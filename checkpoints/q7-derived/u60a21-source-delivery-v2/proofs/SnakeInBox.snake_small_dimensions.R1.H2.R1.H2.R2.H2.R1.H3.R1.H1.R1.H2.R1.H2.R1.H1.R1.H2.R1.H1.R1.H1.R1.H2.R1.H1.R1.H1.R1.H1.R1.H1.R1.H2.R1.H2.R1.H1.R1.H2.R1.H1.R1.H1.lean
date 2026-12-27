import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 4424141)) (.fork (leaf 4407711) (leaf 66524279119897))) (.fork (.fork (leaf 94018647187587) (leaf 4309289)) (leaf 58384685))) (.fork (.fork (.fork (leaf 47514288148) (leaf 53328528777233)) (leaf 767577834835439090877182820374)) (.fork (.fork (leaf 42686259806) (leaf 119311307448473)) (leaf 4227357)))) (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 35738221977645)) (.fork (leaf 4276533) (leaf 1262776220732490710621275799678))) (.fork (.fork (leaf 55614063) (leaf 133605898084451)) (leaf 990414901474535384244131266576))) (.fork (.fork (.fork (leaf 4424193) (leaf 70926889607277)) (leaf 4440531)) (.fork (.fork (leaf 45636067449) (leaf 827006209981051255601953849414)) (leaf 440690401997))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 130305886822477)) (.fork (leaf 4211023) (leaf 70927023824991))) (.fork (.fork (leaf 4506083) (leaf 123709085573325)) (leaf 1188499817268446144018875940960))) (.fork (.fork (.fork (leaf 460020114175) (leaf 440556167885)) (leaf 645)) (.fork (.fork (leaf 64328477483107) (leaf 67627817787491)) (leaf 48317141)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 4276531)) (.fork (leaf 4538783) (leaf 4473257))) (.fork (.fork (leaf 136905775554777) (leaf 16408554645524209763)) (leaf 69823350956087))) (.fork (.fork (.fork (leaf 67627952005219) (leaf 96210421899279)) (leaf 4587989)) (.fork (.fork (leaf 136904298930329) (leaf 35736342732825)) (leaf 139103053717709))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩⟩,⟨⟨⟨(carry (missingC h 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(incC false 8 17 1 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 108] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 57 49 113 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 47781555) (leaf 47245819920)) (.fork (leaf 4473335) (leaf 464584073995))) (.fork (.fork (leaf 450892194535) (leaf 92919001391241)) (leaf 67627683438675))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 54319569)) (leaf 5014110)) (.fork (.fork (leaf 647) (leaf 103915728511021)) (leaf 97318390243373)))) (.fork (.fork (.fork (.fork (leaf 141303419363561) (leaf 451160662759)) (.fork (leaf 473846227747) (leaf 138003542139035))) (.fork (.fork (leaf 123709622493337) (leaf 55237185)) (leaf 103915996749877))) (.fork (.fork (.fork (leaf 58384681) (leaf 26941189365801)) (leaf 105015105675311)) (.fork (.fork (leaf 53823291506) (leaf 1247920940039705221737177874552)) (leaf 55024167))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 54483429)) (.fork (leaf 4497955) (leaf 99517815234611))) (.fork (.fork (leaf 18143082831881) (leaf 101717107974297)) (leaf 653))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 112705109844037)) (leaf 47235773)) (.fork (.fork (leaf 117111747322053) (leaf 58219437)) (leaf 49436541)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 58384657)) (leaf 54532587)) (.fork (.fork (leaf 53330676293661) (leaf 50616333)) (leaf 25839664226311))) (.fork (.fork (.fork (leaf 4587983) (leaf 13745036271621)) (leaf 106114751766673)) (.fork (.fork (leaf 130303739076653) (leaf 46173003905)) (leaf 681))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(monoC false 5 1 (by decide)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩⟩,⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 102] (by decide)) (by decide +kernel))⟩,(incC false 2 5 1 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(monoC false 14 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩,(monoC true 10 6 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(monoC false 20 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 49393565744) (leaf 99513654485043)) (.fork (leaf 18143888236565) (leaf 22541666164741))) (.fork (.fork (leaf 52418793) (leaf 4391293)) (leaf 131407277777123))) (.fork (.fork (.fork (leaf 154) (leaf 26941055115281)) (leaf 141304358772929)) (.fork (.fork (leaf 4334095) (leaf 46574649350)) (leaf 792339655980340863884071403552)))) (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 91818415939715)) (.fork (leaf 419078710031) (leaf 53975463))) (.fork (.fork (leaf 397735486167) (leaf 95110776004621)) (leaf 95115071070253))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 4972590)) (leaf 40669405231)) (.fork (.fork (leaf 53332690018391) (leaf 112706183602251)) (leaf 99513654550581))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 18143888236557)) (.fork (leaf 56908557) (leaf 112713163448397))) (.fork (.fork (leaf 112706183635021) (leaf 140204578824415)) (leaf 140204578889919))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 22541666230281)) (leaf 57645927)) (.fork (.fork (leaf 44) (leaf 461630923525)) (leaf 51533949)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 4342033)) (leaf 51129237069845)) (.fork (.fork (leaf 4473317) (leaf 140204444672215)) (leaf 4440493))) (.fork (.fork (.fork (leaf 4325659) (leaf 42951385169)) (leaf 140202833862815)) (.fork (.fork (leaf 4325697) (leaf 4473303)) (leaf 141304358969537))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 23 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC false 30 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩,⟨(incC false 23 46 9 (by decide +kernel)),(monoC true 7 5 (by decide))⟩⟩,⟨⟨(incC false 9 18 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (dblC h 22 0 (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(monoC false 25 10 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 141304224768245)) (.fork (leaf 85214097530891) (leaf 132506252353737))) (.fork (.fork (leaf 139105067229307) (leaf 141303956250849)) (leaf 423374201629))) (.fork (.fork (.fork (leaf 47961801) (leaf 416125559561)) (leaf 141304358985975)) (.fork (.fork (leaf 68725718556701) (leaf 454113813233)) (leaf 24740957888517)))) (.fork (.fork (.fork (.fork (leaf 51501177) (leaf 1138976170883411369896294056012)) (.fork (leaf 455456154355) (leaf 55531042086981))) (.fork (.fork (leaf 4374801) (leaf 35736342749209)) (leaf 70926889394241))) (.fork (.fork (.fork (leaf 4588005) (leaf 1143923699357457876775989264462)) (leaf 123710025179297)) (.fork (.fork (leaf 123709890896077) (leaf 125908377215173)) (leaf 68727732084845))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 51140685)) (.fork (leaf 49527799858) (leaf 1105924))) (.fork (.fork (leaf 846815668756404478286534066198) (leaf 78624276406403)) (leaf 4596271))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 132506252353681)) (leaf 132505178546321)) (.fork (.fork (leaf 57105189) (leaf 15971647750865510403)) (leaf 891386950410734484999266435112)))) (.fork (.fork (.fork (.fork (leaf 38118957065) (leaf 4440469)) (leaf 134705007239381)) (.fork (.fork (leaf 422031860505) (leaf 438945358537)) (leaf 4456945))) (.fork (.fork (.fork (leaf 118211661586583) (leaf 906244044492249402425136169006)) (leaf 133605897429091)) (.fork (.fork (leaf 118208171548823) (leaf 4211031)) (leaf 415857091337))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩,(incC false 26 53 8 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC false 6 1 (by decide)),(incC false 21 43 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC false 25 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 80] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 54] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(monoC false 23 8 (by decide))⟩,⟨(carry (missingC h 24 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 24 9 (by decide)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60, 36, 20, 116] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 122] (by decide)) (by decide +kernel))⟩,⟨⟨(incC false 25 51 9 (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 99, 75] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 51, 63, 23, 119] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 57, 113, 121] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)) (by decide +kernel))⟩,(incC false 21 43 7 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 471966950177)) (.fork (leaf 141303956250817) (leaf 69827109511223))) (.fork (.fork (leaf 139104664330421) (leaf 95118829920301)) (leaf 4358525))) (.fork (.fork (.fork (leaf 123709085524113) (leaf 57252663)) (leaf 132507192074449)) (.fork (.fork (leaf 4489679) (leaf 123709622460617)) (leaf 463241732871)))) (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 134702322573365)) (.fork (leaf 57039645) (leaf 106115288703129))) (.fork (.fork (leaf 31339772813353) (leaf 4473337)) (leaf 4456953))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 116008879808643)) (leaf 98416693764227)) (.fork (.fork (leaf 403507553001) (leaf 577)) (leaf 472369652513))))) (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 470356140827)) (.fork (leaf 583) (leaf 118207768879239))) (.fork (.fork (leaf 4342109) (leaf 127004935774343)) (leaf 405252596461))) (.fork (.fork (.fork (leaf 727958917284660587363893002246) (leaf 400420168417)) (leaf 4506061)) (.fork (.fork (leaf 4292907) (leaf 141304224686305)) (leaf 1064700371882249584611865968782)))) (.fork (.fork (.fork (.fork (leaf 49289067) (leaf 1129071441200555326253214793800)) (leaf 4243763)) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 44531361898505)) (leaf 53331750412365))) (.fork (.fork (.fork (leaf 4407727) (leaf 53689057392)) (leaf 4407783)) (.fork (.fork (leaf 4456905) (leaf 57219891)) (leaf 88521357615255))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)) (by decide +kernel)),(incC true 27 55 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 108, 112] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(incC false 13 27 3 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(incC true 26 52 6 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩,(incC false 14 29 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 23, 3, 51, 83] (by decide)) (by decide +kernel)),(incC false 11 23 2 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC false 13 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 40] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(monoC true 25 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 132505178579089)) (.fork (leaf 96218744217647) (leaf 4374849))) (.fork (.fork (leaf 58384741) (leaf 1025081454921766890906921844766)) (leaf 469282267927))) (.fork (.fork (.fork (leaf 601) (leaf 476665144109)) (leaf 49305453)) (.fork (.fork (leaf 48895803) (leaf 412903940865)) (leaf 50403315)))) (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 4456873)) (.fork (leaf 414380516099) (leaf 56924943))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 4374837)) (leaf 112707257376845))) (.fork (.fork (.fork (leaf 4325757) (leaf 4292961)) (leaf 56171187)) (.fork (.fork (leaf 31339638497305) (leaf 97318390292525)) (leaf 1049843277800734667185996234792))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 478410187567)) (.fork (leaf 4555177) (leaf 1129071441495734758279226654792))) (.fork (.fork (leaf 35738356211743) (leaf 57809787)) (leaf 134705544077493))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 47782756376)) (leaf 4391267)) (.fork (.fork (leaf 53008689) (leaf 96211495673871)) (leaf 96218744414255)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 4227453)) (leaf 72019286728707)) (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 55630449)) (leaf 31339772813337))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 4407683)) (leaf 4325661)) (.fork (.fork (leaf 70927023825015) (leaf 403641787113)) (leaf 475322802985))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 49 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩,(monoC false 13 6 (by decide))⟩,⟨⟨(monoC false 11 3 (by decide)),(incC false 19 39 7 (by decide +kernel))⟩,(monoC false 19 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC false 20 40 7 (by decide +kernel)),(monoC true 23 9 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 2 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(incC false 13 27 4 (by decide +kernel))⟩,(incC true 29 59 10 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 4473289)) (.fork (leaf 1188499817268455153417153937504) (leaf 426595820325))) (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 4211039)) (leaf 4210999))) (.fork (.fork (.fork (leaf 4391291) (leaf 901291679798411096616602468428)) (leaf 68726792233005)) (.fork (.fork (leaf 54762930304) (leaf 123709085556937)) (leaf 4301323)))) (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 4456897)) (.fork (leaf 665) (leaf 103916265447477))) (.fork (.fork (leaf 22541129293831) (leaf 124807791796355)) (leaf 49930502200))) (.fork (.fork (.fork (leaf 4260137) (leaf 112706183602245)) (leaf 52822711)) (.fork (.fork (leaf 50763807) (leaf 64328745918563)) (leaf 56859399))))) (.fork (.fork (.fork (.fork (.fork (leaf 397467017943) (leaf 4227345)) (.fork (leaf 48856629288) (leaf 4489631))) (.fork (.fork (leaf 747749031476021552104815771662) (leaf 16084238292916330507)) (leaf 136905372803301))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 99513654517813)) (leaf 569)) (.fork (.fork (leaf 4522451) (leaf 404984128237)) (leaf 5218911)))) (.fork (.fork (.fork (.fork (leaf 4588007) (leaf 4260217)) (leaf 4309265)) (.fork (.fork (leaf 623) (leaf 4489645)) (leaf 118211393167559))) (.fork (.fork (.fork (leaf 4456857) (leaf 1138976170883411369896697168012)) (leaf 48699171)) (.fork (.fork (leaf 137997098901619) (leaf 16516641038191779955)) (leaf 1208304440598833875863278518376))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(incC false 28 57 10 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 63 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (missingC h 27 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨⟨(monoC false 21 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)) (by decide +kernel))⟩,(monoC true 23 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC false 9 18 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(incC false 14 29 3 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(monoC false 10 2 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 57 61 125 (by decide) false) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 100615582834823)) (.fork (leaf 655) (leaf 130304812884013))) (.fork (.fork (leaf 4571585) (leaf 4522393)) (leaf 4473241))) (.fork (.fork (.fork (leaf 51304545) (leaf 132506789404873)) (leaf 136905372803303)) (.fork (.fork (leaf 47421063) (leaf 92919001325703)) (leaf 110510650499207)))) (.fork (.fork (.fork (.fork (leaf 141303956250857) (leaf 470624609051)) (.fork (leaf 437603017411) (leaf 140204577906811))) (.fork (.fork (leaf 4489697) (leaf 131403384938543)) (leaf 26939175854089))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 475188568873)) (leaf 49239909)) (.fork (.fork (leaf 22541129293829) (leaf 69825364418639)) (leaf 452771472107))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 55990941)) (.fork (leaf 57729259741193) (leaf 931005867666333557036501762104))) (.fork (.fork (leaf 50599947) (leaf 466060649233)) (leaf 56892171))) (.fork (.fork (.fork (leaf 4506097) (leaf 226)) (leaf 1247920940039705215139034103928)) (.fork (.fork (leaf 35737416622125) (leaf 85221748859011)) (leaf 4555191)))) (.fork (.fork (.fork (.fork (leaf 4260207) (leaf 41743278143)) (leaf 4424165)) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 22541666164743)) (leaf 1267728283084220674327277207680))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 46977351692)) (leaf 4276521)) (.fork (.fork (leaf 437334549187) (leaf 50780193)) (leaf 55777923))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC false 24 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 3 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 24] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩,(monoC false 13 2 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)) (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC false 20 8 (by decide)),(incC true 23 47 7 (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 0 1 (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (missingC h 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 4 8 2 (by decide +kernel)),(monoC false 21 8 (by decide))⟩,(monoC true 17 5 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 61028197523471)) (.fork (leaf 4506031) (leaf 53762445))) (.fork (.fork (leaf 25841275035655) (leaf 137997233135739)) (leaf 4522491))) (.fork (.fork (.fork (leaf 54860307) (leaf 141303419363537)) (leaf 35736342732817)) (.fork (.fork (leaf 113811198697607) (leaf 425119245087)) (leaf 139104127393965)))) (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 4260175)) (.fork (leaf 47797941) (leaf 418944475919))) (.fork (.fork (leaf 53332690051161) (leaf 451026428647)) (leaf 95111044505643))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 124808731320451)) (leaf 124808194449539)) (.fork (.fork (leaf 443643552467) (leaf 123708011454617)) (leaf 136905641074869))))) (.fork (.fork (.fork (.fork (.fork (leaf 70927023824959) (leaf 48502539)) (.fork (leaf 99517816021045) (leaf 52480950366))) (.fork (.fork (leaf 55220799) (leaf 49485699)) (leaf 114912858317001))) (.fork (.fork (.fork (leaf 141302345490649) (leaf 4538829)) (leaf 53778831)) (.fork (.fork (leaf 127008828317795) (leaf 105014032031887)) (leaf 57269049)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 51878055)) (leaf 106114751783085)) (.fork (.fork (leaf 130303739125805) (leaf 88520954912905)) (leaf 1143928535577245169356555534414))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 414783218435)) (leaf 127008023060679)) (.fork (.fork (leaf 426461586213) (leaf 112707257475149)) (leaf 18143888220177))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [35, 55, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 128, 104] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(incC false 27 54 10 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide)) (by decide +kernel))⟩,⟨(monoC false 5 2 (by decide)),(incC false 23 46 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 8 16 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)) (by decide +kernel)),(monoC false 9 1 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (missingC h 46 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 14 4 (by decide)),(monoC false 14 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 128] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(monoC false 27 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(incC false 20 40 10 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨⟨(incC false 28 57 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 133606032564323)) (.fork (leaf 58399683) (leaf 4309347))) (.fork (.fork (leaf 4424185) (leaf 67627683438643)) (leaf 822024830477183337389646970892))) (.fork (.fork (.fork (leaf 99516876496949) (leaf 1242968575345848894931856703606)) (leaf 54303183)) (.fork (.fork (leaf 55528894341157) (leaf 4440571)) (leaf 4309293)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 409816556279)) (.fork (leaf 4424149) (leaf 114912724082765))) (.fork (.fork (leaf 424985010975) (leaf 53332690001999)) (leaf 123709890928845))) (.fork (.fork (.fork (leaf 4489723) (leaf 51337317)) (leaf 70926620958785)) (.fork (.fork (leaf 4473319) (leaf 58384737)) (leaf 4276563))))) (.fork (.fork (.fork (.fork (.fork (leaf 1267728283010415679234809266304) (leaf 4522487)) (.fork (leaf 58384761) (leaf 423642669853))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 122609439695047)) (leaf 53942691))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 683387635040034771392100712452)) (leaf 464718308107)) (.fork (.fork (leaf 14844279480323) (leaf 53332287348821)) (leaf 96218610196615)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 4243757)) (leaf 49633173)) (.fork (.fork (leaf 105014032031895) (leaf 53286355050)) (leaf 53332690051153))) (.fork (.fork (.fork (leaf 405118362349) (leaf 68725987057749)) (leaf 136904298930377)) (.fork (.fork (leaf 4588027) (leaf 443777786579)) (leaf 96217938927759))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(incC false 17 34 6 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC false 27 54 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(monoC false 24 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 2 (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(incC false 26 53 10 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩,(monoC false 15 4 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC false 14 29 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 4440451)) (.fork (leaf 4538777) (leaf 99509896421429))) (.fork (.fork (leaf 140203773452463) (leaf 135805324288227)) (leaf 454248047345))) (.fork (.fork (.fork (leaf 95115071037477) (leaf 950815326183454880137596502112)) (leaf 4538839)) (.fork (.fork (leaf 50812965) (leaf 4538849)) (leaf 54680061)))) (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 390084141765)) (.fork (leaf 101716973658265) (leaf 402030977763))) (.fork (.fork (leaf 88521357598865) (leaf 4358523)) (leaf 411158897403))) (.fork (.fork (.fork (leaf 4563499) (leaf 432904823479)) (leaf 139103322218701)) (.fork (.fork (leaf 96214716899371) (leaf 4325653)) (leaf 428072395559))))) (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 4571545)) (.fork (leaf 4424129) (leaf 48497367))) (.fork (.fork (leaf 57056031) (leaf 119311441666247)) (leaf 50993211))) (.fork (.fork (.fork (leaf 846815668756404478836625522710) (leaf 51132995575837)) (leaf 4407731)) (.fork (.fork (leaf 140204578660475) (leaf 445120127705)) (leaf 56351433)))) (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 4456929)) (leaf 132507057627309)) (.fork (.fork (leaf 42334217707533) (leaf 57990033)) (leaf 69827243728959))) (.fork (.fork (.fork (leaf 4309357) (leaf 119310501748873)) (leaf 439079592649)) (.fork (.fork (leaf 4358441) (leaf 128107668906183)) (leaf 4456919))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 21 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(incC false 4 9 2 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(incC false 12 24 3 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(incC false 18 36 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide)) (by decide +kernel))⟩,(incC false 29 58 10 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(incC false 9 18 1 (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)) (by decide +kernel))⟩,(monoC false 22 10 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 100, 108] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 70927023825007)) (.fork (leaf 132506789388457) (leaf 836910939368709853920291733522))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 51697809)) (leaf 66527500640329))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 1124119076801887445271303995462)) (leaf 127008023044231)) (.fork (.fork (leaf 4530727) (leaf 625)) (leaf 41877512257)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 1228113899115955198964373520496)) (.fork (leaf 635) (leaf 4456849))) (.fork (.fork (leaf 7194383321030331514884) (leaf 4489711)) (leaf 132506789159081))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 136905775440055)) (leaf 443509318355)) (.fork (.fork (leaf 4588017) (leaf 23641312026627)) (leaf 50735906884))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 4227433)) (.fork (leaf 4473315) (leaf 54499815))) (.fork (.fork (leaf 4440533) (leaf 47596229)) (leaf 47601309))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 1247918824308831417896466317432)) (leaf 408474215157)) (.fork (.fork (leaf 66526426865689) (leaf 4571575)) (leaf 136904835915977)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 24740957921293)) (leaf 50370543)) (.fork (.fork (leaf 4227437) (leaf 4489713)) (leaf 470758843163))) (.fork (.fork (.fork (leaf 50976825) (leaf 29139004497941)) (leaf 4260161)) (.fork (.fork (leaf 631) (leaf 135804250415303)) (leaf 4211015))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(monoC false 26 9 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [107, 115, 67] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)) (by decide +kernel))⟩,(carry (missingC h 33 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(incC false 4 9 1 (by decide +kernel))⟩,(monoC false 4 1 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(incC false 16 33 7 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩,(monoC false 19 5 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC false 22 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 123] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 409950790391) (leaf 68725987057741)) (.fork (leaf 76425118900227) (leaf 138005287166179))) (.fork (.fork (leaf 653673446877058986333161201668) (leaf 4555259)) (leaf 121510330736837))) (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 851768033450251791294456725528)) (leaf 468879565591)) (.fork (.fork (leaf 100617059377319) (leaf 4211019)) (leaf 125909315919971)))) (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 39192829977)) (.fork (leaf 4432411) (leaf 657))) (.fork (.fork (leaf 53565813) (leaf 26)) (leaf 250))) (.fork (.fork (.fork (leaf 56679153) (leaf 134702322327605)) (leaf 4342025)) (.fork (.fork (leaf 58022805) (leaf 4563499)) (leaf 68725718491165))))) (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 80823165411331)) (.fork (leaf 83022322917507) (leaf 110512261243017))) (.fork (.fork (leaf 138003407790235) (leaf 7147429601283)) (leaf 58383297))) (.fork (.fork (.fork (leaf 402433680099) (leaf 139104933028021)) (leaf 827006209981051255601953816590)) (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 16084304263614980227)) (leaf 35737416605713)))) (.fork (.fork (.fork (.fork (leaf 4260183) (leaf 139104127590573)) (leaf 80823433846787)) (.fork (.fork (leaf 412769706753) (leaf 443375084243)) (leaf 473980461859))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 43433863553039)) (leaf 639)) (.fork (.fork (leaf 464449839883) (leaf 1064700371882249584611597336622)) (leaf 8246941245443))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(incC false 17 34 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12, 20, 36, 68] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩,(incC true 25 50 6 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 22 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 29 10 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩⟩,⟨⟨⟨(incC false 12 24 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel))⟩,⟨⟨(incC false 19 39 6 (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(incC true 22 44 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276585) (leaf 58384695)) (.fork (leaf 70927023611969) (leaf 54843921))) (.fork (.fork (leaf 4571561) (leaf 4489647)) (leaf 141304224555201))) (.fork (.fork (.fork (leaf 52828443) (leaf 141304358985967)) (leaf 58186665)) (.fork (.fork (leaf 106113677861009) (leaf 51675545682)) (leaf 4506085)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 437737251523)) (.fork (leaf 131407143526567) (leaf 4489665))) (.fork (.fork (leaf 130307497500845) (leaf 109411541508227)) (leaf 4210991))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 141302345490641)) (leaf 45501833335)) (.fork (.fork (leaf 128106594902153) (leaf 97318389293101)) (leaf 742796666782183246296282071052))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 131403384971311)) (.fork (leaf 140204713140347) (leaf 56515293))) (.fork (.fork (leaf 57858945) (leaf 39058595863)) (leaf 103915996995637))) (.fork (.fork (.fork (leaf 42817151055) (leaf 54893079)) (leaf 54876693)) (.fork (.fork (leaf 112713566101581) (leaf 50960439)) (leaf 50944053)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 4260119)) (leaf 138004481663099)) (.fork (.fork (leaf 141304224751841) (leaf 66524279136309)) (leaf 53582199))) (.fork (.fork (.fork (leaf 131404458746027) (leaf 4342045)) (leaf 120407194820635)) (.fork (.fork (leaf 52212482138) (leaf 58039191)) (leaf 4522493))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 2 (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 1 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(carry (missingC h 40 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(incC true 4 8 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 104, 128] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩⟩,⟨⟨(monoC true 28 11 (by decide)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩,(monoC true 12 5 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 70, 38] (by decide)) (by decide +kernel)),(monoC false 22 8 (by decide))⟩,(monoC false 22 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 119] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 46732801155093)) (.fork (leaf 931005867408065628105368862776) (leaf 140203907735783))) (.fork (.fork (leaf 129207851573347) (leaf 4260151)) (leaf 436126442177))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 56335047)) (leaf 44533509398537)) (.fork (.fork (leaf 4522423) (leaf 141303956299993)) (leaf 58384669)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 1193447346517305449837751713954)) (.fork (leaf 402165211875) (leaf 585))) (.fork (.fork (leaf 1267728283084220674326203465856) (leaf 4588003)) (leaf 4571537))) (.fork (.fork (.fork (leaf 4227409) (leaf 131404458745903)) (leaf 47978187)) (.fork (.fork (leaf 127007083520135) (leaf 990414902064898750246649167888)) (leaf 57731139264581))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 70922862583841)) (.fork (leaf 935920755438411884356153589818) (leaf 4571567))) (.fork (.fork (leaf 51173457) (leaf 55974555)) (leaf 4210959))) (.fork (.fork (.fork (leaf 69827243663423) (leaf 52238547)) (leaf 4497955)) (.fork (.fork (leaf 411561599739) (leaf 1242968575382764907675556167798)) (leaf 54335955)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 136905775554793)) (leaf 792339658304644129070137081888)) (.fork (.fork (leaf 92918464454791) (leaf 1257824460501553204927940493436)) (leaf 807196751205625974773244248070))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 4555249)) (leaf 123705863954577)) (.fork (.fork (leaf 4473255) (leaf 106115557138605)) (leaf 460288582399))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 1 (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [4, 24, 40] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 108] (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩,⟨(incC false 12 24 4 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩,(monoC false 6 2 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC false 23 10 (by decide)),(monoC true 18 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(monoC false 29 9 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨⟨(incC false 18 36 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 91, 59] (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 51, 3, 99] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(incC true 19 38 8 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 110512261177481)) (.fork (leaf 53959077) (leaf 34637770743847))) (.fork (.fork (leaf 49796268086) (leaf 2698708711537573147103288501221146424141955106)) (leaf 140200686117039))) (.fork (.fork (.fork (leaf 16404050496141025379) (leaf 4473271)) (leaf 4456887)) (.fork (.fork (leaf 464852542219) (leaf 53328528744465)) (leaf 35736342700049)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 97318524526737)) (.fork (leaf 397601252055) (leaf 841863304062557166928214392852))) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 4522495)) (leaf 871577492225609516479488393296))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 846815668756404478836625522758)) (leaf 4555181)) (.fork (.fork (leaf 53332555767837) (leaf 4505991)) (leaf 69825498701855))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 871577492225609515379708264480)) (.fork (leaf 4325725) (leaf 7129))) (.fork (.fork (leaf 807196751205662003570263212038) (leaf 881482221023039860632889884708)) (leaf 1109271653573455062324326301760))) (.fork (.fork (.fork (leaf 470893077275) (leaf 140204578791547)) (leaf 98)) (.fork (.fork (leaf 51353703) (leaf 69826975031351)) (leaf 1183547452611514839356069757022)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 84122371432583)) (leaf 24740152582149)) (.fork (.fork (leaf 106115691372719) (leaf 1267728283084220674327277469824)) (leaf 136903762026697))) (.fork (.fork (.fork (leaf 43756789853) (leaf 127008962797667)) (leaf 4260177)) (.fork (.fork (leaf 68727597867061) (leaf 4260167)) (leaf 66524279119913))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (leavePort h 48 (sub (by decide)) [50, 51, 53, 57, 33, 17, 114, 115, 117, 121, 97, 81] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 57 49 113 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 22 44 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩,⟨(incC false 9 18 3 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel)),(limitC h true)⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 43, 51, 3, 99] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 24 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 127, 47] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 69827109511255)) (.fork (leaf 57416523) (leaf 140202699514015))) (.fork (.fork (leaf 53926305) (leaf 132506252353741)) (leaf 130304007577645))) (.fork (.fork (.fork (leaf 4399639) (leaf 4334095)) (leaf 434515632827)) (.fork (.fork (leaf 70927023349823) (leaf 107212249784323)) (leaf 1129071441495734758279361364040)))) (.fork (.fork (.fork (.fork (leaf 49616787) (leaf 49076049)) (.fork (leaf 138003407855771) (leaf 70926889590881))) (.fork (.fork (leaf 1084509830362486425114991837238) (leaf 990405230067978467210733617168)) (leaf 55056939))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 688339999733882083300511727622)) (leaf 411427365627)) (.fork (.fork (leaf 69823216672815) (leaf 139104664461493)) (leaf 400554402529))))) (.fork (.fork (.fork (.fork (.fork (leaf 123709890961621) (leaf 66528306044981)) (.fork (leaf 473577759523) (leaf 414246281987))) (.fork (.fork (leaf 4538769) (leaf 931005867666333557035696324664)) (leaf 445254361817))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 29140078338053)) (leaf 70926620696633)) (.fork (.fork (leaf 48051224604) (leaf 48338679)) (leaf 122606218076311)))) (.fork (.fork (.fork (.fork (leaf 787387293610796814962434359326) (leaf 136904298930389)) (.fork (leaf 57449295) (leaf 58384767))) (.fork (.fork (leaf 58384665) (leaf 136904835670185)) (leaf 727958917284696619459446849542))) (.fork (.fork (.fork (leaf 395990442709) (leaf 945862961526514563876414799934)) (leaf 69827243532351)) (.fork (.fork (leaf 4432411) (leaf 48158433)) (leaf 53002939))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩,(incC true 2 4 3 (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC false 15 3 (by decide)),(monoC false 12 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide)) (by decide +kernel))⟩,(incC false 18 36 7 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(incC false 11 23 3 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(incC false 20 40 6 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [28, 32, 60, 64] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(monoC false 8 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(endC h 62 true (by decide))⟩⟩,⟨⟨(endC h 11 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC false 8 17 2 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(monoC false 7 2 (by decide))⟩,(incC true 2 4 1 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 59929625501773) (leaf 4358465)) (.fork (leaf 100617059360903) (leaf 29139004465157))) (.fork (.fork (leaf 49993665) (leaf 53385567)) (leaf 396124676821))) (.fork (.fork (.fork (leaf 452503003883) (leaf 4456911)) (leaf 96217938911367)) (.fork (.fork (leaf 53795217) (leaf 48934106488855)) (leaf 4407803)))) (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 139105066262651)) (.fork (leaf 1059748007188411278803332268172) (leaf 109410601984131))) (.fork (.fork (leaf 107211712913411) (leaf 134702859460661)) (leaf 599))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 136905775325399)) (leaf 123710025179351)) (.fork (.fork (leaf 52232641437767) (leaf 1049843277800703140339202981928)) (leaf 4309291))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325721) (leaf 931005867666333557036501631032)) (.fork (leaf 4424105) (leaf 119311441666201))) (.fork (.fork (leaf 136901614280873) (leaf 43891023967)) (leaf 111610833232003))) (.fork (.fork (.fork (leaf 53420589164) (leaf 140203907735759)) (leaf 132507192058031)) (.fork (.fork (leaf 50601672770) (leaf 4366867)) (leaf 1242968575382764907674482425974)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 95119232573485)) (leaf 4227449)) (.fork (.fork (leaf 48322293) (leaf 127007486189767)) (leaf 1084509830362490931463398277174))) (.fork (.fork (.fork (leaf 66527500640313) (leaf 132504104607917)) (leaf 53332555767885)) (.fork (.fork (leaf 47834326425623) (leaf 141302345474265)) (leaf 123709890961617))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 54] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC false 17 4 (by decide)),(monoC true 4 2 (by decide))⟩,(incC false 8 17 3 (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 6 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [44, 35, 11] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [35, 39, 43, 47] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 53 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 8 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [52, 44, 28] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [41, 35, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 128] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 136903761928345)) (.fork (leaf 138004481728715) (leaf 53332555702301))) (.fork (.fork (leaf 4440523) (leaf 52078248024)) (leaf 87421443301511))) (.fork (.fork (.fork (leaf 53332555800661) (leaf 4587991)) (leaf 35737416605737)) (.fork (.fork (leaf 131403384971431) (leaf 792320313167227029817276104736)) (leaf 4522465)))) (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 431025546033)) (.fork (leaf 136905372803273) (leaf 30239724199943))) (.fork (.fork (leaf 4424177) (leaf 119311441764563)) (leaf 4325755))) (.fork (.fork (.fork (leaf 4227393) (leaf 4407687)) (leaf 34638307680279)) (.fork (.fork (leaf 4489725) (leaf 56875785)) (leaf 4538755))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 138004481728683)) (.fork (leaf 30238247673863) (leaf 66528305913909))) (.fork (.fork (leaf 4407791) (leaf 85214097530899)) (leaf 96214716899343))) (.fork (.fork (.fork (leaf 4522401) (leaf 4440499)) (leaf 40134925950981)) (.fork (.fork (leaf 4276565) (leaf 673482905652448238364382052364)) (leaf 114912455598217)))) (.fork (.fork (.fork (.fork (leaf 415991325449) (leaf 792339658304644129070137147424)) (leaf 1129071441495703231432567619656)) (.fork (.fork (leaf 453979579121) (leaf 4489633)) (leaf 4473301))) (.fork (.fork (.fork (leaf 119310502109321) (leaf 66524816023605)) (leaf 114912455172233)) (.fork (.fork (leaf 129207986053219) (leaf 51484791)) (leaf 26941189365777))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (missingC h 43 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 119] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 64] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(incC false 31 63 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 11] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 68] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC false 21 43 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 68] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(monoC false 25 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 1158778375661147563935220793428)) (.fork (leaf 16079734143533146123) (leaf 408339981045))) (.fork (.fork (leaf 95111044505613) (leaf 136904298930391)) (leaf 4342043))) (.fork (.fork (.fork (leaf 467537224469) (leaf 4260121)) (leaf 50796579)) (.fork (.fork (leaf 575) (leaf 42334217674757)) (leaf 866625127531766708720460480542)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 64328208916533)) (.fork (leaf 4391263) (leaf 4407779))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 112705378295821)) (leaf 419212944143))) (.fork (.fork (.fork (leaf 55450203) (leaf 49256295)) (leaf 87420906365063)) (.fork (.fork (leaf 48731943) (leaf 50870140998)) (leaf 125907840344261))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 4407751)) (.fork (leaf 55530505150469) (leaf 1188490447982663666200514658400))) (.fork (.fork (leaf 96210421899303) (leaf 4506059)) (leaf 52435179))) (.fork (.fork (.fork (leaf 53598585) (leaf 4211027)) (leaf 137997233119347)) (.fork (.fork (leaf 131403384741935) (leaf 136904835915945)) (leaf 15976151900248694787)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 55417431)) (leaf 940910596906454227163330347068)) (.fork (.fork (leaf 4210971) (leaf 1138976170440675999679115264076)) (leaf 106113677910169))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 56695539)) (leaf 46843117578)) (.fork (.fork (leaf 95117218521101) (leaf 4555261)) (leaf 53957525620))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(incC false 16 33 6 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩,(monoC false 21 9 (by decide))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39, 63, 15, 111] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩,(incC false 23 46 10 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(monoC false 13 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 10 4 (by decide)),(carry (missingC h 34 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩,(monoC false 30 10 (by decide))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (missingC h 57 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 40133315338245)) (.fork (leaf 123709622509721) (leaf 61029271330831))) (.fork (.fork (leaf 123708011454609) (leaf 52232641470487)) (leaf 413038174977))) (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 1064700371882249584611865968686)) (leaf 122606352326811)) (.fork (.fork (leaf 1242966761957119472988094644342) (leaf 16516702610843853027)) (leaf 14844816416771)))) (.fork (.fork (.fork (.fork (leaf 121510599237829) (leaf 4227421)) (.fork (leaf 105015105871919) (leaf 871577492225609516479219892256))) (.fork (.fork (leaf 140202833862871) (leaf 1049828770395719859609753681960)) (leaf 1049843277800734667185996464168))) (.fork (.fork (.fork (leaf 16512198461460668643) (leaf 452637237995)) (leaf 55253571)) (.fork (.fork (leaf 136905775308983) (leaf 99509359386645)) (leaf 4522419))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 757673105447744466510940487698)) (.fork (leaf 101716972740661) (leaf 633))) (.fork (.fork (leaf 40132468775) (leaf 478275953455)) (leaf 4407799))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 827006209981051255601953849358)) (leaf 48857825)) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 128107668906181)) (leaf 141304224751809)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 817101480593356630685620125706)) (leaf 123709622493385)) (.fork (.fork (leaf 4292909) (leaf 35738356146207)) (leaf 140204444672231))) (.fork (.fork (.fork (leaf 851768032564776548909739212824) (leaf 455858856691)) (leaf 1084509830362490931464203714614)) (.fork (.fork (leaf 120406926319643) (leaf 12644987756547)) (leaf 467805692693))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [47, 55, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 11] (by decide)) (by decide +kernel))⟩,(incC false 19 39 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 115, 107, 91, 59] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 113 117 125 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 113 117 125 (by decide) true) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,(incC false 11 23 1 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 51157071) (leaf 408205746933)) (.fork (leaf 140204578824383) (leaf 125909316690019))) (.fork (.fork (leaf 122) (leaf 469416502039)) (leaf 4456879))) (.fork (.fork (.fork (leaf 109412615250051) (leaf 96218744414351)) (leaf 99517413531813)) (.fork (.fork (leaf 136905641205941) (leaf 114912724066501)) (leaf 51541311568)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 58384765)) (.fork (leaf 52883652708) (leaf 47832447000599))) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 139103322218709)) (leaf 96218475782191))) (.fork (.fork (.fork (leaf 50419701) (leaf 679)) (leaf 4260193)) (.fork (.fork (leaf 122609976598687) (leaf 138005018534011)) (leaf 172))))) (.fork (.fork (.fork (.fork (.fork (leaf 15944730714125) (leaf 37933755179011)) (.fork (leaf 841863304062539150880236142612) (leaf 132507057823917))) (.fork (.fork (leaf 141302345490653) (leaf 99517816152117)) (leaf 1030033819615609697566438064160))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 133606166782051)) (leaf 129208120270947)) (.fork (.fork (leaf 53330676293663) (leaf 70927023808609)) (leaf 141304358985919)))) (.fork (.fork (.fork (.fork (leaf 40133852209157) (leaf 50386929)) (leaf 103915460059181)) (.fork (.fork (leaf 851768033450251791294590943256) (leaf 1084509830141125496230477217846)) (leaf 123710025162911))) (.fork (.fork (.fork (leaf 476933612333) (leaf 52058301)) (leaf 136904835801289)) (.fork (.fork (leaf 413172409089) (leaf 53331750412305)) (leaf 66528440164439))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC false 23 9 (by decide)),(incC false 16 33 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(incC true 25 50 10 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (missingC h 39 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC false 19 8 (by decide)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 6] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 82, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)) (by decide +kernel)),(monoC false 19 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(monoC false 28 9 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(incC false 19 39 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 56711925)) (.fork (leaf 132505178595533) (leaf 4506057))) (.fork (.fork (leaf 48453926946) (leaf 42280214599)) (leaf 110512261111943))) (.fork (.fork (.fork (leaf 50223069) (leaf 1010224359954776731096469012504)) (leaf 1010224360840251973481320841240)) (.fork (.fork (leaf 132506789404841) (leaf 4325753)) (leaf 831958574674898568059919368264)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 4243813)) (.fork (leaf 35738356211759) (leaf 4243805))) (.fork (.fork (leaf 132503030849709) (leaf 50064736314)) (leaf 4555235))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 467671458581)) (leaf 35736342749201)) (.fork (.fork (leaf 693292364427837485998026178580) (leaf 133606435217507)) (leaf 1109271653573446052925511303232))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 133)) (.fork (leaf 55073325) (leaf 57432909))) (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 132506789388489)) (leaf 55958169))) (.fork (.fork (.fork (leaf 4538837) (leaf 4505987)) (leaf 99509627953173)) (.fork (.fork (leaf 70926889607261) (leaf 53331750395921)) (leaf 113811198828687)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 49649559)) (leaf 80814775779332)) (.fork (.fork (leaf 767577834835412069279418597398) (leaf 846815668756377456688769843222)) (leaf 53152120936))) (.fork (.fork (.fork (leaf 56367819) (leaf 48715557)) (leaf 4530727)) (.fork (.fork (leaf 408071512821) (leaf 1010224360840251973481320742936)) (leaf 1010224360840251973481186525208))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC false 18 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 48, 56, 104] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(monoC true 26 7 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(monoC false 15 5 (by decide))⟩,(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩,(carry (missingC h 51 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(monoC false 10 3 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨⟨(incC false 16 33 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 49092435) (leaf 42414448713)) (.fork (leaf 112711552868493) (leaf 141304224768237))) (.fork (.fork (leaf 4391269) (leaf 140200686117023)) (leaf 461765157637))) (.fork (.fork (.fork (leaf 119310502125765) (leaf 55810695)) (leaf 668530540958600925356459376646)) (.fork (.fork (leaf 140203907735727) (leaf 53221707)) (leaf 435857973953)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 13745036271623)) (.fork (leaf 68727329169461) (leaf 50042823))) (.fork (.fork (leaf 54663675) (leaf 66526963769429)) (leaf 136901614280857))) (.fork (.fork (.fork (leaf 435992208065) (leaf 4571565)) (leaf 58006419)) (.fork (.fork (leaf 132503030833297) (leaf 5021876)) (leaf 14844413698051))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 106115288703145)) (.fork (leaf 101716973494325) (leaf 127005338427527))) (.fork (.fork (leaf 53017886822) (leaf 1109252612881106658073752371264)) (leaf 30238650343447))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 4243797)) (leaf 128104447402121)) (.fork (.fork (leaf 4407767) (leaf 30239724216359)) (leaf 43488321625)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 767577834835439091427274178582)) (leaf 55401045)) (.fork (.fork (leaf 461496689413) (leaf 97318390276241)) (leaf 4358451))) (.fork (.fork (.fork (leaf 70925010280529) (leaf 4292929)) (leaf 114912724066449)) (.fork (.fork (leaf 121509793800269) (leaf 54091759734)) (leaf 43085619283))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC false 12 4 (by decide)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(incC true 3 7 2 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(monoC false 17 7 (by decide))⟩⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,(monoC true 15 4 (by decide))⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (missingC h 58 (by decide)) (by decide +kernel))⟩,(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 138005152948451)) (.fork (leaf 4227417) (leaf 4440525))) (.fork (.fork (leaf 400822870753) (leaf 72019286777859)) (leaf 1158785629363639204299945443412))) (.fork (.fork (.fork (leaf 95119231787051) (leaf 87421577519247)) (leaf 114912724033613)) (.fork (.fork (leaf 444985893593) (leaf 4243741)) (leaf 87421577486363)))) (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 57826173)) (.fork (leaf 1223161534459014884902752075886) (leaf 136904835899561))) (.fork (.fork (leaf 42682916941) (leaf 409682322167)) (leaf 50010051))) (.fork (.fork (.fork (leaf 4292893) (leaf 50467438656)) (leaf 134705812644067)) (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 57678699)) (leaf 123705863905425))))) (.fork (.fork (.fork (.fork (.fork (leaf 50583561) (leaf 1228113899115955196763739390064)) (.fork (leaf 861672762837928402911926845516) (leaf 135805726941411))) (.fork (.fork (leaf 134702591025205) (leaf 4456951)) (leaf 931005867666333555936184696888))) (.fork (.fork (.fork (leaf 54139323) (leaf 66528440148023)) (leaf 29140078370853)) (.fork (.fork (leaf 990414902064898750246514917392) (leaf 469148033815)) (leaf 39033669476355)))) (.fork (.fork (.fork (.fork (leaf 4276519) (leaf 51129237069837)) (leaf 1267728283084202655529647472768)) (.fork (.fork (leaf 52232775720983) (leaf 56154801)) (leaf 402299445987))) (.fork (.fork (.fork (leaf 57285435) (leaf 118210990497927)) (leaf 53554823278)) (.fork (.fork (leaf 4374813) (leaf 88521357615247)) (leaf 48142047))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC false 11 23 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 9 19 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(incC false 17 34 5 (by decide +kernel))⟩,(monoC false 17 5 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(monoC true 27 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC false 20 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 62, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 6, 46] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 11] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(incC false 12 24 5 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (missingC h 54 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,(monoC false 7 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 4374825)) (.fork (leaf 11545476112387) (leaf 47380054034))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 53332555735117)) (leaf 122608365592731))) (.fork (.fork (.fork (leaf 69825498701911) (leaf 125906229502117)) (leaf 4407759)) (.fork (.fork (leaf 4587981) (leaf 4292989)) (leaf 4268551)))) (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 4522489)) (.fork (leaf 69827243729007) (leaf 112705378295877))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 40266702889)) (leaf 91819355463811))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 460154348287)) (leaf 51320931)) (.fork (.fork (leaf 641) (leaf 72018481422339)) (leaf 1247920940039705221737177612408))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 127005875364007)) (.fork (leaf 130) (leaf 51129505521691))) (.fork (.fork (leaf 44964896879) (leaf 49059663)) (leaf 53332689952847))) (.fork (.fork (.fork (leaf 455724622579) (leaf 59930430972003)) (leaf 46732801122309)) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 140204578889967)) (leaf 476799378221)))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 121510599237781)) (leaf 141303956300021)) (.fork (.fork (leaf 469013799703) (leaf 127008828350631)) (leaf 5218380))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 123709622395033)) (leaf 955748349207967563039883952259)) (.fork (.fork (leaf 1158785629363652716749034520660) (leaf 4260135)) (leaf 49272681))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩,(monoC false 24 8 (by decide))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(monoC false 12 2 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 74] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 25 50 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)) (by decide +kernel))⟩,(carry (dblC h 37 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)) (by decide +kernel))⟩,(monoC false 13 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 52074687)) (.fork (leaf 105015642808479) (leaf 4465183))) (.fork (.fork (leaf 465926415121) (leaf 100615985504407)) (leaf 629))) (.fork (.fork (.fork (leaf 4407763) (leaf 51517563)) (leaf 421897626393)) (.fork (.fork (leaf 4276505) (leaf 4227369)) (leaf 132505178595473)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 466194883345)) (.fork (leaf 871577492225609516479488393248) (leaf 473711993635))) (.fork (.fork (leaf 57465681) (leaf 411293131515)) (leaf 4596271))) (.fork (.fork (.fork (leaf 54696447) (leaf 130305886871629)) (leaf 965653078595662189055595044870)) (.fork (.fork (leaf 4211071) (leaf 1109271653573455062323789299776)) (leaf 132507191861423))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 56498907)) (.fork (leaf 4227429) (leaf 1228113899115955198962762645616))) (.fork (.fork (leaf 4456959) (leaf 891386950410734484999266664520)) (leaf 85214231765019))) (.fork (.fork (.fork (leaf 4424189) (leaf 38521659407)) (leaf 68725718556749)) (.fork (.fork (leaf 95115071037453) (leaf 4538831)) (leaf 106115691372703)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 132506252353743)) (leaf 56531679)) (.fork (.fork (leaf 866625127531762202371785605150) (leaf 76424849481731)) (leaf 414514750211))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 53614971)) (leaf 1138976170883411369896697167948)) (.fork (.fork (leaf 123709085556881) (leaf 68726792429613)) (leaf 698225385127853240133640929290))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(monoC false 28 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 23 47 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(monoC false 25 9 (by decide))⟩,(incC false 25 51 8 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩⟩,⟨⟨(monoC true 26 9 (by decide)),(incC false 18 36 6 (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 36, 116] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩,(monoC true 21 7 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39, 63, 15, 111] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(incC false 20 40 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(monoC true 5 5 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 128108608643239)) (.fork (leaf 136901614297269) (leaf 58384705))) (.fork (.fork (leaf 4292987) (leaf 138004750229731)) (leaf 138004616012003))) (.fork (.fork (.fork (leaf 4555263) (leaf 54628696190)) (leaf 54494462076)) (.fork (.fork (leaf 52254933) (leaf 767577834835439091427274276902)) (leaf 1178595087991454503742496538716)))) (.fork (.fork (.fork (.fork (leaf 16512136888808595571) (leaf 4571551)) (.fork (leaf 35737953558581) (leaf 95115071037483))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 57072417)) (leaf 56138415))) (.fork (.fork (.fork (leaf 42145980485) (leaf 4571553)) (leaf 1143928535060736335292688089166)) (.fork (.fork (leaf 57613155) (leaf 4440501)) (leaf 117110136316053))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 136904835899593)) (.fork (leaf 4506001) (leaf 123709085573321))) (.fork (.fork (leaf 69827243728991) (leaf 140203773255855)) (leaf 131407143362735))) (.fork (.fork (.fork (leaf 48682785) (leaf 58384719)) (leaf 48934106603603)) (.fork (.fork (leaf 141304358969569) (leaf 649)) (leaf 55827081)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 4555189)) (leaf 51138609226)) (.fork (.fork (leaf 4473321) (leaf 123705863954585)) (leaf 106114751766697))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 4211043)) (leaf 4588001)) (.fork (.fork (leaf 110511187435657) (leaf 4260223)) (leaf 4506087))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 4 (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 29 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 57 61 125 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(monoC true 19 5 (by decide))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 27 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC false 10 1 (by decide)),(endC h 38 true (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩,(carry (missingC h 36 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 4555265)) (.fork (leaf 423508435741) (leaf 57629541))) (.fork (.fork (leaf 4571523) (leaf 1158785629216065251710269030484)) (leaf 51944013910))) (.fork (.fork (.fork (leaf 128105521160359) (leaf 141304224751857)) (leaf 1064700371365736244199323451438)) (.fork (.fork (leaf 58203051) (leaf 87421577420827)) (leaf 46440415236)))) (.fork (.fork (.fork (.fork (leaf 65426780774423) (leaf 134702322065461)) (.fork (leaf 1163737994057491022556762914902) (leaf 33538661785629))) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 139105067032699)) (leaf 139105067163771))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 69825498701903)) (leaf 134702322458677)) (.fork (.fork (leaf 4235779) (leaf 4407755)) (leaf 38655893521))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 51714195)) (.fork (leaf 52615425) (leaf 437468783299))) (.fork (.fork (leaf 52617515) (leaf 48934106603545)) (leaf 66526426882133))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 472235418401)) (leaf 138005018599603)) (.fork (.fork (leaf 58384725) (leaf 4424089)) (leaf 119311441764553)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 463107498759)) (leaf 51861669)) (.fork (.fork (leaf 51407077454) (leaf 1143928535577249675704961974350)) (leaf 74225826193411))) (.fork (.fork (.fork (leaf 51681423) (leaf 1084492905179650891422031331382)) (leaf 35737953542169)) (.fork (.fork (leaf 29138736029701) (leaf 141304358904033)) (leaf 1064700371882245078263190896686))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩,⟨(incC false 26 53 9 (by decide +kernel)),(monoC true 27 8 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 84 [83, 92, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 27, 43, 59] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(monoC false 26 10 (by decide))⟩,⟨(monoC false 31 10 (by decide)),(incC true 4 8 3 (by decide +kernel))⟩⟩,⟨⟨(endC h 20 false (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 41 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩,(monoC false 27 8 (by decide))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC false 26 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 103915459813421)) (.fork (leaf 51124299) (leaf 737863646672391243276268879882))) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 70926620958809)) (leaf 123709622509769))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 122609976631495)) (leaf 4301323)) (.fork (.fork (leaf 57662313) (leaf 4555237)) (leaf 55433817)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 70925010083873)) (.fork (leaf 100615985488007) (leaf 4276581))) (.fork (.fork (leaf 56548065) (leaf 52642485)) (leaf 1163737994057491022557568221270))) (.fork (.fork (.fork (leaf 51809779796) (leaf 96216999387271)) (leaf 69823350956063)) (.fork (.fork (leaf 439213826761) (leaf 68727732084829)) (leaf 4538835))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 66526963769431)) (.fork (leaf 4555201) (leaf 4260113))) (.fork (.fork (leaf 4424109) (leaf 762606125262424593148619816980)) (leaf 99513654485013))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 4243755)) (leaf 4210987)) (.fork (.fork (leaf 112707257344069) (leaf 891386950410702958152473182248)) (leaf 4325657)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 4440549)) (leaf 4227373)) (.fork (.fork (leaf 4227457) (leaf 140202833862863)) (leaf 1138976170883411369896696709196))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 4424137)) (leaf 45631544647683)) (.fork (.fork (leaf 128108608643271) (leaf 4268551)) (leaf 4235779))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel))⟩,⟨(monoC false 23 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 27 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 8 (by decide)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 5 11 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 54, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 60, 36, 20, 116] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 4276579)) (.fork (leaf 405386830573) (leaf 120406926254107))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 4440541)) (leaf 53330676293649))) (.fork (.fork (.fork (leaf 50198970428) (leaf 5014111)) (leaf 139100905971885)) (.fork (.fork (leaf 70925010313297) (leaf 72019286745091)) (leaf 72018749874179)))) (.fork (.fork (.fork (.fork (leaf 112706183602189) (leaf 4424081)) (.fork (leaf 141302345244833) (leaf 4227381))) (.fork (.fork (leaf 4325683) (leaf 85222151577731)) (leaf 452368769771))) (.fork (.fork (.fork (leaf 105015642808487) (leaf 141304358969585)) (leaf 57088803)) (.fork (.fork (leaf 66527500738601) (leaf 55040553)) (leaf 990414902064898750246649135120))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 1188499817268455153417690808416)) (.fork (leaf 50026437) (leaf 141303419248833))) (.fork (.fork (leaf 136905372803241) (leaf 4260111)) (leaf 101717107974313))) (.fork (.fork (.fork (leaf 414648984323) (leaf 1134023806189564056888371396682)) (leaf 4587977)) (.fork (.fork (leaf 688339998553290462583100424198) (leaf 127005338443943)) (leaf 4506063)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 1044890913106860332580175134758)) (leaf 4424161)) (.fork (.fork (leaf 53205321) (leaf 4522453)) (leaf 455590388467))) (.fork (.fork (.fork (leaf 54352341) (leaf 123708011454623)) (leaf 471027311387)) (.fork (.fork (leaf 58384693) (leaf 4366867)) (leaf 4342113))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel))⟩,⟨(incC false 14 29 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 29 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 40, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [83, 87, 91, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(monoC false 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC false 20 40 9 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 27, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩,(incC true 26 52 11 (by decide +kernel))⟩,⟨⟨(endC h 25 true (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 53401953)) (.fork (leaf 401896743651) (leaf 1158785629363652716749034913876))) (.fork (.fork (leaf 55531042021381) (leaf 1188499817268455151218130681952)) (leaf 4358463))) (.fork (.fork (.fork (leaf 119307817394325) (leaf 43354087511)) (leaf 70925010313305)) (.fork (.fork (leaf 99515801968661) (leaf 130306155323469)) (leaf 121510062301261)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 1267728283084220669928156954752)) (.fork (leaf 1228113899115955198964373258352) (leaf 4555257))) (.fork (.fork (leaf 49665945) (leaf 1163730740281207899548793618518)) (leaf 671))) (.fork (.fork (.fork (leaf 114912723574861) (leaf 4465183)) (leaf 4440573)) (.fork (.fork (leaf 4522497) (leaf 53025075)) (leaf 5021748))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 44025258081)) (.fork (leaf 593) (leaf 53332287348761))) (.fork (.fork (leaf 135805190037703) (leaf 48722395174)) (leaf 48588161060))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 4473299)) (leaf 140204578857083)) (.fork (.fork (leaf 56187573) (leaf 400688636641)) (leaf 85221614641283)))) (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 53188935)) (leaf 615)) (.fork (.fork (leaf 124802288099427) (leaf 4374835)) (leaf 51894441))) (.fork (.fork (.fork (leaf 4407775) (leaf 54712833)) (leaf 4407719)) (.fork (.fork (leaf 1228113899115946189564484649072) (leaf 643)) (leaf 53746059))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩,⟨(incC false 12 24 2 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 108] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 64] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC false 15 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (missingC h 18 (by decide)) (by decide +kernel))⟩,(carry (missingC h 17 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 19 8 (by decide)),(incC false 11 23 4 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩,(monoC false 27 10 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 6 2 (by decide))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3aac13d4ed78c5209ea767cab71c363b3a76ac321127e38047028abe9da70b9c13d4ed1956e3b3e5a3827a9d9b2cec2814ecb99be0af2764c43d12821bb46278db105be3b02763c7450dea154469e803d09420cbc1d0817d1c323b16314827a9d872e243c783469d832efc7608cc5198e2c442f9809b0b313b0673f8aaf025a265404d8b11199617ca75fce8118fa0c3c0f588691d213aee7598ebb0cca301437680e31d393af624c80371392066c72283fe9d773acc33280e31a020d0a75cc7ff1d670a3475bca2305be2efc75a8eb7198e332c7594eb79d6e0da447f8a2307f20b7c613809b1b1217ca75bc12d0b322abc73f8cc51622360c6c285f3184e1f0c1fc88fe9d6b33246668eb398e239fc5888eb1932a2aba757cd17185d3ab61c684a10aa13aae314899a9d530adc4c34ea78a8a10f40a3892118ea1c540828b9f02462a6a752cab70e8a2d1c4cd8e9e9d47140c2f94ea1838e167c3e586291d3f12ac707827a9d3b3a4c6d88c4f0be60b7c04d4e9b85c201e274ccbbb1d293a5e3df8e95923e1482749cdaf068633fc6134e919cae3974747c5371ab624da746cd5d1abe3a2e29b8e55126d3a267448e1d15c93a261d08d5d15ca396429b4e8784f6385c5724e8597da3a0e5b08e8198fa109273fc85b0e1d39f6215868c9cf729443464e798ca21a3273bc1ef0d1939d65b3868c9ce71dac3464e71925a1a32737c5310d1939b6020868c9cd730ec3464e6990621a32733c2c90d19399634684ed0455398e3468bab0455398634683550455397e346897d04553976346857f0455396e3468a8f04553966346868f0455395e346823104553956346846d0455394e346854f12f1394634680e712f1393e3468c0d12f13936346880712f1392e38287aa9c930ab43d54e47919a1eaa722c4d50f55390e03787aa9c8331ac3d54e3f92f2214c3464e3d92f2104c3464e3b92f228dc3464e3992f218dc3464e3795ce25e271ac27f12f138ce25689789c63012c4bc4e2f988e25e2716c83712f138ae1f789789c5328544bc4e278c2225e2712c58712f1388e44e89789c4325e4540857c9c3f25e410e857c9c3b25e45cd857c9c3725e41a2857c9c3325e44b5857c9c2f25e42b5857c9c2b25e4615857c9c2725e4412857c9c2325e41e9857c9c1f25e44fe857c9c1b1a3412681109c171a3424181109c131a3400f81109c0f1a3465081109c0b25e44c284669c0725e42c284669c0325e408e84669bff25e454c84669bfb2f743d54dfb87761eaa6fcc9e30f5537de2f087aa9beb05fc3d54df395f61eaa6f8c6f70f5537be14d87aa9bdb22f43d54deb898a1eaa6f4c0610f55379e25187aa9bcb1eac01f83509bc71eac61c83509bc31eac41783509bbf1eac1f083509bbb1eac50483509bb71eac30183509bb31eac0d183509baf1eac59083509bab1eac39083509ba71eac16283509ba31eac47183509b9f1eac27583509b9b1eac5d483509b97189c0884dc9838a04426e3cb45022137163a181109b870b940884dc1920e04426dfc50b022136f605181109b772f1c0884db98f9204426dbc111183e2a326dac11107962a326d9c1110bda2a326d8c111161e2a326d7c1110e0e2a326d6c1111312119a6d5c1110b12119a6d4c1110242119a6d3c111153e119a6d2c43b0f55368e23386630221368623382010221367e2338b7902213676233877f0221366e09584669b332ab42334d978d4e119a6cacca308cd364e44884669b2311342334d8f94e2119a6c6c467160600026c5c467054600026c4c467099a00026c3c46700d200026c2c467109a00026c1c467081a00026c0c5c3045535fe0ae822a9afb1b541154d7b84ee08aa6bcc4a7045535de022822a9aeb31041154d73906a08aa6b8c3e9045535be046822a9adb2ebc1154d6b8f6208aa6b4c35b0455359e4c0822a9acb08ac65c868c9ac708ac451868c9ac311741154d5f845615cc3464d5d84560f643464d5b845628143464d59845628942be4d57845618842be4d55845607042be4d5384562d042be4d518a320d426a7c0b506a135365eb83509a972e642be4d498f3a15f26a3c3410af935164b3857c9a8715f42f889789a8315f438689789a7f0acc2be4d3d8afa0bfc4bc4d3b991e0d4269cc74d06a134de48883509a6b144c1a84d338fa60d42698c37906a134be4d083509a5b0d4404487aa9a570d445d687aa9a531eb41a84d2786a20d5c3d54d2586a204543d54d2386a22a443d54d2186a21a443d54d1f86a208cc3d54d1d86a200243d54d1b86a232dc3d54d1986a21a143d54d1786a2041c3d54d158a8e0d42689c0f5151934464638a8c9a1f13445464d0d80d62a32685cc67151934264288a8c9a0f10445464d05951a02cc0884d038fae2a32680ca8d0862044267fca8d14a6044267eca8d0cae044267dca8d0bde000267cca8d031e000267bca8d0e16000267ac35107e61eaa679c1b506a133c6599835099df1cc41a84ced85aa0d42675c8f506a133a627e835099cf00045da8a8c99cb00043dd8a8c99c700041b28a8c99c31d1c0004cdf814e000266ecbcb0001336e3e6800099b321ac0004cd7884e000266aca4d0001334e0008ad708cd334600086cf08cd333e0008a0708cd33360008b1f08cd332e000871f08cd332600084e908cd331e000808708cd33160008ba708cd) (q (ReplayFast.packedGroup 6 0x30641e282a50f2a171c5fd8e3b1c5e39d449284870842118455a5077998a3e340a450758dce34ec58388e520e70a9c5e28d28a0e31e84837cc2d057621842928eb8a0db31c4588506ba0d23f342a882971d0e0e84314899b20cd41a670e8ae4a0cf34f42558e1115c941965638a5ca0c719c411650618f2e052a82fd01f1fc631a282ec9bf0791416e26e8986a0b3406c81d505788c22bd282ac5db02f1402e6d2900aa0a73fec37850519e5e29f2827cf3f044d41361138458a097386c13d50498a6e24dc7dd8766a08f23dc0ca815aa08b0bf4821ca9b047a262c5425035a06a331458885991d7616d44908c750e2a04145cf8123153541066b184f2a07f206c33c8ab7121222e46078c970b7640fc49b8fbb1f861d9c3a285370b3e396c228856507d940fe72a8e610a6e0fb47408565071a1144250859f0aa21bd43a2503d9e82385422a88990786305c4f486d11e7236746d08de6a07701744e450398d16364c1a650379a763bc460982a6a06b39fc557812d1d7616d44908c750e2a04145cf8123153540ce7e88c26a063301433285b5205f248454d8c7502461c545cf8104a05b331c6628a9b02462e7c082871518ea24842da8ebb1dba166439d8b110f8640ae6c185f2a0531bb44a08342a04f0c1c812cc750e2a04145cf902382462a6a810c9af05ba1d946d28f41086a20a480e82269fbb3f74660501f9f4a0d845808f3b034d40762349005043d406e7ff8af4a033037480bc48d08c5405620c901388de40460ca8b14a01f2d243cb8c569d473db45454eb5999e3a8c75a4ff79f2a37b40bd8ff6a01b1d94545500b9052087a804cd871b163b02803cf3f1bcd40165c68242a00736941eb90031fd62e72801cda51c9616541eb89d8a00316dc33881e09fff11846604ffd9bda36947018dff173a3fac5794ffb937e301a7fcc9871ed23fde0ee8a7a9feb3dcc2828901130e1e6c31680489fe72b747ba80d69fe305e42ed87129fdf12342934fed971a11ba7f5cc07137e32d27f4c6710d393f9e41489d89fcb264474a4fe387923f864df82749fbf20647eec461002d3f6e23b85db001d3f666608fd788c232b2764cec91d253f5602788f309620d8c6c38d8b1d82086c16f8edd0b6a248463a8715020a2e7c0918a9a9fa730143764fd1989e0b7a75cc21b159a080c75c4fc59f8a2b9473283ec9f9f385470d84ab04f62d1c0994fcd95ca387472c8e5f1f9a3eec49b8d5b1abe3f2a7e6c8870b760c3c3b3838d09423a227e5c53707423a047e4c38d09413f1e7dd89369f8b3b5c5724eab9c2a386c7554ed79c2e387c1b18167127621e42d4875509ae15942288ed70b3d3f0e187838d0942154426186f5181e2b947e0cc971cb23efe2dd87670a6d3ef614080db14ba2b1c48e8c6d184219e43a28ecf0b3e11442b284d70eaa16a443c893b02ce0d8a7ddcc7d10d13a0674081ea9d073a0c0654eb381c63aca75bcaf11d6d3a561808e949f7303045f04fb78fc20e027dac9ab0b593ece35f82669f63126401b4faf991a21fa7d6c43914c53eae33081fc9f532ddc3bd4fa7864224fa7d2c54101c13e8e5ff87fa9f430e9c4e84f9f8b9a05b27cec4b500a13e6e625883a9f330fd450d4f978c2e06da7cacb350e693e4e16c88f89f2313fc04b4f8f82522a9a7c6c6a304953e2e23f801a9f1332744464f87889229b27c2cb890f1d3e0e19989569f0315640784f7f8cd23a627bec2091d313dee5c18e989ef31e1474c4f7786563a627bac94d1d313dce74c851f0f5537f66fe8e989ee31aec74c4f6f84c63a627b6c4951d313dae0198e989ed3322474c4f6790f63a627b2c4371d313d8e5308e989ec3197c74c4f5f83f23a627aec3671d313d6e74c898d1d2d3d6674c858f1d2d3d5e74c81251d2d3d5674c8aa31d2d3d4e74c86a11d2d3d4674c82471d2d3d3e74c847b1d2d3d3674c80191d2d3d2e74c8c991d2d3d2674c88891d2d3d1e74c84451d2d3d1674c8a6b1d2d3d0e74c866d1d2d3d0674c89270f553cfe74c852b0f553cf642d80949e771edc74c4f3990b6179c2334f3791663a5a79ac4bb1d2d3cce02b8e969e63314c74b4f2f90863a5a796c3fd1d2d3cae74b803906a134ee69d8e969e533a5c44083509e4f300474b4f258ffa3a5a791c3a91d2d3c864e98e969e3f173c74b4f1d82de3a5a78dcaed1d2d3c663748e969e2f0a2474b4f15896e3a5a789ce99111e3a5a788ce9908963a5a787ca6f1d2d3c3674b866f1d313c2e74b8b8b1d313c2674b87911d313c1e74b89591d313c1674c855b1d2d3c0e74b80f31d313c0674b8c151d313bfe74b88111d313bf674b8c611d313bee74b832506a13be674b894306a1345668a8e969def3a5c19f8e989deb159c74b4ef381fa3a5a778cc231d2d3bbe40e8e969ddb0f3c74b4eeb93ea3a5a774cbff0ff6042a773c7f90cb61adc17d8b01035d3a9e75381729dcb272c1b14ee39d32288424a8a830fb63b8600b8edf88c218e2766ce851d0231f401e86cd071a0e8418781eb10d23a32764c43d1b1a362c6c38ec91282309c3768ccf1d6a20fc76685f29dbb3acc3328c0501c61bb46278e929db7387c572881b0cf23b3c7108e1b1c2a1bd42a88edb1d0231f47428e211c360c3c0f5886907da3a342b283a108a21b342cf832f02fa3b5a76dc38d007a128419783a102fa3b6669e8eab8956) (ReplayFast.packedGroup 6 0x70c25e89db0652220c4d981e509ca413475c830718ea1c540828b9f048a0b4c36f80db14ba2b1c48e8c6d215e3b343c49085216a2a6a826c3631b0e37fc7008e031c0a388410d87b5176613dc5968ecd206a20ac45287891662160c8428fbd0e520fb436b8e0917f231142488b6ca1bf3ae462a8177198e345c61783490a5e207c77c8cd71a76304c4aa8cc512de2fbc4768f8719fa33241af8983011e42a469f8d411a3633642b7838f08ae3e9c06687a51dd226f42038fa9121a3cbc53e8fb11e363edc3d183110d261e346b08d651f22093c2278673066e064c5c88fab1f0200442878949039218ac5168a670786305c2ae8463094a16042108f59165a437c7a58f4d1e9e3d4408f867f209a04043f983e7060e29d460c81af18ea00844628715026228d408287c7122e2e7c0e189a5048a12f401584fb13b607d45bf85330076057c3f381ab0c92236c843836309621fe432d86b705f631b48578ecd07421d8c3c490850e8a167c10d90ad11e60b4c8188ea91d6e3da44b450df9d7228b42ae842103920f0c4f78463198e345c61787a306221a4c3c68d611aca25546098f810d321ea41c48459060e31d438a8105173e437c8588c6d215e42cc6648955198e345c61783490a5e1e94774862b182e16047ac8b2d049e113c3398337102e1bfc427875106fa1acc0fa853302be1d840418a2d0aba10843d183110d261e346b08d651722304c68d8d3b19b23e048578ecd07421d8c3c490850e8a167c8708a2d0aba108476683a10ec61e245fd90850f2a1d144f5859f118a103c05885a7190a1db41cc84a911d642b41b18dff1c02380c3da8bb309ee0f6c54b8a86a1c342b40b183631bc6265c59f88411c02047c27b872b0f6a2ecc0f2860b09ca160c452882aa1673b341d08763188a1e24704908507da1d14610859f0cf242b485950df91e6048c54d50dd8ce2215286dc04f0ff2196c35b8dff1c0a386c70f8e2104f62b9476683a10f12421476786791f9231b486cc2fb216206bc1e48c1704ea435e61f8f5b10653f264f98c2117260fb412a8e5b05ce14dc45c8e811f92253a86ace011bfe391485c8ecf14f20124501805d15ea157440c82a8a1a725b44ff50d19a761cbc5988ea91ece3da44b490cf9d6e433622c90cb980a19942da8b55219301f4863ca9b032e262c341856ca18b280c02e8af50aba206403650c3931616d43418b55218315b40cb807ca17f12340e450bd9c8a24ec43c85a9033618ec02e81af15ea42ee1b0855d103231a285cce5b1cca14dc756cae51d023ab437a50b79d7240d43b28459204b409418350b59d720c1c63a8715020a2e7c0918b311f7a36cc1f650b39d9e0d8a858c04f0ff2196c35b891d05f62b1c0d78a5d01b61b7c1b183611c02134a857ce191cc63afc1f6838d184200f433c8789210a3b42856c45113e62e4c12a81c9078627bc36f80db14ba2b1c8568a2d0aba0e943158c17102a36d46db8e5b1cca14dc5728e81071a12844a788b905ce09ec70d8165073a3ce2856c3ed1842159444b84d700922d440d78b1906c231a2855cf731bfa0a727accdad1c0a382c72882349eab3d547ac8de6a1533e9c4b78bef019a15bc1c78407193e354c6ab8d591e1e26f478d8fa91219429e0998b92a11339142288e151e820d8c36f80db14ba2b1c48e8c6d1b660fb46108565112e422283dcd3d1a863b341978fcd1d4227cc8408b93026641ec7228def08a21b7c06d8a5d158e36cc1f68c210aca19e444b84d7133601245a88629140606bc13d85631c5a38dc81d8af506c2132c2ae881909a541ee1b18e1b1c3e09ec5728629168e1bd44cd907b0aa1405683e88f305a640c46d989871d6e0fb46fe901512d142967d88b6ea1473b7c15c50a1923a2b1c52e80db05023b341978fcd1a76427c4798b31009e1b7c4c387f906c637f432d8dff1c02380c7028e1b023e1adc0cd8db30f6a2ecc27b8b2d04f62d6405e82fb0e560fb4314808310ae06bc4cd83db079a29e45438049152e132c5948a1312621b5a84fd07d09f640d48188db31b0a361c75b836312d212c477387f90cb61adc17d81af1e760d8405d8b4f03b20f0c60b811704ea08d4419509d8392426e2468292a1332484082871518e9425e33c8c20a12b266c33c4fcd852e05f47e68550a12707242468454a02b308444b804914062e1462f90150f3542461378de6a11f29142948a75004204c43e381c3097a276c5bf86c7029a0324103841f0766047c1488de10c4627e45e185610b3a0ce42428894a11b1d0402c85d90f0635646a98d3b1eb63d1c7a987f308e2047c60c849d118a1f9c20786490162236c2d3887116da2fe413c908b057e107c06486c716fe276c25e81c30f8e04c40108675067215844fc8c5106da06fc3da84f70e5630cc305858308bd422e0cd87b30e561ed43058575023632ea844c04909ae280c5a881af01223dfc52d84cb20bb024c634905d11dd421e6ff8e011c061ed45d984f718660d74006508589861bd47e6894ea107385483fc36304361b7c4799034a0cf38ec243507da0e21a7c54d50819a863b343c48d3d13e62e4c84089f3172609546a18ecd0f1234f4173907d1f9a419c4a7907ea1033a1c13d907d1c1e242409984aaa0ff04cc2618b46a0fb1bd445c8ea5129e41ee33c8887184216ec1f68e5b1cc2412283cc4cf066e))) (q (q (ReplayFast.packedGroup 6 0x345c617896f17de2f9c3d183110d2633147c18cfd14be14ec7c388ed13c233244c190771f4e0d7c127844f0ce60cdc40b86ff1f3e15bc1c78875193e25546098fab1a761ae44058cd71f023be47d68bb91816282c1638d611a7a350c6a98d591d9a3c3c7888f151e36429483f821b20f2086c69e8d431d9a0cbc7e68ea11ab2346c66c8f811df237bc722801102c6152c6328917134a00ac0fa9015211212ac83d8c6d214216e4533843f129211c40bb8f45108a1d0433f501591e64054636909ea0f327243c49081210a31b448e909f158e23cc52e804f01b61fe436f865b06c61adc70a8e1b017a36cc255827b10ae0fb45a390a7079941fe53f8c5502ee331c68b8c2f0f460c44349878d1ac2350c662896f17de23b47c38cfd19920d7c66b8d591df234ec2b7838f193e354c7878f1b1e2a3c444c18fa71f22093c2278673066e205c37f8b9112aa304c7d58d1b19b23e0483f8def1c8a00440b1894918ca299c48b85b9134a00ac0fa90791c4a39146f78cc71a2e30bc3d183110d26358469e8d431d9a0cbc7e68ea113e642045c98133211a24247228def1a2e396c7308e650a6e24dc5728fbb11721d9c60785bb14d2221c4dc855101ae1bd47528b4714f209ec02485630a72280c287909d207542361f68c210cf2225c4cd80490c52280c13d85630a1e072449c83c3052640ea712cc6d2142086a83cce451a8635646a98d3d172234ec66b8cd919aa3be42558e151e8219fc83c88170dfe319405882f1081e1b6c4628e2518321fca83cc5a710e22db45fc827920f236146a18f411c8a35645c88d3b211a040484582bf211e11c47a180ed1cfa155462883c3212139f66c28f411ab2350c69e8f4901da15541e184f914b6024a83cd08d2116040415f908f08e236ac7a180ed0aaa1e2c1e1833504de256c6f38d9d1e7141fe6628cc71a2e30bc4b78bef11da3e1c67e8cc906be335c3d183110d261e346b08d591df234ec2b7838f193e354c7878f151e22350c69e8983011e3e9c7c8824f089e19cc5c889551826346c66c8cd51f02272483f8337102e1bfc6ec8ddd1bc23794628836d037e004433f811f02c61ed427b872b0e82319402c89170bb226943c1802b110607d44d9853303ca2b8427283eb10560d743438cbb152e15d459482bf008e107c1cc80c90eda10bc09c8bd30c6241e43f98f491eb611c408086c714ea2dfc01089db026212f40e187c6a0ff27e42b08339210231b448e8ac714ba036c83f891d158e297406d8cc51b0e086c1b186df11e640c475b896920fa13ec16984b1130e1fe47738deb0cb61adc17d81af1e7602ec5a783c313260724129859705d2143c1ce8e7d20cd41fe84184ab20fe3b343c4908501b619d401081310f8e0cdc40b86ff109e1d441be825d0caa0c5469d8cd719b22d1c0998b9321be34ec77c8f5b1e8e3d4c7ab87f308e2047c33f90790386073c25e80b113b6169c1948871093a2db43f38bf90c9209e446d81ab210e0d8c36f88f3206a086a86fc101112a12142ce8bc3168612f44ed90df01b60a04702821b165a40d44e288f31662013c4c387f91bfa37ac32d811f00221adc5bf80bd0076215c3f3818d0c92085c46d8049210e2c641f5872aa1bf0d8c8388db307da0f3442b80bd0d6e196c3fc84b109f61a7c54d507f84f6386c83f50a997023ecc8548ee91ac226f46bf8d731f5234fc4868d411e5e3c6c53e8b131f62437c10d90b711e63d5410d90b711e625546f78e45215637bc10d8cc71a2e30bc1a4852f103e34fc2b7838f0326304c6eb8e451bde42dc479895518263eac36f80db14ba2b1c8628e4d1ca2398c75f906907da0e346108ec70b3e114444b85650092135c5018b5100ba06bc3788c1704ea0d8461f50c59bde42dc4aa878d1d9a0e841978fcd038e0dc465490c521a2059c85e82af01f60cf422883ed0b3e42e43a250c5a16e2554609878d1c8a37bc86281c706e232a47228def1a2e34ec85c83ed067a308415790bd02ce2cc47548dfd209a39146f781cd03ba12fc84e80a8a09b14dc740838d0942154437a8ae51c2e09ec314859f112e01245018c5f00ba05e42ed800f0f3636f433e50c58e8a167c6d983ed184219e444b8ed1009238dc8624dd786c6386c710827b1d9a0cbc7e686290b3e38047228db307da308444b90c5009142ae63690b11032157457a819b00b93d564e490db06c61b7c06d8a5d158e247463690af1d9a1e2484287450b3e11446d983ed184215947de8679112e135c3978b3121a23b440248b511d522d7c71b81af08b2432c75b896906c2134c5c2855f21ba2f6a86fccc71a2e30bc1a4852f103e3be466b8d3b18262554662896f17de23b47c38cfd19920d7c4c1808f215234fc6a08d1b19b215bc1c784571f4e03343d28ee9137a101c7d4890d1e5e29f47d88f1b1f6e1e8c18886930f1a35846b2824f089e19cc19b88170dfe2e4466a8a7f21be346c68b8def1c8a00442878163039218ac1e18c1704de0a4c0c0858100ba12fc6528a03037e141c27b89f90f6a158419c8675004204c43e382e300b217643c188831eaa1fcc60c88c5081e02c42d3887116da2fe47ac8b2d0dae1ca42c1845f1866236c855811f1bce19247a68be90d31437e4e490df1baa375c6ec8ddb1bd237ac33f811f13f2058c22c89870ac2319419c89170cea269401081310f8e) (ReplayFast.packedGroup 6 0x423a858c3630dbe036c52e8ac7123a31b48488e631d7e0fb41c68c211d8e19e42cf8ed1112e1bd402485512116221c7dc8a310fd2035c7978862a12f346c72281631bde331c68b8c2f069214bc40f8d3f1a821e8c18886930f1a35846b283b9043642dc4798cc512de2fbc47689e11f0e33f4664835f1306023c7d38f91049e113c3398a1d0ade0e3c22b8b9112aa3eac66c8ef90b8e425c7d88e2d14fa09ec77f8b371f2602a40e4862b145a0f0c60b855d094a160400a83dd08423d6459690b11c42398c75f906906c60fb41c686df1d8e036c2cf8a5d08a23d12858ce2d1df23b34492832f17f63f343ca862913d6167c15284510c622f4c09c842f0eda1fc462184f5202a0d8c71186df1cca036c1f68f4514b9425e68d8e4502c6331c68b8c2f049e113c3398337102e171c582840f1bde0d24297881f1a7e35043d183110d261e346b08d650772086c85b8cc512de2fbc47689e11f0e33f4664835f1306023c7d38f9117ee28742b7838f10ea115c64f8b9112aa304c7d58d3b1016335c66c8cd51f023be484b8e451bde3e447c9859301523c3c0e4862b1a8e0f0c60b86db0526254c2c0851700ba3d6409c8ca5037e141c596842f09ee27e43da876d0ac21fc419c8c430cea13d401086950262088c3e383db05c6020c422876102ee26cc4a48c9508e236ac72980eca12f270c59b8fb91dfe12fc53e82930786072405490971bde42c470c8e211cc641a413d836307da41e42ef8b871d0a09b283cca2b20f2059a858d0b711e639146f784bf15ea157440c90b118da27cc14983c31d9a0e8419790a51c8a12fc57a855d19821bc460b85bf05260f0c39185ff1b0e386c70f90d511be399c79f8f73215142967e68363214a071c0b3907907d9425e3b881f320fd43fe87f90e71d9a0cbc7e690f706c61b7c6d983ed21c2167c3a2862904f6385c57286f50f12272287fccc71a2e30bc1a4852f103e34fc6a087a306221a4c6b08d65043642dc4798f9112de2fbc50e856f071e115c68d8cd91f023be487f8fb11c5a29f413d8eff1e0e272459b8f930d82425c479804f0ff2196c35b8d171bfe381470f8e2115ca3b341d087890dea3b3c33c8fc918da247417d8ac7035e297486b80db094a0a041e18b310392094c4c384871bd602a284bc3630dbe036c52e8ac7123a31b48578ecd0f1236cc84283ed1da2425a87fd0b711e643fc7108e631d7e41a41b183ed071a1b7c87290f4a1ff42dc4798ecd065e3f3487f90db139143fe1b186df1b660fb487a859f0e8a18a413d8e1715ca1bd43c489c8a0f7313c2ea8968a11334f46a18ecd065e3f347508d5f216e23cc84089c9211241ec25550fd9a863b3469e90b711e6013c3fc865b0d6e02f442b8e151c3612ac13d90fd1a7a38542558e051bfe357c85b88f3009e1fe432d86b720f631b417d81af21f6435a87ec9c90f1242145a3813317260f346d983eca1f709d460b819b21f30f2415450f79b1a386c8048db3184e09ec16f83ed0c52313c2cf90e105021cbc87585d512d23b9c6368c21112e279c02450f581b62974563891d18da308422888970aca012426b8b1900da27bc1e483c3182e045c13a8f592143036c52e90a1158d43ce7d88770a167206c53c90b2a1e3086c85b88f321ce3b341978fcd074237bc0278cc921e238ec7198ae504f618a42cf90f31b1a40246d98c2705be0fb462790e10dda0a0439790cb08b243a46108c6d1dce25a487585d4a1e70d8c36f90e11b660fb2878cdef1a82086c85b88f3198a3b341978fcd038e0dc465490f11c8a37fc0cd90c5119143c61b186df21e239146f790a507860a4c0cd805ca1e30fb419e82af21c2167c314827b16be31ec22c8b110b323aec2da8b5500fa2a6c0cb856d0d06262c3978167127621e42d487550c76135c0d785650996438a877c75502ce16a4876c879127543ae2a2843d070a4326864875ca1d33cfc7228679112e3b3c02486f514061544250838d1d0214dc7b98b4907fe1bc457a8c170aba16fc66090a8a1cf38847318ebf20d20d8c1f6838d0dbe4384872cec70b3d438e0128048a1c3036c52e8ac7123a31b46108451112e1594859c04909ae2d4426581aea15b21e426b904d8eaa16a2862c05d1baf415c40c50ab94ba19e4563881b123a135c6368b5113e606bc53c84cb00913d5670490b900f6421e76890df94f20122848d0b711e61b7c06d8a5d158e24746368ecd0742388c1978cb31f9a0f0c31489ef0b3e424485b88f30dbe036c52e8ac7123a31b44f990b91da229e40248a0300d942461f68c21112e0124501806c9cfb128474180d6a11f308444b8048a1b338146ff804f0ff2196c86c86b6a117391450183ff02f20cd4389908d80f636fc3204e25971a27727a2c565158e135c850cb51035e0d8486b50159c5a361c6ff8e0311be1ed427b8f3f021e1a5433f869904461d041ed8845010605dc3b089490712299a83cc371217a32a419e82aea0ff2cc40ee8986a14b32cc4f48db51b6e399479c8c7b1c4542a656e8f51069941de1dc8ac90f1a27045c88cc71a2e30bc4b78bef17ce22143d183110d2633147c18cfd14be14ec7c388ed13c233244c1907706be023c7d38f9f069214bc40f87a5019a15bc1c78457080e064c4aa8c131f56346c69d82610d72202c66b8cd91f023be485483b915921e344e08b91198e)) (q (ReplayFast.packedGroup 6 0x135c50190971ca2424471180a10d36404403d5085970209f47d38155121a3cbc53e81e31e1e3bf442550e9a1d235ec5c089c904fa1e247d3908521ce38b476850e99d9a036c52e8ac7123a31b461086791a82086c7cf8d1b19b23e0477c8cc521d22e0413e8fa721ce05547d89051121944067668789210942a672280db14ba2b1c5a881af06c231a44f783c910320f0c60b855d196609d457a90a100ba394471d8e22a1ab12341bd50cfa03e024c4b4802f219d430e5af8c7b08b22c442cc8ebb21862a6a852cb19055143a67668f8d1b023a5c803507b81b62974563909716a236b411a81af022e0f0c4f7819b20f5401e4e48789210a3b447de8b5f18f6219c3978459162208f42c5859911423aec2b685b51f93065c03e8b54a1b7423c1f6833d055e23cc36f90fb0aca135c84b8e5121b543ee8468fcd1d7239146f78d3b08a200942cf80490c52280c13d8b5f1c5a116485e805d060e059c1498c750e5e2cc41e1871503920414054904520b5436e7228def01b629745638f8d212e2d440d7819b06c20aa44f78819078615742ff81c9022e0dec3258af501523d6402e819f1c5a1ad424988df16ba365c6e5848e9d2f3e4474b50d9877233147c18cfd198e270468b8c2f12de2fbc52f853b19ae098466a8d3b0ade0e3c38082a7172225543c68fab206e1e8c1888693069214bc40f87a501f203344428bfd143a138c22b84070326346c56486b913c2202c70090ff1d9a3f3470f8ae51f02086c85b88f3009e3a6476786f50f12388470d8e15199209ec314899b095634f47748d61074242e41f68edb09ae2a6c86c8fcd1c2a386c13d86291f02086c85b88f3009e3a644cd84ab1a7a33246c68c2720120b7c62786ed21b63ecc80482df1dba16d44908c750e2a04147008f8d13e235fc6bc8db31db6135c87d82810e5e432c22c830d1d2e08f4542898b1535436e7668e1b04f633246c68c2720120b7c62786ed1c3e2b947108e151c0a38046ff821b216e23cc02787f90cb61adc69d8cd91f023be46b08d3f074235fc6b989c921b61e247d8908514fa3b3c78386791f9231b448e82fb158e06bc52e90d701b609d43698281182e15743978b3107922b648658ea9055211646fe8deb167e06fc80350d993923f347108d3d0742386c13d86290b3e086c80482df1dba16d44908c750e2a04146648d8d184e313c3768e01216e23cc7c68f9f198a37bc87d82810e5e432c4c58459150a0c3411e9079170209f47d38b7d1d2e05546bb890d1f6e3cbc78d8c791f6243648748e85984231b283ccd7b1b023a5a74cce051c0237fc3fc865b0d6e02f442b86791b660fb41e68c2114f231b402482fb035e435c13a8c17163243e286fc6791036135c7028e011bfe036c8508a5d04ea2b1c60b891d079231b415489f31632437a74bc50111f63a5c0c18e989e8b3e9c13850ff9f1a33147c18cfd198e270468b8c2f12de2fbc52f853b1f3e335c1308cd51a7615bc1c78701054e23b456486b913c233247c3898320ee0e8c59183e3100a43fa847cca9211b0dc480ac1c71f9b3f341978ecd807a3b3475f838c9eab34ec7c981dd130e42c678a8710a1cf0cbc7e690f50b3e1d14314827b1c2e2b9437a87891391425e06d90a114ba09d45638c1703362d441e481af20f70d8415450fd8e8a167c7228def094a0a4c85084d7103619e444b8ed10092158c501805ca1f738146ff90fb214143fe4f08cc912aa304c3c68fab0772202c7c0821b216e23cc02790ff211231b448e8ac714ba036c14086df0e5e0d8c8758d8d201243f461382df1dce41ea87fc3b9043642dc479804f198a331c68b8c2f12de2fbc47689e11f0e33f4664835f1306023c7d383490a5e207c4aa8c130f1a3eac4058d3f21fe331c68b8c2f069214bc40f8d3f1a8233144b78bef11da27847c38cfd19920d7c2b7838f10ea115c4aa8c130f1a3eac68d83b91016336477c8def0022425c1dc821b216e23cc4f0880b1f0233248738ecd07420cbc7e690f11c5a09ec314859f216236348048db3184e0b7c1f68c4f21c21bb4140872f21961ad422c50b186c61b7c06d90e114ba0fb456390b9123a3b446368679216627ca84bd0971e0e3c6c8798a7ca12f346c7228163198e345c61783490a5e207c69f8d410f460c44349878d1ac20ee410d90b711e633144b78bef11da27847c38cfd19920d7c4c1808f1f222fdc50e856f071e138c22b8c9f1722093c4aa8c131f5634ec66c8ef91426425c71d8e3315ca09ec8588fb10142142453e872b1dfe3cbc59b8d770632224c108895d13d6231420780b10b4e21c45b680d31eaa37fc7018e050f6a13dc59684a9059a405434a85ff04460f0c1ed8801010627646ee8de10cfe047c3a08b59108a16e40bb8a6712913d561b186df01b62974563891d18da3d547318ebf07da308433c8ed10dea154444387e90926035a7aac9f31d9a0e84711832f19663f341e1862909be167c7aa83ed1842225c8468048a16309ec5728def1a820ee410d90b711e6202c7c090b11a76202c66b8f811df2388476683a1065e3f34314859f21b231b44f98b9304aa0b9c45c8c0f192e423c2c98f0f1e5e3d147228e091cb642e429b8ecf1d0229e43f4804901ae280c51883ff1fe201ea7a2c3ed184219e444b8ecf00921bd48458551146239f2847cd6513863ee46d983ed2116) (ReplayFast.packedGroup 6 0xa9c5c889550f1a3eac81b87a306221a4c1a4852f103e1e944428bfd08ae346c56489e10772202c7c09007219e036c8738a5d1abe2b1c48e8c6d21022722873ccc71a2e270461783490a5e207c68d856f071e25bc5f788850f4a1e8c188869319aa09843809037198a3e0c67e8a5f0a76335c69d82a71f561e344aa8b9121b2202c1dc89e11592115c5fe90071f0236cc1f690e71bd211644e480db14ba2b1c48e8c6d184219e455b8909220242bc3a28fbd1da20e842cf872f0436385c228902721962b942b283c91d6e22e426b8c1712d2253c5a88275094206bc1c68e810a6e3df480f50e787da331c68b89c1185e335c1308cd51a7615bc1c78701054e43644aa8f83206e202c7c090e71f66143c4e481c922020f0c3a289ef0b3e409a873c3ed198e345c4e08c2f19ae098466a8d3b0ade0e3c38082a712aa40dc4058f8121ce0f0c4f790270b3e1d1488089c8a1cf3b341f68cc71a2e270461787a306221a4c66b826119aa34ec2b7838f0e020a9c3c68d611aca0d242978cc912aa1e9477490d9198a25bc5f78f8319fa297c29d8f9f17223eac81b888517fa2b244058f8103920dec129850f05d238ec2438e271c5e439c7d3827d17023eb46e1848ea0233d5420b823ca12f425c4e450939e823dfc52d905ca10b3ae436f88f3210a37a422c830718ea1c540828b9f02462a6a842d08504353aa64df88d4a1a3331458885991d760d8c3aa85a910f224ec0b3872f1bde350469d8cd91f023be410d90a9206a16d47d88b31124229f463a8f070e2a2c4c8688ea9020a37f48228c5f05d2424c33e5091919e171430750179f3e3e9c5dc82711af22e0287ecdef0ac638ac28790bf21f942164799085202e422675c90311d6e42244b450bd866a306a87acfbb0dea38ce3b385510b76221a813c0db14ba2b1c48e8c6d1842114444b85650092135c5a89027035d3b1606d8a5d158e247463689f30cf229e440d804909ae2d4485081af04ea305c1e4902786c24292874c8b91211401e7e683631f0237bc86780db14ba2b1c8038d3d1aae357c750845121d2382c72d8e611cca425c29b893715ca135c7dd881b0ece19e42dd8ea5110e43ea874c3ed0336159426b8b51035e0d8415489ef078607242878fb3067643a2803ccc91dd2358469f8d6519b23e0477c90071a8237bc7058e5b1cc6399484b853707422b9426b8e812172206c33c8ab71da224242b188b90a1e303c0e48c9707861fa481390fca00f0fb40cd90790b3e11442b284d7212e394480350fb8aa21bd2867ccc50dbe23cc867821aa0f33f346a08e451bde18a413d8e170ac62b942878ec703923a0c1e18293204e0172874cf9f198a11442b284d721d2425c7d68e51170241ec7d3827ca04f3ec429c8a7d1e5e035a867ceb9219e37a48135023a0462e7a842d07120de23cc0e482e915361a7c091841705a608847aa823ca00f11442b284d701b643a483d8a5d158e24746368c21112e1bac02450db9ee62b72867ceb9206a40c475b8969219e0f0c2319088a19f264c3098596a1133a8c813d02708b13a8e79f8ea2a1d337bc06d909714ba3944563819b123a2d4463681af18420d8444b82a9009227bc40c83c30aba072439182b90a1e01ec71d8b491ccd43fe7f088a8a1b33f3466389c11a2e30bc66b826119aa34ec2b7838f0e020a9c4aa878d1f5640dc1a4852f103e0ee410d90b711e643641b186df01b62974563891d18da43fc71b8d9b1b660fb46108679156e09ec3148b470b3e114444b85650092135c58c90e906c61d542d488791276059c397880b0772086c85b88f30dbe036c52e8ac7198a2c442cc8ebb0b6a24746368f811bde422469f8d4121521ad422c8b5500fa065c2b6868313162a6a874d101139143fe86c89c119ae098466a8d3b198e345c617856f071e1c041538b9112aa1e3481b90ff1f9a0ee410d90b711e60d8c36f80db14ba2b1c48e8c6d19ae098466a8d3b198e345c4e08c2f0ade0e3c38082a71f5627844058f81198a43a469e8ea108a236cc1f68c210aca19e444b84d700921d545a885a9035e21e449d81670e5e2c641b082a90792305c13a88ef218609ec314899b09563d047248f7f219d43a676683b9043642dc47983630dbe036c52e8ac7123a31b46628f8319fa331c4e08d17185e25bc5f78a5f0a763e7c66b826119aa34ec2b7838f0e020a9c7d587a306221a4c1a4852f103e1e9446080cd110a2ff450e84e308ae101c0c98c9f1a362b2435c89e110163e046648ee91ac234fc6d983ed184219e48748ecd216e23cc36f80db14ba2b1c48e8c6d07da308433c8d651f1a3e0c7d98805181635fc6bc8d731e8a3a5c86d9006a1d343a4847821b06c636cc1f6833d055e42dc47986df1f3e3e0466290851ae235ec6be8b8104fa3e9c5be90791f9a114487d859f1c663b1283cc56509ae425c728907aa10b086c1b18d411b660fb485b8f8d1f3e34ec66b8cd91f023be46648cc5210a423c7e68e451bde0cf415788f30dbe3e7c6628f9120f23a5c5c08f931aee1b0413e8fa702aa24347db8f2f1e3631e47d890f50b3e18a413d8e170ac62b9405490bd1d8e07240b3838d07862cc47408293130e14dc0e684bea10b42147e690b711e61b7c06d8a5d158e24746368db307da30846b28fad177236046ba90db1c7638cc13d86290b3e114444b85650092)))) (q (q (ReplayFast.packedGroup 6 0x36c52e8ac7123a31b469d8fab178a2e4469486010c9a41ec06d8a5d158e247463689f317260954052805f1f3e382c72d8e630a6e0e843b385bb192e303c07488b912120b9c55b86791d8a29e440d8f990092135c5c090a11f6609d44e4827b182e280c71586f1207541ee1f68c210cf22adc48488b92122303c06d8a5d158e24746368c210cf22adc187838d0e8a2d1c2cf8451112e159402484d704f638641d084a120f543f615385e906221c946948d4f1a7d436677c8cd519ae425c1c789f71a763e0486c8ae51a763eac5e28b911a52180432690fd07da42446bf50d9854e17a418887251a52353c69f510b9df2335466b8d3b22163be466a8cd713223a5483a8bef110a2ff469d8f8119923eac5e28b911a5213bc1658601071e14bc326897313ee002c6578ee921b23e9c719830f071a036c52e8ac7123a31b43a2859f08a238dc1f68c210aca19e444b84d7156e01244848b4704f6385c70c8ae5074222e4250907b181d4366187838d01b62974563891d18da3e0486c83ed184219e485980db14ba2b1c48e8c6d184219e455b8909198a1d142cf84511f7a159439788cf0c1e2d1c10d827b1c2e38642e28ae5074222e4250894f2186401c4e4510b854e1c042f4838f062227dc3928d291a9e34fa884c5bb1d1714b43b38a4b1d15441e4e488d720760a4c1e1852702e2052a882c8d71bde384c1d084a1071a3a0429b8f73201e2d247bd910382f22b7419a87eca0bb3d0482e50519f3a232a849cbb12125439e85b9088a1e311845e85079a11e423480a833d055e036c52e89a70eaa135c2b28451004a1f2c02484ab01b629744d3863b035e2ec46189092a1233f0c37a83a10aa2395c7df88869aff036c52e8ac7123a31b46108679156e3e7c3a28b470b3e114444b85650092135c4678b510c1e06bc1b08b1904f6171481389ef07920f0c60b8b8f180e257c4ec50979a761c042779072a02f036c52e8ac7123a31b461086792166036c52e8ac7123a31b46108ed10cf143f670390d89c673f0c1d08e571c6641a283dc94f192e16ec3b3853720f638ac4e48def1692422a83dd07b139138de06d8a5d158e247463689f3172609540528e0b1cb6398c732853707422b943b3805f0b76325c60780e9117224241738ab71d8a272413d8e3721f942ce7e183a120d6395c719c6f51c6614da87bc94f1391436606d8a5d158e24746da8db71c16396c7318e650a6e0e8457287670b76325c60788b912122adc33c8ec51036135c46790a10c1e12941e189e9138e3ce274bcfcd1d2e086c66b826119aa34ec6638d17138230bc2b7838f0e020a9c4aa8d87206a23cc02790d913c2332481b90f69d2f3f3486c8cd704c2335469d8cc71a2e2704617856f071e1c0415389550f1a40dc0c986b913c20ee47c18f8106c6421406d8a5d158e247463689f31d2e34f46af8ea121c20fb472d8e611cca14dc49b8ae51f761d9c2dd88870aa21bd4752867921653a5e7e68f811f060ee44f086b904c2345c4e08cc7185e15bc1c7819306c6421486c8cd719aa34ec38082a712aa1e347d59037069214bc40f84571a36202c74b8cc71a2e270461787a306221a4c66b826119aa34ec2b7838f0e020a9c3c68d61199225541a4852f0f4a3ba486c8b91198a3e0c67e896f17de297c29d9037019a22145648f99202e425c2cf87451afe423406d8a5d158e2474848908f067a1c2452a860ea12f036c52e8ac7123a425c22880fb0e1229543074e979a7e3a5c83c859f0e8a18a4880827b1c5a43c44e45079a1c236cc1f64e979a7e3e041b1908519b23be474b910121720fb4870859f1392066c83c4e978e8a167c8708db307d9434631d81aea0ef2cc44c38deb1ed641fe83f867ca02f41dc80b50858dbe421447990b7043535fe1f690b99cc642e41d0509196a206bc3a784cb0c1e012446780250ac9425e5a881af0e9e132c3078049119e3b6644b881aa19f18ec2d450d99f9a270466b826119aa34ec6638d17185e15bc1c78701054e25543c68fab1f0640dc35c89e10772202c7c090d9219e361c70a8e1b043640d4479804f1d323b6410d8d87206a23cc0278e991d9e402416f8edd0b6a248463a8715020a44046648d8d184e313c3768e211c0a38046638d17185e15bc1c78193074242e476d84d71536425c140872f166243ac865898b0baa116454289691e7e37a47b68a8b08c60f0c0e4901105d1433e7e690d9198e345c4e08c2f198a3e0c67e896f17de297c29d8cd704c2335469d856f071e1c041538b9112aa1e347d590370f460c4434983490a5e207c3d280cd110a28745f384570326346c56486b913c20ee44058f8106c6433c7cc9077210a036c52e8ac7123a31b48488d3d1abe420475084511b660fb461085650cf2225c26b804916a206bc58c89c91f9a0d846f78e45212612ac4cd862904f6158c715850f213a0172848cf81077227841b190851f32202c6648cc51dd2358480b81491a7e036c52e8ac7123a31b46d983ed184219e484880db14ba2b1c48e8c6d07da30847cc8f9f19b23be40cd90790b3e114444b85650092135c467860f138e17146bf8d7b1b0235d474b90d09aff2e046bf8d791ae63a5c8685091939244043a28ed10b3e11442b29090a19f0d8c86c8cc71a2e27046178cc51f0633f44b78bef14be14ec66b826119aa34ec2b7838f0e02) (q (ReplayFast.packedGroup 6 0x36c52e8ac716a206bc1b08ea521ea355c6a1910d212612ac4cd862904f6385c49c8c6913de20641e1855d0e462bd47338bcf183a22d2877c4d721dd443606d8a5d158e11442b284d716a206bc1b08b191ee644345a48f7d15ba055c2df83c3182e045c1e488d51eb2409c497807a9d2f317c82d510b91722b9288bd11722163ea477c8cd519ae1ae41308e9721fa34ec4f083b91f06336410d907d09f6425c6a990731d3e31b488c8fa512aa447284bcef919aa335c84b838f13ee3ea469d8cd9222a3be466a8cd7212e0e3c4fb90851a9e34fa842cef919aa335c84b838f001643f46b08f81050e1d642c8907517de17d410d8db307da41f427d911918da308433c8ab7121223644fb8fa91a7634a43928601062219342f4830f206e0e348718363210a1b7c8488dcd1b9e38fc47982d31c322b9485b90311a7e0e8476388b921123adc2cf8c0f198225a42288897192e15742b280490fd232b44678af708160f047fc860f01ae07cc79788032235424610d8db307da41f427d911918da308433c90851c7e2b948488ed0a243073482d511f9d0a446288eccbd054e0d4c38c8186a0e734ec839511b9e42218a871ce211d9e3f0c1d0511985021cbc8758cc922321b7c25888f31dce438a88cc3631b0e36348049035184e0b7c4798c4f009e17547738968a1c740c475b8968a20b423c846833d055e076c2d487dd0eaa0b3c26b910521c61592855d0ab01b5426e84d8526a22f036c52e8ac7123a31b48858ef919aa335c35c82611d2e43f469d91171d3e41ce38e860120e5445e77c8cd519ae425c1c789f71f5234ec66c91151df2335466b9097071e27dc87e8d3b222e036c52e8ac7123a31b466a87250c020c4432685e9061e40dc1c68d3f2232036c52e8ac7123a31b44f98e5b1cc6399429b83a115ca1d9c2dd8c97181e22e44848ab70cf229e440d804909ae2d4426581aea2330fb48708c210b3e19e43a28ec71f8641aa88bcd291a9e34fa88acfa512aa0a9c0c3852f06a632f479b8d3ea13f24dc5258928a2173be466a8cd70d72098474b8d3b19b2442c7d28955054e1c040c385e9071e14bc18889f706a61c946948d4f1a7e44466a98d570009444e07b90c3832a11a2885ce9704c21ae44f083b910163e0c88590c31ab2354c69e8ef919aa335c87e8d3b1f020a1c3ac90750b222fbc2fa9113050e1d642c88d591aae354c6a18d3b19ae33547c08ef905961c94300852f062235fc74f84810bd231b478782a7206e3c447d59111198a421436f8dcd11e6086c81a90b72062422475b846312d20f0c3098993213e271c2cb511186c6361c10d90351d32013c47951139a522f1415381870e3a14bc83d8e9f090216ec6368f0f110e3c442a89113210a1b7c6e688f3043641f481a90b7206213ec8448eb70962000c4b487f9066a196c3098a390d6e02ec17d9110a2270d8c6c38e151c36387c10d84ab04f62b9481a8db30dea23cc1f68b472226013a861d0c31a9e3be466a8cd70d72098474b9097071e27dc69f511382661fe45c9865b079a1adc42b80bca2233cec0d7510f9fde27ba886cf73123a2d4463681af1842435c7be88970da601242ae8b4907262b7287cc7f90cb61adc05e8857079a19e453c8c21009231b448e82fb028206bc16790f921ad40462b284d6a1bf41f481a90b72062409427d8eb708b212c44b48de91d461fe4231865b078605044c982cf02c2184c2cb50079f463d62812d0251d71430e66b826119aa34ec77c86b91d2e34a439283110bd20a9c7d5903709de0e3c00586010c9a442c87e8ac913c20ee44058f831f02358486189cd1722401c83788e517de17d484286df21be37344798fb304362a6c85b812320fa422411082d308c60f0c0e490111799437e75c8f9f11ca2fbc2fa84ef071e110486f500786c6361c710821b074240d47e188f31d9e3a6402750c399aa3be469d86b91d2e34a4277838f0cba33f47c18cc7198a14ec80bc5910eb20a1a86fcd3b198a421436f8dcd11e6086c54d90b7206a40c4091907d21123adc5cf82d308c6000c4b4810507860cd438a89931472184c63a8597060e3e6422c8b811eda36046ba8bdb0de6416a885cef919aa335c35c82611d2e43f469d80db14ba2b1c48e8c6d22163a7c38e8601054e2f14694510b9df2335466b86b904c23a5c87e910b1c420e8470f90df15ca036c52e8ac7123a31b44f98b931c2a353c2558133121222e46078c970b76386c69d8bc5054e1c743268767202e14dc72d83ec9c6f118440c50f59abe396c7308e650a6e24dc87a8ae49d3f27cc5c98d3d1d3e357c6bf867918420fb472d8e611cca14dc49b8ae5149622e44948c0f15aa29a274fc25512120b9c0998e9e9aff41ec2dd88870aa2193469e8ea51f863b1637a906aa0f71934296876714963a3287cc275182e31dc87c50df99ae098466a8d3b1df21ae46948725062217a41538fab206e180432690fd10163e047e18ecf21bd43f669d8d510f1a436669482a70e4a240c2f4510b9d2e34ec13086b919aa3be488590370e0217a41c7831113ee1c946948d4f1a7d442e88585910eb20a1a885ce971a7633f41308ac90d7227841dc880b1f06335c66a8f811df233246638cc513223a5483a8bef14be221429d9097071e25cc4fb800b1dd235848858da11b9a37446e98e3f15ca43647d38bb921fa) (ReplayFast.packedGroup 6 0x1228c3c0fb211e11441f6859f21721d128c2cfb51249460e06d8a5d134e1d5426b85651632423402451818eaa269c16751239d061fa47408ebf0a6e0e8472c9122a1f743ec572517f98be2e14320517d8c82404e809879aa2f719dc6f790c4a2f32a6c4c58682a0ff035c29b8e810fd141de6f58f951bfa41dc740853715ba3d4483f4ec58986303c4438c970aa23b128bbcfad15de270c49b517580f6127c6395155a16e40d4812816108b201b479f8de922a9448649b8e5d1cbe388a83bc7e901ae2a6c83b8122a21f34ec62b805d1f72317c35a84dd221e11626f0cdef1a76039457a915118ae01747018fb918be1ad41b184dd08b2059c887d10f130d41767bb887720b945be6f78a5b0f2e45bc81d516387da036c52e91630336191416789a70eaa135c2b284510b3e1d1488089c8a2c7036c52e8ac7123a31b41f68c210cf23bc46778d3b0e3a0a9c7d58c371a5a45c44d382cf22c645c42d488791276036c52e8ac7123a31b461086791a7637bc3cb90c51da209ec719914f1f76167c228856509ae2d448b681af0aba0d840728af522a222c462b805d1c0638f46ee8de11f7202e435a836315ca11640b386f5204a1cbc2a88b3121963adc4b491211e76221c1c687e90942035c1d08e4d1ca6397489a893702b644a45c68f6922e5458e4e491010e8a3b3c768859f15c611442b284d716a245b40d7855d06c2039418482a913de0f241e18c1713d2045c13a9162a2433a048908536a2e723dc7ae50c595c624e4862806ca2e3423c15787550c76135c0d7856506c211442cf8745229e440413d89c90ac624e46f7805d22df375c634516d81b629745638b51035e0d8440c897f0da60aa485086d9200d45ae07291699c6e0aa28b3c56508a2405489284ab071a1ecc74085371ef6417452d89c8a2cb1c444c351638cee454486b8da31b5a3e8c7ac8f390a6a0eac56751039ee637bc5a49103201d443e5989024a2c33fbc400506b81b629745638b51214206bc36983610aba03948a850bb9f72416a830c39d00d941e67d48fab088e06bc7d7874f0dfa183c06b812716d6322a8a9cfab22a6356c6ae80ef066235b474885510c9a0c3c1c680db14ba2b1c48e8c6d1df241e406d8a5d158e247463689f3172609540528e091c1638347308e631cca24dc1d08ae51496017c29685bb192e303c07488b912122adc33c8a791036012426b87552142269c25282cf078629044e4852720c141e61f68c210cf241e41678d3f1a8229f47d890bb09861bd46078ae522be41aa85dc0db14ba2b1c48e8c6d184219e455b89090e8a3b442cf8e170cee114444b8ae50aca012445c84d71482253c5a889c9035e37bc722805d21762bd28a9c64d01b62974563891d18da3a7c8ac84d70eaa036c52e89a7059e38cc3a2859f1f562b1c48e8c6d1df2454c1de864522c2036c52e915909ae1d544d382cf0c8a2b1c48e8c6d13e62e4c12a8ef91c12383483982e71a7e350479b827b14fa19dc5718fb1070e443c036516187da308433c8897156e01245a38d3f1a823cdc13d8a7d0cee2b8c7d8806d13de0f0c2938171159d454e71987450b3e114406d8a5d158e2474636915307da30847de85650cf21cbc26b8ab70eaa2d444848b47134e06bc16783610c8a455c22c90cb1d6e25a413d8e171c322b8c57283a1055222e41e48c0f182e325c13a85bb203e1d9c7be85369d0f167c892914f1d0d425e7308e631cca24dc1d08ae5149622e42969096a2bf325c72f915d8b7624dc8adca4b0a593a46326830f071a221c25085bb074214b43b38a4b1d2144962cf90150e8a12ac7088e13224941e606d8a5d134e1d5426b856508a2167c3a2914f2202272472290791d0f3b1c74351599c661d142cf84511036159433c83ed156e41cc48451578c8a3cfc6f4827b15c607dc5af806d22ab444c113513386c212ac7248f7f2265454e06d8a5d158e382c706907312122adc33c881b09ae1d545a890a1134e06bc36982cf0aba03941b0864522a3175c6f281749d43279c02451119f4a4442838c69f20e141be110906ea11b42340124ecd9d9a1e2275cc3071d713f367e68ea0a11f423c19e5015a02a1f2a8a7cfcd0c513b5e7e68ed69f8b3f347e2514d87fe452e80d834ca2932bdc5ed51479032118415c51459f9a34f47508db307da41f474484fb12d244646368c211d3e450c38e9036a287225c4f380489d130a0439790eb19923adc2ea903111e61b7c1b18d8d20664022745c64d1d153f0e32684c31f861bd46078ae51d1229a472f909fa13e2b527e7cd3d1f9d3aae7e68d3d1d5545066078c9707413b26140872f0b16116c4b689ff09c2190c81290cb070a23cc37686df06c640247e88ec8a27f4244634513da252035a89dc0030bb6229a89cc363226f1b7c47951359c9a39441f35133805e4172898cf731c963df456e901f072644be23086d2a25b28e4895c5db000535d67d7887d1aea0992894c98703e61372868c93b10f216a426590d0a24f15dc61a51258742448e57284a121f5422680390a0a0a3336466a8cc7206e304c38085e9071e0c44586805b20a21892848c55f20c62e8a842cfb90df14456228891d18da381c1f68c210aca225c26b804916a21a940d750739cb6398c732853707422b943b388b9212f16ec87ecc97181d409e7e68d3d1d4211442b284d71632))) (q (q (ReplayFast.packedGroup 6 0x11f44728bef0b5613bc1c78bf112e61fd488b86e71d2a26444e68ac9199233142238ee9035e3ebc3a7860f024e322c6b889bd1f321b728eacdb307da47546ad8d5d239235746778ef11a7635346b782a70e020e3c4fb8d3ea39334a447287250c022fbc188915f0bea17a41538fab01de0cc46b4821b20fa3b2474484fb08b225a47ea8de91eda472436f83631bfe38047028ecf21f219e488f51c9a0fa34ec47982d321ce416c6608dfd0aba32b483491c8a3ab36cc1f68cef1de234ec8ea91cb043641f427d8fd50ff2196c35b80bd10ae0f345c991d30dbe0d8c70f8eab1f9e2b9433c86f5184215446368887123a16ec8e8907b1f56437a8eacdb307da33bc7788d3b1df2331469484ef0e4a18041c783110fea2fc450c85e9054e47546aa8d571abe3a7c83d8c6d0b76247444385511f86086c83e8ec91d1213ec22c89691faa37a43fc865b0d6e050405e82cf10ae01c41e68b931f9e0d8c36f88f3216e40d4873816108c61b741e189930b2e3e1c624860f1e8a2b6c1428cfd1f5a1cca8eacfc10435437e38e82a6a3a7086c47991d304363b2422c8de911e6439c23183c3132640d485b8e8912d2331486f8613073a165a86fc21b1d9211646f488f3216e439c23183c3039236cc81a907d05a630dc83491cd1de233bc69d871d054e3eac660855d15ea32b44548c170b7e1c8c6598d871d1225a47b68d5f1a8634b486f8e232296247463690811cce37a44e48435067612fc7dc80ad20b5474e74f8c6d123a437a8e1cec908b237a487384630786264c81a90b720fa13ec7ea87f92386196a86fd0351b0e0d8c66290dea38705048e182cea3a341f427d8fd50ff2196c0a091c7059d473e6fe91c8a39b38ec71f8748a297395c72c8e231a763dcc7bd8add239242ea8e1ce8912d233140b086130b2d41a67aa8a9b0246105c837823ca397086c6968cc51d923a2422c89691e7e37a47b691cb238241a470d8ae303ee2d7c1b1834d0dbe118c47983c3206a264c8e150699b660fb483e84fb1faa1fe432d86b7017a215c1e68b9304aa41a46778ef11a761c741538fab238d41a63268e91129e41a4173827aa39741f427d8fd50ff2196c76484591eda37a479f8db307da33141678141123a31b46108679156e472c6d983ed20fa13ec7ea8ec908b23db43738e951bd23cfc696899103361ad41a68cc108d215745c68cad15ea03dc02e83ff133a3ee48e2914b186e41f469d83630dbe0b4c82d8dfd1f2a1bcc53d51cb939244047678b4706c609ec36f81f716be23cc1a6903508c60e741e189930c26165a7f9cf7320b644a47dc8ff2a3933e543798a7aa38f3b2422c8e8912d23db43738e951bd23cfc4c88645238e37fc7008e0322a2200460383c3182e149c45485b715722a2a8e3cec908b237a47448969198a0d8c36f88f3216e40d4873816108c60f0c4c986130b2d47166ff8e011191465e8cb9150a387184c2cb51a58f2e106c8d251c1a37627228dfc6130b2d3f066d983ed20fa13ec7ea87f90cb61adc05e8857079a2e4c12a80a51d1225a43268e911f8238e4572805f1c8a27244a780e920d20b9c13d8e190742325c7258fbe9f831fe432d86b7017a215c1e68b9304aa3b2422c8f6d1d2219348a582cf237627244a791af18da0bec322906912120b9c55b827b14f2386c84881f706c60d8436f81af11e60ef47509154a0d3316c45c80e920d22b947e083a0a2971fe432d8de91e7e19347198141123a31b461091af0cf22724768819b0d6a158c8a551bd9c8a27228ddc07f2325452e8a5903aa2bf3a442a884c30dea303c8348ae522be0e828dccfa508d53a361878e811f763a328d6cd3d1f9a114440d85650cf20fb487a8ea4a18b27243cb8def218a09ec8a7899b235a12aa8dbcd3d01b62974563891d18da3a9433c8c211b660fb28dacfa5197946ce3978def1a763a5c02483bd234146c64e4864514ba2b1c48e8c6d22f636cc1f68c211da219e28d6c7b322dd46be3268e331d2227cc5c98255014a253c8d78e5b1cc6399429b83a115ca1d9c02f85bb235946be1f68c210cf2442e55b8ed11212385c88551ad992e03a28d5c671047146262f286fd231146a630a8986a34f21e449d816706c646966ff8e011c0645448b085b6a3471f744d388790eaa24ec26b81671db60d8a8d0c1af160225a475b903121962cc48cfc45922ca464a8cecebb0b322c446e28c7b0b2d466e1e18c17171e301c8a88da3233338f48cbcf9d12bd3a5e3978d3b13ce25a475b903121962cc422c8f3f22ca1ad41a68cc10aba2bd474b83fea32b42e41f685651f9a1142848cf3f15c62d7c0fb90911191464e6f48f3f0f2e1ad48a5805ca31b46344e451919d9e19e28c7c7450b3e34b406d8a5d158e24746368d3b1b660fb461090e11f7a19e444b872f0092279c4b48eb72062432c598845922ca463c6f48f3f0f2e1ad48a5910ea31f272469d91651bd23cfc2f28ab7168e24247d48ea51e6e351413d90af1c2e19dc5718b5f03ee0e845728ba31172118c660894f0786157425085270b9232b41c68e83159e05941878e8101ae05142d88aef1f6a3eec29b841d126e3dcc790879b225145967888f6722c943be87783629d2f3ee474b518d9c1a38246f787970296149c1e18801052645445a5805ca3171d142cf8451134e1d5426b85651b660fb28c4c1af077a) (ReplayFast.packedGroup 6 0x32b44548c170b7e1c8c65980dd132640d47788cef1a761c741538fab1d1225a47b68cc51aca452a8d9cd6100160e3c0ce82ef2366008c81b8d291a2e1d2469d91cf2296261c82d8e71231e1c428d9c21b1d9211646f490e7198215746568e8912d23db48d95187843640d46c38cc51536048c30991cf20de165c4c381430936358411e91b7046e1b8c729852f1c6a207c7118d411a7d462e1c7800b1ac1463e2a18914a2c72adc33c51b3a0d23e8469d91cf20b60c7c38d514b9b0e34ec30991cf1536165c4c381230e2241bc78a823d236e1b8c7298e351cce388c723914aa163126c85851b7939e08f28d8c6e71f0a34ec470871d22a72d4c12882a69fcb1b9c7f251d582b234a27c1cf95170a29ea88bd1170dce3a544c88b691382273413086b91f0627841dc880b1f0233bc7788d3b1df2475488b86e71d2a26445b48653139a098456486b91f0627841dc880b1f0233bc7788d3b22a646c46ae8d4d1ade0a9c380838f13ee34fa8d8cd2d2362086c06d8a5d158e24747788d3b18da3a7c677871d054e34f47e6845101b62974563891d18da3a7c61b8d5f210227240cd91b721ea0fb461085650cf2225c26b8eab0eaa2d441b185a9134e21e4167893b02ce46cc86251b18436036c52e8ac7123a31b48d88cef1de234ec38e8c3708ca0a9c8b1918f231644040cd89c8a317036c52e918b0c8a0b3a8c7c0db231e2974563891d18da42e41f68c210cf23b1489191011f56461c15781db06fe00c43bb8d2d198a27246f78e971f8a1bd42a891a3059e1e5c8d385a90eaa18ec26b85651db61144772859f229e44141de81af035a09ec57189391192375c81d51058b521d5426b856508a2167c8a79015211a461c38489c90f2e37bc7d48d2d220a012425589e70c5e17946a58d451d8e25a430780d704f60e3475b8e1915c624e474083a1207614dc81f829302f23dcc8818b4910060f0c19a8f510102149c007919303e62b3c22c85b121961e6c8d44e97a20227246f78a5d158e247463690b907da30848c382af1a5a34ec3978e9722ca468488089c90f2e1cbc6f78d2d1a76167c8a7827b15c624e481d829315ea0f0c2ae89930a4e330456790e716622a6c4c586830ada065c03e919d0b6a2d548cf51a188a2225c2b2804909ae0ef45a891a0a2cb1cbc6f783ed1f5634ec16789a70eaa18ec26b85651db6423402483bd035e06b458089691d6e40c48658b3108b23cfc8b286b5069a118c8cd88a8a31f036c52e8ac7123a31b469d87450b3e11448c582cf231e0ef46d983ed184215947de867909ae1cbc5a881af035a2c044b48eb72062432c598845922ca424476851639b660fb47788cef1a761c741539163077a47248c18645059d47267788cef1a761c741539163077a036c52e8ac7123a31b41f68c210cf23eac61b8d2d23923504845918d22023b144e48def0f2e45ec13d914f0b3e114444b85650092135c46787550b5221e449d91550d6a124c22c912301ae443c0b383631bfe38048b48de0a21f409469d872f221e2cc486581791d6e0cd44b4871322fe416c4c385430e21455688089c922f61e5c6f78e331f763bc46778d3b0e3a0a9c7d58cc3186e331402e915505261bc457a81790786305c2ae8335196616fc40c800f0e2601b470081610db20d8c8908b110c1e059c2cc8ebb0b6a248463a8715020a2e7c83b8fb900f629948835077966238cc7dd8d3b20b6317c83b9175100645da8c6c679156e242469d87451f7a3b442cf872f1c2e386444b8ae50742012445c917b1392253c250838d1d060c3c7408fbb0a6e39547b98937153646340fb877508b2035c86590b522523adc7ca8deb0c5a25a45c28f6922f94636571867700da27bc1e1852702e22b3a845c3ed01b6297416789a70eaa135c2b28451211a167c0248745229e440413d89c91c2e24e46f78ae51d8e0e3474085371692422a8e4cd2d12320bd41c789f71a7d46c632691af23623ea406d8a5d22b2135c3aa89a7059e19147198cef1de234ec8e48a5d22b2135c3aa89a7059e27243cb85a90c8a2b1c5a88e330e8a167c48e88cf061e34b46368fab231a469c1f6872f184219e444b8ab712122d1c8d981930bea208c1c78bef16c6002c64d87df1ac209ec70b8e1915ca0e8445c8c0f192e16ec3f4876720f214dc1de804913ce440c4b48f511d6e464c86651c9854e1c04583838f17de002c2fa85ab11b235846ba918ea363036c52e8ac7123a31b48d7864d22b2135c3aa89a7059e38cc69691b0a2a7086c6778ef91a761ae488b86e71d2a26444e08d290c021934187838d1de2098439283110bd20a9c165852f195e13bc1c789f7139a3e0c4f083b9101633647c091532392356c6ae80ef066242ac55b8909212e0fb474390e0a3933e0466c880b077227847c186b904c2445c3738e95132227346778ef91a762704694860109de0e3c4fb82cb0a5e32bc7788725062217a415391530c9a002c06d8a5d158e24746368e9f1c6635848ac8e910e8a135c467859f0eaa2d444d382cf0c8a36cc1f68c211f7a19e444b872f156e24245a391c9077a01244f389691d6e432c22c8f3f1bd2472c6a08f3714fa09ec7d88e170cee2b8c5af8ae5044e22e42318cc1129e0f0c2ae852715ea2b3c0a28ebca39713bc1c789f71a7d47264058fa91de209846778d3b0e4a0c442f482a71f56)) (q (ReplayFast.packedGroup 6 0x50448e8c6d18423a7c87186789d5f0ee410d8ec908b2278474489691eda37a47c08f3f1516118c1e18527132627a48d9864d1b660fb483e84fb1faa1fe432d86b7017a215c1e68b93198a3abc4ce8dcb1f8238047018e1f0d8a2b9416791bf0282438c8a24fc193c2086c74489691f0236cc6e183b91d9211647b68de91e7e2a2c0018335147236f417c8f3b17b641f488284630786264c4f491b30c9a13ec7ea83ed19de3bc469d8cc506c63ce436f859711e6474c834891d0bea31b45f78c211d3e2c1c8ac8e33054e135c3a28b510b3e06bc44b83bd13ce0122757c3b904363b2422c89e11d1225a47b68de91f023cfc5458463078607248e68ae5132627a48d9907d1b660fb427d8fd50ff2196c35b80bd10ae0f345c98cef1de234ec66291bf1d5e17d45f78b07054e086c4f083b910163e047e04eaf9a760ee410d8ec908b237a44f08e8912d23db47c08f3f151633042ae8cad239e41f488289870b221d648d9880b19de3bc47578fa122a6086c76484591d1225a47b68de91e7e2a2c23183c303924734660855d195a22a460b85bf0e4632cc06e899313d2193483e84fb1faa36cc1f68fab23a23eac69d8db3239e086c83e910521622a6c1f684fb1faa1fe432d86b7017a215c1e68b9304aa0294572805f076e0d8c79c86df0c2623cc091906f236e08f472986e30742110c8c3821b20fa44148e789871a76416c388914b0a8635940a88e8b1372035a8a9c2a70e022c1c1c78bef001617f46b0814320b610b4143871a9d5f086c1dc89e11f0246cc88b880b1f0a33bc7788d3b16a631bc5f78b071f820a9a8c7c64d1afe438a800d07d220a13ec7ea87f90cb60ee4764845913c23a244b48f6d1b660fb4140872f222e202c7c08f8519de3bc469d8679184231b448e8141059e471c1538b0717de31bc2fa8b53234e3e848008238a38f41f427d8fd50ff2196c6d983ed0cf23084636891d02820b3c7d5918f238d41d67c28cef1de234ec77c8cc713223a5437390751d5e15bc1c788590e02454a83ac6e71f0a34ec83a8bef18de2d4c12886a921b1451648e86791d093f3e7e783a1192e09ec6078e9791720b9a8e9c7f90cb605040b082cea37f1fe432d8e9f20f631b42dd891d110e05042a882cf0dea3f3c79c8161237d47466ff8e011c0a438c33c8c2118da24748e8918f9826463a8a5c21b20fa44146d98cc506c63ce436f88f3229546ce10d907d220a0ee4764845913c23a244b48f6d1bd213ec7ea8db3222e202c7c08f8519de3bc469d8ef911c21c743008c3723622d4c1538e951f4226448d98d6f1ad234a40ac905b03ba474c3558ab9216e23cc36f83631bfe38047018edb09ae3a5c8e751d383ba086c76484591d1225a47b68de91e7e2a2c660855d195a473a8d9d1171f0a33bc4708b53186e180438e83b904363b2422c89e11d1225a47b68de91e7e0a04397880b1f0246cc47986df06c6402416f8edd0b6a248463a8715020a3d548e986ab1516118c66080030786157419a80dd195a28e48d38dbb1b823e444e78f4705f1474e6d982810e5e402416f8edd0b6a248463a8715020a3d5476d84d71c0638046ff8ef119de34ec1538fa11d92116474489691eda37a483e84fb1faa474c7028e011bfe3bc46778d3b054e3eac83e84fb1faa36cc1f68eab0cf23084636891d23a240dc4aa914521f1474e8e98ab9061a3a5c8d351d39d92116474489691eda37a479f8a8b00060cd451c8cc10aba32b44548c17180e118c1e180dd20120b7c76e85b5124231d438a81051de233bc69d82a71b660fb483e84fb1faa1fe432d86b7017a215c1e682810e5e3be47018dff1f563e8454d898b239e2a148e981591a52008c8a851d3930e416c388831f0a863c5411e8a17139e3d1c17c80bb15ee012453c8ecf1d8a448c40980d6a367086c81a85231de20f7c77c8d3b236635646a98f0f1d1a350c69e8f810772278410d8ec908b237a48738003066a28e4660855d195a22a460b85bf08c60f0c39180dd039236cc61b9069206a42dc677871d054e3eac3008e8912d23db41f691cd23a605646948d2d238624746368c210cf23a9476287e91536048c30991cf20de261c24d8f21236e08f406b8f431e8e3d2437181510176399c58e8adca3a736cc10d8f810772278476484591bd2439c23183c3039242dc61b9069239a3bc41ef8ef91a7635646a98f0f1982157465688a9182e16fc3918cb301ba264c81a8d8706c61b7c677871d054e3eac3008e8912d23db466291d31a52345c3a48a9b0246184c8e7914b20de261c73a8f150dc608f2881c91d028144161408b3105a640d436f8d8706c5469e69d8a9b1316473c54290b104793a5e7d587f90cb6115444c8cad0786305c2ae8527180e20642db82cf02822d441548b01035e25548a850b1a162261a7aacf551536262c20b8a850479463e4aa911921f146ce10d90350a463e041dc89e104363b2422c8de921ce33042ae8cad08c60f0c65980dd0392264c61b9069216e3a244b48f6d239a461c7c083b913c2086c76484591bd2439c23183c3039242dc6d98c3720d24734660855d195a22a460b85bf0e4632cc06e8993206a3bc46778d3b0e3a0a9c7d591171f0a23845a986011d1225a47b6880b1df233148d98f810772278410d8ec908b237a487384630786072485b8db3186e41a48e68cc10aba) (ReplayFast.packedGroup 6 0x440435a89c8a14b1fe432d86b7017a215c1e68a790092279c8524ff9930e37f47fc4ea191e6086c83e8ec91d1242dc882845912d2261c6f48ea31ece37f4660855d195a077453d51b393c20ee44058f81043646cc6998d3913223a543738ea120fa44144c38e1f15ca36cc1f6907d09f63f543fc865b0d6e02f442b83cd1726386c76988b91f9e16ec7008dff1d92116474489691eda37a474c871d20f63a444a789c903ba473c65686b50336157440c88c89d333b2422c8e8912d23db46f48f3f03ba473c656855d19820d346778ef11a760a9c81b8fab12aa3a6476791010d6a2722750c21b20fa44144c38ec908b23a244b48f6d1bd23e041b186df11e6439c660855d195a07748e751b3843646cc8418ea09da73b4c12a4e99a0fa13ec7ea8db307da19e488f8e98a107360c6c59082a36736146c69083a27240d2750c21b198a0ee476484591d421d9458885991d7616d44908c750e2a041485b88f30dbe0d8c841830d1f1a46cc6f4911720ea122c6d983ed20fa13ec7ea87f90cb61adc05e8857079a2e4c7e785bb1c3e2b9488b90751c0237fc88283b91d9211644f08e8912d23db4140872f10163e047c28cef1de234ec54d898b150a08f48c78e031bfe3db47c28d3b11c21c7461b8b53054e469c7d0814f1f56226460b8c0722a1463e83d8e910aa2463c37a8ecf14f244641538b0717de31bc2fa8b53234e3e845f58cad009215744f388190551446683e84fb1faa36cc1f68679184231b47d580ef0662446474c518f8ff2196c35b80bd10ae0f345c98fcf0c9a0c3c3f485bb20f63a443b38e1f15ca380c7008dff10163e048c78e8b14f214dc7b991c71f42053c5f580490b2a279c8b59150a38f445c83a838303123db479f83b919b23e047c28cef1df22d4c8e3885918de32b41c78bef0aba1ab430c889b198209641a68d1b1f621ad456189c901ae253c78d8c0911722cdc4848eff026629f42554ea19d4241a41dc821b1d9211644f08e8912d23db46f48f811e7e2a2c23183c313d2148c79c50699d4241a27aac5bb0a5a1d9c5258e8e9f9f387c5728e211c36095444385510dea3f3a750d11720ea086c1dc8ec908b2278474489691eda37a47c08f3f151622a460b8c07236633bc7788ea11c0637fc7c28d3b11c21c745a982a71f42053c7d591509d433a847558ecf231e356c8af4ea18436402416f8edd0b6a248463a8715020a38046ff83b91d9211644f08e8912d23db46f48f811e7e2a2c2348b8d01ee000c19a8a39198215746568463078603748d98db307da41f427d8fd50ff2196c35b80bd10ae0f3488b880b1f0a33bc53c8ea120fa13ec7ea8db307da19e46108c6d0ff2196c35b80bd10ae0f3453c91051d1225a4140872f19de3bc469d8c6f09b22fbc1888b0707a20a9c7aa91a71f22285c4e791d31e8e012405d83bd22313a865a98fa117d63a841545069a22e41d41b186df11e60ee410d8ec908b2278474489691eda37a47c08f3f1516118c1e189e91e72000c19a8a391982157465688a9182e23bc3258cb301ba07244c991b320fa441427d8fd50ff2196c35b8db307da3e146778ef11a76331454d81230c2641bc2cb90690bea0f4461b8bef06222c1c26c82a716a62fac75783311ab635748af87450b3e450c8004eaf87da1fe432d86b7017a215c1e6864d0c26000c19a8a39073a474c0248a791afe38cc76850699eda37a479f8d3b20d247348e790b1236e08f47a38f491ca61b8c05d8fb51c6a2fd47118d41005e204c09d809303ce374c75751c7a0ea3e7c7c28cef1a76331c5a9885918de13641c78bef06222c342208b0707a242c47c18049206e263c4a58f9d055540066108c6d05f644640d78f3b0175474e57b89e717b53abe73a8748a367086c1dc8ec908b237a488b8cc523663abc6ad8d5d22be41d48e986ab09162ae485b8b5f0eca0c344798b110dbe166476883631d7637fc7008e031c0a16d44908c750e2a400408251d3a3663abc6ae8d5b22be36cc1f6821b20fa13ec7ea87f90cb60ee4764845913c23a244b48f6d1bd23cfc7c08a8b08c60f0c4f491d30a463ce47678679184231b448e81410eb60b3a8e9c3b904363b2422c89e11d1225a47b68de91f023cfc545846307861c8c29391171d5e41d48d98d5d1ab6457c6b1907d09f63f543fc865b1b660fb44058f8519de3bc469d91d31bfe38047018e051c3e388476791c70cf20a9c6108b0718da2fbc48e8c6f02822d4c1678fa1136216dc73d8e66a3a7086c76484591d1225a47b68de91e7e2a2c0018335147233042ae8cad08c60f0c39180dd0392264c4f48d5d1ab6457c3a2859f0c9a0c3c83e910509f63f546d98cef1de233141b18f390dbe23cc1f68d3b1536048c309906f0b2e474c48e8c6d184219e444b8ab71212450c1538b0717de17d446c90691ac635748e691cf15ca261c45c8c0f216246dc11e8f471ca61b8c17c80bb0742399c7da8af71f52325c0a880490fd2035c3588f2d2235450e44b80ef0092450c8a44eafa366086c1dc8ec908b237a488b8cc520ea3abc355848b157242dc3b2830d11e62c4436f859906c63aec6ff8e011c0638142da892118ea1c54082918f20013abe88b9075236636cc1f6821b20fa13ec7ea87f90cb60ee4764845913c23a244b48f6d1bd23cfc7c08a8b08c60f0c4f48eaf0c9a148c3ad8f39059e))))) (q (q (q (ReplayFast.packedGroup 6 0x2fbc3fa844118de16ac885894f212e41f45ad8d211a5641444e48f9f033639148a28d5b1aea263c7328035035e35cc5b2854d1f3209f28a2ce63126d399629b87c10a6e07348984e639f2a37f431e80ad067619f462b91a1a0aa003a84bcab7168e3e143738e95132234cc5a98fa117d60b3c4e48e45212d45c64e48e45212e0b3c8b889a6a12f27248bd827aa08f411c7ae4e0b9dbe32b26dbc0db14ba2b1c3a28ecf0b3e11442b284d70eaa2d444d381af059e0d84580916d0aba03948a88da31b5a31a41548e2b1da136b679d89ef0792306c1e18c17066a27a408b82751472435c05d8dad1f463ce46248f589b6b2c0479d84631152000c23483c3182e0cd45c6811704ea28e407b90d701760aa47d181f11eb1461e7578ab7121246cc06d8a5d158e247463691170772202c7c08cef1de234ec6f891871b6a36dc7038e0b223e425c470871d23420a9c73180db1be239928c3ceaf2366036c52e8ac7123a31b41dc8f81230e45947578ef119de3e041dc911723660fb48a291872202036c69d88e10e3a0a9c7a18a5d158e247463683ed184237c47c289e71602012484688970aca167c26b914f16a206bc19889550dce3a544c88d3316a63f348e1859f229e44047198fbb1db233042ae8af508c60f0c3918fa11be2359413d8e171c3207dc73389c91c9607341ff4ed9926e395472f853715ca3a041c690d89e873bc46778d3b0e3a0a9c7d588e107da46cc06d8a5d158e24746368c21222e27841dc880b1f023d0c69d871d054e3eac6f88f3f0dce25544e4819b0d6a39141a68cc108d215745c682b915ea03dc8bf903b22ea471403680491c62423480890a89e873a546f88f85132234cc5a98f430092225c2cf914f20b203dc5c684692385398e3a2859f1d9e37c479f8f8523a20d3423188a908d20f0c60b8b8d13d209d407b8f391cc63e845a98d3313223a543738955163242840248ed909ad398e8308ed09ccb2974563891d18da2adc484909711c2447c3a2899b0b3e399457288b91cc6396c7068e071e7e3e148e88b0113ce0d3402488a91982225c60b855d1036301c57a84d716a206bc19889550a6e1b9c7408e95071a26446998b531f4245443d98ed1095634f41d084a1129e41ce4e48e450ac6017284bc64d1d3e425c6ad9072a343447c3a2859f08a203ec1578eaf156e24247328ae51172398c72d8e0d1c16381c8d991170772202c7c08f8519de3bc469d88e10e3a0a9c81b80ef077a1b9c29b8e951d0226441c68d3316a63e848d081af160241ac26b91ad074212844a7911b139146867788cef1a761c7415380ef2366036c52e8ac70c762d448e084d7129e46b425083a0a2cb193474f915f1ab642ca82ccfa104f607dc0368e311392391482c5175805e3e0e3d98c689e873e846f88dfd170a3d0c751848b1f0632b4237855d171a18e458a8bdb1b8a45d27a1cb851bfa3304001855d066a32b451c8f831b862f6a8e1cea321f32d7c13d4fcd9a7a3f3286ccec72249452e4548c1711de118c1e187231e7e12ac7088e13005e39243d98e671ef6024a8c3cecf1f8145f67ca8dfd0c5a16548be51d183ee3b428a9cea316be3b428a2cdf11d5e46cc06d8a5d158e247463690010c9a3a7c8df8eaf1d9e0ee47c08fc0a37f457c6ad8e329a373a7c7d78f3f235e346c4e48af50d6a1574660834c9f8337c46d78db103ba473c22a8cad078615744f48cc11e721d9475151939f0a34ec6ad80ef126e0a9c72f8b0715ca2fbc45c8c6f129e2d4c5f589c9059e39148c9511d9a763ea44098b0101ae06bc79883bd2239438e38c8352a003423c15791b3222e0ee44058f811f0a33bc7788d3b11c21c741539037077a1b9c74a89911a662d4c7d08beb200244048e089c90c76446c0d7505993923cfc5af831b20b22a2a8a4d1ad126e397472f83a1207e2b928cacd6501ae46b469d919513863cbc1ca80811a8a34a288dcf3f16021ad41a68469171a03dc1b08c68a0032adc06d8a5d158e1d145a3859f08a2159426b875516a2269c0d782cf1602455a757d1b301b62974563891d18da19e46108db307d941860fb9060a23f39945728e630dea447c2a8506982ce40241b14eff9f422d4a68dce9f1ac246bc4c789c9006a066c35a8e451f720ffa74fcd5d1d3d3f262b68fc908b142e657286f50aa2447c1f6856509ae1d542d488791276059c5988505130e42e48e787231b860f0c5a78bdaa2d72d3c8e3c48d01b9447e730911ea1732404024850521720fb42b284d70eaa16a443c893b02ce2cc47fa89871cce37f488cc5110f3547068d980db14ba269c38e88e1222e0ee47c08f8519de40dc3738e95132234cc5a98beb13920b3c72291c0a34f183c00285771979463e79d8b010fb5447e85c8d5b1aba420e49b83a11f7643d6250830f071942e687a90b89d332c048504fd59ce6399a87ecab7168e242413d8e171c322b941d090fd117142962cf914f04f535fe7628ae50dea15447fc834f1afe3a427fcd111197a448c744cf3101ad441679a8cbca0fb3e146778b5b206e2d4c583872718dd3a867ca8f6d0c9a1d9c7458537028644a482d80d71f723dd44098ac3021946ce1dc8f8113c246cc7c585051d421b7c1b1821b1d9211646f4907d220a261c7b38f3f1d1225a47fc8cad0aba33041a688191c0237fc02789011b660fb440590a51d9e) (q (ReplayFast.packedGroup 6 0x45244e4507d94522d3c8b8c48d08013a9669e8ea4a00339144c3814320b644a47dc80d709260ffc57a855d10322a2403685791c6a3b428a4c9e716922a6c4c586830ada065c03e8b550b6a3aec2cc8b1115ee184c32090a323a544764c3838d1d060c3c7408fbb0a6e3954725893702863fcc82d91290b7e3ee406b8c171eea1a2408687751da1475661b86011ad235bc8ea905aa2a737a48a9509787da399475791b301b62974563891d18da445c4f083b910163e047c28cef1de234ec84b83ed211e0abc7328eaf2366036c52e8ac7123a31b41dc8cd919de3bc469d8b01102644748808ec522ca1c7461b82a7206e03bc1de86e7035e3a5431d8b51132216a48e084d71a6621e422c8edb235a456449d902506c6448c7dd816701ae452459891290286261a88ecb01123a31b469d87450b3e11442b284d716a244740d783bd054e1c743268e9f061e1fa487e5097a12e44048b288e10e3a0a9c81b8fab01de0ef43738e95132234cc5a98fa117d60c7c6b989c91bde400422c910107da2b1c8b89101139239147788cef1a762b1c48e8c6d22ca1c741538fab186e2a6c1f6908f055e076c10d8cc506c241f47e28ed723461bd4167855122de45ec8238e571efa388c80f8cb3091a129283ecf3b1d7231d438a8105204a37bc69d872f1662262c858905b0d062a1411e8f930ada065c03e8b550b6a3aec2cc8b111b62148c30984231b5a02ec1548c69169e07641ce8a5b0786305c0e48cb304ea47348c35171835e2d4426b856508a2167c8a79170a12f3994757821b2366036c52e8ac7123a31b488b89e10772202c7c08cef1de234ec3a2910b1f7a167c228856509ae1d544d390972366036c3a2859f08a2159426b8a5d158e2d44757891d18da27847c08fab01de0ef40d78f3b20fa304c3738e95132234cc1de8fab2366445c4f0880b1f023e1467788e116a63e845f58db6a0fb193474f90fd0b761d9c29b8f7d203e09d460b81d9231e36e405d5097854e2c1c38e8bef1d3e3a44637894f212e41f46958d391392261c0cd8b31204a116487391d11982157457a90731da1461e89a8e229ccb36cc73291b301b62974563891d18da0fb41dc918708b23abc863919b2202459454d91b301b629745638ef119de34ec38e82a712aa40447d5891d18da308410d911713c23e046628287236234ac4e4819b22fe01246ee872f13161a0c2b6819700fa2d542da9194a33739948d980db14ba2b1c48e8c6d07da30841dc918708b2086c4f08f81198a1d147de859f0e5e225c02489e7232a16d45aa807d032e15b4341898b1535404658089e7035e01245a8908d2021449e88a86a50a6e3cd465e80051f46449a863ce652366036c52e8ac7123a31b41f68c210772461c22c8eaf043627847c08cc5218e3abc1dc918708b239943738e95132234cc88b8f8519de3bc469d88e10e3a11945a982a71f563e846f583ed2366036c52e8ac7123a31b4610821b13c2202c7c08cc5233644047628a9b23862a6c8808fa12366036c52e8ac7123a31b41f68c21043633f46628fa91602318c40989e70092423444b85651f9a135c467875516a2183c2d489a7035e21e4198893b224638cc06b8fbb1e62412c1b181670e5e262c341856d032e01f45aa85b51d76166458886f303ba45b4309852308aa0f0c20081ff14523eb46f589c91c8a398c49b877d10063e7c4e48deb059e1e5c8408179066a003c8b651c3a32a16d45aa807d032e15b4341898b0e5e3774024917f1391466e7d58fa11bd6036c52e8ac7123a31b41f68c210e8a442c2cf889700922e144f3917d23360cc429b8e81071a42bc8bf89c8a337036c52e8ac70e8a167c228856509ae2d4476781af1b6e0d848c78f9f169e466c0ec50c7a2ca1d147de859f0e5e225c02489e7232a16d45aa90c700f93d0e1b0918f18d242f451c4d739c06381476d84d720d5411e7e285371d020e34250904706c6059c49d88790b521d5426b8565235a114486c859ea08f388475583a09bbb423444b8565209643ba8cacebb0b322c44379916d0c2611bc5ed8b8d0829412e2cf914f209545b66f581dd239d42064e48c5720763ee47d88080a0273864768517f970a3e546fe8c5f202645fa857c94f094242bc1d08d5f210139961f68eaf2366036c52e8ac7123a31b488b89e1101633647c08cef1de234ec6628faf1cca0fb410d83b9230e116475791b3222e27844058f811f0a33bc7788d3b11c21c74300846519860a9c81b8fab01de0ef43738e95132234cc5a98fa117d60c7c06f86e51b6e44047628a9b22da036c3738e951bd626441f6908f055e3ae463a8715020a29745638cef1df233145808c63102606bc31d8b510b52269c26b870910f20b3c76d91ad0c1e24ec1b1912322b2059c06b8fbb0e5e45244c588030d062a148ca856d1f260e0c0cb823d00fa2d542da8ebb0b322c4425791cf0eb60584211846f0b2e2e3404c516d9392036c52e916d09ae1594228859f229e45c28b6cdeb1bfa036c52e8ac70eaa2d444d381af059e3cec3cb916d1c8a0d842ae80e515ea06948a888b118ae38f46ee80ad039a399c7268e53208e44d2732c64d1d3e3a448b2830f21fa1d143f485bb0b3e14b43b384511496159426b875516a2269c88e8e651f5603bc1de8537035e3df480f8275182e0764379918e9ccb0a9c3808b07071e) (ReplayFast.packedGroup 6 0xf0c60b89c9196609d452d9186a36f425c7c083b913c246cc06d8a5d158e086c7328db71d5e3b1448e8c6d22ca445c83a8ef119de46c41438f8511c22d4c7d090c708b242dc02490251a761c741538fab186e44041f691b716623f1437a8551208e3aac77286149d5701247d0821b13c23e046629149139146de4f38ec50b762a6c69d8cc5236e262c3978fc50dea15448238e4b1fe646b475590eea0772724722819b1e7e1ad41a68463198211a41e1855d171a32cc57a80f7207645d403691c51c7638c47118ae52152350c75f84d7071a15948b390e508a13b961f6908f055e076c1bf80310eee2ba4772893b1db642b27f9ce55130e44048918e331f7624dc0a18ff3139244a42df8b4901ae305c7ba84930d1204328dbcd3b2162261c4f38eb918ea1c540828cfd0d062a142b6823d032e01f45aa85b51d7616645888af70a46184c20b842317b62d3c31c83c30aba264c20080dd0c960ae42cb8a29236e1b8c320839d138e17447298fb51f72079c82d82ed0286412285bceb918ea1c5408290251de233bc69d871d054e30dc54d9101123a31b41f68c211df2331444b8ddd1f9a1cbc598898b130e47548588683150a448c7198ead0ada08f47dd8197126e01f40a18b551392416c89485b51bde39147dc80d71d7642dc249859907fe2c44309841705262bd421183c30aba037454491b71e920432863cef119de445c8d980db14ba2b1c48e8c6d1d5e36dc8b291b11f0a23845a98fa1050e41d469d871d054e3eac114909707da423c1578e65043627841dc880b19b23e0477c8f3f1bd2431c7788cef222e46cc06d8a5d158e24746368eaf1b6e45948d88de91e7e3e144708b531f420a1c83a8ec52202425c1f68c211cca086c4f083b910163e0444b859f229e42dc82c80f7171a11a487c8a8aa18f01244f390e7218e0cc46b68d6f23aa35cc598836302ce24ec43c85a90eaa18ec26b81af0aca0d842288db5202a0d348998fb1005e29f2863cef119de445c8d980db14ba2b1c48e8c6d22ca37a479f8f8511c22d4c7d090751a760f7c76291010772202c7c08ef9218e34f46a98d59235a3a347558f0f09ae1fa41b187550b5221e449d81671662261c79080d715860d3466084690aba2e3457a80f722ea12ac4cd914f20e609ea863cde91f422974563891d18da459461b910107da34ec7198fbb1d5a24dc8cc8b311f8a1bd42a890471c96453679f89c90d6a2d248a650e7a06a439c00183351472431a8cccf3f130e050c82d89c91f72391435a914c9d5b395472e8e5f0a6e3ab41d050b7923a31b41f68c21112e412c7e68ddd1de233bc69d871d054e3eac662881320220cc489180d71e6245bc5989035216e439c6c1846311520f0c60b8993171e301c29186130b2e04ec0b0919922a145be61b83df1de234ec77c8cc9130e42c479087111e1e050c77e8d61109608dc38c88c09b6f425c8d980db14ba2b1c48e8c6d07da30843a28fbd0b3e225c6db8fab1d5e3a9487e85bb2366036c52e8ac707da1d142cf84510aca135c5a89097123a31b4610889700923ef4732821b222e27841dc880b1f0233bc7788b1922de1e344aa8287035e0d846da917b236219348d787670a6e44c45a489c8a2df425c8d980db14ba2b1c48e8c6d07da30843a2859f112e012458c8fab1d5e3a9487e85bb0a5a11442b284d716a2279c7de872f2216399410d911713c20ee44058f8119de33f466286e71d2a26448b786e71d2a264469990972366036c52e8ac7123a31b41f68c210e8a167c44b804916323eac7578ea521fa279c7de872f2216399410d911713c20ee44058f811f0a33bc69d8cc511c230dc8138b53066240046998ab7168e34ec8a98de9115211a460b8b8d0b7e03dc82c8ed1215e41841c68e83206a0c3c7408b311f7614dc4c38e551c9624dc0a18ff2a00311648128b31223a42bc58c89e7139237bc8a485371d02391458c8d3b0b761fa43b38fbb200224dc5e7833b18ae05e419a871300f636fc32050278dce3a544c88d3319de30dc84b91b301b62974563891d18da0fb461087450b3e225c02484510aca135c58c8fab16a23ef4757910b1cca27841dc880b1f0234ec77c81af06c236d48a98459204a2cc48ea8447204e261c3738e9513223eac69d8447215e222c1c6838f1d023a3400585371ac244c40a190baa04f222c1c78973001627244c380db14ba2b1c3a2859f08a2159426b8b51035e0d8448e8c6d1842225c0248b1913ce34ec6648e45204e43f47748d61221a050c29b91291d021fa406b84931ef2417a8b7c64d1d22292c187894f0fd245bc6998ab7168e3e1469d91d122a637a40018469066a2e3445380f720b231a47688b5306c2418426c81af206a0c441988b3107a23a844c3516f88b245bc6ad89371536262c341856d032e01f45aa85b51d7616645888af70a46184c8a180750ba241f26dbceaf22163a947788cef1a760a9c38e8e91129e43f42dd864d0ece061c29783530e020e3c4b980490e5e1d142cf91b301b6297456383b919b23e0458c8db71de233242ca91269b6f36dc22c8049163214b452589e722de356c49b89c91bde39145e7833b18ae05e419a8af70e261902863c61323a536de8e891531bd233042ae8af520e63b4282bd057151145ee6958d39130e2cc4873516f8c9a1d9c0248b19043627847c08cc50a6e))) (q (q (ReplayFast.packedGroup 6 0x3bc469d80ef054e2c1c38e8bef1d22292c6378eff232547066d991c0a2af077c5f251c1a3823bc46778d3b2366036c52e8ac7123a31b41f68c210cf2455c8b2871d054e3eac61b8a9b1d8a425c88b907513c23abc4b48eb704360ee47f991c119de445c8d980db14ba2b1c48e8c6d07da308433c915722ca3e144708b531f4230dc54d9101212e41d44f08eaf12d20ee47c08de921623f146ee86f5009215448238e4b22993fce22c90cb0e5e3f146ee86f51dca01242a881b30c2a411c3dc89871cae392c22d896d13fe13843218385087a15144a08e930baa313c16f900906c6059c49d88790b521d5426b91ad22460e847f9903f0bca050c89e50b19bd23cfc10d8eb7180a19942da892118ea1c5408290311a76331c662872f166243ac4c590b10baa1a0c542856d047a065c186807d15161d7423188a9070a0f0c60b843d1326072406e8cb311de25047498e9d082e313c2cc82df1622402429184af239a165c4e7839d1e92394c7118d41005e1ecc7248092a3833bc467791172366036c52e8ac7123a31b41f68c210cf2455c8b28f8511c22d4c7d08d3b0e3a0a9c8809097211e0abc0ed907513c23abc4b48eb704360ee44058f8117d60c7c4e48def23821164865872f1f8a468c6ee86f5059e15448238e551dca185488089c91c8a24746369165186e3b1469d898720b601e40a18f21126e3eec18790b30fd234f48d680d7218a135c5a89188a2af0ee44f08eaf12d23adc10d83ed1f7a1cbc86584591f0246cc06d8a5d158e24746368c210cf21d142cf8de9112e455c0248ea5156e2d1c58c91af222e3e146778f81077246cc06d8a5d158e24746369075212e0fb461086791d4a43f42dd821b13c23abc4b48eb720623ef4598872f2196116440587450b3e37a444b915700922c647458b530b221d641438f3f23a20d342348b8d01ee22a460b8c0708c60f0c5c781c9132627a455b8b471d9e442c60286650b6a248463a8715020a3bc469d8cc50e3a30dc15390b11f5642bc7788cef1a761c741538fab186e036c52e8ac7123a31b461087450b3e225c02486791d4a3a0c88e85e521c2035c798916ea15f42bc82c8a9b13162a1411e830d1b5e36c420b8f390a4612bc8e68597027605848cb51afa35e3992745cd3b09b2238418891af1d160f448cc5157a366036c52e8ac7123a31b41f68c210cf20ee44f08eaf12d23adc10d8fbd0e5e432c22c909720622cc44c38ea521fa16ec55b8b47222e41d47c08f8519de34ec6f49157235e3a2c0a1842d20b60f4418884d916a63e84732509787da423c15781db06fe00c43bb91b301b62974563891d18da308433c911713c23abc4b48eb704360ee47c08f8519de3bc469d8cc7198a37f47ca909722ca2a6c470871d23622d4c1538fa11f5637ac85b8cef222e46cc06d8a5d158e247463683ed184219e484b91651bd63e144708b531f4244047ca8dfd211e0abc0ed89e11d5e25a475b821b07722fac4e491c108b2432c3978fc523461bd416785510f2e391482381cd18ae05e419a800f03ba19f285bd0b71bd63e848d980db14ba2b1c48e8c6d07da308433c8a9b2202086c1dc8f81236e37ac7d091b301b62974563891d18da0fb4610910107723e0444b859f229e39928dbc049218e1cbc7e286f50aa2411c725914ca16f1164865872f1f8a3b5c6ee86f50092154482382871cae18b472590b706c6272c0d987b908b625b44ff84e10c860e1421e8545128217544ef81dd1d3a29ec2cc8455113211bc58883c3182e2e342918993196616fc58a8add08323dec6e28e2318f60e742cb50b79bd63e546fe8dff1c0645446038c171132077433e51499bd63e546fe8cad15ea19f44ce8c56a18f3cfc6f58f951bfa3adc6638cc521d6262c2ea86830ada065c03e875d070a10f44a08e9d13be07742cc8a7b162232b43b28fff1515470688091b301b62974563891d18da0fb4610867922ca0ee47c091c10eaa135c2b284510b3e453c732cf3f13921ad41a68cc10aba2bd4839827aa12f0ee44f08eaf12d23adc10d83ed1f7a1cbc86584591f023cfc6f891b301b62974563891d18da308433c91d1069a33042ae8cad08c60f0c4c989e9156e2d1c7678f951bfa331413d8b5f1b5e36c40ee8f3914f60e742918db90b2d3b4670b8ed0a1233e546fe8a7b093e19f28abd1172366036c1f687450b3e11442b284d70eaa202c52e89a7158e2d441dc89e11d5e25a475b821b1f7a1cbc8658459123a31b46108679156e2d1c7c08f8519de3bc469d88e10e3a2d4c1538fa117d60ef416781af22ae06b48488ed09d5f36cc7574db788c22a22757cef119de34ec8d980db14ba2b1c48e8c6d1d5e36dc8b2871d054e3eac880909707da3084732821b13c20ee44058f81198a431c6958d331a7226444e489871d2a066c373878d12aa404481d8459204a2cc47e28ddd0dea01242a890471dca18548a450c79de233bc69d91b301b62974563891d18da3abc6db91650e3a0a9c7d588e115363b14880909707da423c15781db06fe00c43bb8e650436445c4f083b910163e047c28ef9198a41d48d88b53050e3e848638459204a42dc02489e7236e0cc48ea8d7316620d8c76b89cb02ce185449d898b10f21a0c2d4856d0c76065c0d7807d1e760d845aa85b51d7616645888db115ee184c6d68bdb1e860aa45a781d91c56) (ReplayFast.packedGroup 6 0x6bc8918d7ea1fb46cc06d8a5d158e247463683ed184219e47ea8fc51dca3abc2829037130e18544808fbd0dea15448238ddd0092086c4f083b91f0243f48d983ed1faa3abc48080db14ba2b1c48e8c6d184237740248b190cf23ef47e286f50aa2411c7258a9b1dca141481b89870c2a262c341856d032e01f4880821b13c20ee47c090e7217216d45aa914d08b143f64b48eb72196116488090fc9d133ea44098e89197943f658c8e4b229942e68d983ed211e0abc7ea8eaf1202036c52e8ac7123a31b46108ddd00922c6433c8fbd1f8a1bd42a890470b2a3bc466c8d0b1d8e395c7628ed71f1627847c08cc51d763b742cc82df1622184c8048bdb06c6076431c8167182e157449d8275195a0ae443c90b90c8231cc2d4845105da39a437587550c763f3480f8709035e448c3078d7f9afe193c06b50379de233648d98eaf1a1624041f68fd51d8e036c52e8ac7123a31b461086791f7a3f1437a8551208e37740248f8b1bd63a527fccdff1c020aa274acb1922f93b1e06d8a5d158e24746368c211bba01247de8ed70cf2423c1578fa90bca132c6bf90d1a1c24344825816706c5452e81284591e7e40c475b8969069a3a8c71690a49fe70f0c6598e229fab1cbc8d980db14ba2b1c48e8c6d07da308433c8cc51f0233641dc89e104363abc7ea8a9b13161a0c2b6819700fa45941a789011a1614147788ff32366036c52e8ac7123a31b41f68c210cf233147c08cd90772278410d8eaf1faa45941a789011a1614147c58ef1229637a47c083b913c2086c75785051d8e086c8d98cc51f020ee44f08eaf1faa44042828f8b1bfa3a543cd8c5f13913b1e4c38b3120623adc8738968a297012444b859f202a3f347568de9229e3cfc880914b04f6385c0fb8ae5069a3b1c6608003071a157419a8e81195a28e429b8ff91bfa1e6c0e689c89ff3261c598903520623adc4b486131ff22f6a7f9c459204a432c5aa8b311d6e16d44c389691ff246528a5cf3f229612ac017834c9ff324746368c210cf23b147d48b0110263fe48084e959e7e32b42ae8cc1069a1ad44e44fd58e5e036c52e8ac7123a31b41f68c210cf2240428287450b3e225c7ea8ed11202012480991d11fea2cc48188eb712d237a48734fd588b24094598898707da30843a2859f112e3f5402451c19bfa144451d8218a23337f48658eb712d22a6c4c586830ada065c03e8b550b6a3aec2cc8b110c262f6c5a78639078615743918cad2232399a7ead0cb1d6e25a44f391950b6a2d5403e81970ada1a0c4c58a9a9feb3cfc48080490a0a3e2c4c38dfd1be20d342318cc1078615743918cad1fea42447ea879a9d5f086c4f08eaf12d23adc81891b301b62974563891d18da0ee44058cef1de234ec8e08d211a5634cc69c851d13223a543738ff31ab635743c682a70e3a40dc8af8e9118423ef433c8b31221643f44c3894f0b7627242968e450336292c8a250379b660fb27f9cdb313223a54373821b1d6e036c52e8ac7123a31b47c08cef1de234ec1f68c210cf23fcc06d8a5d158e24746368c210cf23e046779037182641443808b070e3a0e3c5f79165001616ac7de872f2196346c22c4ff39fe644048b289c90e3a066c1538fab12aa40ec33c8a9b07da423c1578eb721961cbc7e28ddd0dea3b9402485510366185482387b9130e116c4b689ff09c2190c1c2843d0a8a250474985d513be313c8be82df21a241a281dc45907da44044e4819b207643842cf914f1cc947066d991c1222e41d48d980db14ba2b1c48e8c6d07da308433c8eff2202459454d83ed211e0abc0ed837f00621ddc40591b3222e3e1467788e116a63e847788d3b0e3a0a9c7d580ef0f1a0cc46b98363139606cc3dc845b12da27fc2708d6f1ada08a461b80db14ba2b1c48e8c6d1842278475789691d6e086c1dc8f811df2475440591b307da3e846b9836301b62974563891d18da30844f08eaf12d20ee466c8f811df242c46ee8167009237a47d0908f055e24ec86888790b521d5431d84d7035e1594228859f202a453c82c91331032350453e855d04f63ec457a9072a163086c39790b11f2a37f46f48f3f123a31b41f68c211d6e331c66290eb1316431c2ea8683009215b48468897032e1594825807d09ae1d745a88385035e10f41b089411d3a36c40ee859916221d942918a8b08c622a466083c3182e15744c981c9171e301c65691cd22a229ec7ce8db912be05842cb51d588b2432c321872f0c2a0e1476b8ddd02ce475421e8049127643446fe8f951bd615144a08e9310f217546d889df03ba313c2d48a7b05be18ec22a8899195a3b040d783c3182e15741b08b8f180e20648a882a91f3a05844af4effa366036c52e8ac7123a31b461087450b3e225c33c8ab7121247046ae90fd0b7614b41dc89e11d5e25a475b821b1f7a1cbc865845908a2159426b8755134e202c77f804923a23cfc8188b31168e442c88b907519b23e047c28cef1de23be46f4834d08d22e3407b9193212e3adc10d872f2196116426c831107a242c454d509796a6425c748894f153641648588fa9099643842fa83311e6a2fbc4bd8cbc9fe7036c52e8ac7123a31b46108eb720621d147de859f0e5e2cc444b8987232601226b9d04b21c235ca84bcd3b0e3a475415351939d6e432c22c90c715353bfe8e08d5d222e0ee47c08f8519de)) (q (ReplayFast.packedGroup 6 0x3b3e3a2859f08a203ec15781db06fe00c43bb8ae9139624ec1b188791d9e16a433c87551036135a741c12d0b322abc5888cc51cfd465669e8e33224b3ab47e3507ba0f63a42762c6df05a54306860875c9b2b3e6c6348d950e05412e21e8941068544566fe8f9514f53f167018dff1c961f044ec50258e5e0a0406d8a5d158e24746368c2107d93a26140872ea1cf361c81a821aa06337f47ca817b172d3a3e0408f0714853a067308e5b061e3a047dd8e8ea1a341c454d51758bb611da7facfdd15153b1e5108ea29d3734ec7ca8d311e42169474d50e18af23d445d04fbd9f2a3ca47de4ed79d96304415a51019c8a0cec0568c56a2cb391419d8bcf18ad3ef65588f1f0e21474679f8a8b1fba3b0a768cff91fbe3b0a802c46f200a3b0a866cf8919ba0e6a6eecde91f0a20f42fd8da50fca3e6c7fc8fdf043d3f567d28e051bfe435c6398ea99d5209d2757cdb31d5e24047c08cd910160ee44f091b304363e2c2828d0b1faa377402483ed211e0abc06d8a5d158e24746368c210cf235746ad8ef1198a433476890cd1d5e24047c08cd910160ee44f091b304363e2c2828d0b1faa377402483ed01b62974563891d18da308433c8ef123a23ef48b2834f163237a47de91011dae3cfc84782af1ac643842ae81a51d8e3cfc6ff8e01055203dc5c68ff508d20d32763c36302ce24ec43c85a90eaa18ec26b87090aca11442cf9015229e3b1c72e8ff5069a118c23483c3171a32cc07b8c6900da45d41b084ab1c4606bc8828f330b8a00142bb860ea3a33abc4808f8119b20ee44f091b304363e2c2828d0b1faa377402480db23a244046f4821b21c215748688987166240c475b90e712d14746480804914ba2b1c48e8c6d07da308433c91d1166240c475b89691bd2439a768c4591da244048b2834f11563a246ec8ddb204a3f1437a8ee51632154488a904b1d8a0d8c1d08167094224ec1c68879061e16a47dd87550c7624dc3849125232a3a0c15c8b150aba2e3431c846f2382417288ac3ed08a2159426b87550b5221e449d816706c637fc7018ff90792206460b855d180e44546a88af2a04b40945988deb130d3a2652e8ac7123a31b41f68c210cf23314768916511560d3c54d9101211e0abc6b18d5d1ab63bc469d8e891f8a1bd47728b190aa2432c2ae863910323fe41b18167127621e42d487550c76135c384856508a240547c1912509e63ee476283a109420e341878fbb126e3a0c58a8b8d08de40dc82e50cb998a2a6c7448ee507da423c1578d631de234ec15c90d1130e1854865898b1d6e1a0c4b4856d032e01f45aa85b51d763b742cc82df1622184c8048bdb06c6076451c8167182e0cd449d8275183621e42d487550c76135c384856508a240547c191a71e263cd488c81aea34f13cc7dc8641147e1a9437591a6a14b2cc44c35195979e272282ec9870c2a432c75b896917b6463c0d78005197a15dc1f8860e9d07190451f86a50516469a762c59f229e3b12892d0151aba3cd47998f2d035e449425583611d06392482e80d6a34f469c0d751198d4a407a7c1cd4d139212ac52d8f829d1340943978b312196262c4c38eb70d0637f44b4856d032e01f45aa85b51d761664588861317b618e42ae8cad1d121e6a809c30f0fd13b468128a5d158e247463683ed184219e47de8b31130e37ac81283ed1f7a2cc44c3872f1da2404c6b19118a22b069415c80e507da3b5c6b18d3b08a2159426b87550b5221e449d816706c637fc71089d91cce174488a8a3f1e6a3ee42794ff58d6a2722744cc5f1391438679f8cc1069a1ad44e450d19bfa32b43cd8c5f1391433675789011f0233641dc89e12366086c7c585051a163f546ee804907da3bc44f384cb12d23adc8668fa901b62974563891d18da308433c908f055e3ef48b2834f220a4342866c72f219a086c4f08eaf12023e0466c83b923663e2c2828d0b1faa377402489e712d23adc81884cb1f52036c52e8ac7123a31b41f68c210cf23bc459891d122ca0d3c88290e10b3e43f48a78e88a3a3404c76891d11fe9377606d8a5d158e247463683ed184219e477888971bba167c3a2914f220245941a790fd1d1246548528459204a2cc44c38df9139146563978a9b13161a0c2b6819700fa358c66291950b3e453c79f904721fa167c8a78cad034a3b1c81b914aa32b116481290cb16aa2cc475b85b5130e46544b44ec59c3209ea852cdd51be2261c598903520623adc4b4861317b628e419a8003214a40460fb8a491745452e4c38b31206a40c48a58eb7000625a419a861314722f6a744c72f1ac635747448fa920222c048824e8992d23adc81890cb166211644c38df11e7e411c0d28cad15ca1bd42a88ec71cba0e842508e83206e261c59890311d6e25a48088b011d11411e2ae8cc1069a07dc13d50fd8b3e453c70b827aa06f37f43cd819114f53b1e7338e1904f53f566d98eaf1202342c2828f8b2366036c52e8ac7123a31b44f083b919b23e0477883ed184219e47ea8ddd1dca01247639037130e185487e8fbd1536262c341856d032e01f47e286f50aa2411c7628ed7211e0abc10d8ef1198a165458c8de908b2432c5aa8eb70b6a25a475d8edd0b320b7c58890090c260d8c5ed816703b218e449d8c170aba21e413a82b90b52190463987550c760bb473486eb09ae1c2480f860f235a) (ReplayFast.packedGroup 6 0x8dc6b052118d263582907c5691a7d483664f8f0ea4170f7c7875209859634a2903c6011a5148160c3905aa40727b482d52018e3a416a8ffc1d11a0547f63198d02a3f7095c8b851f9957a45c28fbc3e51ccd47d63028e66a3e703640b251f1953a388a8f7cad91bcd47b6260910ea3d7316488751e9813233428f3c7931e7147965348c0ea3c709545c951e194ba036a8efcaa10d0547762a281729d7331d475c51d98c3a47628edcb3b23b3140c75851d79f0a20642ae80170bba1a02768cf9b1da146ee7c791ba9d2b3ebc74a517d9f5e45f2801cf8520053b5e7c78ed69fab3ebc7ea4f9f98be39145019148a3a73e248e94ffd9f0a3ff28a2cfb7228944066f79100a31f3e248c751a59f3e4692882cfa522093d167d280049f873ee414e50df9f5e106275ecf9f070d472e7cf85b69d0f3e7c4d850ab9f0a1a0283ccf85173942d67c2879ea2ef3e1454151079f621f6283bcef712c944867d482eaa2d33ea40e54de19f2205aa887cd05145145567c5866aa31b3e44575508b9f220a0a8c1cf910dc547267db8646a33f3e94303519d9f6e25d288dcfa5141d3b667d281a6a1033e941f351c39f5e217a8cdcfaf147d449e7c4851aa0fb3e2405d51439f5e1902750cfaf18e5417e7d386aea21b3e9c12d4ee99f36134a85dcf9b18d1454e7cd82a8a0033e6c03650279f121f6a8bdcf9b0e05334666885969d1b3edc63c50f99f220b6a824cfb114ad44a67db87a6a15b3edc08650e59f5e322a8b3cf8907353afe7d78264a1533ebc35e4eab9f5e125a8c3cfa5045d38ae7db841c9b5b3edc43151b79f72131a85bcfb900c946c67dc8afca3333ee445f51979f5e21f28b7cfaf006944766a08a7ca15f3e145a94e8b9aca270a8d7cf9f17013a967cf894aa3133d0404950c59f362322859cf85043d45c66b28c80a18f3ca4863516d9a0a184c7b4852303ba1bcc8b68a2922e211528a6cdfd229944667ca9118a06337dc818505b9a760a9a8e0cf8f2381473e7b491cea38b3e6c8e24ff99f363fe281bcf95206d3a8e7c78ea2a26b3e9489a50d79f4a435a870cfb721c1468e7c4915e9e7b369c79e50419e564102747cfb71d1d3fde6fe8ff69d8f37cc76351ad9ed245b28acd1ad22b140ee81d84daa27b44f48d1897916161a328d1d1a304562f6434651a38afa04f44bc513da27a468c2be8ac112f1468e11580b70d1944f64bc818b0d1940fe6fe8f6922993b5e68a8f231dad425e2ee8f851c0637fc3f29002a32706bc5a88ac69d3b176c3af50c79f2a01e41818710a1d73fac8a850d99e764362839ce211c364612899cf91139d41666fd88291b4a3b0a858cf910b95403679f8f8f05ba40328eace4515e53f5e7eb8a889adb32b46b9c46112793bfe5658d311f793a0e3078ac7119e2472836cf39091a27a2815c7c306d216648158ccb198e41b2815d02b1d05455e4b689ff09c2455a740c1db1f9b0abc847d08f01f611447e6838d1d020fb2838d07115353b762288564a0eb41d470b84031dba143413d5075a0ea2124572507597923b72732c85719a702f473fc6b721a3196c3fc9137a26e13ec8684ecf83663b96772911f1d9d3b762448799031a215c05e86b70cb61fe410d913709f609145cf81050e2a31d449085b51dba0b7c73f8a9b20e212c427d5137809e23cc2589136a06b40d447986df1b1a0d8a75dc21b1b0a3aea81ac21b1b0a40d289bd0e706c541ee443907b0b7539fe80483629b17362c89b8e7e9b17362c1b14fd18436360c75dce830b6a3aea73fc21b1b0640d2758ceb11cfd46b66ae91aca09741a482586eca0d341a47e88cd3198e3a4a834cccf2076309a749cc711d8140ee81d8e9302222d342334e939d262a3452c81109d2700045b88466a07740ec74980010ee6119a749ca8d0866044281dc11103ae119a68dcfb706953ad680482df1b1a362c41f8c4f16763ad461350519b0e3a0c75d85b50435451679883750c8d45367ca879a9fcf380c6ff8fe6a1b33e947028dff030a3de450750fd935e1d947fa4fcd8b3e3f3487e90d915c93fd67c78f3f1f0a3fd454150b99bf63e143cb80c500ba3a443cf4d7f8f72116a891cfb912293ace7598342a297367c6d08748a08f3e2417c51199e52050c69882b6a0df048c83751a79f6e3c347828c789eb33e8c5498f58a21736947228dfb1052087c1ff8e919c4a090a8afc91b1e9e2f6a74fcc4f0e753b2676480db14ba2b1c48e8c6d1d3e35948af8e911bde39841f68c210cf2442c4a789c8a05b2fbc4728d289da72c5c2fc838f0a5e0bcc4fd82b700f2344c6848d029f9f1c642fc4ec9843637a46f78ded1cc2397c7648fcf08b216ec83d83ed15ca3b4c6c38c7106c61b7c479902d07722082769d03511e6013c36f87f906c6196c70d86b7017a215c1e68b931da622e44a789c89f9f39847e78de91d9211646f68d8718e20d8c36f88f3205a0ee44104fcfa06a23cc1f6804f0dbe1fe41b1865b0d6e02f442b83cd1f9e2e4a7c1caf7142e146a865c91d158d470668a82bc9cfb39f41d0506581b62474832505d9cc233441b1821b206a23cc36f80db14ba2b1c48e8c6d18420fb28decf9f1c02380c1c34ec79f1e3b1a7f3ce451fcd3eee6ae83a11ac6356c49b8e671f761c8c18783c3071a09bc2508de7129e46f2825cd012096051c4908c750e2a04145cf81231535)))) (q (q (ReplayFast.packedGroup 6 0x48c474f5121a36a3d148908577080e48e47d15121a36a3d142bb9120a6631a9458c836122a6435c4e390069dcf4a6475951379dce44da996c83903d22ce47b68de9265a105c7518f4708c64cbe8e39132a65b37a43b28f6d16724abc995d12d208d4ca694d8eb6a64f450487453258f7a3aaa991d24908c5477e8ef90c126434a6c814531f9bd24c767b79038a63737b47b7900ca6333324666931798e24aaa732cdb31cc94c5661b8d51101a187c90b8f07257d4c4e3c69040a6233cdc96c4f558c9a3d52987cd3d214f4a44853530d9f7e357c7e3530ba29e4a3a984d02321314c1e61b864d24ce3efc80980291e5a487a982c0551fc94c0e75a922aa60343dc87a8d899b123f2a97dd0c121da4bea97fcda71b52411a97ed01320fe362672a8fc69d3f3a7c6c48821107e06ea6c4cd851b123b0297dc72f22f14326864929aa5f316cc30991771dc2411a97bcf67255d4bd67b38de9061a0bf4979d2af1fb24452978d29b20513e966f88df71f923f4475d902b1d2536d67cd8fa51b693d0e7cd8b011e8544fe7cd8f3f227d476603b85f31622309c410832313ae22b48ec4ee39be63e2477151d19be63e3c8e8517f9bf23ebc8bf4fc19f1e3d9c7e050939a82390484950219f0a3e3c81051db80ee17cc5888c270972476a977c0770be62c44410805323b13e0e7c48f631f054bb67948f9509361c42731cdef1cc5418630d8f9b20c1403e7218def201d4bae68b89030f4630ba974cefd0e32230442550db9ac606545f990daa5cf3bf40818aff10954b9677e8bdf0df6212a971cefd0fde019c42552e19a2e1fbc2b78c2ea5bf3bf439384c910954b766b189bf0b7e436a96dce53137e254c076511d9df608ec88e52d99df608a488e52d79dfa0a7c42552d59a2e0d24617507799ee2e5483b52d39ac6055c86d52d19ac60e4c86d52cf9ac6033c86d52cd9ac61fb486d515f852a3e2447e861322bd45167939144a2cb280c6f79164a03b37cc7c78f6f1b4a3cfc7c2883d0bf62b0c80e834ca0233cfc7c7861b202144c66b187c122614b2e7278fb5061546167279184a593393c7da81e69f333e6470089349d9734547c78ecaa58f3eac22352c59f26030a961cfab1c0e1cda960cf291f2a234a95fcf291f2a01e295ecf291f2a137295dcf291f2a0ada95ccf291f2a1c4295bcf8d0d854ad67ca8dfd0cf94ace7ca8dfd172d4ac67ca8dfd0431419e7d990669c133eb4704877ca55f3cfc7c78a8aa09f3e3c82752ad9e7e3e3c5d150399f1e3cfc81c4cfb9f1e3cfc1a64e0d9f1e3cfc345500b9bf63e148054f9d9c063e74706895e9f473e8c67d8c34a55701dc2f98b11107e476a79ecef7137e23c479e4eb198e22c445df8eb0a55334b448181d512314a9e69682f5123146266a08195165e4622952cd410bb61cb48c452a39a8211841689188a54335044df88ef23114a7e6a084f923114a766a081b123113b3e54d823d1d9e1ee4450506f953641bc11e4d7f95363b3c6bf50d388b2434c27086429d73116475c81050e29455e8ab821aa537086c1c2843ca533086c2da8664a52f0d0c4b487810ba93ade1a1896912823ada94ac3430f0205ca83ac3a1139241d42218808a1eb43d41d04edd895601244cd8a78a02b12ac1f690151db93b162558049202a225a84ad0950955429e85384aa99a70fb43078cd3184201c2846c3ed009242342b250cf87da167c76e4e859d0a0fb2732ce65079a0fb2868c1af059e43445a881409cff39fc17d81ae9f9b06bc7e690ce9d033a043ee82cea2070b3c88190d0a0e30d8c4c38ec520e143b61b190ed02cd427e84f8536a2b7035c49b915b1371404e80980d6a11f423c384860ea527233c3074e9795ca3a5c13d4ecd95ca272476686f4a1d343a45725291968e09ea8a7d14f04f54a3e024859f112d46a60248ab714f13b9677291a89a7f240c6128d3e9a53240c3928d28a51b240c500528b8e32207c69f4f0f8e32120478752898e3200b2943c719018d4a1638c8316a2e3065409b91709ccf06545068e669c47065434d8e22a2e706548b94de7832a16f46f35283832a203a940c195197d49fe0ca8778a4fb176c3fb8164a4f7176c1208e2299a3176c5de8cd09e73176c4ad8f38a4f3176c53952778bb6101293ac5db0a9149ce23083a502c949c623084751c4549be2308420a4db118417b526b88c225fa934c10315523c3a82dc103078e416a933c103185149960818826a4c7040c1584d6197be2a546b0526197be03fc69f504197be1824820525f97be208a92ecbdf07a9496e34b89bb1bcd443e34b88b7221d496634b820f1e71495e34b89b6a4ab1a5c5ba52538d2e3172928c48d004e45c2927c48d0e46399a926c48d0b920592925c48d0802443a924c48d13263342923c48d0c9549162468252a48712340ff5241891a045a91fc48d171d48f624688729d171fbc1cb8e8aa4771fbc4fb8d3e9a071fbc1798d02a4731fbc4b952378e4e007478752358e4e2c1c82d523392d20c8c1d7523192d215142ea522f92d2301475b502b984e208425c81ba9d3f309c4108e9f205548b64df8b251ccd48ae4df80151c453d764df8bb71eb948a64df86d11bcd489e4df88151e7148964df8a1ea44726fc2c05221937e084a90fca11208148765939040a43706a4820521991d2410290bc8ab2081485608c8d60a427) (q (ReplayFast.packedGroup 6 0x4b429c1ce6521ce3ad470d8e1f1c2a34f49879387229e447c87d8e8520f6432c47091e105021cbc8bc90c125364c848ee936f26e634e469990a51fca1bcc9188eeb13be4e6476e537399d6340467f8d8d1b0e42bc88b9372a77739948738eb51c36387c70a93bb223e43ec83d93831aa634f46ac9387229e3a1486591e105021cbc8bc90c126424e9c69d8eeb0bba05ec76e90a5273a3c7c7d593c724154e0e9dd8e1f21f6388487a93831d5a3f2c7e3906b21824f249dd911f1c3e43ec71093831f9643d47568fc720d643048bc872f050247848658e8521924eec88f8e1f21f638849c18fcb21ea3ab47e3906b218245e4397828123c2432c74293791db6135c83d8ba5186e3ea4725938b2326044c55d916f1cfa17ec6c08f75257a4b049c48f111d9a34ac4879336a79305ec99d53c79a4648029e2cd312787050c95e538b9b4a3ea47028dff0f82435c56f92750bf63f129e0d11f1c3e43ec7108fcb21ea3ab47e3906b218245e4397828123c2432c7428d7f20f630dc76d84d71f523c7c8638d351d9a434c72585dd26c604d405591931cfa1f047b7937aa0d7387c87d907b186e447c76d84d71f523ad47028dff26424e9c77585dd02f641ac78f90c71a3e34c49008fe51d9a3eac4aa8da5182620a49c2936301ca4d7c89790d6a0d73bac7d490e71c0a380c852828123c2432c9d29363026a4e648c987c120d54e0e70f93bb21f6447c9df8ecd1db641ec7d490e71d6a380c6ff938321824c849d393bd1b7217746df817b214a0a048f090cb1b4a20a472293a515e64d8c4008c7f21aa420a9c0c17b2675420e76a9292a70705ec99d53bf9c42387c87d8d7f20f6447c7d48eb5277e34846958d311a6a3f9476688291c8a4e0c9de932121a6420c9c09348a70735fc83d8e21274e430486991790e5e0a048f090cb1d0a4e049a490c8a77f387c87d8d7f22ae324483d8c371d6a4efc7d59383257e3c1c7828f1f242e349c9008295252d4efe70f93bf10523b329dfce1f21f6447c9df93c11afe455c6488edb09ae41ec61b8eb51c0637fc35892bf1e0a3c7478f93a72182434c8bc872f05024e2c0728295252e4e648a853c18bba4d8a9dfce211c3e43ec87a8d5b1f8e41ec61b911f20a2426475a8e8521964784140872f22f2430494d93211b7a0a546df92311e3e3bac95f8ecd1f7200a46b48e7d240233d46798fe525da0cec9c290431002054492853bd8f1a4ed2841d0c122f21cbc14091e121963a142ee9362a70343d46ad8fc71e263cb473e899f1ede414e12f9336a707388470f90fb21ea356c7e3907b223e3ee43588ecd2706414c86091790e5e0a048f090cb1d0a17749b150539bf63ad47018dff26423bac9008cf519e60cec4148e4515e6414c62b5383a74e43048bc872f050247848658e85219317749b153a79d6a4a6c14a9230a7774eec9d38e0721ce3ad46dc82951b7e05ec86491912749432686591e105021cbc85290c923c20a043978e211cca4d54987914123223ea475a90511e3e04d463f80ab26be334c76a80af0faa145485e8fe125024e0c7d8938123c20a043978e211cca4d548a09051186e420c9de883d275a1ac421692fca77b38046ff85fb22a54e06326901322f24e0484190c11f920f449908d35251a33fc6808ed6a77717749ac53b98aae4ede79a9216a76b3bac6799200a767354490b53b195f2304415a53af9e0a4802841d38320a238146ff8f792702124c88d8f4f275a39949aa8e211f7210b468d90f715a2420a9d6d2bf1a6a45e47e453a7a3224e9c14091e1219636cc742506b8bf641aa9d5ce611cb64ea69d090f4a74f1cbc8c88eb51b720a546df938d21914e869d08fcaa73b36cc14a917926ea4e729d2cdb31d094e8e83f90132743356c7e3539f9a5e3b5a9cdce031bfe4e6a9cecfa91d6a38147018dff246240a409a8eeb26be435c56f927527324e6e2fd9150a73333cc6099200a72f03bc90093959a4e485a9c9cd3115964af29c8c6b1085a4e3e7e38fbea1934324918538d9b663ea47028dff026a31fc9af8cd321ae3b5486a84a4a71747847d48e211c0a37fc71b912f21ae464c55d93811cf94e2670f84931d994e1e70d8e1526cd4e167018dff1c8a27629c1ce011bfe3ba42e9917aa70338046ff883d15863ba29bfc1a11f9e44244fd92bea137426c8e5537da22633ea884c64d0d6210b4884537b9f9639f44878f7504be4b7434490aca6f3464470d8e150d6210b48ca914f21294dde3978e8520cb41941405375a1824a6a9b9ccdb23b54dc67018dff1c8a280c4ec536f9b1a40246c392efa05633246668ccf25dd4db658c9360a6d74a6c8bc90c0a6d334f48a78edc9faf37ac7b58ad10fa2346c7eb9344a6cf34f49b2d14f21294d8e70d930aa6c342f47c08ff89d1347847449178a6bf3a1473f535d9176476a9adcd3302d242ba987ce651c36385498753599cca386c94891a8a6af38146ff8f7d233d4d568f18e1b1c3e3a5a9a9c30d1c194d46724809125494d3e6d88daf244d4d367079094a69731c403b903b24b14d2640686b1242d4d1e3f29176a68b18f495a534396be38329a0ce19229d4cfe4cf8e7ca67b126c95d533b9dca45e299cce711cf6437a75dcdb3249d3f468288fd11d76489a99bd0ad20ae0ffa99ad299245e2f0475953339bde1e5c02e4fa38f2e315a91cc2dd1672) (ReplayFast.packedGroup 6 0x440c0a793dd1f563e048d99201056a3c1414c93d11f914f567008dff1f02454a9f7d3e71c3e464487d907b27764fbc9b181fb01be4ebc9b791dd253635fc7ca8fa11f524f7c8aa936102a54ebe61b8d3919d64ebc95f53efa3224f9c9f79191223e3b6c26b93bb1f423ea49c48c911c0a37fc8f090cb15ee36e46df936115be02bc76a929327064fb49b79233149e4f548c953ef85021cbc8bc90c125362bdc9e653eda3c2464488f8edb09ae387c87d907b27ce4eec7d08fa919d64f949c693819f561a949008ef323254e0e7008dff27054f3670f90fb20f630dc71090f519fe3ad46c6900923ba48c48158eeb1e3e34e46759201257e431c6b49124a7cf4f9c75a932121823a249e68eb526424e0486053cd9b664f348c88eb52642430474290cb23c20a043979178a7d703148594fd79ff623529e6d38919224f9c75a93bf27820a5494b53e79d6a4c848608e891d6a4f9c99090c1279a3f5c8c891e1274a432a744d30f270e4f5c8658e889faf4e246488eb5264243047108e1f223e43ec8bc933b0e5e0a048f090cb1d0a277c9b186f3252e02ac73e8f6b1fad4e0e9c180e4a7d3387c87d8fa11f5238847008e051bfe2d6c766936327ae4d8456f88a721ae39fc1ba8a4f1cfa334c7b58409092645ec87090ad07922b447ba922ca3f3124c8bd53e79d6a4f9c987938727ae432c8f082810e5e45e48609320a7cf4e2464892951d6a4c849f391f9232247848658db31d094f9e140872f22f243028b8cc4d237547e69b7911f1d6a4c8486091790e5e0a048f090cb1d0a3b6c26b8e211c3e43ec87a8e6526aa45049e48c371a724eec7d08fa91c02380c6de8dbf1b764f947f291f926c62fac0fd91811d9a4af495f8e870f2e050c24d8f2116ae3f1c7678e7d133e05448b851f99fca36fc6de8eb5264243047108e1f21f643d4732935522824f2461b938919222bdc94b8f1f218e4afc9768fc71f723b3c7568ecd0052459419d8e7d20aa05448fc53e59b7636fc8f08fa11c02380c6ff814f2302420e7438309270738dc7c09152a7bb380c6ff9150a71b380c6ff9150a7774eec9c693dd27c635fc9ee8d0119fe4eec9c1938919224e347108e6526aa45047d48e0523ba4a6c8608db3279245e476d8c370e5e135c14091e121963a148c8908315ee48cc7c08eeb1e3e4ec486993d11a3e34c49008fe51f5625549b68adf2141420e9dd9383271247746d98e8523223b6c6df8db9253632449c68f951f524d8c9bc93df22aa48cc5698c7f21e2420a9f1ce211cca4d549c191411d6a387c9b78d3919d64dcc470885911a231bc83d93c924be43ec860929b27c248c457b935922124afc95e8f05246a03bc609918b02863f929f0d25f1dd63c7c91a92bf218e35a46b053d19c42387c87d90f5257e431c9e853df9c3e43ec7108e6526aa450486093c9186e4f7c95f8ecd1a5634d48698f6d189a4f3a9efce211e223c8478e8e7d21a62b0c6f48c4d21914f5635290d6a7bb3ad499090c127ba478486593a51afe4e349dd938327123884732935522823ad499090c1279230dc648929526de47848658f811a723ea47008e1f1bfe464488f90fb1db6135c9e9929715ee4d8c9bc92bf1e423c7473e90d31b7236fc9ea8f3b273a43629ead19316ca4a4c5618ed527aa3ba29eec2810e5e45e29edd07d27b33d6c85653d7a23e3a129ead0bd015d4f4e7108e1f21f643d47c08d391cca4d548a090c1279230dc78f8951218e4afc86993d19f8e3ab476680291bea1ad473e8f6f21914e266bf9156a71b4e348609389279b0a043979178a713478486593a523c23884732935527764e0c8a0938d21824f244708fa91c3e46446bf933b27124dbc7c093cd26e634ac69b90d31d9a3d9c9e753cda7764e0c8c88d7f22ae324488f8e1f21f6478475a8e2113be4f349b153cf8d6a43229aec9e126b94f363798fd7252e3dac0558e7c9faf35fc8ab8c911db6135c8658fa91d6a38847028dff1b7a36e46df86f3252e04d463f80ab23264a4c73e8ed51ef2244c3ea91ab1fc2435c7eb8e6d1bd64ad27ebce211c3e3f5c91653cb8f2e472a9c4d3bb270646446bf91571922447c76d84d71c3e43ec8658fa91c4238146ff8dbd1b7236fc37989df24664d8c09a8c7f0156464c9498e7d1daa3dac7bc8deb1fae244c3ea91ab1fc248b495a8e6d21ad43267008dff26fa3ba29e4ce1f20f643ec8bc91910e5e0a048f090cb1d0a396c7308f54a71b3884732935527764e0c8a08fa921ce3ad470f929b264247746d98dbd1b7236fc9b78ceb271a36cc76d84d727764a6c8ee936f1b723ad499093831f52439c8288e211c3e38146ff88e126e6348469b8d331fca41ac9cc8c131e1a3bdc7798eeb24621bcc99d90a51f920a048f090cb23264e948c890fb273a436486b8e7d0f8228bc90b8fcaa71b193483d90fb23223a1486591e10502429437989df24624d647758c7f01564e3466990131f563b547b59235122631bc8d593731a564ad420490f6a73b3db47d485c121ba313483e506b9b663b6c26b90e71d6a388470f8e051bfe41ac8c8936321f63b344ef8af71c8a42949188281276a4ef48f08fab12aa3f2c8c98f7d16924e72835cdb321ce3ad47108e1f1c0a37fc74290cb23c20a0485286f313be48c49ac93b5277a43ec7668fab12aa3f2c722935f1efa07349ced0d7225e))) (q (q (ReplayFast.packedGroup 6 0x35d47dc8fc71d5a320c7668e7d27761bcc6fc8f6b246648c495a93732536003c69b905521a6097c72293e8a777439c75a90511dca429499d9375050243049b991e1253634ac69b919324623f2486c825f1c8a0cec56f9055097d41ae8c8911f1db6135c70f90fb20f64e1c8738eb526c6277c57b90a526760a0486091e1253648c49da906b12aa4eea9facfe51a6642bc88b8cdb05694e2e6ee8d0119fe4f448c88e1f1afe4e24648936f23ba4dd494d8ee50de648cc6f58f812762434c7b390831d994fa619d84bea777132c8c9508383364fe29e7d2b51fb24d4a6eed3d12712324475a9321252a43049b7933b0de64a5c8c88d7f1bd63e044a890d31ece377470f819b1d9937766ee937ca7f31ad49bed37d23894f9e67d9113218935b66b691829bbb387c8c886b51d994d766c68d8726b945562f5840907fd495e12f9352a7074cec86053d1a322447c76d84d71c3e43ec83d8ba5186e38849c390f527e638047018f951b7e36ec9e8936326f24e0c9e291971d564ebc7d0866726de47749ba929b0e5e0a048f091811d0e078449192571ff63f84912915527be3f949c68d311d364af473e8d8121b237747e35383a7a24d8c9bc9191223e3b6c26b8e1f21f641ec61b8d7f2712324475a9321252a43049b791791a721cbc95f82811e223c7478f91e121a64a5c9c18beb23024f9c7665383a3224e1c75a9321218245e4397828123c24e246488e1f21f641ec61b93791a724afc78f92971afe3c748698f151d9e3c4471090f5277e39f495e8ba5223e3b6c26b93f3232e43947c08d811f8e3ab44f29193061a37a49c190d89bbb395496153dfa3c24de48c8911f1db6135c9c38d7f1c3e43ec83d93991de6464c58093dea78b03bc6098ead1fca4f147e353e7989a39148dd5383a1fe4aba9e8d191223e3b6c26b8e1f21f641ec61b8e21270e43d49f9938919222bdc9e893cd253643048bc872f050247848ec923327c64dbc7d08d3919d64efc73e93832322447c76d84d727cd4e0e9c085e527054f4657b938919223ad49909295252e4f4c9b751d9a3224e1c9e6929b1a0233fc70f90fb20f630dc1618d7f1c4243d49c48c911b1a361c7758f1f219a3e049d893d323b2434c66a920127a23eac8c89387279a4a6c86091790e5e0a048f0911f1db6135c7028dff12aa464c26590d726da2b7a9e8cfe51a624efc9e885e51cf94f9e2f293e4a7a7387c8c890fb1c424e1c87a907b186e34e49df8e7d1afe17949e953bf9e42431c95f8fc700523ab29c1d383271941966d9817b20c94fce9f993bf27ce43040bd933aa7cf4f9c9df93f31a0233fc7d49051274e05ec99d8ddd27623f229f9d3bf1cca439c70d8e1527e634f498793871d12453c86093f9279e3b729f9d3f321064fc48605083a1064fcc9df93e727763e847d490e71d6a4a6c8ee8db31b7236fc74290cb23c20a0485286f324624fa49ac8c7f19a64d840578ed4a7e336cc9e0ce8522f24fbe86593ed0e5d4fa67758cff201236348158ceb1f423ea470f90fb20f648047d5938327d24f72841d3f3277e439c9fccdb313be4196742906521494fb68f08280a7e74efc9f38cff27763e847d49389192238846c68e1f1c0a37fc8049191223e43ec76d907b09ae4fcc9df93ed2182277c99d53eda77e4f9c67f93bb1f423ea48738d8d20124a6c8ee89df20564294140938327d94fce9b180df279e43048bc933b0e5e0a048f090cb1b7236fc379936115be02bc76a929310de2d9463f8e7d232648cc7bc902b223633ac77b9200a79f4eec06f8e1f21f641ec9df93e71a0233fc7d48eb520a23634804929b23ba40ac67592011d9a3bc47758def056a48c4379933b1f020a647e48f6d279d4efe9f38d3b2776399470d8e1f1c2a4efc6a98d3d1ab24c3c744914f21f6430483d8c3727e64e9c2ee8eeb1e3e3b7490581fb1a3a4afa9f9d3bf1d12430494d91dd27ce387c98790fb20f64e1c9eb911f1c36453c69e8cff277639946c690091c2a40ac9f98fa11f524fe484193eea7e74fcc76e53ef829e440a9dfd3bf05021cbc9f7917921814fbe9f393bf05021cbc9f78d0119fe3ea482893a71bba45e49d88fc8a77f4efc8f090cb1b663a129dfd3ef27ce4eec7108e1f2322447c87d93bf20f643d475693c11f9630dc7e393a7218245e439782810bba4d8c0fd80df27e2478476d84d71de64e2c8c953f1a73248047f28d1f27854fbe7108e6526aa45049f38cff27763e847d48e011b1a380c6ff900927de4fc49fa82811b661cbc742937520563af49f393ef1c4239949aa914127764fd46d98e8505021cbc9ba8cff201236348158fa11f524ff49f393ef27764fd46d98e8505021cbc9ba8cff201236348158fa11f52053c8419102a7fb4ff494d93f89d7b4d640fd80df17d64ebc881864d20f643dc3cb8db91b7e3af41848e3721e245ec76a849319a621bc80953fd99d643049e493fb27064f729fdcfab0d4a48047798e7ea7f33a147d48eb51b7236fc57b923126c24e0c05793dd1daa1a946698a4f1cfd420e7008e031bfe36fc6dd9082a6eb47748bc9374a7ef389462b53f5a3c2432c6d98e84a7e707ec06f93aea7e34fbc9f38d0119fe4eec7d08fa920a238046c68e1f1c06402487d93d720f6432c61b91e105021cbc8bc90c1253647746df8dbb205634e467593d5079227bc7fd8fef1d0e) (ReplayFast.packedGroup 6 0x36fc8418d0119fe4f449f98e6526aa439c9d38dbb0bba41947758f1f280e48547f28ded1b4a48349f185f513f64a148668f81056a33bc91a8fab0bf64f747f590b2a41b387c9808ecd261d4856775939920f643daa03ce1f1d9a4d6267ecdbf1c3e3b348c851c58bf642ca6dfd3d121ce36fc83291c51fca33f47108e6526aa3a248a093c9186e0b0c84194071dd636fc6808cff1a764fcc78f8d3127c6433495c92ed218e4f9415a81591df233bc90392011ade358490a918b04924b9c177920d258e3cc489151c5a106501c7758cfd1c4239949aa8e8922824f246df93ef27a24e642ee935899fb420ca038dbf27a237ec9f98e6526aa439c7108e1f1b7617748328cfd210636fc6d9940721ce4f448328f1f1dd637ec6808cff27e641447028dff05864ec48668fc91f020ad467792011f5615c435a937d238a3d3c7a883c91ff63f849cd919f12aa4d7a67ed07b21f64c3c9ac9141221233f46d2882923aa0c9c7f48f81216533f678f8eeb19fa304c679920320b648d492f940917be18faa04c0bf096624cc9f192c1232e3aac8b38d810d92502465592c4a8133eb416b54079b7e4f449d390c122f21cbc14091e1219636cc74251619b66440a9f2d1790e5e0a048f090cb1d0a396c9f24dbfa1064f4470f919121f641ec6df91611dd64e648ea83271fd236ec7c0900aa2c336fc8c8911f1db6135c70f90fb20f62e9461b8e21270e43d484193d127e64e9c86091790e5e0a048f0817b26764de49e291971d563e843339181280a4f2c8b091d4a80b30dc9cc8f0d1e0a4afc9608d211b024d248924dbfa7a217749b15025815a073420493a2a107420c75a9321218236cc8129178a60339949aa8e21085a1ac498053e59cc24e429d5d3ab27814e2e94d9230a2073a14881540383e63dd473e5083a7a24e246488eb51c3e464487d907b186e420ca019321252e43049c59191218245e4397828123c23e8488f8edb09ae387c87d907b186e35fc9e88e011c064f943648ecd230236fc6dd817b1d0e4cec0f093791e3e3fa495f8d3521a620f480553e5a7a217749b1538b9fca17749b1817b27164cea9e5ce011c0603149e55403a106464470f90fb20f630dc9e8938919223ad4a018fe526424a5c860817b0bba4cec9b1938ba6f24f8e6988f1f257d47566d28e031bfe20a48ea5403a106387c8c890fb20f62e9461b8e21270e43d49e893f32712324475a817b0bba4c8494b936321824cec78f937921ca465c960880d1b024492841c29527a33ad49e8908319fe34046d98e8521964784140872f26ea45e49b790c12536500c9f18fa127163f9484193d11b663a1486591e105021cbc9ba936f22f236ec6df8db91b7a39947008e1b1c3e380c70a86f315ee4e949ff8d3d1aba357c987914f21f63b74443907b17d630dc8818ecd1d363a1c9f292fd03c23bdc7b8881321ba3e0483e5403a6ba48c2a00c1cd24594ffe7d08fe51a6639949aa90511c42380470f8e031bfe45049ff8fa119d6380470190f126b22fac8818e8712460c247fd8e3727ba4f547d591371de648029ffd07b21f64d645f5910321ee3a1c6f78e450f2e07844918b5724a63fec7128af3266637447d886b50e923f247c68f1d26fe4702878cc371f423f9469990cb23c2340467f90511c42387c87d90f5277e39f47b88f8123660ad414c8fc91bd22b0c9be53e3a1064f446d98e8521964784140872f22f2430494d937526de340467f8eb527c64e94379935d24614ff677892009d7b4fdc5ab4fa39c8a3e8a841d3d11d6a4c848608db31d0a432c8f082810e5e45e29c5d3d11d6a4e2c67f8d011b663a1486591e105021cbc9ba917926de430494d90830de64d7491853bb9a0233fc9ae5083a7164f446d98e8521964784140872f22f2430494d937526de36ec6df8d0119fe3ad47008e03274a4f8c7d08b5b029e440c74383091c6e420c6798e1f15ee4d6487d907b27aa41ac89b5083a6ba48c2835cef312aa48029c5d3d11d6a36cc99090c11d0a432c8f082810e5e45e26eec5e323694e9687390a5050247849d290caa7df4f5c9f79178a7a33ad470f9191223e43ec83d93d11bba33fc680938b1f4241ac841936f1b7e36ec9dd89df0de64d8c5f58ecd1d7a3b6c26b8e211c02387c70191e123023a1c9f291a512462d5c7798e25232644043e0922c9d7b0a04397917921824a6c9ae9230a77736ec6df90831f42464488f8edb09ae387c87d907b08ca4e1c9f990e71d6a38847008e03214a4cec14090c123c24a6c9dd8d0119fe3ad457b935d24614eee9b18beb23023b3474387971bde39149f2892316ae3c347828ef31dd63f8471291932462017462b90d91f623ee48e48e7ca107340467f91911c3e35fc9c48c9123ba4dd494d8ee50de648cc9d890d31d9a37ac7b38f8121054f967228e011c0637fc8d28e871f56248c9008ffb19ea2bca835d38b1bba4f44835936f16b64d8c4ef938b27a23774835936f16b64d8c8c8911f1db6135c70f90fb20f6439c75a90a526760a0486091e125364f9457b84cb2462464c4aa93b4a0d7387c8c890fb20f64e2464893751dca277c379936324664fd67759398a71737746808cff27a2387c8c890fb20f623849c58ceb27ea387c8c890fb20f62e94470911f1db6135c9c38d7f1c4243d49f9938919223ad46de906b2732304c7798eeb232e)) (q (ReplayFast.packedGroup 6 0x39f4a1393951f5228bc055886f22de48cc9498fad07e23b52a14d191202e50e4397828119fa50dc6f79413064e157ca0b8e1f21f641ec5d293871c4243d49c48c911c0237fc94a936f1f0250a473e938d1f564e547d4819b22a54e36699911f1db6135c72291e11c3e43ec83d88e11c0637fc147938d19ea106c9d354279f560ef40779193284e3f2a9c0cfab01de50d47e54ebf9ed6391486584d71aea3afc7e38fad0676398c928841b15a24e048c054299c8a066ca1454399c3e464487d907b11c23ad49ba91792832430499053959aea465c7e38c831d5950dea0b8e1f232243ec83d8c3711c238849c390f5286e50649ba8ee51a624de480793c5281e050c7838f051f8e48049ca8eaca86f37bca0b8e1f232243ec83d8c37270e35fc71090f52712324475a9321252a43049b7933b1a664efc9bc900f27c6503c73e8f930936050c94b8f111e3a3b3c7e390d302a2285c1868f8104be33ec80c9182a86b390ca19cf7525b950c6a0b8b6b23223ad499090c122f21cbc14091e12196387c87d907b174a447c76d8cfd271232446ba916f015621bc7d69297252640fc1f881dd0fca492c22a542ba776464a9c0caa52525502e9e59180a777505c8c88e1f21f641ec71093871c0a37fc86c8e7d258e3f2c7be8b01223550765ad936ea81f505c70f919121f641ec61b8d3126f24afa8ecd1e12712324475a80ab15764a5c8989192a85337e47b5914d001e415424983fea01f505c70f919121f641ec61b937925794b1e4068d5119064b1aa0bce1f232243ec710938726c6505ca0d8ecca85b50b487a52c79e5a485aa0bd1911c3e505c76652159bda1f942e8907923363fa42fb53f39efa436a7ebce031bfe3f5c8a85417a6c633f4a0b8e1f232243ec83d93f3242a3f9483592c726c6280c722911f1db6135c67e90e71d6a4144710900f258e3ea49b18a031c8a4fcc70f919121f64e1c88f8cfd1c42230c1508e7d20ca4a6c8608def28524fcc9b18e1f232243ec83d8c371c424e1c87a9389192247649df92331a724dbaa14d33b28260ed4a14910123ed403e8c991e105021cbc9ba917926de430494d8def201e34e4a07500fa14a504c0ee83270bee0ed480792b322020ffca0e800f195a47dc69b92771dbe165496793bb1f924e1486f8f511eb648c46e88dc51b92411c2bd82e8a42b4b1c9b18a032322447c67e90e71c42387c7018dff242a37bca0b940b242a37bc9638fa926c6280c72293f31c3e464487d907b08ca30dc710938721ea447c76d8cfd20a242648659381064e25147fd92552826389446a916518ae0ffc7e38e67133a2ae47d8859521be436c2d18dc51e263d447a48f75252644cc73e942f10063b94a158e2aa8174784140872f26ea45e49b790c11a664a6ca0790a528260c9c1da91512202505290ad2c726c633f4a0b8e1f232243ec83d93f320d64d8c470911f1db6135c75a921509964d8a90ad19323c20a04397937522f25064860825113ce4a6c9da9230a0cb340467f8eb523ba48c49ae936ea85f34c49df52c7a6c6280c72293f31c3e464487d907b19fa439c75a92c7285e4784140872f22f2430494d8def282e41948f082810e5e4dd49b793872322387c87d907b186e388487a8d39277e485473e5065a14a504c83285f72462450c7d593b4a58f4d8c5018e21270e387c8c890fb21ea33f47018dff258e280c8c8911f1c42387c4a28ffb1c4a23548b2940aa58f45442ca8fcb1ab63f1c8b290550e264b1a9c0ca031c8a447c76d84d71c3e43ec83d8e031bfe45445798cf527014856249921527a950be70f90fb20f641ac679911f1db6135c67e8e051bfe4e047549192a85b0ddc17693a0a837506c87a542b9e36410aa14c043284f3df49674ea9a2863aa486b5425a84a17042fb911b23363df42e891f6a84b3fa47c090b4a847450c86d8b14a8434d74918540fa7e64d8c70f919121f641ec61b8e21270e43d49df940f2799507e58a8e431eea436aa0ece1f21f641ec83588e1223e3b6c26b936f26e6053c26590d0a01f0ed40f09191223e388470f8797201e46f457791f6a0d733cc8355419a6de34cc9b9537b9f96390c9bd5373a6e64dba9f9d36327e6464470f94191d99506e5a48bcf2741506667e94179b4a25c46fd9191223e388470f87e5212e41e444f8243249e4e6e7129164a7a73f6c95953f99cee466a891c3f71da14f2e6fd93cb018a07847f49078a7e74d8c9f9938919223ad48919321252a464470f8ecd26de35fc50193f927a64dba9fcd3f92675448e8c8936327e6387c9c48c911d6a4a5494b936f22464e6c766512399fa2c644f38f811c0237fc8a9855f1c6e437415c9122a58b4b1487a54158b2a47daa09d1ab28230774959540f878239f2a06c49307fe375c8bd540ba286165473352c58a2218b49d053f99bf23e044a890d31ece4fe2a04d36d0e26450a9cdce1f232243ec83d8c371c424e1c87a8c5f14624cec73e8d39277d448e8d18dc523354b1e2e8919aa7b34f648134feb8eb6472a90acdd707fd41966f78a031c8a388470f91ad1ed245f422a8e631d754e9e85789cd23014fce86093211d693f5e7eb9142a7a33d9c8a6508385024292864c6b513ce432272dd1790e5e0a048f090cb1d0a396c730938e9b7f43944c7918099fb33f46df90c122f21cbc14091e1219636cc7424dbf99fa) (ReplayFast.packedGroup 6 0x46043cb875b239646947c0935d12460c247369231244a38dc9618b0122a550de9c48fe52322387ca1b8ecca71350a414094171c3e464487d907b27123244a078b5b144e4dbc8ee929527be4dd2a07d3c51f72505c70f919121f641ec61b8e21270e43d49c48c91281e430499d8cf5252a4dbc69c93bf262a39f47e5890f1d99503ea14828123c2432c9e28fb9282e387c8c890fb20f62e94470911f1db6135c75a905125364c848ee940f2732304c83593b526e64dbc99d8ef7232e45bc8c992311a6e0e449dd8fc925260fc49ce53c5a82e464488f8edb09ae33f470f93c51fca4b3c7d08b5b144e1b24766940b27da464470f93c51fca505c9678ecd281637e4513911f1db6135c87d907b19fa4e24648929526ea4e6483593b50e5e3bdc9198281282647842e0942aa7db4dbc6d293ed1bf2387c87d907b19fa3ad494d9321276a48c481f800f22ea0fdc82c540ba322387c9e28fe5282e4b3c76686c91f42447c76d84d719fa502c6d293ed282e33f49e292cf1f423f9436491911c3e3b34a058da521ce4de46fd8a2721f641ec5d28e21270e43d475a929b26424ed4a0292311d563ea4891540ba78a3f94a0b92cf144e2d6c70f919121f641ec9c48c9126de50a48ee929526ea0a049efd29b276a3b949ef9232a7db43048bc93cb0e5e46049f650e7a322447c76d84d721ce4294140940b23c14b3e70f91911d9a33f496791f91bee4e1c8c893c5282617041938e211c3e43ec87a907b282e3f9475f8e7d258e3ab47e38fcb224a36944148fe727963eac82994309d7f47e49678df71b4a33f47b5914d001e45d43f28f8122ed4b3e9e28fe5282e387c8c890fb20f62e9461b911f1db6135c710938721ea4b3c73e92c7224a3ab47e58fc71d7e43048bc933b0e5e3c8467a8281258247646c090e49d7f46449c38e211c3e43ec87a9417259e39f489293c51fca41ec8738eb526423afc67a9082a59f464470f8ecd23f23694a0b8e1f232243ec83d8ba5223e3b6c26b93871c4243d467e8e451bf620a496790c122f24cec9e5872f26f20a048f091810fca41e465a82431ff638947f38c571f560cec9ca916ea59f3ad494d8e1f232243ec83d93c51fca505c9908c13276a48c483591f9105237ec7228da51f5e447c76d84d71c424e1c87a8cfd21ce4f2c3f29079196a090c7fd8fe1244a38947f390d918ae4b0c8c9833b23c23f1c140905326f242929cac98f1f8d47e670f91911d9a4f147228fe5282e387c8c890fb20f62e9488f8edb09ae38849c390f519fa3ad46f791f9282617041da939519fa47e46f79413076a39140cd849307fd4e5673e92c7224a3ab47e58fc7272a38849c38e1f232243ec87a907b282e4f147f292c71d5a3f1c7e591251c8a2e9488f8edb09ae3ad420d873f259e3df48688dbea72b315c3cb8dbf20a73f94a0b9191223e3b6c26b8e1f21f641ec9cc90d11dee4d5e3e093569b7f4c8486091790e5e0a048f091d91b7d43465d28c1320d645bc4c790d0a3f337bc9e28fe5282e387c8c890fb20f630dc710938721ea4e24648819b28520a048fc93c51fca505c8c88e1f21f641ec61b93871afe388487a93891922414c860933b26f233d494a936f1a724afc7888f1d1f02434c12f937ca0a750a414091e1278a39147f294171c3e464487d907b11c2447c76d84d71d6a414494d932123ba503c9cc906b26de4dcc99d8eeb232634dc9188f791f923dc40c29052a3f339f48928ebf21824cec9df8cf51a724a549b74ebf9c3e464487d8e21270e41eca0b93c51fca4b1c7e591e1223e3b6c26b8eb525364c849cc906b1dd6464c898923099eb2e94609940522dd503ea0b93791c3e464487d907b1d6a4774814936f18264eba9e2ce1f232233f480b93c527ee3b32a1cca7723954f1670f91911d9a33f480b93c51bd646449c394172872387c87d8e21281e39f4a0983271f42380c6ff91511f560ed487a912520f62e9488f8edb09ae3ad472293812202315c67a91f70f2e1f0475f91812326199c55d8eaa9d7f4784140872f22f24dd4860936f26422fac9008ef321a13fae3cb8feaa70337ac7018dff1c8a2bcca13c327128a46ac71292b3133a315aa07d3c51bd650e470f919119fa3dac8a6800f20aa3b34a10cfa11c8a124c1ff53c5a8723e84a0b9191223e3b6c26b8e1f21f641ec61b8e21270e43d48738e011c064f148c88e1f1d9a4644a1c8fa1270e35fc7108e1f21f643d46f78e452842430499d8d31201e503c24d81431e223c747678fc721a60c3419d825f1c1a406c62b5421a8723e8475a929b2642477467f8d0126de50344099420a78b39f4a1790a526760a0486091e1253647749b78beb1d9a46046f78e450f2e315c1498fef0eb6472aa14d4171c3e464487d907b186e38849c390f521ce3ad439790a522f24de48609429278a4c82a14ce1f232243ec83d90e71d6a1cbc852917926ea43049b793af264150367008dff1bde3914a0654399c3e4644766901719fa4fdca1c512599062dac89253f79bde391441491d51ffa25141b993f6a87337bca0b9191223e3b6c26b8e1f21f641ec5d288e11c424e1c87a8cfd27123244a1b94130abe244ca1c872f050247848658e4528525064a138def19fa0774959845511324784a0b9191223e3b6c70f90fb20f62e94710938721ea38046ff93811d7e3ea40cd91f8a84f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x388470f8e051bfe4ed490092311dee3c1415092ed2572410c7c98f83142e07645a78fe121ae2aac75d87e51d7d4f56a05936f1f42053c9ea9102a83b3b749cc8c13283a3bdc7828eeb24623b346fd8da510521f949e59079220632d47f090d90d924bf42d2937a9d7f17449255407a78a4e9467e8e6526aa3ad47109141280e3afc9e293f11d7a501c9cc8eeb1e0a3bdc8358c3711c24f149d28cfd1d6a4144860929b23ba48c46d98e8526be432c8f082810e5e50747c28da50fca37b48de8da51c4239949aa9141260210b435885a510524bf483c93bf21b146f69d691371dc53afe83d93c921824a6c99091dd1b663afc7d08b5b0d9243dc9b791bd22053afe6d98c1319e63884732935522824f24860929b23ba442483d864d1d7e36cc6098cf3278a3ad47028dff0bea497c93392350fbe3c3477b8ef31dd645bc8cb935f24623eb41c88fa919a60fc47e28ed51f7e1f547be8fe122353afe87f87e521ee44249e490c12536477487f8da5278a3a1486591e105021cbc3268cfd20a239146f7882920f232d400b82431ff63ffc7128fe724ae4b049d68ebf1bde358c7aa833b0d6a017275fcfbf1caa1f048ae935f1b023bcc8b7905b017d495e6f790991e223c8478a8f1d2026410c92b8fc8a1ff502c9b78d391fa93f166a8921e9fab2344637925f1faa48d29dfd12f002d4dee7c28ba5186e465c9d68fa91dc55076a0e940a9d7b4f1475a932127e243028decda527954f8682c8e9107fd501e7329355280e41ec87b8e211cca4d548a09407279243046d9929b23ba387c83d90fb26b24f847d093c519fa448c722939b1bde4dbc0a7910302e21e5c75e91bca6f3497c9015147a1824a6c75a90511e223c7478f8fc9228e48c27eacf05257d501e9e29017280e4fc48605407a7c209447d093c5274a33f475a8e011bfe4a6c99091dd20d64ed46d992311d0a501c75a932120d64f146d9935f253609449da9231278247745598fa119fa4ce496782a126de3f540a79378a80f4d64a038def26f6388470f90fb21ea41ac1288c371f4234e49d793bf226e3ee4a068e7ca6f74dbc6d287e51f0241e400b8e37226e454a9bcc1712205451e6fa90c8a7ab36cc9e2906b26be33f426581711faa3eac9d78fb92336451c9ea53138f1a33cc7838f052626480aa02cf1f25714f066d993c0a7c33884732935522824f149d28cfd1d6a387c9f093c519fa3ad47108e1f1b6650149bc8da526f64d6487d93ef1d9a43046fd8e4510524c843f28cf320d641e49af889f196a090c7fd8e251f8a3f9c7e58ebb1f56354419d920118ae3c347dc9216a6f34f146d9937711c24e9475a940b264243049e291790e5e0a048f08e8521954f86326907b279243ec87b90c126b24a6c99091dd19e636cc74290cb23c20a043978a0327364dbca058d3910b22344637925f27c248c487f9378a3f325547799234a2472f3c5a48f54a6f336cc6798e6526aa19347109141278a33f495f90c722ba462c2e8878d005248d48098ef307824d7c3528fd4a1ff37bc67993c520a242647028dff1e223c147908f151e3a48d480990431f923eac4aa83c104be4d7c86b90ff26a54dee9e28cfd1cca4d547109339275643dc9cdcdfb07ae36947108e1f1c0637fc3f2900320f2227c121939b1d754ce61eb8da5278a33f475a8e211c3e380c6ff90c1264237b43f28cf3259e400c83c889f196a3fa485f8ebb1ff617dc03a89d92672374c0545405a80a4dec9e28db326f150169e28db311c250649e090c0a6f345e4397828123c23a14865542b9472468a9b8cb49271d4c567008dff26294dee9e293a51a6236cc61b8cfd1d6a388470f90c125364c84679906b26be4dec6d993c520d64d7c6988cfd1cca4d541eb8da50d4a4dc46d993c520d64d7c860929b186e33f475a8e2121ea50ac6ad93bd1f8e48c42e882a11fa94dc687b9371064e3fa47c09058a6f74d6487d8ecd21ea4efc73e937b0f1a4ef490092311dee061486c8f811ee24fb29bdce1f21f6388461b90f5277e39f4860929b1d6a41447568fc7286e431c7e48f111e0a3c7c90092311f5606149bd53eda7da409a873cfdd255d50966d98e211c3e38146ff8f3b05425092a15cdb3278a430474290cb23c20a04397929b19fa414484c8eb51c4243d47e58e551f8e50dc8638fc91e423c5478f8e7d208648c44618a17144243648d193eda1ba17029bbd37726e9506675a929b26424774a0c540ba6de34e49b952cf9c0e3a149fd53499aa24d229cecc37257e4af47838f210286485c97e529389963f529ddce011bfe2c6498ac9e722a544b68968ea299eb258c62b50c9989a43226c4d0f5085a1ac46c454379a6a3c7486353c59c42387c8c8938721f64f14a1b940f1d994f7e7a68de6a01f387c8c890fb1c424e1c766940fa1ea073405693a0a8530bf488a5389a1ea1f443a593a0a82f4b1c7e55437a32233f470f9437282e3b3499fc8291c8a1f947fe5417a322387c7669191270e387c87d907b1c42505c9e294371b4a447c67e8dfb10521f9483c889f196a3fec7f38e6d1f96493c963933ea86f464470f8ecd286e4e247f2942905024f1470f919121f641ec61b8e21270e43d4a0790c1267634c4a17900f1cfa050c4cf8fc6a81f3e848c8911f1db6135c8f093c5282e3ebc75a8e011c0637fc94d932123ba33fc680936f17d6) (q (ReplayFast.packedGroup 6 0x30dc4708e8921823ad49908887278a447c9bb8e1b229e357c6ae8d3d280e3f949d28e651c02380c70a936f28163e8484d93c5274a3ad49f28e8921824c8470f930f21f641ec470911f26ee502c7d0936f27ae432c8f082810e5e4f347dc91471d99426e76e8e9b17d64bf47669103092639143cb875b21364cca9f2d3e5186e41eca038d0f0fca39949aa8cfd0bf63ff472290f6a7cb4f14a038d0f1b4a4f9486087e51bda4c046d98e8521964784140872f25364e947f28d3119fa414484c8eb51d7f4f8c95f92311e223c5478e90431d7e3f22687cd0f278a4f948608db31d0a432c8f082810e5e4a6c8ee8f831f5e340467f8e211cca4d548a09407274a3f946988eb520a2380470f8e0326de43fc7d08beb22061d6c8d290ff1f424f94860929b23ba4dbc9808db31f06343c7108e6526aa45049e29407274a3f946988eb51c0637fc61b93af27c64af474d8fab01de0ef4918814325fa45449af93c301c94696326907b21ee37bc7228797234a472c0f0892316ae418c712925718ae4ccc9bf8e6d1f621ad49168fc900ea300c9cf93ff24614f0e89790d8a1ff343c9f290c1253647749b78ceb26023e0c9e293a5280e3f94698940b21fe216446880ef24be4f0c8c55301a7ca43046d9929b23ba3e0c6878e211cca4d548a093c5280e4e9467e8e011c063ee4980842d0d62169488493d51bde4bf4470936f281650847d08beb0526440c7f78feaa7cb3e0c6878e211cca4d548a093c5274a501c7f28d3127924f9461b92bf257a3c1c7828143272e396a7c1cd0f278a4e94a038fe51a62414484c8eb51c42387c6d993f126ee3a1486090cb25364784140872f1f0650bc7c193c51b664ddc7108e6526aa4504a0393a51fca34c467e8e1f1c0637fc7548fa1260e3aa47d08f831a1e4f146d98e8521964784140872f27e239949aa93cd20f643dc68793c527e236cc74290cb23c20a043978f831d523e849e6864d19d6430494d93771c4239949aa9141280e4e947f28d3119fa3ad48288e031bfe448c6f78e45212e4afc0c985f51bc645447eb89451ff6389446a8fbb22ca315c86f923122ba3ecc7d686eb0782050c7458cd31006404a983d36f1bda1f946d28ffd200641e4696889f196a493c7fd91511f56500c983939d257e19347909012a85f4d6487d907b21ea238461b942f27c64afc95e8e7d24623c4478a8f1d1f26050c8218fc91f8e285c0a8830d23060c748958ec726de43c4a0554038bca436e1bb9214a79b33ac860929b278a501c9d28fe51a62414484c8eb51c0637fc61b92cf27c64afc8a892311e2a3c7419390431f92418c6f4830d1f023a8a754cf831b664f14a038cfd1cca4d547108e031bfe3aa46f687e51b4a4e6c1eb8ffd200641e46968cb51ff645447d586a526be4edc87b4ea99f064f146d993771a1e4e94a038fe51a623ca49b7940b19d621644688c6f1faa497c95f8f0b25794ede83d93b71f953c2e781814302b240b46b7918a9f074f146d993771cca4d5470f8f8326de3c2c7548f831e163e8468793c51b664ddc9b78ceb27e2430494d8e85280e4e9483d93cd1c4243d483d8fb91a1e4f14a0393a519fa387c7018dff259e454440089451ff6235486f85d11d763f1c725940321b54f369ac90f127993aa687d935921ee3e846878ceb1f724f146d98e8521964784140872f27e2430494d93771c4239949aa9141280e3f949d28cfd20a2426475a8e031bfe39148a3864d212e3aa42fa8de322a23f5c4a28e2522ca3eec8ae923103e65092754c64d1f7234c486392ed257245748218f931caa17448b2833b1f7e0a4c928802902a2404aa12c3c120253eee6808cff26b9378e9e28fab0d4a48d46efcef326bd425e6f78f211e3a495c8098fc920c6097c1da83fea28f4f14a038e451bde3e846758db31d0a432c8f082810e5e4fc49d28fe51a6233f482890991c42387c7018dff186e4b3c8a88327100225147fd92551c4a23548b28c5721be3aec4ce8ab91b8a436c7a88f492266410c8a392ec9f073ee47329355280e3f9467e93f721ee33f4a038fe51f724fdc70f8f83278a501c6d287e51bda3ee46d993a519fa39949aa8e211c3e0f5c84b8ffd1f96374c6ef8de300523eec73e85e524293e0e76693589e174f146d993771a1e39949aa9407274a3f946988f291c3e502c9b788e110b223446378ceb0c9a41ec92f90fb21ee4d645018f0b1a1e4f146d98e8521964784140872f27e2388473293552282501c9d290511c0637fc7829257246a22a47d58ffb22a13c2e86392b9231605646b38d69205a3c2c91a4d0f9d6a4c849e293f121813afe1868a211fe94f567f28fb927ee4c02a0ed01b07fd501e9e293a519fa399475a90511c36387c70a94071a7a35746af930f1d12453c88f90fb27ae43049bb888720f6432c94d932111c24784835828126be1cbca0e8e1f280e4c3c87d907b11c23a248608eb526424f1488f9377274a4f549e29407261e4f5c86591e105021cbc88f8e1f21f641ec75a8e8921824c84835935f1a0233fc61b929b1ab2354c9d29051213238146ff93391a623afc7d58d0f0996435c2e090dd1f06387c87d907b1f7204243f28ded0586430494d8f2919fa3ad47028dff284a48c478f920b1df20ad48668fa91d513e0e9f192bf24623c5479d8f8320853afe6988cf3186e33f482890991d6a) (ReplayFast.packedGroup 6 0x3454775920aa4c7498c0cd9065261e447c9e28e1f21f641ec75a8e8921824c84835935f280e07747228df919fa388488a8e631132115475d81cd27f5498e9e28e0526de387c832930f21f641ec4708e8921824a6c70d914f1a7a501c7328eb51c2a498c9908fa126ba33ac76e92cf18be509a832d3c5278241943f29037280e37dc67e93dd1f0242d29eed0c11d6a4c849ee929b2462340467f9065280e41441218fed1fee3d9c9d88fc8a7bb40dca0390651bee33f43f291ad001e45d47c090b4a20737dc3f291ad1fb641e2880cda51bee07743f2907904863fb471290312202440a74ec3f7226e3b42703cf47226543ae7b491ad1c16463a9efca2119f540de2fd9064a623353c98853819b4a3f94a038df71bfa33f48ea93811c8a251493a81cd1ffa40dc21493dea06f003c6d28fe5280e37dc67e8e211c3e380c6ff9037222a16848fa90791c0e43aa802cdf7207e0fdc80251cba3264782a14cf5f2851458685a8e91108d4dde5108ec70d5645da832d3c51c0a501c73293551d6a388483293771f424dbc5f591611b6607743ad91cb21ee4eac860929b264241ec9aecceb1b664f147108fa116b62fac8b08e1f26ba003c22a92751d3a4f74a1c8fab1d76377c900535d9a0233fca0393c51c0a3ad48d6935d2461472ea038deb19fa38847008e1f1c061e5c8e581e112462d5c8d58e2525664404a004e05a3ba4a6c9f890c0a6ef39949aa93c51b664ddc9b78e0528322384637907b21ee3ad47108e6526aa45049e490c1264233ac6d993c5280e066c67a800f24ea41549ee91011f563d546ef923499eb3ad49e490c12642340467f929b280e4f146d99377235a4d7491854199c0a3f94a0c93c527e243026efc7c11bbd498e9e28fe528324fc48604e05a78a36cc9bb936f20ca388473293552282501c75a8ced1c0a238463792630c9a4f24860929b2642304c8fc923526be3c3477b8eeb246233d42e091ab235938169e28db326ee4dbc7108e6526aa4504a038cfd1d6a414470293c527824f146d9937726de41947108e6526aa501c75a90511c3e430494d932126e641ac60993991a6e4d7c9da8ef71f9248c47b391ad113211547f090d926ae3aeca0594071c8a066c731540ba81643da702d07b27924304990937321ee34dc7228fc91ece066c6868e63220533d686c935720263efc6418fc4a20707347aa540ba82e39f29f2d3e522f534366fc8f670d6a3afc8a64de383361ad41ff5065a80e4f1475a90651f4236cc9bb936f1bc64f146d9937726de41947d0940719fa388470f8e031bfe3434a038e6526aa3884a0591029a1b37ac0ee8d0d1f42380c6ff800f113249d482a8cf522a1343695985110c5a3aec8fa880122a22f8c9b04de3a6b24fbc860929b264233fc6808ceb1bc6387c87d94071c42440ca078ecc9bc7378c9e28eb527de43049908e1f21f641ec6d994071c42380c6ff800f08aa49d482a91511f564804779935f0f823aec8808ecc9bc746b49ae9230a8174b1462f90f6a0cb388473293552282501c9e28cfd1d6a387c7018dff1b664ddc9b790651bd60774a0588e118de41ec9e490fb21824d649908ceb1bc62c648a88d0d064d502e8328fe5278a50649f890c0a0cb388473293552282501c70f9065278a36cc9bb936f280e33f475a90511c42387c470940b1c0a501c73293551c42400c9628c5f21ed38169ac90fb27de4304990937320d63b346958d3726be0774a078e451f924acc7b388991cc64fec9165065a0f643ec9ac90651c0934368d592b320cb14443168f5499eb3e846d99407278a39949aa8e211c3e1654916910121ee41ec9d590c1278a3ad49908ceb259d50e67008e030eb650e2881cfa11b66501c9e28cfd1d6a388470f8ced04a2053c8818cf51b66388473293552282501c67e8e011c0605c483281711b6634349495065a0f643dc6fc8e4520ca45349598f511b8e28ec7438f551fde4b4a67ad35921f64fbc766907b218237e4722929b264241ac9da935f246240fc898800f1132415467a922ca5a7165496950659c8a388470f800f113246ac82a85f718ae437c4b18595245934369e293f121814a4e9e28cfd1d6a4c84967906b25264d7a702d3c51b664ddc9b78eb5279243049908ceb253633f47028dff1a1a31bc6f191f926be419486b815b1fc223548a191c3167e17449f98f549a1b3ad49e490c1264241ec9e28db326ee4dbca038cfd1cca4d5482893731a5634dc87b81dd1f92280c72292b3001e415435a83fea0cb0a8483253fb8f823df496e5003a78a4fc49e28db326ee4dbc676940719fa3ad47028dff21824a6c99092cf20d637ac0ee935f256622647f090d70542419275fd1a107fd502e70f819b16323b349ac54279c8a501c6fc8cfd1c0637fc7f2942722a14e06a038cfd27023f929f2d0bd001d3c067818f01240d501e9e28cfd1cca414484c8eb51c36387c70a93a5280e3f9469893e51a7a4c3c744914f21f64f5c860907b21964a6c61b91e105021cbca058ded0fca369475f93c5280e502c6d293e51d1243043f28ded1c3e4c3c87d907b069e3ad4990888727ae447c6af8d5d1ab2355c6a993a51e5233f47018dff07ae400c83c8fbf196a3f1c7fd91511f561a949fd935f1a46343490591871e423ea486d92fc9d7f3b7475f8fe51f724fdc906540b9c3e4f9498790fb20f6))) (q (q (ReplayFast.packedGroup 6 0x5ca23c9af2165511670c9086a887385c8435441935e42d2a1fc1e91ec23aa2a1ec1b913ce468a8d2cf63234950ee21686b123153a668f08e99232541862af900120c247c601791f0a02344ac8089039005e49ea982d115001e32b48959011207200bc9384dbf9bd24aba970c19307a24b8469450d1a022421a9d3ced9233e1d3c803538da272426a841c2950c2637b403a85231eda4f743b2900d1ba2118c85f924b1cf61d227ddc17b1f75414e2b890b4a23f447c74290cb23c240d46c58dc720a6420c89c904b2046426494c8fd326323a4c7608ef919e238cc30994011a763bc49c693fb1b4a23f42d98295274e405c6e353a79bda4f7403a91771d724f5444f9071217e492c69a8f1d1cf633d40548ead1a2e3544903538da23e3a1486591e1213250046c5938d1d2546fe7b191bea107414c88f8e852196478481a8d8b2272412c811909925323f4c98c8e931d82420ca00938d27f6369414a93a7223e3a1486591e12272408c6f6829511fa3694291917704863fb48d69071284e3ea465a909928023bc469d8ef91c66371c8688cf51a6a36fc9828f571ea63cec9ab8e7f12aa004c409910521f54c167d48cb5052a23f46d28ef11a7633c477c8e33069e4be47a58f4d1ea23dc49ab93051f522f141b790fb220a44da982d2071a2e48a442093051c963d649d18e7f1e62255400991b4a74f4f7475c538da23e3a1486591e1236536fe2618ed51c3a4502868d1391e2e3c7483790710eae473a841d0171b8d4c366ae930ca86300a49c751bf9072411a719ce331aba46fa829d11f1d0a432c8f090351b1644e4825902321324a647e9922f26323a4c760852313c24fec6f68da50e7217ec8598cb5002e3ffc6088eb91e7e1d94806904f1e961ad49ab8ecc9eb332d47f0889f2482467c7ac8ed89dab221c87d51979ece40e2853c39f214d4efe78b93bea8430fdc6f690452841499e37883fea77f2dec8e051bd9c8a4bb62b1805c9b8f371c8f090f121953afe75f92b49dbb34f476e5439893650e49764ebda00e42029bdc765255d509630991ad1c16468a98cd319199e40ca878cdb31d094e7686092f0a72f1d94a174fbb9ece37ac6d88daf03ba4c6488a8ec1001e1d94895942ea60f36cc7424dc79b8e3eec98350e79b4a17ec41e90e7216550be7b3942e9f7744e481190991b663a147328eeb1a0240d46c58fe525323f4c98c8e931d8233bc2918fbb27f637b46d28f8118223ae42fd901d1e7e1d948599397113e32d400b82431fd241c47f08fff250617dc5e08d31201a413c7a58f4f1ea23d840fb86b5005e4d5c837922b2816394472b8e5d1a8630dc2fa9085237e48d47d58cd3210e0ef473f8361233d334e2ee90df228637145ea92489d170564816539782f64e5a86ccc7b21b13ece7ef91529f77362c8d98e929c6741ec32684c321f638cc8f28e591cbe357c84f51bf8c9a46fa84bcd531ab23c3a983d139261150bea1792f69d534abca17c3ad1c194cc62659330a72f3d9c7fa51e39162478c1474e5b9e8e4dca8f1c6451f393a5e70c8e9723c54f5619693d522ed3fae6d283d70f0e3b0aa10cda5065a4e7c9ead1751ed2003c88a53ff9f7e00a4809539f8bf63b0a9e1cb0106c236528d2c83908464c0493f91e8a1ff415418e4f8382c20c14668530190724dca687ce0b208d4b6e77e92da9bc739146f1514782c20c149245309a61250029e6d02f2801426e7e9930925314fde6f4920d9672436e3b28ea2a7e72ce475153579c7e38e49144dc79b8e4d5ca00935f21313fbe2e8851125254b4e63891da9d0f3cec1509026a6af44e48119099209640d46c591b31d264c6494c8fd2a00707cc8ae540b9e2a4bb29b9c423226544b659c8de90c261d9489691a2a527466c1d891c29b8f44e49ae8dc7204642649499139204642646d287e51bda36cc7428e65209640d46c5829526e60a5489c9023213236943f28ded07ae41e465a80171dbe3f444f3915ea6e74a647e993191d263b047788cef0c2623f4a1393dd22ee3ae444f8cb504863fec9128fed235a41c49b991370bf62c04409940b200630dc92f935705c20ef49015357a0f636946f687e522ee4d5c44f50039e3a3f946978ef12572342c17090031cc9371ea00935f21314a4e94c922e9dbb46a43a292911c1e3b72801cfa926ae3364882d07b069e221c88891b5220a3cc483f8e571cf9502e71e8e391cb24b0c3775357a35243ec9ab924918f64a429abd1a9073a4a4286cc39d24914dce6f682950fca23f48bb889f238e184c7f28f93093641bc7b184231c0e4be267acd531ab2482aa0cc1f31f8d505672283fea42b1f946d28ded07ae41e47f485f7242a50548a15401a5323aca6efd2b9287322bc95d53dd91fa37b47b690fca06f37b47888f1d201a3f2298cd3192065509e14a88fd22be3b848bb535da272412c9fd8fd32046426494c53fba6323a7a9afd13920454da67328e1b1c2a4da299cc7c526dd4df635a8c4d26f94e068958cfaa4c7379425f4cfd9a9e4b62a03c3bd24014196832930f1c3e3b348328e8921824a6c70f930f21f641ec70d914f1a7a501c67e8e651d6a38549319381202e369441493212672440c76e93f524614e064149380a78b3eac96e5263a0ca3a24860929b1c3e4c3c87d907b1ab2354ca038eb520a24c8469d92631e223d9c7b48fc92462) (ReplayFast.packedGroup 6 0x2bd482a8db70e264fe487053a99eea390c99b50cf9c3638541cf93649d175234a4782b49da73f3c4fd81991e523b4c74592ba9b6736cc69e90cf2682453c70b93a9206543a66d99032a83f507c8744e65a14e3992843d0871cc948566d99214a11b36cc84650159b66405287bd0f721d1455e8ab92329aff35fc8694e679b66399a8facdb323e947de6d991f6a49f36cc927522d9b6648b294ad157252952466d990cea52f455c94b5141a28243a2742cdb31d093b6e6d98edaa91f3ad467f92f0a91b3ad468092f0a67f41947c5933ea9170b84978548985c24bc2a2ed0e920f651747aa538ba1d2450481290f7271239f2986d40f039a02b49865485a90a4e2aa43cd5d1abe4bf2a42d0651d6a02749785483a0ca3ad4a40cbc125e151fe67b8cf924154e7675a9065037a027499d939ca78341449e08fc8a8fb43a46fb8da520ca3e2c71087e52736077483c90f704864b147f69030a62332c4988547b931e42a2a3cc7b325414d467bf9350a8b73914a2d547794064a3a8bfcf6922fd51d617e92b4a8e73cbc1cf847325b151c669793bea1a34344856546f9eee390499b546d936a1dd48704e93a5de3a4aa35c901280d51a6105914ca8cf1ce44d790011fbe42ca967cf6d19f5377677a80131e622aec6ee51a9907a33ea669cdd10e91363e83c8d8f1d8538a668d8e29215941d632c8f712159456e0de93e29c1337b416e8765209d435e697839f277d44be7218c56a68b37ac9a2526ba4d644bc80390d6a7f741a49fd51e59fa6510c84c9298a6eb4dd49b75033a19e43ec3a24e9fa53236c46d78fd3199e3a7c81992f31d814aae9478e19229d4d566c590351d824c6489c909aa27b34f49b491db21093b5676a8e1d21d244f48a050e9898643a470b8e6526aa42149489162a1d339949aa908521d2458a8abcc911afe455a667cccd199231c466792aaa12f362c81a9450a1a34a8434451f99a024bee97d92f0a887408c87690a4a4873ba459590009d4f4a3c3a2914f1c2e3b328edcec5251e477e707914e9b8337048d14e7f8ba24a4a7a9cf53208d43c678b906ea83f41ec7dc90032286507c87b53b99aa24ee273dd20704e64702801c64d27fe404c72a9002a6bf404c7988fbf27fe155c7e24dc79e6a3f129cac6c9174a3ee49ca9024a0bb36942ee83d720f136ee2fd8da5273e36ec8595395a58e43949ca8fbea24341541ff533d9e2a4cf2888d1112241398679090c7257e00a48c54ff19fe2450a8b8cf6d22e142168428e611d0a4172825cda50bf642aaa1ccf1528714176842905d219647846c590352096432c8f090351b16421472e8e551cbe331c9c6913926323b046e3852300ea4d7c9fd8da51bda3e0473d8f811bda36948428e5d1cbe3044878911e9cf751643098295284e45dc44f8cb5217e48fc9258ffb244a17446018e7b0bf62c0486c8f9d01524b0c9818dd31cfd412e7499319227231c482591df19fe3a9c8ed4e7f8f6627629afd0cb23c246cca00935f2131371e80b8dc6a207406c02e4fbb8bba042485a4e979c4a105288fd0231d715166a2c922e9adb50a47af8d6ca1e31d949935085a10a478487890caa10b36bc6d890851d264c6489c909aa147468c8518ea0a60f3d6c82350859b6642148f08e85219551760e690f69a1f07748e78f691a1d518e7bd92a0a8b7280c1ff5085a10a516c9c6913928c637b46d2945d2046426494c8ef11b6236bc98c8ec10b663994983911f1b8e1ce42fd90b3113e32d400b8243217e49047f08fff1c6e3a5c6d285fb198e05ec7dd91031d7230449174e97a0e234d475c87651dba427c82793350d6a07dc0178e231d2e43dc83d906b273239fc9989086a10b516c9c6913928c637b46d2945d2046426494c8db11b5e4c6476085b31cca4c1c6e38cf1223e1ce42fd90b3113e005c1218fe9217e3ffc94185f7210a36c46d793191d8216cc6f687391b4a17ec85982431fda408c6638fbb235a3ae4608922ea10b41c484285b31bda1ce46d285fb2166090c71280171dbe227c92190bf1de234ec7328cf11df23c74a218613052a509c89b8c63287a43644098955210e0b849cc91f921a248142fa8f93212e4afca1b944b24963ee42d291e51c12456c7d19074a887304491750859d721d9476e901d201a50fc827909f266a3c4483786b503ee00bc7118e571d2e4214a218cd3259e46a2a21ce571de233c4a2190870d824e648f254659f264ae28d4d07b21ed43469bc92b8a887510c99a82e11eda4342a21d2b9186e17d47aa92351826510c8d44f57852a3d347ab92f8a8c7405c6e35461821250f47709440a5e707740bd92f2a8bf02746099204a8bb44e4a00902321313b7614a93dca8b7516c8d9935ca3533b748d4545ba27250048119098a8b340bc94c54579a9e481aa05cd3128154c166f89304a64f17ec9935431a7463c8495f90c7286151566438b732455514e86e907ca8a34c64749544f9f1e3c749d652f39bda0b743b28f6725e5511698c8ec0a64f42cc8f8c0171fd23ffc82781f723e1512e71f8e3b0151427e71f8e3b0a1d512671d8e3f1e7e1d949ab862b0a1d40863b282dd135e37b46d288292042402ca24889f209e0c6c7f951e59e5233c477c8cc71cae3a5c8f2909f2896354497092bea35346a4a229326a89b3ffc00b9440a89710b4358909ea60b3d9c98254499ffe)) (q (ReplayFast.packedGroup 6 0x45f4a4a93baa2fb3f246bf93c11d124a6c9909195232247749b190fb26de1f142829231267637ac9629413226f17dc7b490651f16388470f8b1913ce45f489b4fd785320ee474553bba0ca3ad47108e011bfe4eec9879191228238149b78fd727764644702936f1c424c3c8a08fe51a5e41947c58e1b232a187c59e90c126763f9c9d593c91bd607748d68f690342003c656845520aa35cc76f926f1cca4efc7678a1724da204c4ea8c631a1e3d1c8998de10d564da49644fd7a6b22c647eb8fb11f6a2c648328eb51c42380470f8e031bfe1cf428292972642279c860917b27560f2407b89ef21ee3fec712916522a216549274fb5a74a37ac0ee8fb51c424c3c8c890651f164eac87b8c5f1cca46849594fb5a1824a6c99087c52462279c7da4fd7a0ca3ad47eb8b1920ca3e2c75a8deb291a06849e490c125364c843e2923113ce3da48d6917d1fda3d5458a8feea91b3f94697905121323ad49f890c125365234a478e851dae432c91891e11ed246b41408cad0e5e3b7ca494fd7a74a141499093f121813ed69f291aca6d339dc9254e65a61e388470d8e151f62399487b938b282b066ca0a53bba0ca3e2c7108e1f21f64eec397828123c2432c742938726d24d8c7da8fb1219e39f47668def033639149d0940d07fe204c1da8fe728264e727dad3bb0e5e0a048f090cb1d0a4da49b18e211c3e43ec9c390f51c6630dc0d08fe51a5e3b6c26b90651f163ed49dd872f050247848658e8526d24d8c9c38e1f21f6419475a8e211f523f5c73e88131b823c8c99f4dc18e5e0a048f090cb1d0a4e1c70f90fb1c423f947d48fd71cfa17ac71981a11a5e41947c58e011bfe47040688f811b823ee46c48ee51d9a37aca09819b0abe43126e0c72f050247848658e85270e38cc61b8e1f21f641947c58e211c0237fc95d8ee51bd64e24a09855f218a066c7664fb59f6a3f9469793bf232a43047678417270e41947c58e211b823f9469793bf232a4304767841720ca3e2c170809d1dca3f9c8078deb208d370694a936f0c3e2cf47728fe71bd64e248234fb59cfa3c948928fd72382035455d80d11f023f9c8c992bb21d63b92823d2b3195a3b7c9365195a0ca3ad494d932123ba4652936ca1724d93f9e8328eb5267f4a5c8ab919592024dba7ebce211c3e43ec9c390f51c66119470d8e151e4a44948e4914f1e5e42529b4c72f050247848658e85270e38cc2328e1f21f63f946978d151db6135c7108e1b1c2a4da47eb8fa9099617948c98e7d1e4a3cc48e48e2b229e35c484a91951a9a3cac99f4fd78e5e0a048f090cb1d0a4e1c70f90fb1d9a2c6471090f520ca3e2ca0d8fd70b2a3f2c6ad8fc71f0245946eb8ff8a26f39fc8fb536996324e1c70f90fb1c42433c73e8ecd285a1794a0653bb9c3e43ec8328eb51c424dd48bc90c125364c8448087c50a0a48c49dd8eb522f2430494d906526421f1491889011c6606847f28d2f1f16414484c81dd1ed246b40078cad217a35cc76f93691c66068482890991c0237fc58c89e729263ec48bd5369a6c64da49eb91371c3e38046ff8fb11fce2754862819b1d9944de9df9043142e49b471984651c3e43ec8328f8b1c423ea44ea8813226e411c73e8f471e4a3cc46f08fb51c554eee9d2938726c62c644f393bb219e39f4766942d28194eee71981a11fca34bc8289099277e410c7b193bb0abe4374a4953bb9f024eea936cf8123453f9e7008dff1f023ba2a49cd2f277e410c50b8f8123a552562fd949529263f9c936949529264f047c08d351e3a4fc486092331d0a36948328eb52642342c6838dfb1f16380470f8dff1b823b0c7688e9d26b2005c7d488131c6643ec71b81a1220a43147d88ecb19b23a2a7f3d48327e24302a41ceb52536520c918526d9bda49b26e0d0651f164c544f391d71b82157aa49ce1f23223b3470f919121f638cc9c38f8120ca3e2c710949328364e849b18e7d1b4a416465a8ffb1fce47547369416a9273e048328f8b2926124c9f05493a92637ec71093871c3e464487d90f51c6652547c090651f1639f48678da520b232d47fd8fe723aa3eac7688fa9214e34d478e8465186e07cc95d8d7d1d1d429e7e390a71d594cfe99f8ce799ce338c903533fa32238cc68a947f03423b2c70d8e15056a336496c914f21294f866fd8e4527c1524e6fd94951f2a3e0475a8d7f29264a6ca4193632462441c00b8e3726295256a4a8f8120ca3ad47108e1f267e3e04a4d533fa74a3b949c3919121f645e484d90c1214a0a048f0933f2642342ca4e949f1f02527471093871c3e464487d90f51c662e946fd8edb09ae41947c58da51c8a52649e5939b1c4a46049b18c570d92449419d8ed11f8e3ea4a3d549f9cfa3e143f284932215527670f919121f638cc9c390651f163884a0d9363274239f49638fcb1b4a41647368cb51ff64e129d0d0f5133e243c9d054739a9e51caa4dcdfb29323fb48328f8b292e4162a4cd0651f16090c3f290b4a92f37ec8328f8b113e525c0ee92b2a92f388470f81cd015a3aeaa4acded24d9441e8328f8b0fca42d26e0d0dd1b8149b67c090651f16380470d8dff1c2a36949cf8ed1002e38dc93690c50bd6441aa49d0511f9235fc919933aa1a73dd49275233a0ca522c75a50a79e5a35440149216a067388487a90651f164ea47e58d5b1f8e4fe419d8846a7f3) (ReplayFast.packedGroup 6 0x50a2a1ac90f28694bde6f892f6a62f41a498b5341a682524273ad1951026267c72e8e5f1cea376c720833b108e1bc457a922b1b6e3a1273ad1951ee2204c4cf8e5d1cbe387c73a8ff31bde51ba742c6cb21c139d64cf8293044a22d473a90e09c3f267c60e86cb116a415c8704e2186ee0f0457b85d10e264a4a832c9012401381e703907ca6cb36a46d59132a3bf52448ef90149c2742147098e1926c952568428e111c2e4d929b1d4910e8a4d048a78fcb1c2e43ea719d0850c9a38cc7df87452282384c84a51598c9a45628b1d163210b46548424ffd8d6a38128c8cf2103e644629acc2e1037a4a5a9a9cde91ec24d4a8cad19526b246447228ffd26c63dcc6e79191232a52546f990651f16388470f8e851442416444f90bf1d76405c3f2833b00ea02a2742ce85232246548328f8b273a4e6c9f753639d0a46448ca90651f164d8c8c88e4526b246546d294951be63e1479f90651f1636347b68a2120b2474465a82431ff648949148e25061a1f949cd938506264b6c62b8e6d25863cec77184f122e54d8e9ce939b27df4fbc9b18fde9d0b52549ac91951b4a37cc8328f8b1d0a46448ca82431fda525a742c7e520f1464670f8ecd23223a1486591e105023ad484d8e8921824654a4a8e1b2906387c766930f26b2465470d947d1d1243048ca8fe7290951f6a3e9086a9074294a41923314424c548435359a32a387c1eb88291d9a3a248c89359218248cca428fe727494fbe70d93eea32b52546f4919521823a249e490091eda4322804d3c9232a430474490651b1a40246c3936f14063914a4a90651f16317c686536fa6764dbc2828bc122ae4bba9b7d0651d6a4a5494b873d26dd4f268ca90c11c364f248ca90c11d1252546f4819b26f94f269e493efa10e4d8c9f74e899d12388470f8ecd21ee46449d55195a92a37a47108e1b1c3e46549dd8ed5292a4ce47b693bb1bd2387c9e09495267237a48d684552356441c89b53c1a74a46448648ecc9dab421c9b18ed521f63b349e093a5261a003c82a8de2a7070cec9164fdfa1823f7a883ce211c3e18b42888eba9ffb41947c587e51ff93f7ea4193a4a62b52546f48109262a3f7c8834fe7a92a37a451093d4a7934f247f353479b4a4d1a9eac1dd1b4a1f949ea5485a90a3ad29ceceb520ca4e74918929725360b849c14e8b9e424aea9e0d3ef21824eec99c91ad2749381662692cea8af3beca2b537da92a3db49be53d79c16449aa4ad49527ae4644702936f27820a641dc8e8b27e243029ebd4951d6a4f5ca4a905126c6332c8ca90c12676387c8be93871c4243ec87a8ecd1bf241947c5940f27923f9c81f800f20aa3b6c26b91790e5e0a048f0940d03363e8c73e9181224a1b24a4a905126c6332c8ca90c12676387c9c38e2121f643d47668df9281e3b6c26b91790e5e0a048f08e33174a41947c58d8d2012361c7fc949520a24d8c665919521824cec70f917d270e388487d90f51d9a37e48328f8b281e2cf47f3903f001e415444c8f6912023b6c26b91790e5e0a048f08e33174a39140cd8fa31cc60ffc8c08fc7245a124c4c791311cfa464c8ec94129ff34bbc94a8d0b013a455c7b4903f001e415485e8e4503363e8c73191811f8e263c7c090a91f523fe29ebce0527824f5c9f8936f219643048f0932123660a6474553c9a0ca36348048d87279150366fc90651f163dac8a6800f20aa39140cd91552819504e2f190a8a81f387c87d8e21281e3b32828d3871c3e43ec710905128363b32828d49520a2504c6668e3322fa3b6c26b8e1b1c2a3f5c8bc872f05024784a0484cb23264c448a79094a8273f246bf93bb28264ceaa04d0651f16388470f8b1928124db42ca87131cfe47d27ebd49521824a6c8ee8fd726dd3336666949520a249bc8f082810e5e4dd48bc90c11f920ee4745526fa92a38848658e85270e49bc9d8917927b24d8c8ca8ccb1afe3b94867938aa4df432c7428ccd292a4144937936121963a149c38fb11c3e43eca4a8e211c0237fc81990cb1d0a4e1c7d88e1f21f652548328f8b1c4238046ff8f691dd23da47d88e1f13ce4f947664ee9a6c646546bf90cf1cfa3b344098df9229a003c85e8f811dd140ce77293bb1afe433c73e8ecd1ee2204c6659363186245ec81980f713de376c7129281116a43848568e7521a54d869ba917921823f241dc8e8aa4df4e1c7d88e1f21f652548328e211b1a40246c393391afe433c73e8ecd24de41947c58e211c02387c6ff8c310bca45ec9b089ef0e262194453919b21c21bac2e8924f20e63dd47b290aca4df4d8c9e48fe6a7b34e1c70f90fb1c42506c76653b1a70e387c87d94951c4243048ca936328363b329e4c09d167a4f22665d0651b1a40246c3861f05c24f22666cfb11c3e43eca4a90651f1641447108e011bfe33347e48d7f27823a248bc919527764ce49b18ee51ed24b144f38f811dd2157c86e91ab2346370c9585413a92a35fc8ca93c126c64ce48328f8b1bd6504c89b53e5a0ca3e2c7008dff1bf230c49f2914c999b33346658fb11c3e43eca4a90651f1638847008d8d1bfe40246c38f8105324ec497791571c0a4e1c8678e7d1d9a4e847b888131dd2157c07b90dd25024f629e4d29525dd4ce68328eb525364c848ee933924614eee8328eb525364c848ee850526dd45f675a949520ca3e2c8288e211c3e)))) (q (q (ReplayFast.packedGroup 6 0x522e0d0907b1f3a38cc7e49299245e43dc83ad0851fca068483d8fdf162e462c8b9915d23a23a14722899f067641d484a8f3321f63b4ca3b948aa0eb196483a9057097d348e7b88f6f1dff48bc7e49298a10746540d0907b1fbe2c5c8c58fe51aa23f3c77192d51f3a45cc8ae8e331e52362c81a91392136516488f909726323be46788ec1241234e484193fa9f3b42140d0907b1fbe2c5c8c591d11d0a507c7ce8f3325be42527cec1a120f63f7c58b918b1f9e3e747758eff1dd63c7c0d0907b1fbe3f3c4fd8199162e3ca4a0593e325c635a491b8d2324093bfe7f2878d19e648127ced19503423b8c83d91d121d2135c8268fcf13f64a347ce8eff25f53e768429195034241ec7e789fb1e3e3f7c8b990f7162e462c8ae91d11d0a3b8c87484d703323ca47f28ed3251e3e7495c92c11a3a400c67c8d03292e3bbc7768c7126aa47848c988c323f5525e0cc8cf91406068483d8e4523a24a3491b92d70cf6525c8ca81a120f6474487484d7251a1dbc7d488c322ce3bbc776919318e247849aa5497a91643eaa0fd19503423b8c83d91d121d2135c826928d15622f0497dd1ff25f6333a67cccf719f248da7cecf2903323c7c7ce81a11dc641ec7ef9265162e483c77d923719ee34146814f9d83423b8c9468b1719f24b5c1348d029da735440d0907b1fbe45cc9329109101a487a8fdca031c8a474483d90fb291714e470f4e339c6651448ca9085034241ec7ef91d121d2135c82690ed0e5e45e48608f1d1a6a3a148b9948b232a068483d8fdf24ca483c8e890fb21d2135c82690ed0e5e45e4860929b1c6631c478e8d3522e64a3458d8fcf13f61934990934f0d1247ec6b290c71eaa2f0491894032006404c95d8f2f073e35f474651fba32a068483d8e3318e23f7c8e890e909ae4134876872f22f24304990934f1b6236bc79c9265241e4a6c8b9928d162e45748c585d11a9a3ccc8fd8d0b1782486c9188e21200547ee0d091d120f643ec78e8d351fbe45cc7e789fb257e4ae487b8fb920063e4c60e86cb23f5522e947948b26fd500e1768f751ee20f0471452dfa3a241ec70790fa9dc7465483d91d121d2135c82691f920d151466d88daf28a1474683d8fdf22e6396472f8f54a2b34bc46674e33834241ec7ef8e33210a45640d0907b0c9a3ef48b9915d1cbe3a148e8928f21ee3b8c96f93ff21f614e4a0152df834241ec8b991591f7a19347df8cc9198e3c7469a8d151f9e27ec94681991e524aec99e8acb25be47fc77892371ad63b4a719d0851992331c78e8d351a2a068483d8fcf13f64a3458b8f291fca4b5467892091a5a35446a78e33231643dc72c8e57218e3a148a090951ef63e748428f1d1a6a3f3c4fd90c71f1606842d7836b25764a3c8018a030b2a1794a0f4f9da3fe0b8494791230b2a3e749664fdfa10a34f49a6d4951d0a4d3487d5403986239d29fccef1246d47466648cc71e3a34d4946937f06d60b848ff4ee3a32a068483d915922e6457472f90e909ae4134876872f22f2430494d8fbd0c9a3efc6648cc7251a3f3c8918ee321f647446b493ff0a7234148ff8ef119de48142828bc124624fe49fd8de502121774a0151d19a9a33246638f1d1a2a3b4a771d265241d4fe67c585e518624fe46f783fea2e745cc8a04fbd9caa395c8ae9140a2b3421478e8d351f9e27ec0d0907b0c9a2c5c6ad8d5f2322431c0a1911922b23ef4a1d84d721ee45cc8a08fbf2026396474290fb251e14e47719085034219347e789fb2322357c83d8d5b22e645048098b171e3a446487b8fbf1cb243ec29c943b1d0a4a3c7ba8fb91ee20f04856905723a145ce70e8e1921f53b8e8ca904d21da1cbc8bc90c125363ee47c592311862474475b8def076a1bc4282934f1f023fa49c2d44127f53ef66648cc71f9e27ec9468fbd178247fa8e8cdef1c8630c41ff4d8d9272186c5248df51bc6406e80d904ea73702749cc53efa58e41ec8744ecda0d2333c69b839f1e4a3b2c1dc92d2a88f1ce4a235291a4423fec71e89d8a74f2b7c1ac93a6a02b385c70c90151a7a39f48744da392aa3bcc8da50159c1e40527ceca5b0f664a927abcdeb1c2e38642b1922d1c86073425f4eb1a7f64c641dc82991d6149f663d839d24f93b4e6988f951da54406414817b22014be614a88fd25f135b66f582fd1ad951863c388fd28c143f616e8ded21f9442e7c2910a9bab23f46ea8f56a8d733aca3554399a6250e2a2fccf31dd6517a9efcf6d1be64f7a969d03b25a54b9e6ac92e6a5d333e497452df9ab24b7a972cd5925c94b5e6ac92d6a5c733e497152db9b564b6a71ece3d1b463e728b1d1631d9a4a4287dd16321f64a429cececd0e893a1687d8744a4af45e492b54679bda519a90ac5dd24294dde6f993769b6b3e246da4f439f123d0a89fcf8f227d4fe61bb93f8a753243c9d4546f8cb251baa24cde9289145566fc9154a1731c5c85c4ff59be63fd29a3cded268d4f566f593d4a7c320a49f050759eee41d28decdef2379439e6f990e6a84b1bcca1253019ec64c02a13c5b3284d4e7e6d2939ea1d71bcc8755005865a4012849cf9b212551ae779946aa8d337dca3454079de6501a9cbcde9272d378e6fa8de2a627354498953af8a0a4eba9a1cde9268540366f9900ca67b34c499e4dc78aae371a986d30d110d4f466f893d0a85f37c4a1754299bd6) (q (ReplayFast.packedGroup 6 0x3e2c7258fcf13f64d7c68992bb1a5643dc5a48a0307fe4154389914313ce462aa0ec36b05c24d7a721cd231eea392c1768595286622a45238689225242b41e08a33245e4a647e4934326a646126f2cde51a0a4d7a6f2d085232a0684326907b1fbe45cc8ae8fcf13f646448098de521ee3b4c6b28f551c8647447428b1728764a3c7dc8f75028634c487484d7209a43b4397917921824a6c719925d283a46548428cff0342193483d8fdf22e645747e789fb2322404c6f290f71da647447428b1728764a3c7dc8d651eaa3dd487484d7209a43b4397917921824a6c7198f8b178214146918db11b5e3e74918933527f64c647e48df312e23b0491c944ca83b431ca028f111e0a507467592031f5650cc34490ad078248c47579450a83b46540d08ed320f6474487484d7209a43b439791791b6236bca0e8af71f395076860929b246248bc9fd9319253237ec4b88ec11f92507481c544da89a40e26f2c1a10c9a41ec7ef917322ba3f3c4fd91912026050c6989119267a4af47888f1f1a0a379476990f69bcb465484281a120f63f7c8b9915d1aca3d548e88e8526be0b8494782ed0a0a33fc7c58f7521d2135c82690ed0e5e45e4860929b1c6636c46d78f9d24624cd49fd931921323f246f98ec1208648e481c85b303d222a48958fff1fea229c00b8de5215a51043f192dc9f3b46546d78db1078242b445380071e7243743098f812345462e860929b1d6d45768ca9085034241ec7ef91d121d2135c82690ed0e5e45e47198e8522e63f3c4fd8b171e5245748c58f9d210634c4692937f1ad24cf487b899f1da641d484281a11da6474483d8e851a1603bc8b4928ea0eb4d7c9c9836b0b3641d494783c126b64feca00917921323f2482193df02a244ac45390e0a6b745e48609320a6ff068483d90f7232a42149bf935f034241ec7ef91d121d2135c82690ed0e5e45e47198f9d1a4a348c8b9915d1d0a267c769935b06d6166c947907507823b2419d90fb0d964384453912b20aa4d0c4238fc912e23e9a9add195034241ec9bf935f1f3a474487484d7209a43b4397917921824a6c9ad9195210a06848e8907b1d0a2c5c7ef935f1f9e27ec841939328764a3c6988acb257234948b9915d1f3a43a426b904d21da1cbc8bc8dc7078243ec8ca8ed3133e41ec8e890e909ae4134876872f1fbe45cc32686cb183a4384453868922564154a458ddb108e25c492b92991fa23f4c90d8c70a6b73adc8ca90850342474483d8e85162e3f7c7e789fb21064e4ca1d928f1a622b2c95c8d251da645cc8ae899f21d2135c82690ed0e5e01cc32683c11d920cec87d86cb21c2229c895905524ae211c94c8fa112e23f4c9ad93fa9f4f4a64816cfd327f541d6860929b1d6d486e67493fa9b8f430494d8eb6a6ff421469290831a623e740d0907b1fbe2c5c8c5917322ba38cc8e88e851f9e4a34794937f232a42140d0907b1c663e747ef91d121d2135c82690ed0e5e45e46928d2322e64574860929b1d0a0b84282928f06ee43dc87d86cb0a7230746e39085232a068483d8fdf22e6457469291d11d0a0b8494783770a0a38cc7ce90e909ae4134876872f22f2348c860929b076a1bc457a90631b6e43841e09231266a4fec9a78fc91bf640e26e3d48b1bb6211c4b88dc727f54dfe87b8ed322d24a3c884937f1e0e3c1490d8d2724093b4e8e8907b0a7243ea8b4d195034241ec8e890e909ae4134876872f22f245a48ca908506ee068483d91d121d2135c82690ed0e5e45e46918e851a5a376c72090951df60cec87d86cb1da641d47e7807303323e844b893fb19d640b44e090aea0eb211c1da8af520c636dc9a190e11f920f0483a5169a1f646541bb8d230d963074a4583b50de22bd48318db721c20f049179299269e3f246fa9038a0eb4a649174ed39a46430494d8dc79fa648c494c8e211f9244ac9a1548b9bde12fa692d0831a62068483d8fdf162e462c8b98fcf13f6193493281991e52400c809933d1e423cb473092e32576344c9af8d071a1648dc692921ea6bf46540d0907b23a243a426b904d21da1cbc8bc90c11dc62c5c8ac8d02a10742147ce81a120f63f7c58b918b22e63ef48e890e909ae3a147718fcf0c9a49947948fe525aa354484191e126be42140d0907b1fbe2c5c8e88e852916371ca1d85e5251d371e0d0907b1fbe2c5c8c58fe521064784a4591d121d2135c9328dc70dfa464a9afd00320264d7c7908f2d23263b4c7e2928f1f56266404f907522d218d488e920ea2d342140d0907b23a243a426b91e123263a14947907509964a3458d806322d22c641b08fa70fd649ac7468af51f6251dc84a8e491efe46243d7815b211151de7d881a120f63f7c8b98fcf1df6482487b8d2b1c8a448c1ff50758996068483d91d11fbe45cc9468b1b24ca3f3c8e490fb241e3ec477d90f72412066c1b08e45224634ac1ff8af522f738dc93585c522f5522e8ca81a120f638cc7ce91d121d2135c82690ed0e5e45e4860929b29163f4c91892991f9237a483a90f6a91746540d0907b1fca474487484d7209a43b43979179291633c4a28548b834241ec7ef8b1723163f946a88fcf1dc64b540cc8f29291634ac8168ef928a1522e8ca81a120f638cc7ce8d231fbe45cc8ae8e5d23a2522c87b8e45133e097c19d84bf076a1bc457a90631b6e4d0c8568f772455) (ReplayFast.packedGroup 6 0xa4c8de90f69c3746f471291e89d13066c83d91d120aa46f487d4eb59b0a3e047588ded135e36948e250cb905246f28fdc0ab16d63cbc8e4503d9e8240f2a3cce491eee51e28d0cdeb06764d148d084bea07b226481e94979b4e36ac7ae4cf9a64a135c83d8fdf22e619347978f37202606148c952fb833646f2764d195269e22648d65083a32a4c9426b904d21da1cbc8bc90831aee3b249a788a8a53b39247bf929ca107465499284d7209a43b439791792182466c90d8f812112420a82bc2431c4a17ec83d91d1237a43ea844d195269e32d46e3521ba32a4c9426b904d21da1cbc8bc90c12536477477183b905324b4a6e3cded1b754d7e8ca932509ae4134876872f22f2430494d91dd1dc62be49af4fa799b24b4a764d0751bd23b245af8f81209d3b2683d91d121f54d6e83a8de923a241ec8278b5f21f545a62828e8ea0eb474483d937f83ee43ea7eac31b21f53c2e63788591fca34c4794907b1fbe4afc95e8f0b1fa9349684291d120f63a147ef91731f724424801928f21ee37bc7228a031da60ffa841d195264a135c82690ed0e5e45e4860929b23ba36bca26cdb125df4bbc760539386d64e4a891c97120f63f7c8b991231bda47447228c570ac643ea7ced1951b6236bc92c4ff1a67a410aa2ed07b1fbe45cc056945ca8ef24047735325a3a24c928a1c39f1c25422e8ca8db11b5e41b48e38e531c9e105c21184af211541de77882e1273144767a78f58a0a716cc16e82951eda40347ff801720a5348670c8e1d22c5469e6ee9192a69b4d3484252dfa10a525483d92df1d0a4252877d1951a7a45e48ef90eea7f341548b252e3a52a3adc8148af9182241a4969528d95f24d7e60892d2a64b41ec87452d1a5323f4c91789e127f54f4e4ef8a3b2565372694d923128a1466e67f8e8ea1df43bc3974d1f9bee347c8cd8dc91b964f4c85a4d1f8e2623548ba918aa283221c7ef9140a31746549a787390b6642ac6ec9440a6174c2c8425367a6ce4212a2fd14f292150769ce94909cc3357c6b2925da0f63d548b9512fa32a280c7228e591cae2d242ca92cd20aa49ec1ff8e27225d507e6648cc706d60b848fe4e43a1ee38cc9ce4d779f924a646d88daf1fa651126f2d1951152118c91491c71b424d949134e8fa5e23f3e6d88daf2889457687b915d1c67357c6ad8e591c3a3f2a8aed195273a524426b904d21d948269789450a5ab4b549045265834241ec87b9195210a49940d0907b1fbe45cc8ae8d651eaa392c8e890e909ae4134876872f22f238cc7428fcf13f62c5c7478de51f7250ec8018d77251e3dd42ca8e4314064b74a0286f1283d37968ca90851d1e49940d0907b1fbe45cc8ae8d651eaa379472591d121d2135c82690ed0e5e38cc742925d0b1a3f3c4fd864d03322c5c7948e61210a3a3c9328de51fca45740d091d120f63a147e789fb24ba5074947945f1e223c148c59195034241ec7ef91731aca3d544878f751c96395c8e88d2b1a3e141c39f943525a21bc434492a3097e44a471792709a3f34ac68f81a120f63f7c8b98d651eaa243c7ba8fcf13520ffc9d486f11f524b747d59325240a4d7a8c5d2bd0b5e4d7c679918aa8bf465484281a123a241ec742941d251e3f7c8b9915d1aca3d544878f751d1e49946f28e4b1fca43a426b904d21da1cbc8bc8e331f9e26a44fd92bf258234ac2d78d8126be517c6098d231d5645bc7d48fa1266d39868098f211cc24a349608d1d1a3e34ac69c85af0d8236049af92e327f23f944d4945f182648147558ef10c6a3e0410653f9a51e16545a48a0307fe1bc4a1192dd18e23c4c9fc528da10a3a3c93281a120f63f7c8b9915d1aca3d546f28e4b1fca4744742928d16363f3c4fd925d162e3c8473092c11a3e34ac2d78d7d26be3a348d38f1324063eac609928f1692280c96e9266a84745e41da86f120c63f4484c8fc926a6410a8c5cc13240550768ca81a120f63f7c8b9915d1aca3d544878e8f24ca392c8e890e909ae4134876872f22f238cc7e789fb0b2a390c50194351e3e1bc495f941f9a560ffa747d195210a49946f28fe5034241ec7ef917322ba35947aa8e5723a243a426b904d21da1cbc8bc8e331d0a4a3458d8fcf13f6193492e8b171f623b4c80190131e4239849608d1f1a7216bc6be935f1d1a469c7478f2f24063ea484a8c13086a4a3c7e48b49253248548165265a10a068483d8fdf22e645746b28f551bca392c7f291d11d0a4a3458d8fcf13f619349328199162e3ca47c5941f283a4a3c2ca918b1f6243dc5a48ed31406400c8098f21284635f460492bb25c6483c6908d1d1e5e447491b84731962341c83b518ba10a06848e8907b1d0a50749478fdf22e645746b28f5523162d2487b518ba10a068483d8fdf22e647448ae8d651eaa3a14a0e928f0b2a392c8c59195210a450c6838de51fca33cc67f81a10c9a41ec7ef91731c66474487484d7209a43b4397917922ba35947aa941f1d0a50749478e4320263c8480185951f163f3c77192d5251a2c6c0cc8f291e263dec84a8efb1a9e48dc96b8c0921ee3a346d68a0328ee3ea47f8518ba5ba1bc48c581a120f6280c87b518ba1ee37bc1ff54239d1a3a3c7898fa92845450e84291950342193483d8fdf22e638cc8e890e909ae4134876872f22f245746b28f55283e3a14a0e928f1c86404c79090030b2a))) (q (q (ReplayFast.packedGroup 6 0x36c46d7906ca43736c46d78f389d1336846ce9228a4cf391c5018f7b24cd45669f093faa1c73864a2f4f7b9ef6165496e5205998a4a647e994509d2731c46d88daf1d2540b694c85dd2059415e3ba945ea8ef45e4a3e81a121323f24a389042a81751f461b940aa0b7416c94c8fd31f9e148ca3b93fb1f02402c8d29056a8ef500494c8fd328a251dc8d28ef119f233c4609920521c645647be8eaf1e9e3a241b093a6a2b3456483d8fdf264a135c82690ed0e5e45e48b98cf90c9a486c4f091b31d5e478469191931bba404a82dccf920f64a647e9945119e23f7c7de947d1c8a47447d58e6d0e7e50047e785231de2416c94c8fd31f9e148c7c091a52215416e9fd947716b6416c05f8d751f5246941ff83b521ba494c87d856318f62f346de8dc31f0227848d1922e9dc733e44068d511e563bb46788ef922b23b8c90e921920823f149428d0322ce480c33d91fca53b024494e5093a3c2464c6189092a74b41549665315a5462bd2919cdfb28c1421e1ce94669fcf30c482a90bd291638c480051e3a272408a91ad0ad1cde46728acd32509ae4134876872f22f2430467f91589bb7211c6ed88b4a03737d4618861b20360ffa7e2cfc525ce49a270dc89f002e471c891cedf237d3af69118fe11d79417621a8df507fd497e96e88a89ae347246b88e2a9ceb44ac97b4d039dc604bc681547da02e33e2955d4431d71340e04e8d02a10b4aac84251f1a32a47c2993d195264d47e68ca91f8a6ab46549aa51dba3b64212753cea7210947968ca91e4a8874654a215455a32a5152810d19520414e368ca938ca60b46549825011a32a4042830d19520c14d768ca935ca69f46549a7534ba32a4d2a762cec5210949668ca9258a0db4654836528fa51e4212876d19521d93fce8ca8ff2a4574654915527ba32a49ea938d19524e1388e8ca8e22a3cf46548f35095a12a421279cd1951e71489e8ca9226a273465489c4eb5a32a41c27e0d1951f813b6679d935101222b7c76c4eb3a4623ac291bce4b25b9420e0ee89df2565440681190991dcd520e4d78739221533e667c948320f63f7c8b9910121ed33e667c9483235a115484186130a4641ec8e88f8121b243ea67cd19519f2420c6c2932509ae4134876872f22f2430494d923719f2420c6088c70a46f48c47584cf9a32a520c8418c71264a135c82690ed0e5e45e467c8f691ece3f2494c8fd3245e48dc4f093faa46f41ec7ef91732906440487b4cf9a32a33e4007912b22ea520c6f5908318e24c9426b904d21da1cbc8bc8f8126f63f2494c8ee71fa63abc9fd817b268d33e683d948303ba37ac95a945d21ed4b6e96d8f5c9a4b23f49fd51a5a3a241ec9afc93921f54d6e55d8daca907465499284d7209a43b4a419443214a47949ad52f99ec64be276ecda51db9521616e831b20163f767ee8e08a4cb32d47fd88b0a6b74d6ca2c907b210631c48e890fb1c3231ec9329195210631c48e88de90c3647c46e389e127f549966088eb8a5db186c8274f558e72371a9add0830c2606e483d85231b0a474487d90d9113e118c9ad8dc71d623ae283acbb12541520ea4190751bd2420c3b2861b209e418c1da91d120f63d5472590fb21ee066c9764f55a0f63f7c8b98f55265e43daa31ce4b0f66518a997c19b1c8a0cec02e52f98846105c3098ded1b4a0a5447e92f9268d4c066f68da5284d46fe20b91bf1e8e4c0297cd2f9113e3d1c9975483a32a420c638948319ae3e047f28d3124ca3ca42918ef9199241ec99284d7209a43b4397917921824a6c8e894851fa64e3494c91e121323f2478e935f28e2470491890431f1a03443098f63082e4b7c87d839d21b233448d28293169e0c7477e8d251c0e4aec67c92370be952168ca9485227247848ca94831f023f9493290830a4641ec99284d7209a43b4397917923a23acc94c90991f923ad4a38889f208612bca3e4eb39f02420c2918c711992474483d8eb31cea3ad49af889f245e184ca3e4e75a32a42148418c7119aa3e047f28d310a4641ec7ef932509ae4134876872f22f2474474291731f9239d492f905d1f02420c2918c7120f647444f0922f0c262bdc7858b4f21b243ea82ed3fb1bda420c291907b20ba090c712912321ed497e947910924be386c83d8fdf22e644248418c7119aa335c7c08d831fca4c9426b91d10c9a36946e3889f196a48fc7fd92351f02371c44f90830a4641ec8e8861321b243ea91ad22f22b617d491a8fab077a03bc8c98fbf06c2392c8f14e1ba7f6278488b922f215e184c7d090f71c3643eaa42cf812106148c6388cc91b0a41ec8e89023223e42649af8eb1253248bc6e3861321f6436444f547da1b243ea987c2ed28653c2e309943c9ceb421428282e1266a4fec94786131bda518270dc39d18f624e470d4ed3a32a3b4c83d8fdf264a135c82690ed0e5e45e48b9922f1a46204c73a93a91ea9497e8418c7119de497aa41d195264a135c82690ed0e5e45e4a4191951f62420c2918c71199241ec99284d7209a43b4397917921824a6c8e890f71e16066c7c0935f2462184c87d839d18f6386a785d07b21ee3ec46f790831b0a3ac482b8f811b763ac2a41cfc920f64744a41907b033643daa41d0fb21063e04638907b25323f4c7d89483245e27849fd8dc720ae43da92fc8d124be3c2aa41d0831f62148c83d861321b2) (ReplayFast.packedGroup 6 0x48346f89038a0134f3c94f94692012433477c8d3d23be135c82690ef25be46e495890f91a7633d47918d771c5a48347c08f449c5b47947e750f9a19a3be495891b91eca3434984938f219251d2804d0cd1df234f48ef84d7209a43b439790ef21824b7c84c90431e3233d469d8e8ea79f4a647e98fcea8d343bc860929b26df48c47e74fa58f8248daa3acdeb28e943267b28cad235636dc86452b19a7a4b7c7948f1f19e94c2669e91df09ae413487690a526113d167b2938f1be23d128dcd0cd2632478469e91df09ae4b7c1a78d571aa63ea437e919319b246e2866d0ef21823a3c94f90ef218237248cd929b23ba34f48ef84d7209a43b439792df186e20b41618d591aaa34ec68092d3240a426486690ef21824ac489e929f1b924e3c7b590ef2182466c94d91dd1a024b4c90290991a7a477c26b904d21da1cbc96f882d1ab2355457c88bb1aee3e949b7920d28d2003c8958e0d1f1a4f3c8218f192011433681e94431e3e2f0467a90cd1a3a3ea495f8fb921f248347b78ff126a543e6821845319bf337c87c53cf85fa4f3a9b7d0ef21824a6c8ee8e92a5634a7c87790c11b92466c94d91dd1a7a477c26b904d21da1cbc96f882d1ab23554958936f241234049cd92d31fca481457c90991aee3dbc7168d3d25be4e6c7f28d3b01aa30dc78f915b19ea14fc9e34e2da88638b48218f191926402622990f8a6df43bc8608e8f25624a7c87790c11b92466c94d91dd1a7a477c26b904d21da1cbc96f82c31a02027496990cd240a3c4478f8f192132510c71690429e8b33ec7f8d12b20c63fc2958d29f21de43046e4919b2536477469e91df09ae4134876872f25be0b0c7d492091a02027496990cd15f248147888f1f1e3235dc84c920d1bd2510c821938f208a4f3a94fc813253d3fc645390c8a53f3dc469e91df09ae4134876872f21de430496f929f1fe23f4c99092991a7642647e4903d1a2a4e3c3798cf51e2e410c50b8757256232b476f8f8123453fc694f8ff1207a5004a288fcf1ee24c0475793faa07b43bc69e91df09ae413484c8fc9207a510a686c8770eea4d9a9aecfcf0c264d727f8cfcf0c261bcc8d68cad1dbe4d767c091a2a07b345469e92df1e523c7467a503b9d620a641dc903aa00b17ec8024e2d9bd64e3c6fe82fd256a32b48d58d731b6e43247168e2926ce392481e4e2d9e923ddc46e93671c5a42c2864cd431a7a525485690e11eea05448fb529fa41a37a4702931923c243bc8608d3d23be135c96f8463253e464c864932120da31c48968cef1f162bdca0391daa19334f48ef84d72632478494f91932256229c23191c7115243246f48fe5241a3cfc7b88d4325be0d3ca4a8d571aa64d744538a39241a3dc46a18d3d25be52547a48f751eee47d49b386cb16be43847dc938f06ee39cc8ed90b11fe24264a008d0d1fa14d769ae90ad233a48d48ed8fb9271e48b47b98e6b1d123d144da838b26ce3a0ca3692a09e8b28e469e92df25b63fc46d39099244e3434a00546d96ca3e5c8dc4d0da8d6457c9fd4ff19a7a477c26b904d21da1cbc96f8c371fe2510a94fd12b114e22a49068f3f1ee2350c69e94951ef23cec94f50c9a1923434a28529fa15a467491a922d1ee639b496d838b1d793b667bc920d1ee2350c69e949526864d9c724935101223b6494f88a70f8248d49274d0da19231c49068f71263247846a190ef21824a6c8ee8d3d23be135c96f94951fa64c8494c906d1f3a4264231822527be3a4c6868f791eea3ddc8c991f726ce51ac365946d2279343669e91df09ae41346a192df292a42b491a938f23ee510c17685051a19432698c91e121de430469e91df09ae4b7c7c090c926423d148c9936f1f162bdc686536f9e763dc48138a39225a486a864cf81241a3dc4864909926de4c647c0920d1ee2478469e91df09ae40248c98f3b1bd233ec8958a3920fa36e4813536fa27a4dbc77c920d1ee234f48ef84d7209a43b43978d4325be52545c294431e5233d478a91bf20854dbe9b7935d1bd24b3a686d39923b53d1669e92df069e355c6a9801312aa3d129b7cf711a8645046af8d5d1eb63dd47bb90271f7e4d9c20a8fc7250243c6365946d86ee43828dfd1bf115244ac9ae88a71eea3ddc916936706ee51b28dfd20d26a54d766a18d3d292a22a489588a7215a48d4176922ca41b2dcc6439366a01334f496f834f1aae354c00985e31e89432669e92df28023f3c86491db27323e2c89650c99f9e2bdc89653199b1640d489c909b26323b048648eb5212e3be469e92df1e5233d478f94591e2a41bc41c8f1d223e07a459c9009102637a490684632256471c51c84171c0d4326864938f2272426c84b8ef92012362c81a93191d82408c84c8d3d25be3b9c69d8cf526ba1bcc47e8df7229a003c656912b1ae63b7c98d91bf21e2447a9aeceaf26b9361e69d8cf4a71f350c8a08d5f1aba1f443a5938ea65720e459c81e926564bda864d1392046426494c922f1b1640d484d93191d82425c77c8d3d25be3b9c69d8cf51e46447c97991392136408c84c92d1212d402669e92df1e223dac67a8f291d694f2632c853926cd480e69e949522c64e7470790949a07392444f8cb5048638948b2924f16923dea942ce3921f54106a3e8c371a623c7c5e092011ad24afa90cceed01de02746779200a43b3d940a89128a0db)) (q (ReplayFast.packedGroup 6 0x3da467a90ef1d5e43047474d8b9b1640d49c6944499bb3be469e8cdd25bd51a667a946921de430467a919b1176278484b4cf5a1de430494d8d3d25be31c477c8cd713c233d463883b91d82350c8a093c9290e34f48ef84d7209a43b439790ef21824b7c23294951aaa354c7b48eaf2642500484c8fc91be2404451c800f239e1bcc3ab935d229a410c7d48fb91e3636b267aceb71a763abc7888cf49d8334f48ef84d7209a3b048f2945119ae34f48ef84d7209a350c8a08ec128864f24a438d5f1e4a3ae487690a51e3641bc8f293091f9e07a4793945919be4fcc8958a3908c6471c4548fe124462ce4309945119de3c4475a91e125be148c996841725f249247c58af71c0e44cc8c193fb17ea48048ed813f1e9238d4a3590071f564d9c8c98091233d4c2676093089abf34f48ef84d7209a3b048f294511df24b7c67a8d3b26123b069018ec11fa64a646a191412792521c7908f2919be357c6ae90ef21824a6c69e92df291244f476c8d1d1a6a33d47e48d0d271e280c9188f6d224e40248b293709db33b047e992991a8645049e494871e423b6468691e3207a33dc66b90969db3337c7609489227a350c8a093c9290e3c8479490ef21824a6c69e92df186e3b6466f8ec1291244f484d91391a8645049e494871e4234f48ef84d725be30dc4f38c312102424c87790c11a0e4bc2849d2bf1f7240243788af5269e38dc63881b920023bd41ce909326cd3b66918938f19ea3be4638934f0de23b6495f8fb91862402276cd0ef218252029c7d0ef21823bac9785127876a1bc48319039269d42067608fd32532350c8a093c9290e3c847948cdf1a7a4b7c67a903d1df23814638934f1151522684d913923c23f4c94c8d4322824f24a438f2121de430494d8d3d23be135c96f8465186e35546a985a51d1a36b47d88fa901562aec9189193291234d47e48e05189a066c1b09234a913522495f5235a0c6157c85d51e3a1de34f496f81a11f6234347658fc8a0130ffc6ed8e4120113b067609450a013158c9b34ec19e52350c8a093c9290e3c8469e92df1df2335c67a4ef381224a82686c31b086a4d9a66fcdef2405337669d8ef119e9344e68992bea53f3dc40c290aca7934f2466b929ea7934a7c7828cf7212e4f2469e91df09ae4134876872f240a42648218d599a7a4b7c4168d591aaa337466f5097a1de430494d91dd1a7a477c26b904d262d4f269e490971a1a43bc860929f1de63a3a98bd2d323f24c5a689cd13257540ae8158ec0a12f425c8048f65253e3bdc6a18d3d292a3de48f190ad246a46741ac8adf23ea0e2c8038e6d2101343694f8cd718e1425e84b90091eca4a7c77b800721ba34347c0907c9a1b4a7c686909710723bcc87790c11d1d4f269e492029a1b343494f912719ae31c2893d29f1dee402400390dd212e3d943448f791d7a01348938f8b271e229c9a89367136a49548958f051a7a477c26b904d21de4b7c61b8fd121323b64a2188671aee34d4a3291829d7b3f849118ebd200e4336306911aa71f001c8d58f65271e51d284bd29f21de430484b8dc91dd648228f1cf7920123d948ce9351136a4d9a84bccd7253d402694f90091de634f4804929f21de43048ef84d7212e464c77a9208a12f4a7c8f091392136335c84b4ef399ee43bc860929b23ba34f48ef84d71a023bc477992d3232648148f091e32131402694f900919ae31c2804c185253e43bc86094691dd63a3a94fd29f201231c477c90cd1e46105c7f852ada0ee42927f8cd3d1fe24ab489590f923b6118c8e388a920124a7c6388ef9219a3c8c25791bf03d248347a2931923c2350c8ef84d725be0d3ca4a8d571aa6460c8998b1d09ce39bc1c589b51e8e48b474193671cda39ac75e92a128da464a7f8d2ad08c6471c4549009253e31c477c90cd1e4612bc8df81e9241a3d1498c91e11a8634f48ef84d725be0d3ca4a8d571aa63fc494f900918e23be486684171e453fc67f88fa923060b044da815126ce48b472392dd230e4a82956d009237e4a7c6388ef9219a3c8c0f4920d1e8a3e049564f239a7a477c26b904d21da1cbc87790c125be3c8c69e91df09ae413487692df2562510c852909920de3b9c78c8d869e4751649179329214a4a6469d909919ea3c5482150cda37e3d14804938f1be24334895800f278f4ad46de914ca37f40246388cc9253e43bc860929b237e3f2497190ef237e3f2484c929f201231c477c93c7271e3614860929b1a7a477c26b904d21da1cbc96f8d3b19ea3c8c78b923120861d5c68690c920623ac2864cf45263247846a18d3d23be135c96f834f292a355c6a9800f113232b422a90c924fa36dc7d49129243a26d492793671c8e4b7495291879f56022c8c351bfa53e40246388ef9278e4e3c69e91df09ae4134876872f25be4a647738fd3245e34ec67a8f231e323ae482191bf1a1a40246388cef1e8a350c69e92df292a003c44c8cad08aa432493e8db70bca44a490e91db136a493c04e93671c8e4f1490051bf8eae40c44f093faa78f34f48ef84d7209a4b7c81e92991dce48bc69d92b119ea510c7918eb89e8b40246388ef91a7a4b7c7888f6b1ede33d481e8d3b1dcd38b64f093faa1f3350c69e949506ee0bb48fa527da012350c8a08d5f1aba3dd47bb8fbf26ce3f1c4da821524f9461e8c39192a3731bf485650cd9ed6) (ReplayFast.packedGroup 6 0x135c82690ed0e5e45e46f790991cba395c8218f631d3244cc87184d72132408c89c8d551fca47847268e512162464c1b08f3b1602446c84584a4a2673f2462686b52266406467d94232256378c1df8fc2a27745047b888132276124c99b919d1f923ee45189025114e4214a219175289e3e2c30f82e11d1e4c840dc9384a27f438c26b8d551bde4264811913903363f948f08e571cba49741a78f6d189a1ad467d90630abe44fc63893c32326377484289e715ee44b289fcdef189a3db435a8cfb269e22a274ccf6321c6135c8269099204644e46aa8fe523c243b439791791ca2279c57b8e9921c6135c8269099204644e44f38f631aaa066c876872f22f23f948f086a507f6464c8588fc9189a1ad4186913e9d333a646f78f389d333f2485891931d324fb42e081b91f3942c68589007873e384a858ce571cba49749888e129e933edc87184d7209a35546f78e452132408c89c819b1fca478472b8e5d24ba3ee47ec92df210a510c4f38b8522fe40fc352800f232641541ff8fb12622384a6aad0e309ae413484c90ed0e5e35546268f49208642c489d919f1f82510a6aad0e309ae413484c90ed0e5e45e472e8e571c9e39347e48f811aaa401c8a184231d91450e80390e309ae4134a218e4f1cae39746978f8d24ba068478e91c1228645044098e4d1ec63ec48ce908b04493556a3b8fb1228645047b88813233a001c87184d7209a43b439790431cae397492e8c371aaa510ca1c92f52109467e72b8e5d24ba30dc96f933ca16337d46904f499e9237a489d4f49a1c6135c82690ed0e5e45e48608e571cba497461b91411bd2406479c90852266510c74d8e8ea0333db40f4943f2032357a79ccc4d1eda36c46d78a1723a628e4895943f1e7144ee6268f6d1c9e39344098ac3233a44ec67d4d55a1ba1bcc6aa8f9ca07740ec9fd50079a5e438c26b904d1cae397492e8c370342401c7b18f9121c6135c82690ed0e5e394c7278e4d10263d247b188a7000e49546af921a9e93346c8ce8fb91f623d24a2190452162471c22a91aca00f45047928e13073e47048038f631f22438c26b904d21da1cbc7298e4f208a42c48e384552359401e068944325be3a2a7a4cd2f1cae397492e8c3703423c7495d80d1238144ce6fe8de91eda3cfc7298e4f1c9a0c3417e90b1063a14f48e3912b1eba11547518ac52229337e8c993099cae397492e92991dce3f4c170945119de501a6afce531c9e20e48c651358a0a4fea9f9cdef28b5417e7278e5107e21bac82f4f9f9fca438c26b904d21da37bc7228a031f3e017485294431572473c9f98eb8a19b393472890cd22694d767978e12a65744e48e78f111e423c6c7928eb520de447c379932a9fb3397472b8fd8a39f426c7e74d77a1c6135c82690ed0e5e45e46bb53ed9e764fb489a5317a1da1cbc8bc90c125364774638919b262d404687184d7209a4794a285169a2d23f7a6a9cd9d1b3e45da6accaf721c6135c82691e527f635647e752f5800e43744538af72436355630991a2a5bf395c72e93ffa28250649ff4d598c2616cc8d18a3922ea0f5c6d290aa9a7b410ca2190978a0a502a9b3d17921824a6c6d793671f9230447595367a5323f4c91789e127f53f665b58c831d8133d6007908299bb396472f8ec19f8e3efa81ac4290ed24922877d47d186e43d473e91911f8d4c3e8469015261e4d8aa43d0ed0e5d4f2672a8e5d1f9545ce722882907fd3ef6a348fbca74351a49d053ffa7fe45ca801d00322e54e2ea34938aa72b45cc05681cd272950c6a189172a87751a4a1d4d89a8d236229dbd469276d45069d19172a4af495c8b9542da8d250b29c4d4692711350ea3492c4a21344248b95391a72245ca812d02522e5506ea34941a9f9751a47e5507fa0fe45ca7dfcfbf22e5483ea34920ea51751a49454d3fa8d234fa91dd46924754986a3492609ac351a46b05213a8d2484a87ad46921e94ba6a3492e8a42351a490852fda5fa45ca809d01322e539f6a348e7ca397472c75a53f5813a4fd2977c73d28154b367ba8e4b0b2a4b32686c74b1bd64ad2a3acf5f28e94d6e798935a9fbf3c8469c92bea0131e349d9cf2d27654e969d284be9a4b4bc46929328a02b40548a794909c5b31c494c8fd31c5a48ba9b1d46926c54b868b98cf11df2331c61b864d1f7e35449705173a8d2221c8b95203a10a4c2c70b922ca4bb4974a34d469240640249fd51239ae6448a901d2031fbe34349778c711a8645049e4948721de43047e9903526413f7e9778c711fbe350c7609203261a37e4a3491412792521c87790c120124fec7e99321253233747888f251e4e3f2467a90391fb24f42804d2ef1d82480c6fc85710e7240241da8fe902f65102977d2ef20123e741da50099fbe350c7609203261a37e42b890091272296c9b35035a06a4a62977cdb128d236bc87790c125364774977503599ba3c947e44cf5a8d23b0487790c1253633d4918817b27f533d63798ec0a8d351a476086f31a86450487790c119ea466c81a9097240a426469e91df09ae4134876872f2792521c6ac8f1b20864b7c6aa8d769b4336846cf82e89ab33b0467a90ef1a7a477c26b904d21da1cbc96f8d772182466c81a9097240a42647c08d5925ea410a6aacec128d2313497a52dfa1de430467a919b206a0a6484b54458c9e3a0a81acec128d2))))) (q (q (q (ReplayFast.packedGroup 6 0x4fec6d29391210a177487e8f611ede467c82153919cae397492e8c372722456a89dc92b21654cae9958d992276438c26b904d21da1cbc8bc90c11b924a6c7578eb6a657366489d945921c6135c82690ed0e5e45e48608dc91cae39749958d99227648bc94c90e309ae4134876872f22f243046e48f6707723f22995d0a50772348c8a0932b265144ee4f088bb262f438c26b904d262d36667c08d9922764a647e9945121c6135c72b8e5d24ba387470c90fb1f823bdc79d94011fa24fec9848e571cba474c4099140a6134c2400392f521ba421470591cb232a34ac84d902321325144a008ef119de3f3c9a084d71c9a41ec9cd8d2f1a6234cc75c93fb05ba16cc690905328b20274a0392011d3e1d947d5907123c2464c6dd90e706c244729cdd195110e426c811909928a250047788fcf2682135c72e8e5720f60d3c7f2939b27325164170890127f63694a1388fd27aa41c48f088131602469c9d151cba8d63b048e54fd19cae39748e991411a42204c2498fd09d8333bc72b8e5d24ba30dc83b82e127223f9490092bd01de050c7604fc19cae39748e991411026395c72e91d322823dc489d92991fa63f3c984800721ba184c83e53099cae39748e991411ee234847278e4d233a02e468d4d999cae39748e991411ee244ec94c8fd31f9e34847278e4d102606e4249919d114e001c85e90dd1b32438c26b904d21da44ec72b8e5d23a6450489c881325323f4c7e781b91c9e39347b88d210926467400390dd1c1642948f08f3b23264bd498490849b3341f46cc819b2001474e89d91d321c6135c82690ed1f823f6489c90a523c2279c5808cdf21093f667e0913b25323f4c7e791d31fb2401c7d88fb71a42395c72e911f1eda37d459c8cfb2256418c1df83b513ce3f0c6f14fc1a2763f6480392991fa63f3c7e0913b2802474c94c8fd321c6135c72b8e5d24ba47844f38b0113aa42148c9946b27aa4fea7e0d139223e2ce47e051d39fb2401c7d8913b25323f4c7e78d2121c6135c82690ed1cae397492e834f23a6447c89c91e10372066ca00861321aa474c7ec9007223e1bcc6af50d5a34628e40ec8edf22ea44ac82a90bd231643546ca93c327f6464ca35932b210a42947b48f971e62368c7cf51d3a2764a647e98fcf167234846fa8f6d1fb23ec467d912b1472382c83183b50abe0efc7db8e5d1cae066c6f190011f8636648e94e0ba5323f4c7e786f31c153f6689d92991fa63f3c6908fd91f52417c6fa8b3921b61bcc7058a3922563ff286dd13b25323f4c7e7905f167234846fa8fd91f52438c26b90db20c6157ca228fd91f524432a22ceb523c21ad4a2250d59f52135ca224d5fa1c6135c82690ed221a4292a22c19b278640048c989c72889417e82f913b25323f4c7e781b91fb23ea469090e309ae4134876872f22f2430494d91dd1cae397492e81a10de6382c51c91751abe384c766905927f5357e89d86f325323f4c7e78fd91f5206e47058f691f2a357c88f8f1b2272478486a8f2f1c25417e7ec90e309ae4134876905f1c2644ec94c8fd31f9e3f647d490e309ae4134876872f22f2430494d91dd1cae397492e81a11d9a4c049fd505fa23e42947d4910da2764a647e98fcf1dce4c0499593faa1ab44ec3798d211bf23f647d492991fa63f3c72b8e5d24ba11948718e4f1ca210545a78fed21aa40fc7dc8e8d0fd63a0c62489c722193f6689d92991fa63f3c87184d7209a43b43978e571cba49742328e4f1fb2279c82f92329fb342147ec935d1aaa472478d8f251ada44ec94c8fd31f9e348487184d7209a43b46fa8b39203241bc7e090a49adb447c75c90a520861bcc41c84231ad9357e6af913b25323f4c7e78d2121c6135c82690ed037245fc6fa901920de42943798e0aa2ff44ec94c8fd31f9e438c26b904d21da1cbc88f8eb9214a410c37988392345382e30991a29abf348487184d7209a43b43978a39082a44ac93f8fed1abe42946fc86f3222a3ff48228eb89abf44ec94c8fd31f9e41bc88f81e91abd417e89d92991fa63f3c6248af720be244c86e943ca46744ec94c8fd31f9e48cc709532b9f6e395c72e925d186e4b7c2828fdea4673cbc6aa89e71a4244ec94c8fd321c6135c82690ed0e5e45e4860929b23ba395c72e925d034206e4919932b23c2382c6908c311e5e279c89d92991fa6514487184d7209a43b472b8e5d24ba11941a78c371dea4c4411f8fe5236a4b646f78fab1ade45fc7df8fc7232235c48528f1b1e4a4f5a705d1931c164aac7668d58a557438c26b904d255606e46908e4d1eda1ad46fa8cfb1d7a22a2995c9e724663cbc309932a9c173da46fc86f318be40fc7058e869aab3edc72b8e5d24ba119479092df23914f5e8379019223d48ce690913b25323f4ca288f4f2802184c9198eaf27f54cae7db8d211cae397492e8465265647247dc92df1d6a3da46fc86f327ae40fa7e8cf712276393c726919d000e1a2486e915f1fa144ee69090e309ae4134876872f22f242648608e571cba497461b8e4f1c9a066c7228def22763e0487184d7209a4264811913923c235547f28f4921da1cbc8bc913f1f9242c48c98b011e76393472883612236170486e8adf217a129474c8f1b0336454c8998d9920d944ce84c90e309ae4134876872f1cae397492e8c37234641f47c58f69275a510a74ccfb721c6) (q (ReplayFast.packedGroup 6 0x43b4397917923a241ec742864d272e3f2494c91ad03ba420c91792b5251e3c447b5905b20263efc64180ab1e5a3b8a670c52303ba2f328d7ceb925db1d949764ea59d4a46bc6728ce125a5438e6d991de9c9f1f449a24e4d9c9a393c87184d7209a43b4397917921824a6c6cc932b1dfe37f47fb8f6b1cae4fec79e8fd324624a6477b8fc91e7e37c4561931d115244ac453919d0dfa394a72bceff1fee3edc72b90251a41395e72b8eff1bee3fdc7b58e4f1c9a45346568db7225217ac68d4e5782f63bfa7fbcff71e9e395c72e91411aee46ec902931721c6135c94c8fd31d3e386489c91e11dfe4cac9fd8df719ae33547c0925d1c9a50048428eff23764a647e98fcf26564fec0bd8df71f020424a2082431fda420c62f8d20a10b421404e94072402464c1b08dbb1f563d627fbd1bb25323f4c99593fb1a4215c477f932b25323f4c9fd8df71f9e3e040bd8ff71fb6510274fceff26563a7c8ddce571cba45046bb8ef71dfe438c26b904d21da1cbc8bc8fc91ece46ec8d889af0eca439a8d8ce571cba45046bb8ef721c6135c82690ed0e5e45e47e491bb1dfe3d9c911d21b001e3fda8ddce571cba45048dd8e571cba450477f8d771dee438c26b904d21da1cbc8bc8fc91ece37c47c08f3d26f6418c2af912b077e003c23190bf11523f849118ffb2442430494d91dd26563a4c3b28cd719aa4fec79f8dfd24ba374472993210a4607741b0933105d2445495a87492362405c7c589050f2e480471e8fab22a146ee6908eff1aee3bdc87184d7209a43b439791791f923d9c6f88f811e7a4dec83183b50abe44ac00788a91fc24264811913923c23cfc6fe8e571cba497472286b5033646ec6f192291ca201748c08c5f10da07b48428fe5222a3e2c9ca4d779aee3664a2c913923c248bc94c90992656438c26b904d21da1cbc8bc90c1253648c49fd8eff202232d41218fe11fda50a48218f1b1f9e07747fb92f320623d3c7e48fb9200e4d74a3b8fa91fca433485891929aef4cac6cc90e309ae4134876872f22f2430494d923127f605ec77f5011a656366487184d7209a43b4397917921824a6c91893fb1f024d1a77fcf812656366487184d7209a43b4397917921824a6c72b8e5d24ba30dc77f8fe5202234c46bb8fc1286248bc918919f1f164a649fd90992086422c44f9346a023438c26b932b209a43b485291e52022473c9fd8e191b4a17ec7ee86b51a413f0677f932b1b32438c26b904d21da1cbc8bc90c1253635dc91893fb1bda369491792992132372466b8cd51df23f946988f811cae397492e8c371c9e3f044d790a11f1645dc44f80171ffe36dc98d93291d82422c8429477208617947d88f5d2679428684c8fe521c6135c82690ed0e5e45e4a059043214240dc8458462a1433f946988f291cae397492e8c37218e4ae495f8fc702b242847df4d779dfe3f946988f291cae397492e8c371e3e35dc77b8d9921c6135c82690ed0e5e45e45e0933521324e447e44d77a8624f8ca0290c71f8205647e38c711f7e3be466a90a19ace481a77fceff1e7a3e048444effa1c6135c82690ed18e23bfc8508c711dfe336472b8e5d1aee45047c0932b21c6135c82690ed0e5e45e492e834f25be3c847098c111f923ae494c90231fa644e49fd91e11b4a37b44d785fb288e227c65a8017048649047f08e37250645147d88e511f864cc48c98f311b463b9a7e1ce571cba35dc7c08fc322163482709cc711b32438c26b904d21da1cbc8bc8e571cba497491792991f9251cc70950a1a14a3862728d0e309ae47847c08e511f520dd485090bb0c1a464a8a2cf811cae397492e846521c6135c8a2935d232602aca284effa656366487184d7209a43b4397917921824a6c77f8f8121c6135c82690ed0e5e45e48608e0923ca4dbc6f48765209e22a4895906324463f841df855f076a52046bb90e309ae41349c691e11cae39747c090ed0e5e45e4860925d1a4239140cd83ff1f864cc48c9906b25e1382699593fb1be636947c089af0bf642cc00b8fff1c121ad46904effa4623bfc9fd535d9cae397492e846526ba472277fcda50bf64dbc7eecdf31fba511a9b7c6b51a4135de99590e309ae41348768fc118e235dc7c0932b1b32438c26b904d21da1cbc8bc90c12536393c7268c7126de31c47db8eff135e407277fce19227231c47c08d9921c6135c82690ed0e5e45e472b8e5d24ba478477f8c111f92371c99a8ee7113e32d400b906b255a49047f08e371c393bfe87184d7209a31c477f85fb23c243b43979179135e369466b8cd91f0236648608e571cba49741a79329255a42146e391d7113e32d49208fe12662464c4aa91111e6e384a9b7d3fb1fa648c494c8c111f921d945618f6f1b7e44ac453919d0bca421495692f09aef42948f28e1927f626bc80e4fc19b32438c26b904d21da1cbc8bc90c125363f046bb936f1def304457c93169f833cf47c08daf1be63dbc561901d19f6367c91388a89c333664a2c8c11223d38768c99451a662421277fcd9921c6135c82690ed0e5e45e42a980eb1dfd3d767dc90e09e7b438c26b904d21da1cbc8bc90c123364cac94d91dd1b5e36c481552ad9b32438c26b904d21da1cbc8bc90c11cae397492e93f51b924ab4a2c4e539b32394c7268f3d1eb94e4699590e309ae4134876872f22f243047f28e8f25e2) (ReplayFast.packedGroup 6 0x1aa4608945923a239347c58ded135e23f48bb82431c4a005c76f889f284e184c7d4930724963eb49938d0322ca44bc7335327a5c24c9c360885d1fee42a494751d1a0f64e348dd93551b1644e475a90671ac23f946789049223e345c7948d3528ae38fc8d990951c1e458a9fed40b1f164f7499a902321314c9e69a8ddf23b541267c58dd127ba4124a2c4d619c9a46ec9aa938d1b1644e475a90671a2e365c71f8dd1135e37b46b08d35223e1d9416e93269ac33efc83d8fe519e23be46648cc71e52481c86392bf2572359c5e282691ac24ff48fe4d979c9a4e348dd93551b1644e475a90671c7e37444d78ded20de108c7c08d9728b23044993911e9b2f362c97c938ca01b3d84806504997823b9c81190989d6b3c5475a906ea0cf4e3489c8d8b135e419c824928f1b2e47448dd8e7b1f22362c309906720924a3c9c68ded28c2362a7c8d40b266a408c84c505b9cfa0f0487051d187ae4742817d2f52159365e7df938d23764d546c5913920ce39ec824928f1bda31ec3b28d971b26447c608945915ee40bc99e8ab920b646bc947902f1f22227c65a80170486491c76f91a30782102c9658f7b1c22396472f909521ae45027bdce4d1f723fcc7268e491ef6399c2e89250a60f3d44983502f9c9a26bc6f68da520b6227c00b8243217e3b7ca258ff31e8239246f38f539e963d4a8e8cded1f0a0ba46d290bf113e40bc8e85049a71a362c4d78ded236641246c5926318f6453a931cfbf235e39ec8dd933d1f72502c7c5938d1b1644e48d989af24c639347dc938d1b1626bc8dd8ded27063efc6c5938d05ba26bc8dd91911cba097c88553839fee358c0148e5d263622a423190bf0e9247349c15263a23e51c47d88f8124c6158c8a75049a09231ec8a7504985d242fc44f8f812015498e6f68749217e227c149926322ed3fde7268cdd1fee3a1273dd067271a362c4d791391bda41bc2118e7b26aa44e46c591bb20923efc83d91af1a6241bc77c8cc91e52050c06881592202408c7788cef2132481ca1d92bf1f164cd4996911f238235149538d6b24164b9c90752a79a8a34fc9084e7b85d242fc44f8f812016416c94791b3a73a397c8d950499f7e44e48119099237634c495c906f271a362c97c9334a47748ec43a90489a9741ec8d78d4b1a8e39eaa1dd07b02b234c477c8f29220233bc9038ef10286359c90992e92416352c94550679f7e41ec9aa91391b163be48dd8f29271a419c698943920de3ad46ef814302b244047788cef20ee0b849039201257e35bca1d9213254e4ba46a5920aa0cf46ec9aa913920f63f9483b902321323b9a75acf1f1e3a516488f82952659377e7df8ddea37746ec75a5245a48a43648a39066a0f336944148e4520f232d412192291fda3d3488a51bba71a4d546c5913902f64bcc88f91bb04863fb48d68c1128b146ee7c09346a367393487b8e431f8e43d29c6d355271a4fec8d991392802408c84c4d779c9a4c341ff535598e24d5272bc1090e72400272ece4d1cfa39747268e7d1ac6395c8a04e5da0fe39647424d1b863629246fa8f81209e418c1da92faa04b3934a0d8c311bb5394e39791791a433934773919d21823f24978876527f636944d782dd264d467672c8e5f21c53bde83d8fe5258e4d8c7dc8c711fca3bdc8ce890f202a3f7c99d90c11a42400c83d8c711f723f948328ef7233a3b9c48790151fbe4cec6f79099288637747e68e6d1ca6477ca398f2f19fa3e047e48fb11eda4b3c0cd83611b6934866908e5916925072690d08d20ca27849944e539fca31c423991dea33b39649ce94909def39640e68ef6a0cb41ec6748c131de241927efcfbf0c3e3f7a77bd39d29213cf66d991de9caf397c74253d39bd64f4a6e6cbcd1b9a1f3a7fbd0f51a1b4f247e35097a0461cbc7b38f61214a425c8214e4f9c9a003c72781dd1a1a47d29e6cd3b27993bfe7268e170ac6391425f890f133e47d2995cf7505da42b26ccce4d1ede3cfc70b91290d9626d49168f7325b539867ba9128a137426ca2c89e127f5416e6d289af07ae42ca7dec46520f54b865d2907aa0070d3c83d4ed392ee41ea7dfcc3720f546be0d0907aa6f30b0c83d525791c241ea884cda71b5241f2a2ed2e91e1d41ee83d945d21ed33e6918903aa3870f048d18dc5238551f62fd9446a7a34f446de92b4a34b085463d8bcca3a34a649e7902d1fa6363c9fd545da8ba0ed48e8907b234a066c8de90faa8bb51747ce4ee3a3561bcc81f545d98e23fa4831932509ae4134876872f22f24694a2e8ee328fa33e47e992991bde4bb46088fc8a88f3694a234cf99fd251740cd93fb1b4a37eca23547d83364c9426b904d21da1cbc8bc90c1253648c49fd8da51bf6511a771d45d03363fa48e8907b1d0a06e4771928f28fa4fec831932509ae4134876872f22f23f4c94c93f719f231c467891ab2182193499091ad1de2304c8f2910924ae0b849bc93aca8fb36946fd89af21655176a2e947d0336469467c8c7120c64c9426b904d21da1cbc8bc91d120f63a143268def235e0ee463851afa35e510c79489e11a723efc9768fc9253248bc769901320063f7c77192e1251e3ef483d90f71bde416c7304ee3a1ba2bdc7854fbf98e2278499284d7209a43b43979179218214149948ee727ee3f22a2ecc710772418c6fc945d18e246ac99284d7209a))) (q (q (ReplayFast.packedGroup 6 0x3f228d7cdef22ce3dbc81c912b20c60ed477f945e99d3423463883b9287227848ce941d1c8a38a46748d7f235e3b3c7b284231d5e4ca441c90e91eca187c6f78d3321ea4e846c492bd1f26050c5b48fc7215e0cec0a88fa118ae43fc8c151af9a463f247578ee69c534674a0e9015211a38a47d08beb235e2dac6418ff7292146be8468ecd1c8a3f7c6f78c71077227848ce91af21da3a040b09333076a2bd48318e3725da43a49a2946b1f023f341b090c4a68b3b9c9a28fc9261a4cea714d015211a38a45b58c831fee5242714cc71211a34cc7148ee7202a0ee47ef8f8526763f244f090c12652517c6fa925720c60ed497d4dd782c24ccc6eb90c4a68b3b9c6bf8fc926523b8c99d50759efe41d27c2cc7113c23f7c7c28d331c520ee49a28d7f26525164766819b1dc53b3649c945ea8b3467498690e89eaf11cc67e53459bf24674a2f8a4906363834454912b20c6400c00783b5268a3d5a7c2cd331c523e14a2c8f671ed24ca41dc8d7ea8b33b9c99d90c125e24ca47b6903b1f9138a66749117120242ba8d7cc7113c21cbc8bc91af1c524294a2c8f6d0772447a8d7c72f22f2430494d91dd18e227847578ee726524bc484c9023214a37e48d792571d9a3f22714d0c125363e147b38f69245e48c494c903b1f913b3676691dea4af2ce496791678636517a8d7cdf9233a22a4895800f20064ad46de903ea0070734056922ca12f48bc94c9099212e4ca267ac1f728bd39d63b28de91a8639d467a4e839ee63cfc7b78f7525b54f3679490a52799426e84d947f2149504630d90d8a58b338491351a1a33a517c82a941d25f724e497d52179c8a066c82b83fea6b7405483dd0ef00524f22726d45f259a1b2c8714e0d86363832a3fcfbf28fe4fea7dfd29b24624f8c5e092f0a8ff34c44f093290a0a3abc78892be9f4f4cec99e8ece99cf3bec697839f1e4a3b2c67392d928fe3e9a8b4cfbf22d143be72690eea433486483d4d139f7e344a7decfbd26b54c969929217283a3ee401491a121493a2e7df8e8a9a07393468153b3a76641ea804d00920f54fd69fa907a9ae33ef46b8533d9f7e4cf2a34ce4d28d24b14a0851e19d0647826d1d0031b4551fea3f907aa3233efc8c853939f7e4e4a8fdcfbd23f541de83b907a9d9b46bc7665457a8ae41ea673cce720f54e8672693a0a7734ee483d4ddda006377267eccfd20f551cea39907aa6234c4483d546ba8d641ea8f8ce4d23e1435e8d790d6a2b73efc8ad538b9c9a4e2a986ce4d261951c68d79470a89f3efca2754559c9a5152a1ccfbf2871501ea03907aa60b393498250619c9a4182a02cfbf2809485672692149b1339346c44f019e0241ea9dbce4d276d50b6726942ca71339349c44d439c9a350a888d003222150de7df9436a75b3efc9d65349a69241ea963d2c720f54e669cc907aa75f4ebc83d506ba0d641ea75dce4d1d75506e726941aa7c73efc9f153bda77a41ea9dad3b520f53f2e7268fcaa5b34b6483d5201a40241ea8c9d19323c144667df9118a18f3efc86351f59c9a47d28fbce4d23ed48b6726922ca60739349814ff39c9a3fca915ce4d245549ee726927aa4e339349384e239c9a388a8c0d18123c143d672690f4a417482c83d52e1a42e41ea903d20720f539f67268e7c9d373efc74d51c1a35e47026bad2e11ae93b2e8d78ecaa5833efc96052bf9f7e4afa95ecfbf257947267de91c8a5773efc95d52b99f7e4ae2746cfbd1d1946d680191b4a1cb4b848725379a6f2459a854d2e121513aae9708eaa9c573ef47154dad9f7a36b28b7d2e122dd42be92b90aea32b3934a349195147934467df907b1fca344468592bd257e056478050878212421a813ca39114e409c7ad8e289d6b393483d8fb721de4f240149008a52f3bb47789296a273184c59c91e8a90b26bca424e9183364bec74894469e133c1c7848d4a9b17400c7838f05236946ee43b94789ba3429488f538d9c9a1dd443b8e22a3c347849c650679c9a362487b4ee39bf239141ff8ee307694e369c68dbd20cd4e367df8e4d271a37446d290671f2646ec6c591391d6a26bca248f81271a37447f290672376362c89c90211f7e370c6e580751b4a37b44d7917722ea1c4c1218e25002e3b7c65a8f931d6a4f74a1393071baa447c69a92bb1bbe3ee49018fb907ae0f0486f859527fd480e94792031ee6358c725923724523fdc0f68e430e7e315a810d33520464262a24d2b9258234d488f90fd1e963dbca24902121ee43d473e80752831480e9018cb49ba34e348dd8d8b2272374488f906f082e419a837d06f1b4a4ff26e8d067227237447df91af271a46ec6c591391d6a419c7c98d3125763ee44d794711f623e048858fbf235e4d5489c8c1128b23e04a388fb12376419c7c9938d1b163ad469892b91f16377c95d89af1bda43dc8d9928f1b4a39347dc9177002e36dc6e993c91cf200a482d4dd39c9a43bc1e094269ba3105c83750679f7e46bc83d8e4d271a46ec9aa8d8b22723ad44d78ef91e5237b48338dd11ba6345c6cb8d611a6250e4a05933d10da3e2c7dc93fd223e51c46088f8119aa3ec4a2c9177240e005c1218d671b6e389425f90f723663f2c9e4928f21de3dc41e0932a9ac341ec6cb938d23764d546c591391d6a419c68b8e3f1ba23be47948fe519e23584824911f1a6a515c9038d51178a) (ReplayFast.packedGroup 6 0x4f5699892d1279e23f49ea52d1a79e31c496893cf266237dc0bd9401236650ac9c58e5d1ed64534007917524c95006998942b271605ec6fb93cf18e250046779299245e3bb4a4884d7216a027490c9201280e3eac8c981dd2062003c44c917524ca43dc73e8fcb1ef248da85ad3cf251e42d4998942b271605ec9e78e7d0bca1ce40848d1ea16b43dc39c90b4a85750ac8d993cf0b663e04805933103ba46cc0bd8df7196a090c7f692b32006385c8a752659b4a20a46c750b5a79e4cc40bd8df7216a090c7f6926503ba40c285ac5712881499665a933118be400c70b930aa8574a649178f27279e16cc9988df718e250046778eed2922135ca15928f013a4fd40559201280e4de47d591931f0e51f41b08739113e499486c8e391c8a458aa15d3cf0b664cc4a1590b5279e1ce46d293cf0b664cc40bd8df722ee090c7f69468a16b43dc7c0897102f637dc85a82431fda420aa15d3311c5b317c6a190f69c5318b4288922c9bab477ca2f8dd523793e264d78ded22ed37562398fb10a7233f47978e5ca6634cc482684d725323f4c9e7945f073a37549fd8f891fca31ec7148e2d0372279c668c61315ee148c668942a9c5b38b49e74f89a79e413426b8f8925324f3c638904d09ae477c4f0922f29224674a2f91311cba43a4a1690269f133e24a00502790263dc43ba93cf03720e7492190bd15ee409a898d131279e4a6463889e1245e413426b90251b6e38dc9e781b9073a524463889e7200239743ba940321e236ca812cf891dcd44c657a93cf253231c44f0922f209a135ca48919d21d23cbc7ab91b31f6244c42b19024a263413426b919d279e31c48468e2927de377477b9130a0033cbc7ab91b31f6230c48004dd5a79e4cc482684d72922517c6f691b31d9a3a42932cded0bf63694932947c9d733bc49cc5131a6c644c47e64f89a11a31c471490651fc93b767978f56a6634a649988edd1f1248ba76ed2991fa64f3c6388f6d1dba4fec75794009b6b22a47f08361203e36d47be8f79033642da7c4d3cf266240ac6388f8925a140ae4d790e6a05b518c91550e78eca36948738f4b05ba1d946f4947d1e7e32d49ab91f0a6634cc4816902b1d7240ac6d293cf0b6640b49988c7125323e04608922f0bf6184c14a8dd52156227c65a801704863b7c9838f53206a0a549e786130b6636942fd90ab002e3b7c7a99307196a227c6ea8b01102631c46f690d926ae48ac72487b32546296c8d990f729224a3c73e84d71bba464a81acfe51bda43649ab922b206a39243d992a29d733ae4a218fa9279e31c4a008ef119de4a647c09335279e31c466c8eb91f52500477890ed0e5e490483b908d09ae2c048c98955236a3cdc8ed5241a79e36946ea82950c2631c466c8f811f5250047788fe51bda4be49a39043196a005c99e943928163b7c846928f1a163d4c26b93571d0a49048c9818520f54cd691793351e3e48049bc8f871b8e4a6491793cf0b6650047a08fe527ea3d5444f90d92615371ea48928f09ae304c90c940723263f9437e8d311d36431c97e507ba0f63972920d1b51e6e476a815d0ed25323f4c9fd902b25323f4c9fd94012482371a815cfe52056429481d911ea05b4cc49e78c7121da4a648168ee1245e412c94c93cf205a3b84917933118e250047788cef18223ae4a218f55266a005c900906b1f56419c1b0926b138e3eca833d3f52326423426b504b9fca3d541218e2520964a6491793cf18e250047788cef1a624cd47a08f1f20824afc863928f20ce362466e92fb21f5412e8528c11223d3b8639c85b3052a457c770904aa05b43b494c8fd327f640b4a0092991fa649049fd502d9b8e3f9481590a52076447a6e3d2991fa64feca0090ed0e5e34f481d8eb8a4834f3c638929913c23abc7b1922ea6634f3c638940125323f4c99889e726024fec9208f631d5d490694c8fd3266249049e789e726024fec7f2940121da1cbc69e903b1d714cc694c8fd3245e4cc49fd93cf0e72371c58c92991fa64904917933127f636948168fe5279e31c4a008ef119de43b49e68ef9113e32d48ba923f1ff61c4c6088eb9288634c499a940524024f8c0ac8fab1f72481c86f8d2d02e238f43775331a79e27846385241a79e31c487692992482429488f9331279e43b492090a5223e2c6494c8fd315ee3c2c51c81d922ea462c81d5331982248ba920cb1925323f4c81593fb205a36949e785b328024a6439c904b23ae227c65a801724823f8476f93311e1648bc99a906b277a464c26b949126c646cc5a48ecd221540ae9e78c7128023bc4677902b0a0a445c9008251215d3d0694c922f279e31c4a008ef119de3c7c99a8d312082431c7fb502b9a7234dc8155035a1b2468c9158bd5206a3d047248de69a673fdc9474d23a12a52547079162a73b4674a488ecd273950d68ce90e8a057510c75c50b7a36643dc9478e7d258e3f2a7d9cded0e7217ec7d9947ca36f46dc72a90b69ba33c947908dd0a30b291c34490ad2252268c8c24e759cea35fa6d8cdb11b5e40aa70fca031c8a28c487f8e1f21c236cc3448595286943fe29c945e99d3502c7674e2998e24674714941d235e33a487f8f6b26760ee44f08d22a1ff4674a0e8e451bde38a4a2f85630a7243fc25f9055233a50747148c711d5e46bc67494011c9e4cec69950ff921e267c8714d338772)) (q (ReplayFast.packedGroup 6 0x4054779908d27de4d8ca488ff71f4239b4a2c8fb91a4243b46ee8ef719ca42347478eb927ea51ac6da8dc8a153178c55d8fbd1af642a26dacfcd189a38147b68db49a43426480a90230e5e42948bc8f211fbe34849608d8122de304c7298e8e9a430b846908e8e9ba34f3c84c8def233a50d49d090151de642349f794911fee51647dc90231ba24674a1a93a1202a3bcc84693ef26c639b473494911fee51647dc90ed24a243046bf933b1e4a34d4a1b8ddf1f261b046be8ecf1f7a3f341b0901f18e2375418e93a7095e3d3c72d5251a79e50d48ce93a1202a3bcc84693ef26c652447fb8fa128b23ee494d91dd24a2377477b8fdf23364cec7e48ce51a6d374639790a51ba245e47ef93ad21823f247c581bd05c234d497893291d1e377c9fd88fd0d8220a4a208e1b2085407e7ce8fcf0b82407c9ac4ce592023a3a69bcd3719da42bc1dc829919c949469e7919124a24cec7e44ddd9d9a37bc779908d1bba4fd49788e8f27f63a44a2f4ddd83364a6c8ee8ecd21da50d48ce93a1202a3bcc84693ef26c652447fb8fa11cda39a47258fb91bba466c9e98db107ee3f8c7e685e3157635d48548f8b131e42e47404fe386c2407c5808fe32175377676690ed1bde4674a1a93a1202a3bcc84693ef26c639b4734949118e237747e68dd515be407c91893fb1d22517a6eac19b20aa3752928d29b23ba3c9469791df28e60e7c6388d011d9649427d0ce6d1cd24e8477994591f723e847f693cf211a1b2480a83b520c61aa4653921b202a329c35486f1076a418c8468b5b1f4237bc7f090c126763c848c28ecd27f6477c79792d9073e35fc7fe935326b23b3c36092c09fc34f3c6f78ca70d523f84831916d253647748468b5b1f42461487493fb253642346388ddd1f9a4c849fa901f246145b6876872f1d9a45e48ef8f2f25b20e7c7e492ed1f39486e74090ed0e5e3b348bc91df1e5e4b646f7839f1f924bb47ce4fed9d9a46f4a2f50e9a33636c28c2cdef1fd236940628f8121653bcea0d94349eff3dfc77953159c823dfc048931528b54fa637893e923093bae84c8eeb1782342ca2190e91f994f4e94d92311f9d3406680920899cb33949694d119fca46446988f2f1f6e50d4a48935b1fee35349708d1124113bbe84c8f211e363b9482151b5a36a3bbc6e44d8f9bda36941eb85dd1b1d49468cd92d29deb3bd411f90e99e6e46d2751c74b1ed637ac0ee92b528c6226267cccf9251b41b46808cff251941b68ee906d09ae41347514fd3a90e4a6a836d06d1fa647748ce90e92536430499d89df24a23cf451d85d127a6003c7f6921b18e2148c8b691ed22ae36446088e74a7a7494479e919d21d23f4c83691dd2536430499d8d4327a549467e9906d23ba4a6c860933b233a43a46a18deb24a23a548ee929b1bd6392c4ef8d43233a4d3c6388d63229a003c82a8b09283a3b346bb4e959132420a928d1dd253641b4860933b1fa646748748deb1a8649449a78c711ac6477494d906d21824cec7e98deb13be3a526b1cf691ece455c6088d7ea4a32264841506da0da413426b919d21d249447e98d631f963cf42e88ea122ae2bdc58c89e71a32184c78581b91472428c85e83fb273a365268cd06d209a135c8ce8d1928393a865e093bc9a333f4c7ce83b520da413426b8d6322ca3cf26b1cd6320da413426b919d21d243d472a8fc71a32431c8ab8fd31d423f4c836904d09ae467487490f51caa3f1c68c90c722ae2bdc78591a114713a8690d8a390e262bdc2ca8b1913ce3a846e28f812345358e7e9859520da413426b8e4b1ac6477494d919d21d249447d7941d283634ec1da86f11f3a4c3c63891df28be51cc6c68d7e9a773f4c836904d09ae4674874941b24a233cc69d8ecd28b634aca2b91dea18f3c7c5e090c6a0db3a8c8ee5251a3ba49448368bc122ae3e2c7f28fd323ba4674874929b218245746b28f3d21de392c2ca82ed2866076446a8f812385457687a919d1f2a3f1c2e8807522ba46749ad8e2127f250728aecfa7142e45747ce8523221d45761da91652839494626b904d253643048bc90ed0e5d3a8e876872f22f2430494d506d9fca3f4c8ee940b20da3ee4751904d09ae4674874935b253643d486091791d9e1cbc20b92511fca4674874935b1f723594a1b915d1e7a35fc8d7921b259949467e385d102a250748b2833b24a20a4a751d1dd253643048bc90ed0e5d41b67f2940b1a623f4c8ee93e3257e455c78e8af7253643046bf8ecf1bd20c34996906d08c63e047514fd3a3ba3f4c94d8d2709ae46748749491211a0b846c49389233a43a46c482e1292243049cc90771e1a3c14638934925824afc836941d1fee34d423186c11afe3b3c8b39352a7133f946988f069a4f477494d90c122f21cbc82690ec9e0f4afc95e8f071e0a050c7fb80ef2402349c9704fd3a3ba3f4c99d91790e5e43b482684d7211a37ac8ce945f21d24e248ee929b266231ec291839d23d231c47788f27013a02ac60893791afe3e047c39323285d47a68ab91ad0c2606e47f691e8a66346747ce83b525f650729c4d0151ed6393c9c49055242e50727e9d0c125354a666f58f6716be3aa2a43d487218147166cf8d9d2389444e6268e052226490a9eacb6b1fed48d691a8cfaa13342649e7d3cf18e24f5494c8fd326624b447b493fb1d5e3b9aa43d48722f1) (ReplayFast.packedGroup 6 0x4d6c7f291df1f523c1c80a92c71f9a4d6c7f28f07202a4b1ca2f92fb0de23cf47d293629f9b3f342f18cb11b163cdca488c6327aa3ef47fb508da11a18bc4f384cb211e3f346588f372922155c7728ff71d9e200c99d81f31b593e967be8fa4a1af3c1c80a91df1e5e3ea4792839f2392435c84c935b1fca3c1c80a91df1e5e0e7c67e899926223c947d491c91ae238ac6a78ecd1c8a408c8ce862f09963f348c990ed211e1cbca1a9491128e43d47fb90431f8e00a49928f5f2885435e84693d529214d6e7d48ecd03364d6c9e791df28be3ea47838f3d202a33d497d83b52356435c783901523be3cbc792839f239235c46418ff72921435e7e494352922435c7908f1b21c5435e9ea91790e5e43b48268fa921ae3c1c80a8f2f1e7a47246d68d4522b63c1c79e901523223024871515b9fee4b844f280ef1f9a2c043a7915b211e4cec4a38dd0a6b7423431789e7099652449e7919d28be39147838f3d19ea3a14772935b233a3a1487a8f07202a477c797945f1c8a3cf41cf91b51ae247247fb8fc71ace307496c948b19b24d2a9adcfc926b6003c82a83ff116a37e460e90ef26754d6e9e7919d1d0a3c1c80a91df1e5e517c7228f3d19ea3f246bf91790e5e43b48268fcd211e3b3c99d90ef26b630749e4948b277235349708331076a34447478fe91b1e51fa767cee51e0e40548ef8f2f1e7a37e47678f3d1ebe1d5c75f4ecf9d9e251c7158dad1a923cdc6b49363225e3d444ef914c9dcb4f3c7838f3d202a33d47888f211e363c947e4933b1d9e1d5c75f50e3a6763746a3a8ecea7ab3c1c80a8c8327a9435e78390151e5e3cf467a90c11afe3c941cf90d723923b3c2d2947526753ef67de8803211d3c1e8ce8f071ba25072783d099279e33d478390e326763f248ef919d28be3b949048cc72182510c70f908d20ae1bf47e691dd1f5627949b18e4b28661bc497d941ca0af4674a0e945f20ae4bec57a8db721c238d47c08efea3bb4a6c8ee8fa910263bd46e48af925a5438e8718f6b1e7a4674a0e8e45033637e48aa83b5235645346de92b4a1c7415c79e8f6b21c61a24a2f88a7217a3e04921839d269d387e8ef8f81233a507482b8f3d28be17947228e1f1fce393275fce451bf2280c75f4f079e0e1794783919d283a43fc7228dd128be477c70f8e4d1c5e4154a4552e3a5c640a46674f07a33a507487f819b1e0e517c8de8f9d07693c1e8ce941d1e0e43048bc872f21da42347c08c7128be477c1ce8eff1f521bf47e68def0ac64e9277fd45f21fe490c07b90bd1bde389477f521781a23f92783d08d1e0e3624a1a4f079e0e42348ce941d21fe374490b8d2b1f16187c17081bd25e234948ac4d2b98e24674a0e90ff257e34ac69c8d311fca41dc9788cff28bd485e9e7919d283a43fc6e88cf51e3a3c547e48ecf1bde108c90b945f15ea158c1ce89b524e533fe74893fa9e0f42347478f071fca50d46c494912536477467f919d283a43fc9fa82e118264f4c9cc93af1ee23c347828db126924b046fd88291fee4d8c6c093a91f523aaa783d4351b1252446988e8f05c23c1a9c0d3e927c54a862828e8ea2f72c6426586a522f551664f088bb25a533d667a9459233a4a8483183b51bc65072950cde91f02413c5af945ea78f4d3c44c93c6a1c7517c87090ad0d963dd48714e059c0a4bb49e9534ba6960ed29f4cbc11d1d4ca637090aea36b34bc792820527dd3cde79b8ef52369456e6c4915b26514e9677a90ff1ba23eac4f293631c963dd49d24e41a7ea3ae46e4546fa8de3dbc7bb8df51c824d4c67d93e903a64a82a37cf6f1eee37d472090ad21a251bc453875327013bce7bb8e490f6617948685459a33a3744a0e4d01a04642628fcd1f9233a135c82690eca3f31cbc8bc5295a41243b4397520999fe45e48604cff999233fc904506da0da4a52663ccc722f24302834d1f920d1331e6638d009e7b46746e8941ca7df0e7c8e04dd19ba24fbc766819b1c8a0d8479e93cf28b23ee4779908d286a4e846e88fe51bde4fbc7d3939306c2066c766933b2536477480a8e711cde4f249978f2b1e5a1bc414992211ff6477ca2f8d4d19ce4b847e48fab16be45449268ae31c793cf679e8e691cda517c8de83b50de241549108ffb274e22c48a88da71b3a38f492c8f811bad4e4e80a94351e523c84877939328723a6c9e492f124123cb466790691df247f49728cd724153e9e6e88def1fca50d49d090151de64234a2c8fb921824cec7d38f2921de3a6c73893c9252a3b340cd8e4500ba3cb41da906326a6477c6bf8d4d19cd4fbe6e88fe5286a4e84779908d28b23ee49f790c122f24cec39790ef21da39549e48fcd13ca4edc6a691dea7df4f3c7dc94591de64234a1a93a11ba23f9480a949127de43b47e68ecd1e62405455d90ef1d36459a798d33b1e623c947778fc926a6418c1da92fb28bd3cc69e78abb1e62066c7668def2392477c8a7839f237a3f241da8b5f20c63e0482753efa132408c39790a51fbe456ca1c8e9b25e24ca48218e8f25f24fea8b3d3c92412477c4f28ef49ba337448b38def286a46749d090151de642349f7936329223fdc7d08e6d1cd251647dc8d21218245e499d872f1e4243b40cd90a91f9a0d84872901f1a36517a872d2c10d82360476790e51ec23ea47c092349a43405c6e891671f1e37bca1a919d2742)))) (q (q (q (ReplayFast.packedGroup 6 0x45c49da4db1a1da1cbc6d89179218136c66c6906d1cd2514c7f28ced21da397c68090a51b62336c757546f9ede383ca3c8ef311524a3ca3791b2a89b41b46d7944c99b73f94734814f04a243dc8c08e4522e24ed69e9873d276a3a3a757cd3920da3dbc7478eaf0a0a4b4c66d90aea8a7397c561906d21da1cbc8bc945321824262676d06d19e233b4749532999da34c47478eaf0a0a4ca49695453a6a64d3c4545099a1da1cbc6d890991d1d40762d9901ca53f4a7c0c28f3b28a6001a6c6d0ed0e5e36347ab91291cbe517c9fb89af21cd36368bc8fc91cfa396487d8d8d21ed370e6e182e8a52f397ca2190ed0e5e45e48608c71252e425c9fd545f9a823ec4a2f931f1f6235249ed531f8a464c7c89588a708c642fc45487651ede37a484f922b234a370ca0851a5a13e37348d28e2f1cc248b29edd31f20c60ed489588a71472378c9ed90ed0e5e45e4860904d2886186c98f88a90a463ffc00b90630abe118c6a090f71c6648ac86c839d212e12bc6dc924327f6410c6648fa90dfa4c84775940a999331c4664923124724d1c9fd545fa1da1cbc8bc8fc8a6374c6c7ff80171ea944a6894945f20d144a673e934c9eaf3d5c4d790ed0e5e45e48738fc89eaf43b43978f572252397c86890ed0e5e45e4a0e8fc89eaf45e47ab8fc8a7b72ce430993daa7ef43b439791791f9146e67b78ac323713d5e3b28f5727ee430c29191391cb239f41ce90fa9eaf37a472c8e7d18e23d5c876872f22f2430494d8c711cbe510c94b92ef27f53d5e7f292af26223d5c87d91931e263ccc0fb907f25da392c3e0925ea12f1d946f4929b18e243b439789e1212e3adc75490990a46118c2579410a5df47847b0909725de410a94bcd3121da1cbc8bc90c125364a5c9189321218e33bc82092fca25331c47f290691bd23dbc3b2945f1a824c447ab91931e263e049bd88a908c644ac85f88a70a46427ca2a922b215a44a46cc86cb11ce48dc916545f8eca3dbc6f48ea91152418c8dd83b5212a378c8d95069a1da1cbc8bc8fc8a1a34344a2190ed0e5e1d947b78de90a46350430d8ac31d5222a423190630abe0ed46f191b321ee38cc915839d2822490c25785e5208650e494750d1a1da1cbc8bc8fc8a7b73dc44098ac327b53dde7248f771ee2204c43b90d0a3c341b4757938b1d6d50763b28f6f1bd22b0c75488a920c651e41da90951bc646ca72fd0ed0e5e45e48608e5f283a3b2494d928d27a540166d29004a8ef3d5c9694d3d982234f2868c7b321a134f657c92d2a51b4a349714fd395f23044969504da09a3f4aa43d04d290e4c826d8d2951b61426684c904d1a794f3ea3b93cea33b46748f052d5a0d24b528f2d04d23c9510e82694432131513ea2793cea843508484c52e7a52a4b9a975d06925d5464ea2f9192a1db41348764fc99f924f3a8c0d45f23014b4e834929525a5410e8219098a5af4a5496b51ffa0d24a548ff5045a08a42629c5d29520d227849c54e69a09a4f3c876872f22f23f22a4bce69292d4e2e45d92d29c9f43dc71991629cbf4f3c826941d20da43b4397917921823f247b38fcea8b34c2c9478e171d093f3e834929525363f3c7649223246251646d84e599cb2397c8a053d3a09a43b439793d322f24302a0ed41d2716393a719d0f51cbe38cc7e34da3a8be3ea440986fd1b463ada832ceb7246241949fd538ba71645d495a529f9ef24a7a870d0ad21c23dd47bb922d0d9649ea95ad38b209a3e3c63890ed0e5e4ad47b49366a56b41340ee8deb21da1cbc95a800f1132115485e927720aa3ec47598d41282a148c7c78c711b3641347e98eb09b3748ac8e68d9b1b264d9c4099242a82b39f4a0a90f69d674134a4a92af1fa646ec93d8eb18a4631c46c28f8118223ac486c86132461393e9e7904d1bd650747d890ed0e5e148c0ee91791f923d9c3b2903908c644ac85f800f239a44547278db91cfa504487d4ecd936a02148c14da39b46464aa0ed41d271645d2a0ed41d27163b328bac17b2062003c8ba8f81268d3b3682690ed0e5e3b348bc90c09d9b3b3494d8eb3279e413494d8c711d9a3e3c876872f202a3be4a3b92af28ea32b422a8d731d453ace75992af1ed6512a759d45f18e236149888c111f02464c8758eb2a897148c0ee8deb256a003c93b944b195a36dc22a8899237649ec63d8775234a338475d8e2f1cc13be66978cf11df23c247ab4ea3a09a4f3c0ee90ed0e5e5254a3b8423095e460c4da8151232a3aec43b8ea299eb4c849fd4ecda7164134876872f1d9a45e48604ecda53640547668fe4a02b3da471b4ecda09a4f3c0ee8deb1f1e43b439792b5001e11547668d411f0251dc8efd2770a46108c25791cd21b249ea766d04d279e32b46b981dd21da1cbca3b8423095e460c9579495235626d40a8919522c647dc32c8ea2a55f39f49a6541da71650743b28f671bd6077495a800f22563e0495753d1801e3d9c6f893d0a83b41349e790ed0e5e45e47e44ef390ee3bca94ad04d252941a6834904da09a517e26b919da33a517ca0e4f079e4a08148e04e3799f24b8a818c1dd2061517ea2f92fb15ea38dc3788f071d9a4d3c1ce8f8124853c1e7838d4123bd3c1e9e78fa91d9a3c1c80a8cf528be477c797935b1fca435c7e48d7f22f24bec39783b521da46ac826908d279e33d486b8fc922f21cbc876904d1afe) (ReplayFast.packedGroup 6 0x4304638904d1fca43cc6c68f8f1cbe4f346088cf9257a363463890f3209a43b439791792182304467c8fe51a6a3c7468a8f8f1cbe4f347b88f3520764c843098cef1de250e46388ef119de34d43098f711fca3c7468a841725523e2c45791211a963e0490588131dfa468c8b59372a8734f3c8218f9b03723ec466c940b28724a7c7c58d0b2242464c6a591109e6b363463890f3209a43b439791792182304467c8f711fca34d478e8d151cbe4f34a2792bb267a446490b81592086470441c8f8108f240ec66a8cd719b23ec494f9321240e464c7bb82e11a16351488890951e6a3fda95ece5d1cfa4af481d93210c264fcc6388ef119de396473e8e5d08464aa4457928f21f63e0478053f3a79e410c7d8940b28723e2c87b928f27e63a5ca1e52bd9cfa36347f28d351e3a34548768e5f279a4aec90b8159238233549038d4526993c061ce89e719a144867bb88130372425476291a32366280c51c8def1c8a124c89052a99fca34d478e8d15286e4ae4900921702b235a48e09207242235149544cf999f23ada879ce5f2885363672f8d8d21e639a478092bd21da34048528fb926fe43b43979179218237cc79f8d01214a3dbc8f38f6f1be63ee49c093d314423c148618ac3259d479e6d291e71152118c89590631ffe471c85f8a39077e005c6d093d314423fac78a830d27c639cc6cf8da91b56442458e918c9b3f489c6cf90b320162cfc8cc8f731d113c566f98f6f21da340485291e71152418c23191c7217e3ee46d093d31442430c7c58fff002e3fac89583bf14721cbc8bc90c11e7e410c78a92ff2582464c7c98f79030a3cec96d91091d06373c9138d9f201602a47389198a6ff39f472c937f21ee515483183b5219643eaa2ace7d1cb24dfca2a8e591cfa43b4397917921823c7c9f492c121ee3f549a990430d823a3c9de92fca57b3c0483690ed1cbe43cc68090a51cd236347dc93cd289a33b469c90ed0e5e45e486092a1257e4af47888f151f26410c7548d3925424afc7818f11257a4ca474793af004648b2754cde9061a3aa44548ceb08c551569ef93d29b433dbc876872f22f243047dc8f1f27d24b047c98da11e3e43b4397917921824fa4960830d16be410c97f86c123263a3c9de8cdd28aa4a749154da19b42489c6d393651d06410c3608e8f277a33747e591e0a6273c7c9f492bea3cf2b0c8f34f059a623e2c3c392bf257a3c140a18e8f26264e646994ceba38e42fc9f1d3651b42489a916c159240d3c068768e5f21e634048528e691b1a3ee43978fe51a624cf478090ed1a0242949e68f6f245a3ee47b78fe5267a34c46f490ed0e5e45e482190c1061a4a849f192bf257a4f4c7478f031f2605640a18ceb275e481c6b78f8119ba36fc454846322562b0c4099479217e28e488491132456489c718914aa45b48b4a264f01a2f243048218f61245a513495092bf257a3a3c0ac814319d64ebc97e8d6f1e013b1e7638a21218744ac7ff90c31472005c6a9522d9b4a3ee47f2933d1a6237a479f90ed0e5e45e482190c1061a4e049e98ec7144222a4231912b1ffe430c8e390bf1472005c6a98f8b257a3e4c9b292271b3e452c8e68e71245a3dcc7358de4a1e73634879901d1b6143ce6c68fb91cbe43b43978fe521e64c7416e89af1b4a4c6ca21933d20863d8480690fd22563ffc1df80170bba46da98ed31d1cfa396481c8fd521ed40e698e90ed0e5e3ee47f28e5f28864cf48218f611a6245e48608e5920261d946f490391152118c8e38417095e460c73791411f8e050c95e8f8b265a3efc94b9463260543ce876872f22f23f2280ece5f203a39f472c90f31152418c1da8de91cb239f49bf90f7265e4bec8169140a48739bc7399182a7432f3c5a49140a1e737a49bf92eca03b4074a218c711ede3ee4876872f0eca4a24231912b238e28e4879942d2742490c59c86131c0e410c78a91b3251e41dca4393fb1a72187c95f52439ede31c48269289115243cc7199455274250b429190630abe118c30d9479236648ac947839d282241949218f871e3e3bb40de8fa926f1426e876909aa1e73dbc94488a90a4644ac51c8463217e471c3b28de91f7243b439790f31672184c7039043267a427c8b990f6a1e73dbc63892891152148c23190bf0eca37a47dc9453213e4782703c41723062c7470351e1a2e643daa29d0ed0e5e45e4860904d23c2514a8b9c90f133e48b2944c7651bd23aa26d8d0ed0e5e45e47e451b7a01646da98ecac31f723f9472f90ed28864cf439785231bd24c7423190bf238e22a47b787652086105c25791cd1d9a46ec91554539f7e4fea6c6cd8d1cd2514c6d88e7d1cb24dfc73e8e691be643dc9449063076a45ca944d0f71cd237cc79f8da522e639141da92891e96496c7c08eaea51337cc7c08cfa9d5f37cc827892b22154bfe8358e8ea3cf3dbc6f98f8119f5354e6a992ff23cd36c65618db1269e22a26d8cf6f1be620f467d53779f164fa49bb93d2a8a739a4a298e7d1cb236c47ea90f69b633634734906d1bd243b4a26872f22f243049c58e05269e22a2a29cd8d289a39a4a298fe519da36c456190ed1c6636347f28e691ede397c68090a51a724f347cd8eaf1a823bec6a792d5251243cc98891931ef246e4453912b268649ea757d0ed0e5e45e48608fe51d5e2d6c0a78251230251bc84a91b31c8a)) (q (ReplayFast.packedGroup 6 0x4b8468386c128b9487e8768e5f279a363484e92bd1f723c7469a92bb255e31c466a8cf102b2515a973d2bd1f72427499e90ed1cbe4f346c68f1d1a2a34d495d92af19aa33c4a2b8c3d19ae47046a3920b25ce4ba488c8d4f0e5e45e4860929b289e4b8c685921f2425335669a8f1d1a2a3f9490b815923823354903cd45240d4abe95790ed0e5e427495e8fb91b1a45e4860944f1f363a3c1708cf923b53e6e7cd923b285a204c770942d102631c46c6909d07723e0495e8fb921da1cbc8bc90c1289e3e2c9fd86132642468c17081d9237634b2a16cc7121da1cbc84e92bd1f7236348bc942d1fca430494d9135135e421aa16d2af21da1cbc84e92bd1f7236348bc90c1289e50b46c6909d1a6a43b472f93cd28a631c478e92bd1f72446495d8f9b1a6a3c74940542d9d1e0b848ed942d269933e6a16934c9a5b42547628a312365514e84e92bd1f72363478e8d35257643b4397933d208645e4860944f02b23e04a298d8d213a4af47dc8f1d1a6a4aec7c090ed0e5e45e48608f93289e3e2c68a8e5f279a31c421183b919aa481c6968cf925f2204c41c93fb2346148c9908a3903b22d3c170927524f23e0c8dd91df249638f47628dd904d626b43774cf9a13a363495e8fb91e3a34d495d8c711822108c7c090ed0e5e45e4860929b1f2633e491889af1eaa37b4257889f196a42fc86c91bb239a4c0aa29d2a12112513284ece5f28854af695e909d1f02422284ed06d1b1a51341dc829925a551de69a8f1d1d9651da945d28b1e86354496a50f385320ee496952bd98e24af46788d8d21e634d48768e5f279a4274a2989af1bda388c6a094571a2e1ce42fd9447113e090c7128e39217e31ec6e190d89c733fcc71d8e391c66315c87b4e239c463dc49574e23a55e4274a2989af209a4af46c690f31f3648ec843538d8bf637b4a23889f217e090c6a08da523824c447c69193213e143c37e938d1c4638c4a3350878bf637b4a238cb52376227c85f82431b4a34d478e8c7123824b8c7c69077213e3b14711938d0bca421aa29d09d1b1a43cc69a90ed1cbe4f3463892bd19e23c74a2994570e723be484e8d8d18e2514c95e8d3d102641548af4d3d9b1a31c4a29906d257a34f48798cd9213a413475b85b320ee483c6a38da31f621ce46d285fb221643dc7538e3323ae395c1ce91629df339f472c90fb1df23ec487b8dfb0ae226bc0ac856325723e2c8b0520f9df231c2a29cc711b1a154c95794531b1a43cc95e8d351a2a43b472f93cd18e233c484e87390e5e3c747c78ded135e4d3469f920f292a48ec6c4947123824f3c8ed92d719ae09cc7b284af0bca04247dd9269240e227c1218f131a5a43649c6933722c5514e6c690f3257a34d48768e5f279a31c478e92bb22324a0668a8cf124763d0c8e08d51187a481a84ed0ed1b1a43cc69a8e5f279a31c495e8cf1213a4a04a298f771a82515c68b92eb24a643b43979179218231c467890dd1f1650dc81d8cd7264248446b49200a1bb204c0dc8c7121da1cbc8bc90c1209a40ec99086130a4641dc8d18a39169e437493b8eb10bee49ec98592931c7638cc6e580a91bde43da929ce7d1cb243ec87b856318f64bec6f783b524a6148c2874f77a8a64abc7b8cf7103723ddc4099095236639146f7819b09260ffc99b83b51eb64374309907ca8a7413471b8d8ca50343b46c690f31a6a397c9e68c71257a33c49408c71209a363495e94531ee250f440981b920aa184c83e91a31e763e2c8c9906b205240eaa1ecd8d18e2154ca2990ed0e5e42748798d8d1a2a397c9e68c71269a36248ed83c1292a34fc7b88f1d1f1e48ec0dc9471279e4b5c66b883924162bdca1e8f1325ea10549c690aca503397473e8e5925024abca2b90fb03720e746c68d351e3a056463d8ddf251e279c66852819b1a413471b505590263dc451c81d9082a41549408ef91f62438471d8e391c66522c87b5453a09a38dc6c64f439a7e484284ecd8d21e634d495e8f1d25763e4c84e90f31b1a34d478e92bb1f2643b4397944f1f16344c6388e5f279a4af46788f431cbe31c487992bd21da1cbc99e90431eca514c6c68f1d223234d495d9179218234549e68cf101a205648e092071f0240ec66b8fb11aa24c849098ff7102641dc9748f0f251e3c4c8174f43a26a3d0c6a7945725d649fc82186c125c247fa7a1d0ed0e5e513c7c58d351e3a4aec7b88f9303723ddc93f9095208646cc360819b09263d0c7fb509d9cfa42748768d8d1a6a3c7495d8c7119e2345472f93cd22324bf46a88159240d427687b8d8d18e237bc72c8e7d21e634d48768e5f279a4af467892af28ae43ec68b856318f64bec84e890aa5c3342c9088f3325c13d0e7a193b9232544d66c690ed0e5e513c8268c111d6e48c489a527f90723d9440981b91eee468c51c81d9082a415493f8ecd245638ec71990f70336124c6ed52bda57a4d7c95e9301257a43b43978c71209a36348798e5f279a33bc6388c111b1933be75b923119de3bc47c492a9115e3cd487b91b31c6648549474f8998e233bc69a8da5135e3f9478e8d15289e4aec99e8f8b05c2485c0ac90432382481c7b284af1f0235147c491db269a227c65a8ef31c664364981535f9cfa396487b935f29054c064099300a5f33f94876872f267a4be48214f358926520a90ac5e524294af6876872f22f2) (ReplayFast.packedGroup 6 0x405c58c90611f5218bc8048dad233a200c6864ffda0d643da742d16928993ede7e48fcf1f6e3f927e4d0ed0e5e45e47e44f3f9f9e3cfc7428ffd269e22a279fd0ed0e5e45e47e44e859d0a3cfc7198ffd254237cc7b68e851e7e4a847fa941b19f53fd67fa8ffd25423f94876872f22f2430472493f51d893db69e98f6d14424b3c706843523293cfe8d990951c1e393a724ce491b4a37cc79f883d0bf600bc8d487b3209e3d2c7a89189254647bc121913a9d0b3ff4742934f11513a167fa8fe51d0a51649508ffd21ee5254876872f22f243046f993f527a628847ea92cea7eb4fd47474e85a54243dc6f98e8520c60ed48b2949520c641745a491f69d0b52547fa92a11ffa43dc876872f22f243047f28e851be610d49ef93d327d24bfc8c9931526a22f3c5a491f49d0b3a1484a4ffda0564a82835c02903e63432950cff51fca397c9508e5f20d63ee42d2802903e6337468690f728b237d482e8ffca0d731c47fa8fe521da1cbc9a68e3322f2430483b8de920d63ff46a891daa0d746cc84a8e0f1c9d4a86a268de922d23ee42d2802903e6337468690f728b243b4397917921823a3c950906b23261ad46f1931506c21bc457a917b24553546a0d905ca0133f946768f291cbe40246a8948723fe4fec9758d391a5142fe6fa8c711fca43b4397917921821d947fe846320c642fc1da8523213e41dca2c905d22ca2d2475d50779cbe41dc7ef8cf49ffb37d435a92eca62b10d498a4ff59fea3ff46f98e5f232234c47dc85a50052343466e90f728b241749a990ed0e5e45e482190c1281636946f993e926ee4f4c65a8d031eda383491553539faa4d4a67dce451b4a37cc79f883d0d6a378c67d8eaf076a3d2c92d4d319be634c472f8f2121da1cbc99e92bf20863e2c8bc8f61061a43049c08ec727a53fd67fe82dd1cbe46443b289af1b4a3fd40148d0d19ba43dca4290fa9feb34c472f8f2121da1cbc99e92bf20863e2c7b08ff4a0bb280c72288a920c60ed482e945b18ae389c9154ffd9cbe46448368fb7289a45a47dc80291a1a43dc35a8f951bd2378c1da90631ffa4d4c9e990990e7a33a486051699cbe43b4397916922f2430275ace5f1a7e4d3475a91fe9f6f397c8c887651f6e16940148d0d21ee516472286b51f72406a7dbc7651bd2186c6988e5f1e423edc876872f1d164cf495f8f931f16410c7b0943f08c63ffc8e392470a4612bc8c19411249247ac73b89c72591375e6eb8cb51a064a44912946320ea4b0a7e7cfcf26f639a4a218f3f1cbe3f947db8dfd1be23d9c9e892f3107a48849428e2d1c2e2d7c94c91f1115247148019227292e42da910d2f324414f469e88e3b272e44ac6c24e3ba89a38ec94c934f115138ee6f88e4f261a39140cd86b521f638ec8fc805d21820ed48318e04a7a33f947b38df127a24f1a910cf671be24f1a9bdce692886405c9bd92211d923d9c9114ec9a6f64884764906d289a4f4c84889e125a54a1641e8f671be2393c98686b50ae24a1487d8cfb1c76440a9e8cdf11cbe31c49e88edd22563ec48cb50f59c5a4a3ca2c930d23654dee7b38df126f64f1a686cd0d21e94dee7b38df127a244ac7c0937a9f9f3f3c6c18fcf2716510c6c2912b25114e2e876872f22f23f226c1ce6921da34048528fe51b0637ac7b390ed0e5e45e4860938b2352425441e8f3f246a36946fe8deb11523ffc9ab80171c524e7c7628f8b065a39047475235a532453a6c1d0ed1a02360c85253e7a61a4d328d4c83d0bf63694707802f0f6646a49f3923508c63ffc52a923d002e4fac7cc538ba89a41b49c58ec927a53816836938b1c09360e6f58f67278d36169e8800f1ece37c46c28d83251222a4231876503ba148c85f92c5222a47347388db91ff6186c9224fcf9f9e405c97b4fcf9f9e39a28d4c02f23514246a2688bb27a53f3e83690ed1a024294397917921823d9c7e74e0d96be38329f3c7b3005e17ec41e93e69ff7073405691f4a5133d9c94452f7a5ee43b4397917928863f24910c7651ece37ac30d93971152118c895906324423fec91290bf001e07742919091239a4c146dc9411228e3fcc71e8e490f6600bc7bf9463258647dc1478e7119a540c66f5947d1fb640c297bd0ed0e5e45e4a218fc927a21d948958f8125ed397e876872f1cbe4f346c692bd1f72427478e8d35289e4aec689917921824abc6848c711a2e335472e8e7d19e2515c9d08d8d255e43b472f93cd257a3ee484e872f289e3c7469a92bb22f243046848c711a2e396473e90fb073a3354678945720264cf488c92e7187a410c7e391c11ec620e40428e711cde490c7d8925523e54e8697590f723fe4e84170928e9a133c7469a92bb1a2a3a3c6848d071a16353c78e8d352576345499e9119240e515c61e91c11a8e482c90992951f89484e9749212a40f345490b8159240e47026a7cfe51a9e515c96a92eb250e4b846a286c11a8e3b2c95b91c09a2f345c4098ee1255e41b48768e5f279a363484e92bd1f723c7469a92bb18e233546a78cf11a2a487c96a928728ae4bac662872f289e51dc6a38d45290e40eaa3bcd351e3a51dc8e08f33256e1b049084d17a1da397c9e68d8d213a4af47dc8f1d1a6a4aec9578c7119aa33c4a2b921f25d6353c68a92d50e5e45e468b8c1121824a6ca2791351d6e26bc9708d07271a1b046a3945c9a8b))) (q (q (ReplayFast.packedGroup 5 0x476ca0d945b24ce0a4c7589194a89b43cca264eb5a69a3ad48358d12a2d3510c7fe91692886397c7e48d351ffa3a2c7928c711b4a470490b94731a4545a68b4944c9ffb510c7fe8e5ea887510ca2390ed1a0242946bb8fb91f921cbc80293d326d64a32a23d443288e31c4a218fc91cbe3e3ca398d22a887510c8d58d771bd645247e48c711cbe51cc7dc8fa903363b8c8268e36a29335dc6f58fb91cbe3f248a4839f202937ae7dc8deb1f02148c78386f3207e184c22a90d91c9d3c1e7e4904d1c6d35de8768d771e0e35dca238dec9e0f34048528f0728e23f2472f8d2f1ed20cb41fb900520b24f9c00b839f26223b7c8c791929a5f43b4397936b1f924a349e95471a1da1cbc9b58fc91cbe51c41cf93e7200a4a349e94f07a0da3c1c6978dd71cbe3f2479290ed0e5e369487b8d231c9e3cbc67e93111d1a25844cc8ca723264ecc6868fcb1af235ec6048f7d0f82410c94a8ed31d49410e8219421208a460443393d3018a19dc8fd8dcd21ea48dc3154f079bae397c7e494731a4534be6eb8e5f1f9241b46978da51e0e4b4ca398d229baf51c46d2cfc91cbe0e7c69154719fca3f2483690ed0e5e3f4ca38942127a539164148e451b4a37ec39c947d14b61ecc6eb5447a88637ec4149447196a26bc6fe903102f607748018e3f20f137b66bb8f8f18e23f2472f94731a453e3e7e48f8f1cbe43b43978fe5135e37b439c947d113e46cc7278e0f21b24254257839f279d35de6bb902b2392420c9869442a1073f2463891c91cbe51cc9a64d779aee51328d5d44d1aef3f24836829907724b4a986cc711f92397ca398def261a34fc8268e451f52066c6bb8ee3076a46ac8418d0523b647fc832809d1d713ea6a4a893914b646528e4d02b1cbe3f2479291491e5e0e7c8e48fa91f0240ec8f29425209a38da8a4cfc90336510c826934d261a40547d88ee31c6d4056876872f209a3f247f2819b1c8a3e3c9e790151f0238dc8a486f3224540ae81591ad288540aea268fc920da0a641dc92d29a4746cc69151ada09a393c7e48e37235a3ac422a4fc99f9240ac7e7883d211140ae7e7902b1f913f3e7e48e5f1f9e4a3c7428fb90b4a00a40f9906b28b2337487d8fd516be37d482e8f81209d3a167e78e85251e3cfc72f8c711f6e3b747d890bf1c663f246fa8f3f1a824bb4454906324560ed497d50bfa51e3f247e790bf18e23edc7e4928f1bea3f3c7ca90ed0e5e4cf482191792182426c83b8f3928b14a3e7e78e5f1ffa3f3c7428fcf21da1cbc63890f72366393c8bc90c11f6e41dc947839d1cbe3cfc7db8fc91bd231c476e8fb125da34148318f811c663cbc77d8fcf1e42) (ReplayFast.packedGroup 4 0xe7c8bc90c1292a3694a268e8f1d36476c6fd941b26993ff68e0944d1f92510c69a8f291a2a397c876872f1ffa33c47e494431a6a397c792919128e63ad28c8ce5f288646447fe91c1289a3f248368e8b1f721694014906b19ba51646fd8fd327a53a2e7fe91c1289a3f24a218d351e52397c876872f289e3a2c7c58cd522f23ea48608f811d1e4f8474d934d2836476a678cfe528e633c4a4a928b22f24d349309437283e43049f491db27a6506c6fdcdfb07ee3fac3c393e1002e340c49c9270a383513439c91c10ae237eca2190ed0e5e3f2472f8c7128fa51cc9a6906b289e3e2ca20889f1f5252547488ff2a8fb51348e08dfb28863ca47e48e5f20da3f94a3e9191002e090c71292fb229e3504797927119ce353466e514fa38251346fd947d0486389497d914f292a391484a51c198e23ff67e494431a6a397c7928ffd1b4a3a2c8e0921728e6348a7f9ce451fe551367e4906d289a31c48b48fc9288634d47948e5f1a2a33b46388fc9288634d472f8f2519ae51cc75a4cd79cbe510c8c88c711f9234d47948f251a2a3e0466b8f0727de3f24a218d351cbe3c947c692172576377c014906b19ba43ec7809458a7df4fbc69f934d1e8641ac796933d25ae482a676cfe519da51cc6f7949525163ea4930934d209a356ca1b941f1f96)) (q (ReplayFast.packedGroup 2 0x4b4c765839f1b4a52548bc90c125363a6c7f28fb11f7216940f991db251637ec67992e29f6341b4876872f1cbe3f24a218d351e4a3ff49698ecb073e45e48608da51f624704a26944f26263e2c74793d305c20fdc8ed93e128364d3274dd06d23823f247fe92d315f24f4ca2190ed0e5e397c69a8f251d96) (ReplayFast.packedGroup 0 0x51347e494431a6a3ca472f8f251a2a41b4876872f1ffa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2200040080049000000000010440040000040400000400000200 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2200040080049000000000010440040000040400000400000200 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
    exact Bool.eq_false_iff.mpr (fun a => (j6.mp) (eq.mp a))
  have b45 : plus l z d 45 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 45 = true ↔ _s 44 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 44 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j13.mp) (eq.mp a))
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
  have b56 : plus l z d 56 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 56 = true ↔ _s 55 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 55 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j14.mp) (eq.mp a))
  have b78 : plus l z d 78 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 78 = true ↔ _s 13 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 13 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j11.mp) (eq.mp a))
  have b79 : plus l z d 79 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 79 = true ↔ _s 14 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 14 1) = true ↔ _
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
  exact peel_all [9,34,58,66,90,102,106,112,156,159,162,175,186,201,205] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b29,b33,b45,b51,b53,b56,b78,b79,b81,b87,b93,b100,b102]) rfl
