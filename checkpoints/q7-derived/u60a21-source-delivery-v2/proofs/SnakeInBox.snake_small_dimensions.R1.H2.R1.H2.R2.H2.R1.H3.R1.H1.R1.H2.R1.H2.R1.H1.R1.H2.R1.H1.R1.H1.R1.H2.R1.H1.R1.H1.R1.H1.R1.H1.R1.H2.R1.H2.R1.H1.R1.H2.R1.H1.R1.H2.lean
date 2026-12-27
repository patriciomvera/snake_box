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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 55417431)) (leaf 4325725)) (.fork (.fork (leaf 4391269) (leaf 454113813233)) (leaf 26939175854089))) (.fork (.fork (.fork (leaf 95115071037477) (leaf 53332555735117)) (leaf 56171187)) (.fork (.fork (leaf 688339998553290462583100424198) (leaf 118207768879239)) (leaf 1208304440598833875863278518376)))) (.fork (.fork (.fork (.fork (leaf 4276549) (leaf 69825498701903)) (leaf 35737416605737)) (.fork (.fork (leaf 42334217707533) (leaf 23641312026627)) (leaf 1064700371882249584611865968782))) (.fork (.fork (.fork (leaf 55450203) (leaf 52642485)) (leaf 123709622509769)) (.fork (leaf 118208171548823) (leaf 931005867666333557036501631032))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 66528440148023)) (leaf 1267728283084202655529647472768)) (.fork (.fork (leaf 31339772813353) (leaf 136904835915945)) (leaf 1129071441495734758279361364040))) (.fork (.fork (.fork (leaf 4538837) (leaf 861672761804897222335639683100)) (leaf 4325661)) (.fork (.fork (leaf 53823291506) (leaf 53975463)) (leaf 4358465)))) (.fork (.fork (.fork (.fork (leaf 127007486173319) (leaf 119310501748873)) (leaf 4497955)) (.fork (.fork (leaf 4391239) (leaf 4260167)) (leaf 4538755))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 127008828350631)) (leaf 579)) (.fork (leaf 655) (leaf 58384765))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 24] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 27, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 14, 110] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 115, 67] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 100, 108] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [8] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 59929625501773) (leaf 5014111)) (leaf 1059748007188411278803332268172)) (.fork (.fork (leaf 136901614280873) (leaf 461630923525)) (leaf 135805190037671))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 7147429601283)) (leaf 1005271996146377638875499642902)) (.fork (.fork (leaf 56187573) (leaf 1105924)) (leaf 66524279119913)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 141302345490641)) (leaf 668530540958600925356459376646)) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 1010224360840251973481320742936)) (leaf 4391255))) (.fork (.fork (.fork (leaf 4456857) (leaf 443375084243)) (leaf 4399639)) (.fork (leaf 53331750035473) (leaf 4260175))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 4243755)) (leaf 103915460059181)) (.fork (.fork (leaf 7194383321030331514884) (leaf 1109271653573455062323789299776)) (leaf 4268551))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 58384753)) (leaf 4358525)) (.fork (.fork (leaf 4456905) (leaf 4456849)) (leaf 4243789)))) (.fork (.fork (.fork (.fork (leaf 38118957065) (leaf 4309289)) (leaf 4440531)) (.fork (.fork (leaf 464852542219) (leaf 120406926254107)) (leaf 14844413698051))) (.fork (.fork (.fork (leaf 129207851573347) (leaf 87421577420827)) (leaf 4596271)) (.fork (leaf 55073325) (leaf 139104127590573))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 54] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 67, 91, 107, 11] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 19 8 (by decide)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 104, 128] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 22 44 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 4334095)) (leaf 70926889525345)) (.fork (.fork (leaf 138003407790235) (leaf 130306155323469)) (leaf 140204444672231))) (.fork (.fork (.fork (leaf 601) (leaf 140200686117023)) (leaf 58006419)) (.fork (.fork (leaf 911196409186092210184164016208) (leaf 4276569)) (leaf 475322802985)))) (.fork (.fork (.fork (.fork (leaf 112706183602189) (leaf 131404458745903)) (leaf 135805189939383)) (.fork (.fork (leaf 105014032031895) (leaf 112707257475149)) (leaf 5218911))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 70926621089889)) (leaf 1188499817268446144018875940960)) (.fork (leaf 4506031) (leaf 4407751))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522399) (leaf 4505987)) (leaf 80814775779332)) (.fork (.fork (leaf 107211712913411) (leaf 123708011454617)) (leaf 4522465))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 1109252612881106658073752371264)) (leaf 4588001)) (.fork (.fork (leaf 57613155) (leaf 109410601984131)) (leaf 70927023825007)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 4342045)) (leaf 4210987)) (.fork (.fork (leaf 4587981) (leaf 61029271330831)) (leaf 58384727))) (.fork (.fork (.fork (leaf 123708011454609) (leaf 123705863954585)) (leaf 95111044505643)) (.fork (leaf 101716972740661) (leaf 97318524526737))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(incC true 29 59 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [115, 107, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩,(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [47, 55, 7] (by decide)) (by decide +kernel))⟩,(endC h 42 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 1124119076801887445271303995462)) (leaf 35737953558581)) (.fork (.fork (leaf 53017886822) (leaf 58219437)) (leaf 53582199))) (.fork (.fork (.fork (leaf 727958917284660587363893002246) (leaf 132506789388489)) (leaf 1138976170883411369896697167948)) (.fork (.fork (leaf 4235779) (leaf 1262776220732490710621275799678)) (leaf 4555265)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 96210421899279)) (leaf 827006209981051255601953816590)) (.fork (.fork (leaf 4489679) (leaf 53331750412305)) (leaf 43488321625))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 846815668756377456688769843222)) (leaf 653)) (.fork (leaf 11545476112387) (leaf 4456897))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 70926889607277)) (leaf 615)) (.fork (.fork (leaf 130303739125805) (leaf 58384737)) (leaf 110510650499207))) (.fork (.fork (.fork (leaf 58384681) (leaf 802244385921482852506127581188)) (leaf 110512261111943)) (.fork (leaf 137997098901619) (leaf 4571545)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 135805324288227)) (leaf 965653078595662189055595044870)) (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 737863646672391243276268879882)) (leaf 467805692693))) (.fork (.fork (.fork (leaf 4571561) (leaf 141303956299993)) (leaf 91819355463811)) (.fork (leaf 140204713140347) (leaf 58384657))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(monoC true 5 3 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 23, 3, 51, 83] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 2, 98] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 767577834835439091427274178582)) (leaf 51132727140365)) (.fork (.fork (leaf 4538769) (leaf 767577834835439091427274276902)) (leaf 69823350956087))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 4374811)) (leaf 123710025179297)) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 437468783299)) (leaf 681)))) (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 53328528793617)) (leaf 5014110)) (.fork (.fork (leaf 92918464454791) (leaf 4505991)) (leaf 119311441764553))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 57072417)) (leaf 4473241)) (.fork (leaf 110511187435657) (leaf 37933755179011))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 4440499)) (leaf 1129071441495703231432567619656)) (.fork (.fork (leaf 88521357598865) (leaf 30239724216359)) (leaf 14844816416771))) (.fork (.fork (.fork (leaf 455724622579) (leaf 4506059)) (leaf 45631544647683)) (.fork (.fork (leaf 122609976598687) (leaf 4243805)) (leaf 58384695)))) (.fork (.fork (.fork (.fork (leaf 4588007) (leaf 13745036271621)) (leaf 46732801122309)) (.fork (.fork (leaf 647) (leaf 140202699514015)) (leaf 55024167))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 66524279136309)) (leaf 56892171)) (.fork (leaf 473577759523) (leaf 64328208916533))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 6] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 80] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,(endC h 26 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 125906229502117)) (leaf 100615985488007)) (.fork (.fork (leaf 846815668756404478286534066198) (leaf 4538831)) (leaf 53332690051153))) (.fork (.fork (.fork (leaf 4227425) (leaf 70927023743041)) (leaf 35737953542169)) (.fork (.fork (leaf 443643552467) (leaf 931005867666333557036501762104)) (leaf 61028197523471)))) (.fork (.fork (.fork (.fork (leaf 44532435656713) (leaf 4571553)) (leaf 70926620696633)) (.fork (.fork (leaf 42686259806) (leaf 46173003905)) (leaf 136904835915977))) (.fork (.fork (.fork (leaf 141302345441441) (leaf 4489633)) (leaf 85214231765019)) (.fork (leaf 931005867408065628105368862776) (leaf 39192829977))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 226)) (leaf 4309317)) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 55040553)) (leaf 24740957888517))) (.fork (.fork (.fork (leaf 4563499) (leaf 119311441764563)) (leaf 87421443301511)) (.fork (.fork (leaf 29138736029701) (leaf 4555257)) (leaf 136903762043081)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 95118829920301)) (leaf 55253571)) (.fork (.fork (leaf 127008828317795) (leaf 47380054034)) (leaf 53002939))) (.fork (.fork (.fork (leaf 4424185) (leaf 4227369)) (leaf 4260105)) (.fork (leaf 58384761) (leaf 4456929))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 8 16 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [35, 55, 7] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 40] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [28, 32, 60, 64] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [108, 128, 80] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(incC true 2 4 1 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 1 (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 26941055115281)) (leaf 665)) (.fork (.fork (leaf 57056031) (leaf 62126769446957)) (leaf 4473301))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 931005867666333557035696324664)) (leaf 69827243532351)) (.fork (.fork (leaf 141304358969569) (leaf 51129505521691)) (leaf 4211015)))) (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 62129722662957)) (leaf 4276567)) (.fork (.fork (leaf 141304224751841) (leaf 62125695688749)) (leaf 62128917192781))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 44531361898505)) (leaf 62128917192777)) (.fork (leaf 76425118900227) (leaf 106115288703145))))) (.fork (.fork (.fork (.fork (.fork (leaf 1267728283010415679234809266304) (leaf 59930430972003)) (leaf 114912858284177)) (.fork (.fork (leaf 130307497500845) (leaf 34636696870927)) (leaf 72018749874179))) (.fork (.fork (.fork (leaf 470893077275) (leaf 451026428647)) (leaf 58384685)) (.fork (.fork (leaf 4522497) (leaf 4489665)) (leaf 110512261177481)))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 4211043)) (leaf 58384717)) (.fork (.fork (leaf 57662313) (leaf 53332555702301)) (leaf 68727732084845))) (.fork (.fork (.fork (leaf 4440523) (leaf 119311307448473)) (leaf 250)) (.fork (leaf 4424129) (leaf 51129237069837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 40] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 6, 46] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 43354087511)) (leaf 68727329169461)) (.fork (.fork (leaf 55614063) (leaf 96211495673871)) (leaf 106114751766697))) (.fork (.fork (.fork (leaf 4522401) (leaf 43891023967)) (leaf 53332555767885)) (.fork (.fork (leaf 4211071) (leaf 106115288703129)) (leaf 56711925)))) (.fork (.fork (.fork (.fork (leaf 4260183) (leaf 43433863553039)) (leaf 4407731)) (.fork (.fork (leaf 4334095) (leaf 4555261)) (leaf 123705863905425))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 69827243663455)) (leaf 134705544077493)) (.fork (leaf 85214097530891) (leaf 451160662759))))) (.fork (.fork (.fork (.fork (.fork (leaf 121510599237829) (leaf 116008879808643)) (leaf 4309361)) (.fork (.fork (leaf 4276503) (leaf 97318389293101)) (leaf 4391281))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 4276489)) (leaf 822024830477183337389646970892)) (.fork (leaf 1158785629363652716749034520660) (leaf 70922862583841)))) (.fork (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 4440541)) (leaf 57088803)) (.fork (.fork (leaf 140204578660475) (leaf 34637770743847)) (leaf 26941189365777))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 4358445)) (leaf 4210991)) (.fork (leaf 4473315) (leaf 4227453))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(monoC true 22 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 4555189)) (leaf 4276533)) (.fork (.fork (leaf 55531042021381) (leaf 866625127531766708720460546078)) (leaf 871577492225609516479488393296))) (.fork (.fork (.fork (leaf 4391291) (leaf 4489647)) (leaf 45501833335)) (.fork (.fork (leaf 50601672770) (leaf 633)) (leaf 460288582399)))) (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 4407687)) (leaf 1010224360840251973481320841240)) (.fork (.fork (leaf 623) (leaf 69825364418639)) (leaf 141304224751809))) (.fork (.fork (.fork (leaf 42145980485) (leaf 911196409186092210183895384112)) (leaf 66527500640329)) (.fork (leaf 631) (leaf 127005875364007))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 139104933028021)) (leaf 80823433846787)) (.fork (.fork (leaf 53565813) (leaf 649)) (leaf 87421577486363))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 762606125262424593148619816980)) (leaf 906244044492244896076461097006)) (.fork (.fork (leaf 641) (leaf 473711993635)) (leaf 4374825)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 1138976170883411369896697168012)) (leaf 4391279)) (.fork (.fork (leaf 4522423) (leaf 643)) (leaf 57731139264581))) (.fork (.fork (.fork (leaf 70925010280529) (leaf 55630449)) (leaf 4596271)) (.fork (leaf 53959077) (leaf 70925010083873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43, 63, 15, 111] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 19 38 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 55 [53, 51, 63, 39, 23, 119] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 4456911)) (leaf 69827243729007)) (.fork (.fork (leaf 44964896879) (leaf 2163392811492445440261135065858036871672676356)) (leaf 25839664226311))) (.fork (.fork (.fork (leaf 119307817394325) (leaf 140204578824415)) (leaf 1084509830362490931464203714614)) (.fork (.fork (leaf 45636067449) (leaf 54499815)) (leaf 4424141)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 1143923699357457876775989264462)) (leaf 70925010313305)) (.fork (.fork (leaf 106115691372719) (leaf 106115557138605)) (leaf 70927023808625))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 62127843434573)) (leaf 96214716899343)) (.fork (leaf 35738356228129) (leaf 134702322573365))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 1247918824308831417896466317432)) (leaf 4227373)) (.fork (.fork (leaf 4489697) (leaf 133606435217507)) (leaf 4522389))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 139105067032699)) (leaf 51944013910)) (.fork (.fork (leaf 120406926319643) (leaf 140204577906811)) (leaf 141303956119745)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 58384687)) (leaf 124808194449539)) (.fork (.fork (leaf 64328477483107) (leaf 29139004465157)) (leaf 5021748))) (.fork (.fork (.fork (leaf 450892194535) (leaf 46574649350)) (leaf 4571537)) (.fork (leaf 4497955) (leaf 4342033))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 64] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(endC h 22 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 57252663)) (leaf 101716973658265)) (.fork (.fork (leaf 112706183635021) (leaf 469148033815)) (leaf 74225826193411))) (.fork (.fork (.fork (leaf 52828443) (leaf 1188499817268455151218130681952)) (leaf 4440573)) (.fork (.fork (leaf 57105189) (leaf 99517815234611)) (leaf 4522493)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 70926084087873)) (leaf 58186665)) (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 12644987756547)) (leaf 54335955))) (.fork (.fork (.fork (leaf 4407727) (leaf 88520954912905)) (leaf 114912858317001)) (.fork (leaf 141303956250817) (leaf 136904835899593))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 1134023806189564056888371396682)) (leaf 4424161)) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 99509359386645)) (leaf 4301323))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 133605898084451)) (leaf 114912724066449)) (.fork (.fork (leaf 132503030833297) (leaf 56924943)) (leaf 100615582834823)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 56695539)) (leaf 48934106603603)) (.fork (.fork (leaf 136905641205941) (leaf 57629541)) (leaf 742796666782183246296282071052))) (.fork (.fork (.fork (leaf 99513654485029) (leaf 97318390276241)) (leaf 4456953)) (.fork (leaf 56908557) (leaf 4276531))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 1 1 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 24 9 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(monoC true 22 6 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 58, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 55810695)) (leaf 437603017411)) (.fork (.fork (leaf 135805190037703) (leaf 53332287348821)) (leaf 106113677910169))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 4260111)) (leaf 123705863954577)) (.fork (.fork (leaf 4489725) (leaf 4260201)) (leaf 4440451)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 118210990497927)) (leaf 57645927)) (.fork (.fork (leaf 100617059377319) (leaf 4268551)) (leaf 440690401997))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 61027123585067)) (leaf 53942691)) (.fork (leaf 140204578824383) (leaf 1193447346517305449837751713954))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 124808731320451)) (leaf 434515632827)) (.fork (.fork (leaf 4292909) (leaf 97318390292525)) (leaf 35736342700049))) (.fork (.fork (.fork (leaf 4489723) (leaf 85222151577731)) (leaf 53330676293649)) (.fork (leaf 47834326425623) (leaf 4227345)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 4211039)) (leaf 35736342749201)) (.fork (.fork (leaf 44) (leaf 58384705)) (leaf 1064700371882245078263190896686))) (.fork (.fork (.fork (leaf 139105067229307) (leaf 103915728511021)) (leaf 112707257376845)) (.fork (leaf 4555201) (leaf 4243757))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩,(incC true 4 8 4 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩,(incC true 2 4 3 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [41, 35, 11] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 53188935)) (leaf 105015105871919)) (.fork (.fork (leaf 134702591025205) (leaf 53221707)) (leaf 1143928535577245169356555534414))) (.fork (.fork (.fork (leaf 99516876496949) (leaf 138004750229731)) (leaf 443509318355)) (.fork (.fork (leaf 53008689) (leaf 66528305913909)) (leaf 96217938927759)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 112706183602245)) (leaf 54303183)) (.fork (.fork (leaf 53330676293661) (leaf 35736342732825)) (leaf 56351433))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 66526963769429)) (leaf 140200686117039)) (.fork (leaf 68727597867061) (leaf 66526963769431))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 38521659407)) (leaf 56531679)) (.fork (.fork (leaf 22541129293831) (leaf 827006209981051255601953849414)) (leaf 46440415236))) (.fork (.fork (.fork (leaf 42817151055) (leaf 140203773255855)) (leaf 46843117578)) (.fork (.fork (leaf 439213826761) (leaf 4227381)) (leaf 141304224768245)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 123709622395033)) (leaf 129208120270947)) (.fork (.fork (leaf 53795217) (leaf 4440525)) (leaf 4276563))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 438945358537)) (leaf 990414901474535384244131266576)) (.fork (leaf 861672762837928402911926845516) (leaf 470624609051))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨⟨(monoC true 2 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩,(monoC true 21 7 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 5 11 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 6 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 62, 110] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 141304358985967)) (leaf 4391263)) (.fork (.fork (leaf 4440533) (leaf 53331750395921)) (leaf 31339772813337))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 119311441666247)) (leaf 114912455172233)) (.fork (.fork (leaf 136905775308983) (leaf 7129)) (leaf 40133315338245)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 846815668756404478836625522758)) (leaf 29140078370853)) (.fork (.fork (leaf 113811198697607) (leaf 113810124972175)) (leaf 4555191))) (.fork (.fork (.fork (leaf 4587983) (leaf 76424849481731)) (leaf 4210959)) (.fork (leaf 100617059360903) (leaf 91818415939715))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 140204578791547)) (leaf 55401045)) (.fork (.fork (leaf 136905775554777) (leaf 1247920940039705221737177874552)) (leaf 41877512257))) (.fork (.fork (.fork (leaf 4260137) (leaf 124807791796355)) (leaf 663578176264681548157429039108)) (.fork (.fork (leaf 129207986053219) (leaf 58384767)) (leaf 18143888236557)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 1158785629216065251710269030484)) (leaf 40669405231)) (.fork (.fork (leaf 4292907) (leaf 125909316690019)) (leaf 4227441))) (.fork (.fork (.fork (leaf 58384741) (leaf 4325753)) (leaf 599)) (.fork (leaf 4555177) (leaf 136905775554793))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩,(monoC true 15 4 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 6 [5, 8, 2, 14, 38, 70] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 1010224359954776731096469012504)) (leaf 141302345244833)) (.fork (.fork (leaf 70926889525313) (leaf 16084304263614980227)) (leaf 118211393167559))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 127004935774343)) (leaf 62129454227497)) (.fork (.fork (leaf 4407767) (leaf 56515293)) (leaf 55777923)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 4292961)) (leaf 127008023044231)) (.fork (.fork (leaf 4210971) (leaf 128107668906183)) (leaf 476799378221))) (.fork (.fork (.fork (leaf 4325659) (leaf 35738356146207)) (leaf 127005875314855)) (.fork (leaf 138004481728715) (leaf 44025258081))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 133606166782051)) (leaf 141303956300021)) (.fork (.fork (leaf 4374801) (leaf 112706183602251)) (leaf 4407803))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 4473337)) (leaf 4522491)) (.fork (.fork (leaf 4432411) (leaf 55531042086981)) (leaf 130305886822477)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 127008962797667)) (leaf 140204578857083)) (.fork (.fork (leaf 575) (leaf 4465183)) (leaf 117110136316053))) (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 4243741)) (leaf 95115071070253)) (.fork (leaf 48856629288) (leaf 62129856700463))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(monoC true 17 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [107, 115, 67] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 116] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 29140078338053)) (leaf 57449295)) (.fork (.fork (leaf 53332690051161) (leaf 891386950410702958152473182248)) (leaf 136903762026697))) (.fork (.fork (.fork (leaf 4424189) (leaf 62129856716879)) (leaf 136904298930377)) (.fork (.fork (leaf 127007083520135) (leaf 657)) (leaf 4276579)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 42951385169)) (leaf 569)) (.fork (.fork (leaf 96214716899367) (leaf 135804250415303)) (leaf 38655893521))) (.fork (.fork (.fork (leaf 118211661586583) (leaf 66528037642341)) (leaf 653673446877058986333161201670)) (.fork (leaf 16079734143533146123) (leaf 4522489))))) (.fork (.fork (.fork (.fork (.fork (leaf 65426780774423) (leaf 4374793)) (leaf 1064700371365736244199323451438)) (.fork (.fork (leaf 4473317) (leaf 125908377215173)) (leaf 57269049))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 4374837)) (leaf 469282267927)) (.fork (leaf 52212482138) (leaf 54483429)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 53385567)) (leaf 70926620958785)) (.fork (.fork (leaf 4522451) (leaf 70927023824991)) (leaf 698225385127853240133640929290))) (.fork (.fork (.fork (leaf 47832447049751) (leaf 114912724066501)) (leaf 132506789159081)) (.fork (leaf 57729259741193) (leaf 4440549))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩,(monoC true 26 8 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 60, 36, 20, 116] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 123] (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 99, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12, 20, 36, 68] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 27, 43, 59] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 24740957921293)) (leaf 593)) (.fork (.fork (leaf 49796268086) (leaf 42334217674757)) (leaf 136901614280857))) (.fork (.fork (.fork (leaf 4407763) (leaf 1025081454921766890906921844766)) (leaf 4260193)) (.fork (.fork (leaf 117111747322053) (leaf 4292877)) (leaf 1010224360840251973481186525208)))) (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 4972590)) (leaf 68726792233005)) (.fork (.fork (leaf 866625127531762202371785605150) (leaf 4440501)) (leaf 851768033450220264447797690392))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 35736342749209)) (leaf 4342043)) (.fork (leaf 95117218521101) (leaf 62128917192721))))) (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 827006209981051255601953849358)) (leaf 123709622493385)) (.fork (.fork (leaf 140202833862871) (leaf 4571575)) (leaf 139104127393965))) (.fork (.fork (.fork (leaf 69827243663423) (leaf 39058595863)) (leaf 136904835801289)) (.fork (.fork (leaf 52232641437767) (leaf 30239724199943)) (leaf 133606032564323)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 53614971)) (leaf 4587977)) (.fork (.fork (leaf 4473239) (leaf 4555239)) (leaf 1109271653573446052925511303232))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 118209782145159)) (leaf 99513654485013)) (.fork (leaf 112711552868493) (leaf 437737251523))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (dblC h 22 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39, 63, 15, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [35, 39, 43, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(monoC true 5 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(incC true 4 8 5 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 54319569)) (leaf 4424149)) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 673482905652448238364382052364)) (leaf 455590388467))) (.fork (.fork (.fork (leaf 119310502125765) (leaf 48934106603545)) (leaf 43432789811215)) (.fork (.fork (leaf 4325729) (leaf 1188490447982663666200514658400)) (leaf 53746059)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 96216999387271)) (leaf 4456887)) (.fork (.fork (leaf 461496689413) (leaf 26940249612297)) (leaf 141304358985919))) (.fork (.fork (.fork (leaf 56367819) (leaf 1143928535577249675704961974350)) (leaf 66526426882133)) (.fork (leaf 105015642808479) (leaf 57826173))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 4211027)) (leaf 138004481663099)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 64328745918563)) (leaf 4506085))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 26)) (leaf 121510330736837)) (.fork (.fork (leaf 4342091) (leaf 95115071037483)) (leaf 4555183)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 137997233135739)) (leaf 70926889607285)) (.fork (.fork (leaf 99515801968661) (leaf 464584073995)) (leaf 69825498701855))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 14844950634499)) (leaf 4555235)) (.fork (leaf 935920755438411884356153589818) (leaf 463107498759))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(monoC true 9 4 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(monoC true 6 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 24] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 87421577519247)) (leaf 48933703852101)) (.fork (.fork (leaf 112713566560397) (leaf 67627817787491)) (leaf 473980461859))) (.fork (.fork (.fork (leaf 109412615250051) (leaf 2698708711537573147103288501221146424141955106)) (leaf 4555181)) (.fork (.fork (leaf 112707257344069) (leaf 141303419248833)) (leaf 66528440164439)))) (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 26941189365801)) (leaf 99517413531813)) (.fork (.fork (leaf 469013799703) (leaf 88521357615247)) (leaf 113811198828687))) (.fork (.fork (.fork (leaf 57285435) (leaf 136904835670185)) (leaf 445254361817)) (.fork (leaf 4227417) (leaf 4227433))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 17044242358287)) (leaf 792339658304644129070137081888)) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 577)) (leaf 54680061))) (.fork (.fork (.fork (leaf 53598585) (leaf 881482221023039860632889884708)) (leaf 4276521)) (.fork (.fork (leaf 22541129293829) (leaf 112705378295877)) (leaf 128108608643239)))) (.fork (.fork (.fork (.fork (leaf 772530199529286403885239697432) (leaf 4424137)) (leaf 137997233119347)) (.fork (.fork (leaf 827006209980988204657079271438) (leaf 138005287166179)) (leaf 172))) (.fork (.fork (.fork (leaf 38790127635) (leaf 22541666164743)) (leaf 4391251)) (.fork (leaf 83022322917507) (leaf 4391257))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 70] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (leavePort h 48 (sub (by decide)) [50, 51, 53, 57, 33, 17, 114, 115, 117, 121, 97, 81] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 54, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 25 50 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20, 12, 60, 92] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 54628696190)) (leaf 123710025162959)) (.fork (.fork (leaf 807196751205662003570263212038) (leaf 4366867)) (leaf 1138976170883411369896696709196))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 55974555)) (leaf 4530727)) (.fork (.fork (leaf 53332690018391) (leaf 70926889590881)) (leaf 136903761928345)))) (.fork (.fork (.fork (.fork (leaf 4276519) (leaf 945862961526514563876414799934)) (leaf 138005018599603)) (.fork (.fork (leaf 1242966761957119472988094644342) (leaf 58039191)) (leaf 85221614641283))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 1257824460501553204927940493436)) (leaf 111610833232003)) (.fork (leaf 96218744217647) (leaf 4243813))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 688339999733882083300511727622)) (leaf 767577834835439090877182820374)) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 72018481422339)) (leaf 435857973953))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 4588003)) (leaf 436126442177)) (.fork (leaf 58384693) (leaf 56498907)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 100615985504407)) (leaf 52822711)) (.fork (.fork (leaf 58384725) (leaf 836910939368709853920291733522)) (leaf 8246941245443))) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 72019286745091)) (leaf 911196409186092209084383756336)) (.fork (leaf 4243835) (leaf 95119232573485))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 43, 51, 3, 99] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 115, 107, 91, 59] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(monoC true 21 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨⟨(endC h 41 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 84122371432583)) (leaf 1223161534459014884902752075886)) (.fork (.fork (leaf 4227337) (leaf 92919001325703)) (leaf 727958917284696619459446849542))) (.fork (.fork (.fork (leaf 452503003883) (leaf 128107668971721)) (leaf 87420906365063)) (.fork (.fork (leaf 65424633258023) (leaf 112713163448397)) (leaf 123709890961617)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 911196409186092210184164016176)) (leaf 96217938911367)) (.fork (.fork (leaf 53205321) (leaf 53025075)) (leaf 4243739))) (.fork (.fork (.fork (leaf 435992208065) (leaf 131403384938543)) (leaf 461765157637)) (.fork (leaf 437334549187) (leaf 131403384971311))))) (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 51132995575837)) (leaf 69826572574767)) (.fork (.fork (leaf 57465681) (leaf 69826975031351)) (leaf 125909315919971))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 51132727140421)) (leaf 133605897429091)) (.fork (.fork (leaf 128106594902153) (leaf 585)) (leaf 103915459813421)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 68725987057749)) (leaf 4391267)) (.fork (.fork (leaf 4276537) (leaf 53762445)) (leaf 4309291))) (.fork (.fork (.fork (leaf 53926305) (leaf 140202833862863)) (leaf 1109271653573455062324326301760)) (.fork (leaf 99517816021045) (leaf 4571551))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [104, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 3 2 (by decide)),(monoC true 2 2 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 26 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 57, 113, 121] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 27 0 2 (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 476665144109)) (leaf 455456154355)) (.fork (.fork (leaf 96210421899303) (leaf 70926620893241)) (leaf 5218380))) (.fork (.fork (.fork (leaf 673) (leaf 85214097530899)) (leaf 140202833862815)) (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 127005338427527)) (leaf 138005152948451)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 475188568873)) (leaf 53778831)) (.fork (.fork (leaf 70927023349823) (leaf 141302345474265)) (leaf 55827081))) (.fork (.fork (.fork (leaf 54352341) (leaf 57990033)) (leaf 55958169)) (.fork (leaf 4473335) (leaf 134702322065461))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 4243797)) (leaf 4424165)) (.fork (.fork (leaf 4276601) (leaf 4358443)) (leaf 866625127531766708720460480542))) (.fork (.fork (.fork (leaf 54696447) (leaf 4358523)) (leaf 454248047345)) (.fork (.fork (leaf 4325697) (leaf 4473257)) (leaf 80823165411331)))) (.fork (.fork (.fork (.fork (leaf 4260207) (leaf 4555259)) (leaf 4342025)) (.fork (.fork (leaf 990414902064898750246514917392) (leaf 4374849)) (leaf 18143888220177))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 123709085556937)) (leaf 103915996749877)) (.fork (leaf 130) (leaf 4260217))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩,(incC true 16 32 5 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [64, 44, 28] (by decide)) (by decide +kernel))⟩,(carry (dblC h 37 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 128] (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(monoC true 29 8 (by decide))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39, 63, 15, 111] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 4587991)) (leaf 35738356211759)) (.fork (.fork (leaf 747749031476021552104815771662) (leaf 4292891)) (leaf 69827243728959))) (.fork (.fork (.fork (leaf 467537224469) (leaf 4456951)) (leaf 127008023060679)) (.fork (.fork (leaf 35737416622125) (leaf 1129071441495734758279226654792)) (leaf 4506087)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 460154348287)) (leaf 141304358985975)) (.fork (.fork (leaf 62125695672361) (leaf 4473303)) (leaf 96218610196615))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 45099130993)) (leaf 4407799)) (.fork (leaf 18143888236565) (leaf 871577492225609515379708264480))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 47782756376)) (leaf 4227449)) (.fork (.fork (leaf 56548065) (leaf 4407755)) (leaf 97318390243373))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 51133264076869)) (leaf 130304007577645)) (.fork (.fork (leaf 136904298930329) (leaf 4276581)) (leaf 53401953)))) (.fork (.fork (.fork (.fork (leaf 40133852209157) (leaf 4292929)) (leaf 98)) (.fork (.fork (leaf 68725718556701) (leaf 99509896421429)) (leaf 125907840344261))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 107212249784323)) (leaf 139105067163771)) (.fork (leaf 4227429) (leaf 1129071441200555326253214793800))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩,(monoC true 4 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 440556167885)) (leaf 4538783)) (.fork (.fork (leaf 1084509830362486425114991837238) (leaf 70927023808609)) (leaf 1267728283084220674327277207680))) (.fork (.fork (.fork (leaf 846815668756404478836625522710) (leaf 122609439695047)) (leaf 99509896388659)) (.fork (.fork (leaf 693292364427837485998026178580) (leaf 871577492225609516479219892256)) (leaf 46732801155093)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 1084492905179650891422031331382)) (leaf 68725718556749)) (.fork (.fork (leaf 141304358985951) (leaf 61027123585063)) (leaf 68725718491165))) (.fork (.fork (.fork (leaf 96214717030447) (leaf 127007486189767)) (leaf 1030033819615609697566438064160)) (.fork (leaf 70926621089897) (leaf 139105066262651))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 452637237995)) (leaf 122606352326811)) (.fork (.fork (leaf 51407077454) (leaf 68727732084829)) (leaf 122606218076311))) (.fork (.fork (.fork (leaf 4325757) (leaf 40266702889)) (leaf 122608365592731)) (.fork (leaf 70927023825015) (leaf 1188499817268455153417690808416)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 92919001391241)) (leaf 105015105675311)) (.fork (.fork (leaf 95115071037453) (leaf 1158785629363652716749034913876)) (leaf 4456919))) (.fork (.fork (.fork (leaf 4292987) (leaf 4292989)) (leaf 70926889394241)) (.fork (leaf 4506001) (leaf 4260119))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 55] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 41743278143)) (leaf 138003407855771)) (.fork (.fork (leaf 4506083) (leaf 625)) (leaf 671))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 136904298930391)) (leaf 69823350956063)) (.fork (.fork (leaf 14844279480323) (leaf 110512261243017)) (leaf 4342113)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 432904823479)) (leaf 139100905971885)) (.fork (.fork (leaf 767577834835412069279418597398) (leaf 5021876)) (leaf 35737416605713))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 112705378295821)) (leaf 138004616012003)) (.fork (leaf 4276535) (leaf 478410187567))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 22541666230281)) (leaf 51129237069845)) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 85221748859011)) (leaf 463241732871))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 78624276406403)) (leaf 120407194820635)) (.fork (.fork (leaf 31339638497305) (leaf 103916265447477)) (leaf 132505178579089)))) (.fork (.fork (.fork (.fork (leaf 4276551) (leaf 123708011454623)) (leaf 464718308107)) (.fork (.fork (leaf 70925010313297) (leaf 66524279119897)) (leaf 990414902064898750246649135120))) (.fork (.fork (.fork (leaf 43756789853) (leaf 1084509830141125496230477217846)) (leaf 131407143362735)) (.fork (leaf 4211023) (leaf 1138976170883411369896294056012))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 2 (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 40, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 1242968575345848894931856703606)) (leaf 52883652708)) (.fork (.fork (leaf 141302345490653) (leaf 445120127705)) (leaf 1084509830362490931463398277174))) (.fork (.fork (.fork (leaf 460020114175) (leaf 135804653068487)) (leaf 639)) (.fork (.fork (leaf 69823216672815) (leaf 123709085573321)) (leaf 69827109511255)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 136905775440055)) (leaf 645)) (.fork (.fork (leaf 124802288099427) (leaf 4366867)) (leaf 15976151900248694787))) (.fork (.fork (.fork (leaf 2832537685053138941085243776625896084418019386) (leaf 140204444672215)) (leaf 70927023743073)) (.fork (leaf 1188499817268455153417153937504) (leaf 4227421))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 58384719)) (leaf 940910596906454227163330347068)) (.fork (.fork (leaf 54663675) (leaf 990414902064898750246649167888)) (leaf 55433817))) (.fork (.fork (.fork (leaf 4227393) (leaf 95110776004621)) (leaf 131407277777123)) (.fork (.fork (leaf 464449839883) (leaf 841863304062557166928214392852)) (leaf 757673105447744466510940487698)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 72019286777859)) (leaf 98416693764227)) (.fork (.fork (leaf 48051224604) (leaf 4309347)) (leaf 139103053717709))) (.fork (.fork (.fork (leaf 4374827) (leaf 4538849)) (leaf 452368769771)) (.fork (leaf 4424105) (leaf 792339658304644129070137147424))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩,(carry (missingC h 49 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 128] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 123] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (leavePort h 60 (sub (by decide)) [62, 63, 57, 53, 45, 29, 126, 127, 121, 117, 109, 93] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 22 44 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 851768033450251791294456725528)) (leaf 871577492225609516479488393248)) (.fork (.fork (leaf 4407791) (leaf 141304224686305)) (leaf 4440493))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 123709085573325)) (leaf 4587989)) (.fork (.fork (leaf 66526426865689) (leaf 119311441666201)) (leaf 4235779)))) (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 119311039013063)) (leaf 4301323)) (.fork (.fork (leaf 851768033450251791294590943256) (leaf 1064700371882249584611597336622)) (leaf 4506063))) (.fork (.fork (.fork (leaf 851768032564776548909739212824) (leaf 56154801)) (leaf 931005867666333555936184696888)) (.fork (leaf 123709622509721) (leaf 55990941))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325721) (leaf 112705109844037)) (leaf 54532587)) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 4563499)) (leaf 58384669))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 990405230067978467210733617168)) (leaf 4407719)) (.fork (.fork (leaf 53332555767837) (leaf 47832447000599)) (leaf 42414448713)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 29139004497941)) (leaf 1247920940039705215139034103928)) (.fork (.fork (leaf 106113677861009) (leaf 22541666164741)) (leaf 4538835))) (.fork (.fork (.fork (leaf 4571523) (leaf 4374835)) (leaf 1049843277800734667185996464168)) (.fork (leaf 30238247673863) (leaf 136904298930389))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 102] (by decide)) (by decide +kernel))⟩,(monoC true 10 6 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123710025212121) (leaf 4473271)) (leaf 121509793341517)) (.fork (.fork (leaf 118208171532423) (leaf 140204578889967)) (leaf 470758843163))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 101717107974297)) (leaf 106114751766673)) (.fork (.fork (leaf 96214716899371) (leaf 136904835899561)) (leaf 4473289)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 455858856691)) (leaf 40134925950981)) (.fork (.fork (leaf 58203051) (leaf 4211031)) (leaf 136905641074869))) (.fork (.fork (.fork (leaf 476933612333) (leaf 4522453)) (leaf 53332689952847)) (.fork (leaf 70927023611969) (leaf 4424081))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 50467438656)) (leaf 35736342732817)) (.fork (.fork (leaf 4243837) (leaf 138005018534011)) (leaf 121510062301261))) (.fork (.fork (.fork (leaf 4374829) (leaf 55237185)) (leaf 67627683438675)) (.fork (leaf 4588027) (leaf 133)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 42280214599)) (leaf 911196408632676376074215096368)) (.fork (.fork (leaf 4276565) (leaf 141304224768237)) (leaf 141304358969537))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 4440571)) (leaf 96218475782191)) (.fork (leaf 55530505150469) (leaf 121510599237781))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 70, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 30 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 74] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309349) (leaf 53328528777233)) (leaf 4432411)) (.fork (.fork (leaf 40132468775) (leaf 53328528744465)) (leaf 53331750412365))) (.fork (.fork (.fork (leaf 69825498701911) (leaf 4522393)) (leaf 1143928535060736335292688089166)) (.fork (.fork (leaf 53330676293663) (leaf 4489631)) (leaf 62128917192783)))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 467671458581)) (leaf 4407759)) (.fork (.fork (leaf 4358513) (leaf 4260209)) (leaf 106115691372703))) (.fork (.fork (.fork (leaf 67627952005219) (leaf 1163730740281207899548793618518)) (leaf 4358463)) (.fork (leaf 4407711) (leaf 70926889590897))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 99513654517813)) (leaf 4309265)) (.fork (.fork (leaf 123709622493337) (leaf 139104664461493)) (leaf 792339655980340863884071403552))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 466060649233)) (leaf 4260161)) (.fork (.fork (leaf 123709890896077) (leaf 138003542139035)) (leaf 1158778375661147563935220793428)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 4407683)) (leaf 54876693)) (.fork (.fork (leaf 55528894341157) (leaf 69827109511223)) (leaf 1247920940039705221737177612408))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 1138976170440675999679115264076)) (leaf 55056939)) (.fork (leaf 583) (leaf 13745036271623))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 4260121)) (leaf 635)) (.fork (.fork (leaf 69827243728991) (leaf 127005338443943)) (leaf 123710025162911))) (.fork (.fork (.fork (leaf 54139323) (leaf 16084238292916330507)) (leaf 439079592649)) (.fork (.fork (leaf 58022805) (leaf 53332287348761)) (leaf 68725987057741)))) (.fork (.fork (.fork (.fork (leaf 787387293610796814962434359326) (leaf 4465183)) (leaf 4506061)) (.fork (.fork (leaf 444985893593) (leaf 443777786579)) (leaf 53332555735073))) (.fork (.fork (.fork (leaf 66527500640313) (leaf 4489645)) (leaf 101717107974313)) (.fork (leaf 58399683) (leaf 466194883345))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 4473299)) (leaf 24740152582149)) (.fork (.fork (leaf 58384665) (leaf 1049843277800703140339202981928)) (leaf 1178595087991454503742496538716))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 50064736314)) (leaf 629)) (.fork (leaf 123709085556881) (leaf 138004481728683)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 4391293)) (leaf 139103322218701)) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 54843921)) (leaf 88521357615255))) (.fork (.fork (.fork (leaf 122) (leaf 70926084087889)) (leaf 123709890928845)) (.fork (leaf 841863304062539150880236142612) (leaf 1044890913106860332580175134758))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 9 19 4 (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 40, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [52, 44, 28] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(incC true 23 47 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 11 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [40, 48, 56, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926084186193) (leaf 56335047)) (leaf 473846227747)) (.fork (.fork (leaf 18143082831881) (leaf 4424089)) (leaf 807196751205625974773244248070))) (.fork (.fork (.fork (leaf 4555263) (leaf 478275953455)) (leaf 4407783)) (.fork (.fork (leaf 68727060930605) (leaf 4260113)) (leaf 43085619283)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 679)) (leaf 54494462076)) (.fork (.fork (leaf 4473321) (leaf 68726792429613)) (leaf 96218744414255))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 123710025179345)) (leaf 58383297)) (.fork (leaf 4538777) (leaf 35738221977645))))) (.fork (.fork (.fork (.fork (.fork (leaf 15944730714125) (leaf 54893079)) (leaf 72019286728707)) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 56875785)) (leaf 4309293))) (.fork (.fork (.fork (leaf 4292893) (leaf 1049828770395719859609753681960)) (leaf 1158785629363639204299945443412)) (.fork (.fork (leaf 4374813) (leaf 4407779)) (leaf 66528306044981)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 54712833)) (leaf 95111849811981)) (.fork (.fork (leaf 4530727) (leaf 4506057)) (leaf 452771472107))) (.fork (.fork (.fork (leaf 48453926946) (leaf 4211019)) (leaf 4325755)) (.fork (leaf 123709085196433) (leaf 817101480593356630685620125706))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 64, 40] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩,(incC true 28 56 10 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 51, 3, 99] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 4 (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 6] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 4538829)) (leaf 106114751783085)) (.fork (.fork (leaf 42682916941) (leaf 15971647750865510403)) (leaf 4227357))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 57809787)) (leaf 955748349207967563039883952259)) (.fork (.fork (leaf 66527500738601) (leaf 33538661785629)) (leaf 47245819920)))) (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 66524816023605)) (leaf 99509627953173)) (.fork (.fork (leaf 4276505) (leaf 118211393151111)) (leaf 99513654550581))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 53286355050)) (leaf 103915996995637)) (.fork (leaf 136901614297269) (leaf 4456873))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 134702322327605)) (leaf 141304358772929)) (.fork (.fork (leaf 453979579121) (leaf 4243781)) (leaf 39033669476355))) (.fork (.fork (.fork (leaf 51809779796) (leaf 139103322218709)) (leaf 141304224555201)) (.fork (leaf 128108608643271) (leaf 114912858316945)))) (.fork (.fork (.fork (.fork (leaf 53332555800661) (leaf 67627683438643)) (leaf 119307280490633)) (.fork (.fork (leaf 70926889607261) (leaf 135805726941411)) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 4571585) (leaf 4555237)) (leaf 56138415)) (.fork (leaf 101716973494325) (leaf 4440469))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 68, 108] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x35bc5b78b7113ca153404584f29adf34b44c08115110e022c4f28b750a9935b66978b2d056e06dc3c38d409ad7358c6b585b5159618c406a8d4c9ad7358c2da80d5175e0b9a6b4c7231ac709146b3c8fd05162a2c6b28d6716e22dd46b14d679ace0c3440688fd07160a2c574808b189a15326b3c11509e626046968b6f13ca311c624854d15d21ba41c5880c9acb2dcc5bb8d63964234b44f28d61910e26026afcbc915e13576197841f0969355e6998239019624cc4cb881f163a2b8c2e48d57089a1a342808797106a05241828cd119ae08c41a0861305b2332c0ac84271ab715f44474d579a5e2cb46998d57098e0cbc1ea82b7036e35443c381591a820b6430983409ab312ac1e2812f10462c9432980f314d2042c4b74d578e7217246aa803905b2056431b8d51096a0f5420f84c7068234441be4d55931219f450a888f1a9d354e23a854c9aa3064c27c86f10afa353e2138cc5046135366a18c7316121534145808a9a970a340354d49950e35126a3c6e51a8b20842444d4398e20b9c5d68ae89a8334146858d3f893e30744194d3d983e308469dc49f1a73340c4194d379a6e334c4df4d378682307c4df8d07093d34d61188ccd137d34ce5598d31946234be59683ae9a5b1ddc3264d2b876a1762694c9250bb1349e0dc85d89a4b28dc2ec4d238d461762690c2bb0bb1347e41685d89a3b126c2ec4d1b807a176268ccaf70bb1345e3a685d89a2b09cc2ec4d138bb2118c0f74d118bb229dc0f74d0f8bb20be40f74d0d8bb221b40f74d0b8bb213740f74d098bb225940f74d078bb2176c0f74d058bb207d40f74d038bb20fc40f74d018bb212cc4344cff8bb203644344cfd8bb22b4c4344cfb8bb21cac4344cf98c861b4a67bc2590da533d63f086d299e721a43b785d899e321a41ce85d899df21a448685d899db21a42c385d899d727044344ce98c4221a2673c23510d13396020886899c72bfc4344ce18ea621a266fc37f10d13376478886899b7159c4344cd98f6a21a266bc86912aa136a66ac86903c2136a669c86914ca136a668c86905d2136a667c86910ba136a666c869099a136a665c86915da136a664c8690e86136a663c86906da136a662c86911ba136a661c5d9042203f2660c5d9080e03f265fc5d9003a03f265ec5d9169e03f265dc86910ea0faa65cc86909ca0faa65bc869020e0faa65ac86912da0faa659caa50da532c61aa86d2995f14dc3694cad93aa1b4a655c6390da532a63e886d2994f10fc3694ca580aa1b4a651c4210da53286369803b05e9327e369874b05e9327636988e905e9326e369855b05e93266369817305e9325e36989f505e93256369865b05e9324e369827105e9324636987f305e9323e369846105e932363698a7505e9322e2bd80fc9913064407e4c878cf603f2642c29101f9320e40980fc990311ec07e4c7f812603f263eca9301f931ee37780fc98f303f4570896298ef03f41b2896298eb03f42a3896298e703f44f0896298e303f4322896298df03f443c83ea98db03f427383ea98d703f408483ea98d303f44ba83ea98cf0f0c3694c6587d616cc07e4c6387d6072407e4c6187d6291c07e4c5f87d61acc07e4c5d82260faa62dc5f107d531665a883ea98af1eb41f54c5587a60faa629c94707d531461f589db0001313e1f58251000131361f584450001312e1f5805d000131261f5876b0001311e1f583990001311628c81ee9887050c0f74c41937207ba61fc61b03dd30f611781ee987710940f74c3995fa07ba61bc75103dd30d61bd81ee986701ec0f74c3194f607ba617c6d903dd30b617f81ee985721c40f74c2989c607ba613c1ef16ca1762612c1ef0f761762611c3e303dd30860f784d30bb1307e0f783710bb130760f788e30bb1306e0f788ff09b530660f7857709b5305e0f7818f09b530560f78a1309b5304e24182f49823028c17a4c0f953e0bd2606c6ff05e9302e18f82f49813226417a4c0794c6136a602c6c509b5300e17284da9803216426d4bff89b6152c4344bfd89b6192c4344bfb84be136a5fcc4db054e21a25fbcb3f05e92fd60cd82f497e7286417a4bf18d0e0bd25f7c29b05e92fb640c82f497d7120417a4be995320bd25f3c6f905e92f9618d82f497c7224c17a4be185ea01dc3694bdf85ea29e43694bdd8daa0bd25edc2f505f61b4a5ecc2f509be1b4a5ebc2f502021b4a5eac2f512ce1b4a5e9c2f50bba1b4a5e8c2f503ee1b4a5e7c2f500121b4a5e6c2f516c61b4a5e5c2f50ba21b4a5e4c2f501ea1b4a5e3c4ad05e92f1652c89629787214c4b14bc181ce258a5dfc7d912c52ef622389629777017c4b14bb99632258a5dbc76d12c52ed61cd89629767258c05080fc97631bf44b14baf92c60ee407e4bad92c624ac07e4bab92c616a407e4ba992c615240004ba792c6058c0004ba592c6278c0004ba392c619240004ba185ea0e0c3694b9f83060bd25ceca0305e92e6e33482f497330a0417a4b9790060bd25cac46f05e92e4e0008a8112c52e4600086e112c52e3e000830712c52e3633f80009717025c0004b89952a00025c3c6f300012e16012800097071e240004b81876200025bfc92100012df600089ad07d52dee000861507d52de600088e707d52dde00089f307d52dd6000865907d52dce000845f07d52dc6000807507d52dbe0008a7307d5) (q (ReplayFast.packedGroup 6 0x35a2780cb2113c93bf677f8e75096a092c69a83410afa223c77e4eff99a626fa77ecbf9084e331c4df4efb932e24ca77cc5c503e13bde45783609deb114c43b4ef3912a00fa757cc671d5d3bc66ed89529ddf37ac0f54eed99a208c2775c49f1066399c34e4ee998d231b46378e0311da20140b481409dcf0a94772c96f040621ec4ac4ed79dae2dbc4f284f31ad614344118b250ca603cc534810b12dd3b8e61284669dbf1ce42e48989102a1f3456a8b450a223b7c4198e671cda1a7433e849f09f234241ea84c706f93b864c28bd306213b7e6818d0f093e0df469784c7065e0f5420f84f9096a18dc33e4edd9bda332c1ec87b106ba2b7446786171bca317c6318ca29db7175c62b82f09db32fdc6cd8ad904a53b5e6968981022a35ac2868823164a194c0798a69021625ba76ace7915d13b4e56585b50a1a3b46411896f164a042c3298a6901e53b3e623854c9d9b18c441d82e69d970abc764cb250ca603cc5348ec7821625ba742ce8516d53b1672984ef05ce00fc5fb8d9b101e094a761ce4d060627646f381789d8303a43ed4ebf87ba37ac70681c105e13af601580829d770fb475581e29d7337b4713835307ba32ac706802b0db60bc404187bf115e1ff275bc0cd1d6b103c1f34eb387ea05a44f34d539c26257a6b2cb791aa6359274dce3d1952055c74d4eb18d36257a757c74703c53ab66258c4f1add3aae52b82089d53319c1b78ea71d1e299a753cc6719f213bc1b788c49d4b143c2e281ac9d470f945b54ea19952319c65c8cb514ce3a3c4e74e9f915e2b3274ec8771c1e3a6e0d289509d33386423b880f10ee1b0c2bf803e9d2f26cc70d80c49d2b103c2474e938c563512748ca5707e93a3e56688af16c13a362e285e49d17220c6a24e89915e08b2743c7371d0b0f9400a4e8387f614cc0064e8196d639fe1f28b589aeb35d46a14e7d808a200421583051896313c6b781df0516361c2868823164a194c0798a69021625ba73dcacb0c6139e6584828a9ad3077c4d081cb1ad139be73789bf1a260df273bcccb19a2109c1188a15023539d64df8cd31a0e343473a8e67106630746108e729ceb1e8c28882b70d3a0cbc20f8d369ce7127c1a08d2f065e107a738ce67106539be6c089be9ab7332c6688d5a9b03333466a8305029220d43cb85010d1a113426383d51b0213e2736c2b7065e107c25a843d0c6e2b544df8b451a0e39ae288869d093d39a611c80cb1266265c40f8b1d15c6172433e8d7b09f20f54263844d0d1a14043cb883502920c12733cb2d0f0d34be69781b69a6334c405b4d6381aa358a6b3c9cd1acd39963bb8a249a8b0aa46a24e63815a2aa2730c7090649397e44f85049cbb04ac4cd4e5b8c0e089272cc4190065395e59e879c9cab0f0449c4e538b62071a728ca450d61393e16488389c9b129c0684e4b958a1c7a724c3451179391e293814c9c8b10bc0234e43960a1d5a720c38511ed38fe2b781849c7b281c3364e3b850a201a71cc471010d38de088897a9c6b17b41074e3388060062718cb4b0f5138be1e789429c5b17040e94e2b94a61af2714c2dd1099389e25e80e09c4b16e46a44e23839e3522710ca4f1a91387e35b8d489c3b0b546a44e1b908a352270ccd49090e1b4a659ccb31a91385e3018d489c2b08846a44e13882a3522708c02f1a91383e59c8d489c1b1e646a44e0b877e3522704c9371a91381e2d78d489c0b070c6a44e0386123522700cd4910fe351a6ffcd49021a351a6fecd490bd6351a6fdcd49041a351a6fccd4907fe351a6fbcd49002e351a6facd49168e351a6f9cd490f4a351a6f8cd490796351a6f7cd490b7e351a6f6cd4910521b4a6f5cd4909261b4a6f4c7770109379e36e8d489bcb1ddc29f83ea9bc71f246a34de18872351a6efc04d1a8d37765868d469bb71d7c6a34dd9871a351a6ebcd47006a0bd25fbcbf71a8d37566a3879f05e9374e5638d469ba31c846a34dcf868e351a6e6c8bf1a8d372e2948d469b93053c6a34dc79392351a6e2c62d1a8d370e1208d469b8310c46a34dbf9a921eac6a34dbd9a920f446a34dbb928a351a6dccd470b8635226dbcd4703aa35226dacd4714aa35226d9cd470d7e35226d8cd47109e35226d7cd49097e351a6d6cd4701c635226d5cd4715b635226d4cd470a7635226d3cd47162a35226d2cd47059e0bd26d1cd47107a0bd25e3cbc71a8d36866a382e31a91367e2648d469b3b03bc6a34d9b95ca351a6ccc73b1a8d365e1b48d469b2b235c6a34d93958a1c7c07c4d918e3a16ac2ff82a313b205fa6accd5902a5363e45b83049b1b352447d841512ae1c0c6c5c0151b130f942c44d339a6634bc59680390c260cbc1a082b7036e1e1c69e4d79912a351c5fb8bf31a9535d61e28c51189e312c6ba883b15d218c45bc8d650eb635e42a64d879ac616d456580d50c622c246a14d8599aa26fc39c85c91af6335c6688ccb0c6e12d46c28d2f165a34cc66b8cd1056e06dc3c3837d1a7a131c1a083d50c2613e416c81591b0136161978039083e0b641a081591b072fe46adc4271ab608c26c0c57d046135ee4c48cd11af535fe1648839196e32ec4c74d7d931235ee50a82309af3283423a4d77971609a26bac3c5107618c45848c73051635ba6b9c67d0c6e12d45fc8039083e0b641a08159199e15f41184d7194a61af41754d6f9516) (ReplayFast.packedGroup 6 0x24d42508b81043e2dfc5fb84d1066218fc1298e530d960ae42ef82ed092e1cf436680b90f422b0437683db07262f344cc860111921cb45b98d9318462fec63a837d05c2096c0d18321005a1aac45b80631cba3dec61a81189ef734cc5fe81df1c8e2f345c18e271b462dbc7bd8a4d0466393c7a8813b1cb23bc440b4f779c8e018c7bb81189eff103c18e4f359d86020c42d802b1e693cae5178b2b07ba27942798d6b1e5625ba7bec9eb04a93dee61c81189ef305ac0378a269a8f38e46a34f7586a62dbc7148bab16e222c45e48af110c22ad449a84a11702087c5bf8bf709a20cc431f825314ba212c35d8e531db21b2c15c85df05da125c36680b90f422b043768393179a266430088c90e5a32dc7b78e751c4e077c7918801008a35246688ccb196e391c5b98b6f046215f4447842717f2364c6118f751cea332c66882310afa389c0ef8f23100201146a4888f084e2fe40318c229eeb39747858119137a30e461a8817149a3dd41194f77987229327bace4f02753dce5718b1c9a9332ec65b8cb50e3a16ac2ff80a70ee6172463a837d06ce2b8c4a78b1d007e0a8c0bf8f39045a2b744f58f649e87172439c844d197632dc65a80cb1e7e24cc116899715ba207c1b08b1d04aa23544f58f429a8f11cc4048d4702b635227b8ce4f04513dbe5b78e2917562dc44588bc915e2218455a893509422e0410f8b7f17ee1344198863f04a61fec4cc860111922dcc71788731e3a0dd43948f609edb2d547b5c3151ed3064c73ace7505b234ce01c8d331ada0cba7b3cbf71c76069443b8f219b82193a7a8c2d91cea2f347af84f90afa08c466689bf1ae60cbc6988d2f093e3c2c08c8e1919f226f47318929018a386c4d9851515ba175407d8e111c2a385c43b83dd10b615ac674cf311acd3d4e0658f3f126608b44cb8add02de28841b0817f060609527b0cb6f16e22f245788861156a1fec4648e2f17562dcc18084d106621bb43c98b4d179a2fdc1a9872d1702368c7b08bf9182a306c6dd8dc71e323c2a7b0c35303be3c8c400804516de2dc45e48af110c22ad43fd88c91c5e2eac5b9830110e601f472786cb0572177c17684970e7a134419886ed10962b6435d8e53179a1cb46118bfb1cba3d847a98d3305b239d40c9831516aa3d8c182862318ea0df41708f4f04b613e40d1857d064208c40168ccd145e2cac67486ab137e0f744f28d8f1ae613cc1978d311ad634bc286849f1e1604645138e1919f226f4731892900de25bc062816b1c36133c4d985cf0a2a21ec56e856b0baa21dc7088ce10d9d3d865b88bc915e20bb424b873d17f61b2c15c85df1846309c0ef8e3909a20cc43768bcd1c4e3d8472c8f0a9ec33c8c4008f6119ae34446b68eff060a0df419786231ea23d7a7b0cf2310022f3469982d91cea3d841a08bcd19a2335479089bf163a3c2c08c89bd1cc631d41be8ae30b9235ec31b84b5083e0cbc6988d2f018a127c70d8e1919f226cc09e851506ba2b742cd85d5104e29b27b0c3050c4631d41be8f5f09f215f41188ccd19d226fc6b9832f1a6234bc24f8f0b0232386467c89bd1cc6031470d8a6d1ec226ca7b2c36104a93d8e6288cd11d5a31d4574823105160df42be8b0909f23d3c11c86671eaa14bc42d8d91163a2b8c3d788cd007d3d862ea88af0a293d7e0658933132e207c58e8ae307aa1ebc263803f089a27ac0308f5d91a60d841ae8add020608b478f8f3f819624cc79f89969e9b1ce44a78f4c9eb71a347acc1490a023d5e3cb88349eab12ac1e283291e5f3cbc34a4f5399ae34446b68eff060a0df419786231e9e3d466b984f89e9f032c4998997103e2c7457183d50f5e131c7a6c03f089a2884221817e9e971e5c2268f498d1a14027a3c9330b92265c39c881f089a2c7451088d502fe253c221803e9e8b35f47a1c94f007d3d0620f8d3101893c8665d8cb5008a1c742d58f210bfd3cfe510817f06063ce279eca01034a21da78ec9990d7622c452e8b7117922bc44308ab50f421b2c15c85df16de38a45d58935094238bc3fd88c916e621cc180807d1c8e212c56c8bf70e5a2e046d18f1d06a6266435d88b116e22f245788861156a1b2c15c85df16de38a45d58935094238bc3fd88c916e621cc18084d106621bb43c98b4d179a2fdc300872d1702368c5428ad118462fe460a8c1b1b76371c78c8f0a9e3b293478e806318453cee2e287709e430a8c790817f06c22b741168f3995f638043a74f3790be237a79acd671e670f74798cacb0b6a14345138f2f80de3cb64b7816b10f6173c2674f2b90f614342e78a271e53133c0b5806e9e4f103c0ca4f259a12344c24f8d5d937e34bc6ae86369e4735a476b869b07ba3b2676482ae9e43011438e85ab0bfe207c151899702fe24cc0658623060a0c0c65b84489e3f31bc65d8cc119fe07e278ece4f10c22ad405c84d106620e4c5a68c151832306c6dd88ad1b8e394440b4f1b8236297a78cce5914793c5e6c482649e2b3c342368ed71da631d46248c4b1ace0c1442d842b1b221c742d585ff054605fc6f38303014a287c0d0835d15ba040c11681f90e9d3c4e41180f30ca62c92788c88f0b9139d612581591cea12d277bc08316363bdc3fe4f0f99de102a786cf050bce25ba785ce5d09ed3c263158bf713ba1fd4783c25315222f72782c6c91e072bbc133877d091a))) (q (ReplayFast.packedGroup 6 0x3d4c27c867d1f1a3dac0658933132e207c6998f6d05c2191c49685649ea7032c4998997103e3d4c1ea80ed0c8e24b42b24d2b9a56393c5428cdb0e523e1c7b0813b186a397408c4f879eda39d45fd8e27060a3cac5b78f871e4a0df47a782e109f2096c2be8231199a26fc0ef8d731d720cbc6988d2f093e386467c8e5d1e1604644de8e631252031470d89b30a2a2b743d88f3d029220d43cb85010c7a3e0a7c3c67d09f23d3c63a837c9f07162c0bf4f3d940221dc6538e111e7a172a66dc8b11702087c5bf8bf716e22f2457884d1066218fc1298a5d16de38a45d58861156a24d425080b90f42266478e4d2b9ed6032c4998997103e34ac27c867d1e4a0df46998f6d1ed60b842268647098e15940118cda9a57032c4998997103e3d4c1ea80ed089a191c39c85650f5e336e2c0803e9e3b3c7466d4f2b8c463cac4008f2303bd3e361be8f259a223c941a04d33944205fc34484430aca00fc3f18023098d3d4e510817f0d12110c2b2803f0fc6360e3d787389d97162c2804f759cea22c45c0821f16fe2fdc5b88bc915e21344198863f04a6297442586bb1ca62dbc7148bab10c22ad449a84a11db2266430088c906a61cb47138f751d96312c6658cd103be3b5c40080451a92360c0ef8c4b1dae20040228d491af63ab41458d870a1a208c592865301e62dcc6288ae9161218c466b8cbb196e2dc45e48af10d960ae42ef82ed092e1cf43668861156a1e8456084d106621bb40b38d9318460d04792837d1b0a11344b78f530472199c5008f551e6221ec29783dd12b2216c6f58ca51c26257c1f3835d032a3d4414a4ecb9cea3dd45b88bc911622bc45b78e291756218455a89350942391c5c0821f16fe2fdc26883310c7e094c52e884b0d76394c76c86cb0572177c05c87a10dda1e4c1c98167169a2f344cc860111920d4c3968e271b460c147658e411e3a3cac0658933132e207c58e8d3317f2305460b8c19183635446dd83d51b7a31d41be8ae3098e172422687e30d1a2884280817f0f2e20d40a486671cba3e34447857d0462146c2b289b11ee2205c0d78a2b15a2222a7c6cbf916de109c6f68e2503be25bc43d85cf099e05ac0378f8d194a257c75a8d2a9f1b0f745138f310a1a359c6b5885b09e6379c76189e50ad2145c79d80a49a67308c7208e5d1eed3b2e73a83051eea2dc45e488b115e22dbc7148bab10c22ad449a84a11c8e2e0410f8b7f17ee1344198863f04a6297442586bb1ca63b643768793179a266430088c906a61cb47138e5d1d96032c699893317f230844cb8d51103e0f5458e8f8d06fa3e0c2638ae311a60d8422687af06ba2b74510803f14b62b340bf830313d634ac64c8c9b118a319467888549a673db472e830518ea0df4170825b03460c8401686ab116e2dc45e488b115e21b2c15c85df1702087c5bf8bf709a20cc431f82530d76308c5b78e291756218455a89350942018c699837d16e22f244588af105da125c39e8bfb0d960ae42ef8b81043e2dfc5fb84d1066218fc12986bb18462dcc42586cd1b2629747298b6f1c522eac4308ab5126a128476c87a115821bb45e689990c0223241a9872d1c4e3ddc78581df046639647c34f519ece0e8c1014f538d1a14043cb8835138a2f345b78f5300c63ddc1198bfb1c9e3d427c8cded1c4a24c477b4f2b9ad2188c4008f2b194a0f741578b250ca603cc534810b12dd3cae79581de9f1f22bc3f44cdb9c8e393c542822918762932795c8011e563ad462ecd691da6359c62e885a9e6b0b7c56f4d2b832a11f414a8cef1cb634ac79a8f0b0232336c1dd8a3c9f1b33046848d0f1a263e1424f8833137e35547c5ce670c6e3e2634e84b50a221e8a7a8cd33179a3c2c72c8f5103bd3e1e7278f509f07032c4998997103e2c7457183d50f5e131c01f844d14423e0c0bf4f85819624cc4cb881f163a23542e4894f0e7200fc2268a211e7e05fc1168add06c23e0e1818f7c9f031f3440a4ef1896a18da765cb6f0c4620040ef8eb99ad23ae46528eca9e6b065410b840b08f93b1e7638a689e573c147818801032a0a544b785e702160e8c13f81e51ece080a7bdce1913653ae66b48ed71da6359c42d8eb906ba0f9c62e4eb9910a15a42784c5d9aa63b2e76583dc9aa737ac6a94f6f9d121efa7bace7516de38a45d58b7111622f245788861156a24d42508b81043e2dfc5fb84d1066218fc1298a5d10961aec36582b90bbe1e843768b4d179a266430083531b46077c79188011eea0c1431180cb1266265c40f8b1d1ede39046758c5d13ca13cc6b5850d10462c9432980f318ea0df457185c9046215f427c888f07aa131c226868d144214040bf8797106a05243338a011cba3ddc6118bf9182a306c2138dbb19ee38944b7887b0b9e2564267816b00de289c1ee8eb9056a21dc6e082029edf3dd44588b81043e2dfc5fb8b7117922bc426883310c7e094c52e884b0d763b647b78e7506a6077c7918801060a188c0658933132e207c58e8b81043e2dfc5fb8b71179222c457884d1066218fc1298e5311921cb47138b6f1ef62fe46a883d518ea0df457184c70b921ebc226803f0d1a2884280817f0f2e20d40a4866713d60c0c12a836115ba08b43fe8f2b046215f444784271bda33dc7128f349ef73db41a981df1e462004182862316de38a45d58b7111622f245788861156a) (q (ReplayFast.packedGroup 6 0x344c24f8341137e1a742888b4515aa1f3440a89890b92253c39c803f089a2884221817e9dfb0df47a78ae309f2172433e8d731cda3bf27d2cbdd18222fea7d1ce4d1096094c0af849705ee2d9c6f18bfa9f4320cc48f882a9e7b368c5bf8b810c02087c6958bf717063cf4726884b04a618fc0af85410662125c15c88d905ee197c5ee8c1117f63c5660a8c1900093e760748f9f82d20fb27cbc5c509853cf6695821f0c0223241a9872d1c523cf47cb8c1b182a2fe46d18b7f17023e145fb8e27047e1a4478484ed156a153c7cf823f0d2213b460d8c19182a2ffc5fb8b8116fe389c6d182750cbe156424b82b91f26353c2028541163a36ec1298ed91b7a394c7ce8b6f1e56188c646880103be3b5c7918ed318ba359c1f3885b06ba15a44428f15116a13c27cec3051896077c76b8d49008a20027cfcbdd1522094c0af8657092e3d7c6a784050a222c746dd87a31b7a12d47cf8f2b0c46323440081df1e1a3b5c7918ed308da31746b3842b0006216c38e82df0b5615a448785ff014a0a8c7ce4f9f860a312c6658cd119aa077c2138231137e3b5c63a863710020df450a8f9f00893e5e7cb8c111b462dfc5c08601043e34ac7a9833111b22fea7cfc11b0e3a297c2d583670bfe1dcc0534f9d9bce05fa7cdce9511a53d9638e85ab0bfe029c3b983670b92253c571803f163a207c151812702fe09ec7b28f389ea3131c2264f439e1a3b5c7918ed31d9211b46b383dd0856216c6528d530e3a0f9c2d5835d024e221413d81450ad213c27ccce4b1e3d3b267648d689f2f2e0410f8b7f17ee368c3008d2b17ba197c15c854104a6394c76c84650662002c2ac859f1e7a3e144cc88c906a61cb47148e2718463e5c45c8a5d1f323c0c3fa8ab50a9e3cac3118f43191a200472d81df12de3c8c0858f0d18ba079413f83e706ba06547a88a969e8735a472387f5156a153c2328331078e3d0a7ccc3051896335c0ef83411dae39b44008d7b1a9201127cbcb7f1b462fdc3008d2b17ba119419885ad175638a45b88b6f09423c762768691047d3d0e5fb8b6f1e56188c646880103be25bc7918ed71da6042c7868c5d1ace29a413f83e70006216c079835d05be194c442890f0ad22c9427882af1c820f745268e13188a30e455086351de93cf66d18b7f1702180410f8d2b1f0a2fdc0658933132e207c58e8f3d1a9e195c2ac825315222f7279ecda316fe2e04300821f1a563e1479e8cd7068233547a189bf019624cc4cb881f163a235452f8ccb1822109c08d88150f9a2b545a2851119a22fdc54882530cae167c34e8f1d093e34241be4f9587ca1cda7c5cc211a12343c689849f10663e2c4df4d4f91aa297c5fc8d4f18423e4c2e48ae306fa34246878d13093e20cc4df891f0f9a20ac56a89ab127d353e10c88150526046c6a74f939ebe14443d184b50b3e2fe46aa8e6d1eef18dc77e4f5f8b3e125434e891f1a793d961168add164e3d927a1cb81043e2dfc5fb8da30c022f7432f82b90a82094c7298ed90ab2167c7c2872d1c4e39b46bd8f429f0b2fdc60986bb1eeb2f74129865f1022150279ecd2b17ee087c3008b7f1b463cf476c863f0a820cc415c88d90cbe2f746088bfa9e7b3cf42768691047d3cf66958bab043e2664300872d1c522e045bf8da316e22dbc4418d451e122ad449a84a11ea60cc40058c231b462dfc5c08bf71e7a368c5bf8b81110635147848ab5151e1e845608bf71c4e2dcc7298a9114ba2f7423285590662167c4318d931eea393c5428f890cfa13e47c28f5f06f93dd60658933132e207c58e8e271eea0df457185c91ec6032c4998997103e2c7457185c913122dbc33e84f907aa131c3f18565142a08c428d82331cba3dda79ec2530c7e150419882b911b2197c5ee8c1117f53ae62888d3b892a1a7448f8d3a9ec30b7c38a4ef79bda3bda7c3ce450fbd3e4653e8f9099b73c8c62e4d3387ca2a6a7c6ce6d0c6e0d0425a8d051cd61e8a7a9cbf70c7e11947834f1d819624cc4cb881f163a2b8c2e48f63019624cc4cb881f163a2b8c6be85c89f1339b41a08d051f123bfa7afcf5f1c8e39040318a4c9ebf3d7c72c8f4d80c63c2a7c2ce47198234246888d13093e0d044df869d0a222d1456a87cd102a26247c28e4100c629327b1ce6d06823bf46828f898c6e3e2424f4f75819624cc4cb881f18ee31e46608d091a22344c24f8341137e1a742888b4515aa1f3440a89890b923e1439c844d0fc63cfc2b2842306ba233c45a8de49a5739d469581df1702087c5bf8bf716e22f244588af109a20cc431f82531096312c76b8801008a3dd44648b731db23d8a695ce751eea2e0410f8b7f17ee2dc45e488b115e21344198863f04a6212c35d8ed902ce180446483531c52389c1828f2b019624cc4cb881f163a23546958bf9184235447a7837d1a12343c689849f106626fc733869d0a221e8c25a86371aaa17247a64d2b9c4e38a41a988c90c02087c5e488b116e22bc4268833102ce0c147958f751ca22dbc5d58861156a24d42508b8116fe2fdc31f825310961aec7298ed90d960ae42ef82ed092e1cf436680b90dda2f344cc8b731b26308c6958b71179222c457886cb0572177c5c0821f16fe2fdc26883310c7e094c35d8c2316e6212c17684970d9a364c7ba8a5d16de38a45d58861156a24d42508ed901721e844cc8e411e3a) (ReplayFast.packedGroup 6 0x113426383d5181239d2774cc09019624cc4cb881f163a0df457185c91b362e6c5fb865704a6394c4b08af517c23ba47b6825b03461c1444d87970d1a162c41a844d02fe36142638303060a0f540a48f6918ba199c7de8427065e0f747128f911a5e3cc477b849f1ace396442d8ee11cc63eea774c27b1dd23b7c226868d144214040bf8797060620d47f884c101ae3f5465c83051cba05243338ff30606331c6648e251f2226fc1a08ef70c6e39640158ee1096a0f74731841f1e620cbc6b38d2f10b63eec24f4ff3884e223c7e98ff3065e34bc6b68feb093d3fce7f98ccf04613fce1a0841f096a18dc4df8ccd04613fc60658933132e28840bf83030e6e21bc30c82551e7e18747cc4feb9c463864683830301ae0ac419a89b31cc63b8472c8b1b11a60d841ae8add119e040c5af822d1fd633627f7c0d71f2a095276fc4c707aa3da462e8427065e34c46638cc90db634bc4df8341093e3b7c7108ef71cb21e5449880c50d4a3b82774c81f163a2b8c2e4898917ee19f47348d7b142a13e4447866707aa109c2638ded0db61134510817f1fb638941ee8ec91e6228046b3885b1d86108c116861906ba2b7426088cf06c2035c12a8fd50f8e05146328c9f1bca3ba46de8e0f1fdb193c43b4feb8b8e3f5479c8c6518de392c78f8de5093a0d244d14fe9936639647318ee09fcf3a543924fe5819624cc4cb8a211e7e05fc30c83030982035c7ea4eb59d6a123a65fce631de93f8e19e80609faf3f5c6168e5d02313f5e2cf80cb1266265c40f8b1d1a9e3f74226868d019624cc44d827b1f1219f427c8e53132e207c58e8da31fae0d5c2ca8fe3019624cc7ee844d0d1a226c13d8595132e207c58e88d514be08646d18cbf19863e141498bfb17fa378c11889530b8e26ec72c832b1f3601827f1c37d15c617243d78989007e28545fd8bfd1bc608c44a985c71376396403088d306ba123c0a889a29faf3e2433e84f907aa032c4998997103e2c747eb837d15c639a426385c90cce11344c4868d1442205450a889b02fe09ec18185951fb60f747988d6710b608c46668ccf137626fc1a082550f9a0d8456a8add168a08b42888ec30d3a388c24f4d3589f231747e98d349a57343c6888d1310660d044df891f0f9a12546954fe1968a34347efc5111066247c24a4d418b3e0adc19787a3083e14441a084950d3a247c6a04c5d89f23da433e8427198e332462e4d359ae634d27eecf890cfa13e41ea8739098e17241be89891f0a20527edc5951bd6329411889bb038228bc0308fd99f3a07aa7dec303084e33dc7128fbc9faf032c49989971982330c7c288151312172439c844d0d1a288479f889b02fe186413d84c101ae0c0c2ca8fd58a6232840aa4d51919a00fa78ace4d1e293c162f38f049e0707947814f6b9ed6008a6b4c2af1ad139d673a8d509edb3db41704f699ed21bc27e9ce750af9360673a8d809cdf39d47374fd193a22a827e7c73707ca09927e6ce7517f2354463a837d1e1a34dc236885b1f4e2c745718d4f1f96195c76c4fcb8f5e233401f4d378472199c7aa8b731ace14bc76988010c460c146288ed51d5934ee2cf8d3a9cdb167c21e8e6d0c6e2b544df8d37127e34347d0cfa1135539de5fc8e769ab739d45fc8d5a9f932b545a283409f8f332c66a8cd7084e26fc1a0811b168a205456a87cc9aeb08e433384e907c2217c46f84570b263b247988329100218c431183051d5a39e46ba4fc5800614cc3de4fc3860a3f0631188009f7f33ec67f83789f7b00ac77b4fbb9c3233e471189b31d860cd47dcc3e50c313ede4878fb58a66000a7d9ce570f3630e41114fb190ee06fc2294f83906a1e5c28084431f053ebe4dd806098bb0d04647c9bf083e3bc27c6cf991e7d3cae22581189f47130c77c8a6e9e0f398c31d4f5387aa207c58e8cbd06fa2b8c26387af089a00fc51085ef02fd3e166848d111a26127c1a089bf0d3a1f34695c5111e7b2d1456a4f5b889a3d6a7d2cfa51e7a39446d18b7f1702180410f8d2b1f0a2fdc46483531c522e0c0ef8f0d08da3d4c60a8f071a9e2c747d38e4d10963eaa7a9cda316fe2e047a9833111b239445fb8b831f46368c5bf8b811ea60cc446c8f2b18222fea795cda316fe2e047a9833100163e146118e27047e1a442768f09156a153c0ef8c7506fa3c342368fa7163a2b8c2e48989102a1fac46c8e5117ee2f7432f85590572167c2a082b71db20cbc77e83051e56188c7c68c8d191e33cc400827f199e26fc7918ed317f60d046b987cd18ba359c27c8ad516d6216c1ea87af168a1304263803f0e222d643f189d1072e0d6c74e8565018a06fc6ed87271f513e360ef8c7506fa3c342368fa7163a2b8c2e48f2b19e626fc7c68d7c9f5b3dcc7d34fab96ce094c17b865502bd3c1e5fb8f069f5337343c04efd99ae35ec73683409f4f08e43338f5516e63e9c311842b1002364477e4fa7860a312c6288ead1dae2ba41458801161201142978d9110b53bf67698d6710b53d1e7a380ca9f4b032c4998997103e2c7479e8da316fe2e04300821f1a563e145fb8fa51a9e3c1e32b85591e0d3e966d18b7f17023d4c19888d91ca22fdc5c18fa31b462dfc5c08f53066223647c28bf71f4a032c4998997103e2c745bf865f0ab20ae42cf8541056e3b641978bfb1dfa032c4998997103e2c7446a8d091a22)))) (q (q (ReplayFast.packedGroup 6 0x307c8178c1f1736366c5fb8c0f1866094c31f833111b22fea817cbdd0fea197c2ac8ab505723bfc2a7854104a6394c06f82db185a077c7868d751a6e11b41ee885b1cfa3294709902f0c460c1465a8cb7197635ec7b285c91f5940be7868bf7100209fc66d8ef516d632cc2608b59205a40ba819cc7506fa2e6c6cd8bf7206640fc0ef8f0d08da39f438e85ab0bfe029c3b9836714be4104311830519aa356c73b89bf0b9218dc57184b5163a1e8c40f851120763d7c7298f42a07f30240ef903f18ea0df40ef8c091736366c5fb865704a6394c74b8623060a332c213903b103e2c7457185c919a2223c7e982309d2f366c5cd8bf70cae094c7298af503be3c342368e7d0e3a16ac6ba83dd1a6e216c7098ca517c22dbc400827f1e463b5c66d83e70f7e2dac1ae8add098222140ca851516b23a5c7e38d7507ba32944008f2319b60f9c1ae8ed7110a40c27e3c27b024e207c58e8fc7067a40e27e3cc0918ea0df457185c9194a2bd48169035137e35f431b84b5083e0d046648427111e3f4c118503f8b3e40fc2cf8c7506fa3c342368e7d0e3a16ac2ff80a70ee60d9c52f8d7507ba34dc42d8e13194a37ac72e8b9b1b362fdc65b8cb91f8e3bf428885c9129e34ec34e8ae3093e2c7440f8127207609ec729825309de27742ca803f156a169c2818a8f1dc200c472c8e5505e23ad4452503f860a188c400903ea06731d41be8b9b1b362fdc6d18b6f17ba11943fa865f0ab20cc455a82b90e322adc47a800b151e15041299033182e30646108d4f1ebe2c74288881f0f4612d473681df1e1a35d469b846d07ba216c73e8ca50e3a16ac2ff8127014e09ec3b9806506ce297c73b83050c4620047918ed719b605141f3861f06ba22142788e2f160215947b889b1047a2eac72a866aa067308c0ef859f1f12394c63a837d04722dbc7868d751a6e11b41ee885b1cfa37ac6528e130e3a16ac2ff80a70ee60d9c72e8f0b0232396473185a712520bc41f38b6b06ba13044428b5904ca40cc33e84f90b921ebc6bd803f060a188c13f887719662944361503395c62c7440f812704f6165481988cd1fb216445008fe0a06700fc4a78d7b1afa0c144dd8a2f0c4620048138ed69e87195c129504183be200482081df1aea0f74652880119b60f9c1ae88851dae3c8c69b885b16de3d0c2b4833d09e13d0e0ef8d7507ba32944008f2319b60f9c1ae819518ea3b5c786827f15ea40b481a8d9b17362fdc32b82531ca62dac2608b590f7e2b7428a865d16be0e3c6258d3710b6384c5fc8e7517fe2f841be8bab1e8632fc40f8b1d15c61ebc68a856920663bcc71e8cb3034a2542779c9031dea21dc2958ef2a083353c58e881f1e8540f66ba83dd194a336c1f3835d110a3b5c7918f0d08da39f438e903d0b553d0e76b8c4b060a2dbc7a1503f83be35d41ee8ca519b60f9c1ae88851dae3c8c7c48f0d08da39f438e85ab18ea0df46aa85c915c62c7440f903d824e40c413d503b9e1a11b473e871d0b56049c815827aa07315a42785037996640ba81accef19e61a0265fcd051a0e32fc66c50338c6a274477a8ef310ed32fe5fb8e191c4226cc8178cbea06334dc42d8b6f028a15a4278502d9ece25bc08583a31e06080a74bcbf7065e34c415b8d2f1cce127c6818e1910663a5c71e81a520593a5e70c8ef51f62398c74b502f9c7a40b631a8950a05735d41ee8d3710b6384c3158d45194a37ac4418595205632d465b8cb91faa1c94566835d15ba123c3df850f1316257a815cd7507ba329469b885b16de0c1431188011e463b5c66d814507ce0d74442856909e140a665a8cb70fb540368068fd4a04f15a42784fe194a221da77fcd41096a10f431b8ad51dfe26fc7f08340a04b39341f74d3d856e34bc7338d3c9fd326cc09e851506ba2b745af85d501f61e543548cd89fd7386472e80cb12661a3444d827b0b2a265c510817f1fe20c0c71184c1066a3fa47f550238db63e42810ce5d035e28ac770501f97f239d41ea8739098e17241be8f8b1aa940765fc80cb1266265c40f8b1d1aaa17245718c7506f9406e7268b66a0332fec611873d0caa07ea80bc5c503fd401e29e863d200d40562b588769fcf1e5c41a8149060a32d465b8cb91faa3f9c28750138e0a226c3cb868d106a11340a48d85060940466b584f313ca321c59584f0a01f33c4806ce4510a93e8e6f589bb145e07047d187daa01735ec2e45009819624cc4cb881f163a31d41be8ae30b9230246aa4fed9b7a38347f64f5b9eb60c127accf590609401e0bf8357007d401672f8826a007032c499889b0d1a113426389eb1ed600fa800c68d113609ea647cd310e2234bc6b6849f0682341c6474ef19de226fa7ffcb1314a216427fec5911ff73acc3614ff992de21ec2e74ff7818a127c69787109eef10f456a87a3168a12d47bb4ff59caa272c45988329fe701b420e8b229fb33c8c76b8ec9028a0f740308deb194a3f6264fc6671cc618ac6a2888316b2035c1328fd50f8e16440368c99193a327c4e5893b1066095449480e914ae0fb466d8a0110ee294442d8d671e620f7470685cb081a257a69ccf891cce331c6648f91137e0d0431b84b5083e0cbc6988d2f018a127c3528d389def332477b83411c42107c24f8d2f065d3fa67f48ef69f2338743ca8ef69dd30df406589331dd2165413d889b0d1a) (q (ReplayFast.packedGroup 6 0x80a7aece530e3a16ac1ec87b116b20d7456e84c1091e2b3439b850f04f6049c510825513b205fc4258fd49e433c8443b4f679ece25bc43d83a312b2080a810c84b1f4e3d92803c1df1dae122c71383531192077c6ba83dd194a336c5b584c116b20f9c1ae8b5f019a06544428af5205a3c8c69b885b1c2640d47f48e2706a6232457a8d9b17362fdc32b82531f4a38ac3f88a230ab2077c6ba83dd194a336c5b584c116b21efc56e851507ce0d7432e8b5f019a06544428c751e4634dc42d8e13200d3fa60ef8ed718962dbc4b7810b0ad240dc78184f110ee04b420d8c230406327c0fd86271a02125c673873d19b22ff45fd4feb8662002c6114ec193121722803d02d206a077c76b8e5317362fdc6d18b6f12de042c2b49037197e3c0c43b8ef50c9e3704101801f0c4e2f746928bc90d0132fe6258bf70ad240dc4b784f110ee042c3278f031b82080c64f86271a02339c68a8cd919ea32fa790c41b1e41327e45d8202a03b18ac7158bf70fe2195c817ca23042a094a745c62b1d153f5e09f8bdca06738f452889509f4b3e943158d45110628e445885a51172087c4cc86011c5223241a9872d1c4e2e6c6cd8bf71b4640cc7d2862b1a8a220c51c85a51172087c4cc86011c5223241a9872d1706389c5cd8d9b17ee3f5c8178c1f181e30cc129863f066223645fd502f97c240bc0ef8d3d019624cc80f844d0d1a226c13d85010f2e165441a89971442207c3f18d9b182a368c5fb8c1b163a353c1b98dbb1b7a2e6c32b825312c229c436882f317f239d46108c19182e2ffc80e8f8b06fa2b8c2e487af1ab63ddc18285110292199c4b7887b0b9e133c0b5806f0d2a0ca43888c9f1ca2401c0629025078a3d5472e8b7116de3d3c0bf899102fa2764770885b1cb2359c2978f3110760f746a68deb194a0bc427983ed13ca295c0a28ec0993f032c4998997103e2c741be8ae30b921a3444d827b0b2a28847298c9f06ae05fc7f88feb0606130424f890501ae0ac434e87c71cce324464c8833129a3fa434680cb1266226c13d85951fe213041588997144205fc1818e571cba40844c88b3b1dc2395472c89a3163618747ae4fe9818a3e44213888f00ce2b247e98681134633ac1184c9f819624cc4cb881f163a0df45718e750f5e36f4729803f193e399c34e849f1a0e38647f58e4d07de40840628e1b05323fa264fc0cb12661a3444d827b0b2a394c4198d0d129a272c64f8e4d07de4084062831900da11541ae848f16be268c4dd902319b1327e06589330d1a226c13d88331396253472e8595132e28847298bab079a05fc7f887a716920c0c2608331156a327c15888f5166a3b844d1866b1e32390430e81af115a1592817c1df205e2e6c6cd8bf70cae2bd4538896107d2094c77480cb1266265c40f8b1d20123c941be8ae30b923ddc6478c091e8e355c7374f47903e2c745718e511cea0f543d784c7089a1f8c5108f470cce39747288bf7119a160429e844310b61594062817f1ace37745658ed31e6216d450083dd0a1a37ac6528fed10462c9432980f317f61cf424b81fb18461c9c3528fb11dc21e046598e3d1cb2371c1788ee716d613045ac85cb035225427a3c03f06ae05fc344863d0aca03144c88b3b021e4062774cc7506fa366c5cd8bf70cae094c77483571e8e400c2ca827a9e8f30245f0896106fa3d1c065893311361a3476f844c9e8f09ec6cd8b9b17ee195c1298ee906ae032c4998997103e2c7457185c91ca63b7c22687e30d1a14043cb88351e8e397469a8cb50db60c1421381491ed2223c3d78fd3007e3f6472c8ee117f608c439e8ccd199e1aa424b89bf068207ec31b8c23096a1a947a04fd98cce366c5cd8bf70cae094c7298fd914023fd47318bfb04621cf44dd849700c207ec39b80e91846130452b892904ca0fb443b8591194e294475f8ce910b53fd67c48e6716da25847708bfb0462236439e85c713760cc424b80610f2607ec4698f1918460d7424789a308663fd439385649a6b0df45718d351f12399c1be8ae30b923bdc72c8ee11a72109c4478fd31f5a130439b8255137608c27d6c0d7193e3f540a48cb906093bde58d88d306c20d7456e848f159a3f5467889bf0c6e12d477b8427111e3f4c11885c7137605444d14d35807e39d43d74f479aaa1722817cc090196167c7c48933132e207c58e8c7506fa2b8c6aa85c89faf077c5cd8da317ee18047d2862b1a8a220c4588bdd0ab2167c15b832f1b36087c32f82b90a82094c13a849716b61fd455a8a8f08ca0cc446c85a51172266471488c906a61cb45c18e271fae40bc60e8c1f01be0b6c7a38989102a34ac1be8d351e9d40be7138b830e5a0d4c4648e290c02266410f8fa50c56351444188b90b4a2e6c6d18bf711622f742ac8465066223643fa8ab5151e09d424b8b5b1b36197c15c854104a63f5c2cf82b70016032c4998997103e2c746a78f8918463f7433e844d0fc613e45108c7506fa2b8c2e487af1312205450a902f06ae00fc29e8fad17fa378c4a98231199a333c4df83410f9a2b545a28711137a03127d6c465066223645fd502f8e5a39446cd821f17362fdc32f82b90a82094c72984010fea2ad4281846506622adc43187191f4a18ac6a28883117226645b98b6f079a364c0bf8e570d1215940878b3b186a22b4720861ea06731d41be9033183a) (ReplayFast.packedGroup 6 0x3c8c34d82b51002279431184f3060a35ac65a8cb7197232ec2868823164a194c07990211d4940be7d28f09200e31d41be81df1e1a11b473e871d0b560d4c6ba83dd119234dc42d8e13194a37ac713895f07ce0d74467902f0b3e122c3498de504f6049c40f8b1d15c6353c77e85c8a05f0d4c0ef8d7507ba232469b885b1c2632947138deb12be0f9c1ae848f110a233c803859f18ea0df4786846d1cfa1c742d585ff014e1dcc1b38a5f16de40bc4488c8b208232dc65c8cd50c1a26fc13d9027024e3bf47e650419192077c69b885b1c4e31d464283531aea0f747098ca51bd6257c00182df121e31fc1508de715423c3478c83e706ba221446790070b3e11b473e837d1736366c5fb8b6f060a379431184f110023d74816881f0a9e2c7455a8ae31a9e27747ee8f8904a6113433e8a2109f205fc3d78357119a00fa817c35303be35d41ee88c91a6e216c7098ca51c4e37ac4af83e706ba065481a89bf00060b7c4878b6b09822d64066838f110a233c803859f1e1a3c6463a837d08da39f438e85ab0bfe029c3b9836714be3e943968e2b1736366c5fb8b6f12de40dc43b9027205e059c2a7836b06622ad415c800b067227742278c2304a6288c72990410b3e3e2433e84f91fba11341a981df1aea0f744648d3710b6384c786846d1cfa31d41be8e2716de0c146f286230ad22004278810b1e0640ec56c884b1eba207c5108b1d02fe2b8c6f38fcb014940ee4648d3710b615a4729812d184e167c7c4867d09f23f741a98d7507ba384c63a837d1c4e2eac3c1844b125240ec40f8b1d0fc62b8c3d7803f13a22a841508903072e37c472a8565193e292c459502f97ee0d4c0ef8d7507ba32944648d3710b6384c7138deb12be2dac2608b59206e3c3478c8877200e1cb45cd8d9b205e077c6ba83dd1a6e216c7098ca51bd6257c1f3835d032a40d45b584c116b21efc56e85150cba2d7c0668885119e167c786846d1cfa31d41be8e532082394c5fb8c75206e077c7868f191e4225bc1be846d1cfa1c742d585ff014e1dcc1b38a5f043202544df805306a20c146f286230ad220040858f03193e080c680862706820f247f481df1e1a3c6481b887717ee3bd43278cbf0952309c09b8d3b11560312817c2530c7e0cc40058c23025a24a477a50218b3e3e4c77e4ea59e1a3c642368e7d0e3a16ac1a98d7507ba232469b885b1c2631d41be82390cce3e943968e271c562e6c6cd8bf70b922b8c58e881f024e09ec815825313ba2ad458f854f1446408c7248ea503fd40ae786846d1cfa1c742d58c7506fa17245718b1d103e049c13d8e53204240aa784ce2b1736366c5fb8da316e2220c6a2862b1e12357c26883310eea18fc8174f098c5638ac5fb8f09156a2c7c51182150bea3dd27e6c81f0b923dca73bce7706822d141188ad51ecb1f341494f5d8e3a16ac093814504f5409e38e85ab1a9e3d7c58e8511103e1e8c09384b504f618dc73b8de5028a409a820ccb5196e32ec77e85c915c62c7440f903b20432b648104cbf83be3c3478c8c7516de0c146f28623100232fa803c1df1e1a3c641a98d7507ba232469b885b1c2632942368e7d18ea3e943968e271c562e6c6cd8bf71b461fc432b855915ea407451182531a8a39244419007186630b45ee813f1dea069482085f713163c8c4008623060a32d465b8cb91b0a11347ae9036a08306940ef8d7507ba34dc42d8e13194a37ac4af8b6b09822d6481b50079f4a38ac5cd87f114462bd42ac865706a6077c6ba83dd119234dc42d8e13194a37ac11c86670e5a389c80388010c460c14756828b1b0e14344118b250ca603cc7b390410bee257c1f38b6b00060d7426082df019a2d64487902318fa320c71c88bb1be20a82820cc750472199c756828b1b0e14344118b250ca603cc7b38d85089a32e465b8cb51b362e6c5fb82531c9235d41ee8d3710b6384c6528f0d08da39f48208cbb196e32d46cd8b9b17ee094c7298f0d08da39f463a837d1ab617245718b1d103e40ec76c884b1f9a3d92820d04113160ad47ae9022a08335d41ee8d3710b6384c6528deb12be000c16f890f16d613045ac87bf15ba2b341f3835d019a3ab41458d870a1a208c592865301e6366c5cd8bf704a631d41be8f0d08da39f438e85ab0bfe029c3b983670472199c6d18cb9196a394c724896f10f640dc4ac9041027e2f740108fd4a08321dc77a864f058e12a46e0820311e622ec6f882a1014a274401f894f1af63ddc64787330189401e0ef8ed70916366c1b98da317ee401c60d8c151b7634f45ff8bf91c4e0d4c46481df1aea0f746528cdb00060b7c4878b6b09822d643df8add0a2a0f9c1ae865d019a065463a8af5205a3b5c7918b9b0cae094c72985591a6e216c709837d206a410409f8bdd17c240f440f8b1d15c617246aa8f770e2225bc0858569206e3c0c43b841b1b9a327c10180c51bde37c46f98627026e029468a89f11365410663a81df1c4e0d4c4648d7507ba329466d83e706ba06547918af5205a40d46cd83731b462fdc60d8c151b762dac2608b590f7e2b7428a865d16be03344428ed718960c143118b9b0cae094c72985591a6e216c7098b6f20822f745e4868112de042c2b49037197e3c0c43b8d251b82189c1014ee9903e049a78cc239140209fc76b862318960c12811cbf712de21ec81b89591e42))) (q (q (ReplayFast.packedGroup 6 0x33546658cb9196e32d402280a9101e2ee45518c7506fa08e43338fa50e5a2e6c5fb8da3137e39dc7be8d5b1af60d0431b84b5083e0cbc15b8d2f1cce35044418d450c5639645c18b9b17ee368c5b8855903da25847a68c1317ba357c17684970e7a39742f98c2912a62fea7a6c96109b215644418d450c5639645c18b9b17ee368c5b8849f1a0620cc6068bdd0af2357c5358a3306c63d343ef4f7d8e3a16ac2ff80a70ee60d9c4a7803f119a3df273bc71d0b5617fc053877306ce297c66a89bf1cee14445ac84c10e6e32dc65a9023194a38346f58b5909822dac1788e590e6e33446658cb7196a15644b08efd200e3e9c6078427111e3f4c1184fa797ba0cdc7854efd92c223942ac8cd5137e38346528deb19ae32dc65a8b5909822dac39b82f112be396471a82b5200e356c6bd8efd068218dc4b78e67096a21ec20f8959065e080c697849f1a0620cc1938fa7179a112c10d4fa797ba0cdc78550239ebe350425a86371af6401a74ec87719663a72803c71d0b5617fc053877306ce253c01f88cd13d609526a8c80103be3c346ba8d371e463c641ee885b10ee32946a98e0d19662dac2608b59034a2542810cbf503be40846a88c47189e401a810cc4918a2401e7e18ed69aa3077c5b783531aea0f746a8869b13ca13cc6b5850d10462c9432980f31e4620043118305056a38d48038ca51f4a3c242068c7506fa3c342368e7d0e3a16ac2ff80a70ee60d9c52f8e770a2233544df8fa51e1232dc65a8f1906a635d41ee88c91a6e216c70982390cce1cb47138e2b1736366c5fb896f10f625641019021197232d47098e2b17ee1fc432b8af51446094c8118e49026a394c3d88add159a3f52810cf5f1a8212d481086371af6253c7d3825313ba2ad458f854f1446408c7248ab116b200fc26088cd0e6e09527d3cf0d08da39f463a837d0b922b8c58e8e5301be0b6c7d38d48a0431c742d585ff014e1dcc1b38a5f1cee167c288869d197232dc65a872d1c4e408469d894f093e38648158e49026a2ac401f84ef119a3fbc7ea502b9f4a3c2419381611c2637ac1a98e271c562e6c511902b0eea1f945ac8331146613042fc828f16d6086c1788bcd1cb23c2a6a8cd51205a0d4c0ef8d7507ba232469b885b1c2632947138deb12be0f9c1ae88cf09163792816cd5120593d9e28884950d3a247c69f4e7799aa26fc66b8cd104321e8c25a86371ced35467d28f0903be0d4c6ba83dd119234dc42d8e13194a389c6f5895f0f7e2b7456690071736366c6a88cb9196a38ac5fb87f10cae288c1298e49026a394c7ea4d519aa2356c6bd9021183a3bfa6a8c1df1d5a0a2c6c3850d10462c9432980f3196e32d41a98d7507ba232469b885b1c2632947138deb12be0fb452b80e900060b7c4878b6b09822d641f3835d019a401c63a837d1e1a11b473e871d0b5617fc053877306ce3e943968e2b1736253c6a88f0d08da39f463a837d0b922b8c58e871d0b5617fc053877306ce253c78c8d3710b608e43338b9b1b362fdc58f844f156a0ae44ee836b04a63d9c8118e3911e622ec8178df1007e02941ab8fa69aa3288c7248ab11aa20952816cfa51e120c14311880106a6077c6ba83dd119234dc42d8e13194a389c6f5895f07ce0d744678de500060b7c4878b6b09822d643df8add0ffa166c5af80cd032a22148038f0d1e3211b473e871d0b5617fc63a837d1c562e6c6cd8bf716de25bc08585691e0613c4816854f06d62bd455a82b913ba113c1298a231562349416d8c1d183e3bfc33e84f91fa23d72692c37d0e3a16ac2ff80a70ee60d9c2cf856900060b7c487833d205e00fc4a78f931f1235f2816ce13194a37ac5fb902d206a40dc7908c9f040637c46f98d010c4e029472f8ce7157a33645fe802b0e66048c04181b319263492815cf091c8e38ac5cd8bf716e2288c3ba8b1f089e0cc455a82b913be0f1c4ee836b1e4240cc01f8ed91102210c752ce4504ad3d765718b1d05463e9c0bf8de7014940be4e888cd154134966928680a00f077c1a98d7507ba32947d28b6f200e40bc60e8c1f1dfe3c247ae85f7081a262c7918a2f0d360ad440089e50c4613cc6be83051ad632d465b8cb9197614344118b250ca63a940794f5da00e40bc60f8c1d1dfe31d41be81df1e1a11b473e871d0b560d4c6ba83dd119234dc42d8e13194a37ac713895f07ce0d744678f5d091637946bd85c915c62c7440f81270d2609ea7aec35303be35d41ee88c91a6e216c7098ca51c4e37ac4af83e706ba19742478fa5205e3c248038c1f183a3bfc6128f0d08da39f438e85ab18ea0df43968e2b1736366c5fb8f5d196a32dc65c8cbb19aa335c6bd902b0b92094c57189dd163a2ad440f8b1f024e288c13d8e49114a143c6948d149ebb077c6ba83dd1a6e216c7098ca51bd6257c00182df121e2dac2608b5907ce0d7432e80cd032a22144678c1f183a3bfc33e84f90b3e0adc7868f1908da39f463a8b9b1b362dbc1828de50c4620041be8bf712de042c2b48f0309e23d7440f8b1d15c617243d78989102a3f4412989dd156a153c3f5902d184a307c81a9037137e21dc3e68ad51e42327c1018df11a02189c15080a50682345472f89d11ca22d1409b803f0e2203142fd8dd91f513f463d780df007e3f2c7e8502fa00e077c1a98d7507ba32947d28b6f1e1240bc2fb840d1316) (ReplayFast.packedGroup 6 0x2f9c1be8f6d04b640840658933132e207c58e8ae303be23243968e2717362fdc6d18b6f1d6625bc7ff896f2042032c4998997103e2c741be8ae303be389c5d58b6f119a00fc7b587af098e13e42268fd30d1a140444d8797106a3bb418281490cce21ec2e784cf02d601bc513850d1ad613cc4f28635034a3fcc2b4848b07b20d74442838f120602d413d8145202208c27ffcf850a1a289c037816b099e173c43d86671cde18dc25a8f4d007e29447fe8fff1f9a30b46198bdd066e222c72c8fa905b605fc6c1858b1eb13ace7298e49019624cc4cb881f163a0df4571867d09f20f543d784c7007e1134466868d113602d4759827a9e5b3bfc33e8e6909f2199c3d7803f119a3e142868a271e5a01ba7d4c3031abe2c6c79a890e9b0732e465d8d85089a3f927e6ce6f093e34bc197841f1fd20c140a488350f2e1404346844d098e407c1ea904109f13fa666b8d5b06813d367b587af098e3bb47ad4f859ad613cc4f286351fe615a41fa8aa114ae0e7a776c4f91fa63bb27f9cca7034a40da759cca7034a054481b8eb31fe53fee6678d7c9fff294471e8cb316263fec7ff503d86fa344481080cb1266265c40f8b1d1f4a23247138b9b1b362fdc81e8fa51c562e6c3f886571db218ac6a2888317ce1e0c511503d8b3e353c77f8f3d0cfa144427c869d07aa131c2268a21207a394c06f8357093e05fc7118ec3045a2b740d086351abd40f612989dd156a2c7c7b18bf51aa13d8e715862b1a8a220c5f38783144534ae1508cc19b122d627f8c0cb1266265c33e8d7b09f20f54263844d0d1a288444d817f04f60c0c4ec8ff10982035c7ea8c6518f22c6c12a8cdf1af931e66f388d306c22b7c1ae8add05be233c081822d121e3ce40528c6f1c9637945808f1e98ef27646f383e70f7e000c1f6835d15ba0b7c52b8103045a243c0748f39014a095472581bd1e3d3d766888989102a40840658933132e207c58e8fa506a61cb47138b9b1b362fdc7ae8c7718f232f46608d131a561fc432b8f6304a640f40658cab1f093d766889021019624cc4cb881f163a0d4c7138f5d1dfe34446cd8b9b1c4e0d4c8108f4d1eba3ddc0658bf70cae0fa41298fe91266265c40f8b1d06fa2b8c6558e51119a1ccc4ec8b17007e3dac3d784c709f211343f18fd3144215940bf82db1cea3f3427c8f691f12323c73380c51bba360c61387271f523f2a6c1c8331a06343424f89bf1a5e0cbc8204fe99b362e6c5fb865704a6394c3f8837d2042032c4998997103e2c745718fa511920d4c3968e271fd22fd480e4fe99a8a3fa444d868d089a36148154fe9995638ac4418be714463fa401f87af09f23f4c7ba80e914ae0fb47e6503d8cfa13e46bd8cab1bd638ac69282f107ce1efc1f6835d15ba295c467822d01d2379481e8e4914462f9c4418d450c56212c4f58f3f007e360c226503d9fc635f27c2ce511266265c40f8b1d1312205469583e90fe2344c33e888f09f2343c6848cc3197a37ac7158d250e66276458b88cd05e200fc3df87af15ba1ce4566844d0fc628842b2817f05b6212c24f862b1a5e35144418be7144639247ea86db084e2fe46f18f3d1f0a1c4473380c510661c9c7d44d2b8b3e353c6958c1d1f093d8e7d28e2b17361fc432b8ed90c5635144418be70f06288a77fc59f1a9e3bfc60e8f629eeb39241188faf016a09ea65fc02b0db62c6a7d7c1c11f5d3fa67248cab196629447f48d53081a40cc5ac83f50982295c2c489e71542321c7f94fe994a232cc5b5800309820b7c5ac890f20663214550503b816a09ea7e6cd53204f28bc1184e7597f239d2820cd7318b93f2e3df8add0ffa0f9c1ae865d1bd6109c6638cc9005633dc36d8d151c42020a7d4c6a5137a01c27aecd7b20553ff671e8cb30afe13bc7fe4d25838235f2816cd53145e35f27a6d021019624cc4cb881f163a3d342cf8d4f1fde34446bd83531c4e40aa7f7ceff183a3e22815ccab18e231cc0d2903707b22d641ae84c1119e2dac6f2869b1aa535267158bf701be094c4ee8ab5163e1e0c5114fab97ee394439989d9018a05fc6ee83571f553d367d28e2b17361fc432b8ed90c5635144418be70f06288a688d021019624cc4cb881f163a17245718c7506f93f8e0e08fe29a27344c4df8d110c6e3d3425a4d4f983e353a7bcc4cf1ef20f72792c9bf0c6e12d47a6837d098e113434685010f2e20d40a48a0108ee21dc79290370cba32141ae8a1f15412f3620780cc9e9b343c7a64fa78f1e0312792c80f007e11dc792837d098e113434685010f2e20d40a48a011d3221dc68a8cb3200f11fc3614efd8cae1fc47d28e2b17363b643158d4511062f9c3c18a22a047159400284d516cd3b1601f89eb1d8a2c8a6afcde713b21c0a7a6cf25183a307c41983411cce3e2e20f82b7065d3c967c58f249efb348c68a4f3d9312285440a8231199a333c4df83411e7a1f3274ec4f91fa608c2795cc0d1e553e4e7bb89bf0c6e12d469b82f31f26350269bcf1516ce323c78ccddd018935d66f08b669aa338ac5cd8a2d1db2288c4ee8661163d3ec671e8e130b3e1a7469d849f025a3ec477a80c51cc6386c399899301f540861a98e271192408471984771aa2188c18281df1aea0f746528f0d1e3221dc7068deb1a6e216c74e8b5909822dac17887371d5a0a2c6c3850d10462c9432980f319ae)) (q (ReplayFast.packedGroup 6 0x2564267820302d601bc513850d1ad613cc4f289d1091615a41d183ad1542287c2c4835d098222141c780cd0b3609942788903193e189c2c8833d116a14ac6808e5f1cc606cc77a8299025a3baa762cec91b362e6c5fb865704a62bd440f8b1d06fa2b8c6d187af1e9a39d45008fd71f1235747338ed9106530c66cd8b9b1f4a40840658933132e207c58e8d111f2e3bfc80e8e2b0fe2288c724823f1e122fdc32b82531ca607b47b1837d1eda096c79681df11920d4c3968b831c4e368c6f58ca51862366c5cd8fa52042032c4998997103e2c746888f971dfe40746528deb1c561fc45118e49047e3c247bb8f6306fa2b8c79681df11920d4c3968e271ed61ebc26384f9089a3f4c346889b1d8a3dd40748a5707da409c4af4c31807e233466d8f2305b630c46198fd71b0628041828149106a1e5c280868d0b1611340bf84c706060f5463b8f6905e23ef472c802b12a53c8e6cd8b9b1f4a40840658933132e207c58e8eff203a32946f58e2b0fe2288c724823f1e122fdc32b82531ca60dcc7bb83530e5a389c6d18f2317f2305460d901f1a7a356c6dd844d0e220c14346850111361e5c41a8149140221dc6e680c513260bc41f68a5701d232fc213888f1fa608c47d7903a9e4732946f58e491266265c40f8b1d1dfe258457a8f7706fa3db412d81a317ee323c7c48e671aba20cc76c8a011cde36048098637096a3f346828e5d016a112c13d8f5d12be0bc42fb898b1cb2264c0158fe7018a1404352868d1116113460484c7084e3da41ea4f5d87ce1efc1f6835d15ba295c5af8acd01d232fc7d78cd9196a32e47ea4cdb9dae336c00182df121e3d726aecd031a16343424f8d5d06813b6676c88769d8b207c58e837d15c61ebc7768e751e9a366c5cd8bf70cae094c7298b6f0e663d4416d8c8f018a37747628a011dae3c8c66d8c4707ce1efc1ae8add110a296c566848b0ad213c40918145201e3f52762caf506e6366c5fb8da316e621dc7908dcd0c9e36ec0968da718461d9c0fd86550fa93e5e7b19021019624cc4cb881f163a0df4571867d1cd213e41ea87af098e1134346889b1f2e394c6888d551e7a144481080cb1266265c1be867d09f20f54263844d14423d8c40f8b1d15c61ebc01f8e691e5a077c7d288c906a61cb47138e2b1736366c4f58ec50d76212c11f821502fe0c0c63b8d511e124074511859f1a761f9434e8a33093e0a3c7dd8e63142e3caa762cf632042032c4998997103e2c741be8ae30cfa13e43d7803f13d634446aa8f3d0a2212541ea84c7089a1a3444d8a21119a39a43338f2d03be3e9446483530e5a389c5cd8bab16de18ac6a288831d8a18ac6a2888317ce3d8c81080cb1266265c40f8b1d06fa2b8c33e84f90f5e00fc68883d5098e1134346889b119a39a43338f2d03be3e9446483530e5a389c7158b9b17ee2eac5b787f115ea288c6a78989142a40b41f68a5701d23dd26a7c3dd1d92280479080b504f6353c43d896e9d8b167c48f82b70e223b145f38989142a38ac5fb8d25205a000c1f682df14ae1ef40748f75163635f451183031fc6113c0bf8ed705720b6c500836b1f6221da762c3dd1d9228047628c1d106625bc43d85cf099e05ac0378a270a1a35ac27989e513a2122c2b48fd100ce14ac77e4f979a22366c5cd8bf704a6277455a854f163e00fc46686671e5a3e941a9872d1c4e38ac7cb83dd1d92280443b8bf11e12288c790803f03be23247138bab16de25bc43d8d4f016a09ea7aec569205d3e5e7158f9717ea288a7cbc989142a40b40f88f971ee93fc6408836a9aa32f7c5f888771402336a762cf2d10ee167c34e8be7007e23340ef8fa51192389c7158b9b17ee2dbc69d849f025a25bc43d85cf1252133c77a816b0a9e0dac0378ab50572289c4ee844f0a1a288c2da8d6b016a358c279827b1e2f27944e8856902a240bc78b8ec49db304b44948ef49a9f35a4592865301e6173c4ac84cf040605ac0378a270a1a35ac27989e513a20e8c245856902a240bc77ec903143e3eae207838e9aab2fe46aa4fd795ea15646168c331fae3bd2816cca520593d8e1be8d112042032c4998997103e2c747d28e2b17363d8c1be8d112042032c4998997103e2c745c18b9b1b363eac77e8efe9f57276440f8b1d17ee19f427c83d5098e11345108fab02fe0d5c12986570b3e353c15b87111e793d8e7b18eff0fe2195c76c862b1a8a220c5f3878314453d8e7d28b9b1b362fdc7b19021019619f427c83d5098e113449989971442344440f8b1d1192389c72980df06ae05fc6f38d5115b218ac6a2888317ce0d5c72990211f4a23243968e271c562e6c3f88a231c922ac47f84d518b3e353c79e85110d3a127c7118ec3045a2b740d08d5f18f602927b1c25313ba2ad458f8f6317ea354281ecfbf19b13cb663a9021019624cc4cb881f163a3444796903d1dfe366c5cd8fa5047e2fd480e503da07a40840658933132e207c58e837d15c60d4c7ae83dd03be23247138b6f0cfa39a427c86670f5e00fc4668f850a1a289c037816b099e173c43d896e9ea32764466817f007e28847b58f509e5b40f481080cb1266265c40f8b1d06fa2b8c1a98f5d07ba34440ef88c91c4e2dbc7968d1106a63d741ee903d0c5635144418be71f4a38ac5cd8d9b17ee1fc432b855912c2288c1298e531c9218ac6a28ca71106) (ReplayFast.packedGroup 6 0x14bc2e784cf02d601bc34a8329078a20ec6a18d4d0d26054458484f305162794756869b028a257c1f387bf16d60d7456e84c1110a123c5af86170ffa099427888a5134631ec3c585c7074e328c66c8d1704262ff475e4eeb87ba3cc43338e6f0c6e363c25a81810ad63f3436f83e110be237c22b859306520f14255883b1a8614bc584828b1d5a0c140a488350f2e1404346844d203e3baa79ece51182a306473a83ef1e9d3c866528deb03be359c56585b50a1a208c592865301e63b4c5fb8b7116de199c5008f5510f63c8429785cf12b2133c101816b056a01bc4af869507ce1efc194835d15ba0f144428195019a2d7c3fe883b1a8635341d18b0909e60a2c4f28ead091610a481a84f111760cf46f98d0119b22ff401586db19ee020a6aacb9b1f4a40840658933132e207c58e837d15c617247d18eff1c561fc43c18a229f470d4c4648d1110b6359c0ef837d1cd2199c79883dd1c4e37ac81080cb1266265c40f8b1d15c61724396867d09f20f54263844d0d1a349465282f107da295c07487af1f4600fc44d8ed31402355479e8511111e262450a8f2d1f4a3c245c18e2b17362fdc6d18ef5144634ec7d28e2b1736389c1a99021019624cc4cb881f163a3c24796837d15c617246aa8f3d0a22077c4648d1110b6359c7698e691402199c79883dd0e5a19f427c83d5098e11343468ca50f5e3e8c01f89eb1dea288c2768691047e37ac69282f107da295c07487bf15ba2b341f3835d14b6065444288cf1136262450a8d7b159616d42868823164a194c0798d9b17ee2dbc32b8af504a63c847298f7512de21ec4ac8203056a31c463983a31bca122c214903509e2048c0a2900c9a77167c69d82b71eea309c76c87110a7a3d3c7e5854f018a2ff46f18c09137a2ad43d989529deb2fdc22787f1057234ec1b58ed89f4740840658933132e207c58e837d15c617244648d1110b6359c0ef8e691e5a3b4c50088771aaa3cf42888fa51e1238ac5cd8bf71f4634ec09683b71dea0dac15c844f0f06288a796c37d1eda096c0d18321005a1aac81080cb1266265c40f8b1d15c617247d28f091192344442d8d6703be0d4c7138e2b1736366c5fb8b7116de32cc71e8f2d1dfe25bc3f88657203a288c1298e491ca6329c7628b9b1f4a40840658933132e207c58e837d15c617247968eff1c561fc43c18a229d8b3b14729823f1bd6329c7249021019624cc4cb881f163a0df457185c912de3db412d81a303be0d4c3968e271fce37ac6539021019624cc4cb881f163a0df4571896f1c7a32cc6b381df06a6389c5b88b6f1ed63d342638667089a3d5443d868d0a5e173c44d80b5099e09ec0b5806f0d2a0ca41e2883b1a9a069434984f313ca1a6c0a2895f07ce2dac1ae84c1110a2d642788c7b12a13f9e01f8c310cce39bc6c090130c6e12d47e68d05016a09ec7f38cf90afe34146538e3d19660f9c3df8b6b1eba0d7456e84c1091e2d7c28a8b591366172c3618e21112213ec2848133134632e44dd8cd89fcf257c178840d0bee262c0158f631fce0f64280835d0d1a2d7c2268d85145e3362762c3dd1e62199c7378d811e9a18dc01f84b51f9a08fc682857f19f23b1418288b703021b7c1f0885f11be115c2c98329078a12ac41d852f118e06946a6895109e60f643d883f513ca0d7456e8a57091622145af851513ce26cc1d38e21190e3364595833d09e13b166538e3d196632d465c8fd5159a2b743d881a50b9530c66f58ca71c7a32cc6b38b7116de3d5443d852f0b9e133c0b5806f0d2a0ca41e2883b1a9a231c0d284f312a227945ac869b1d46257a796c3531192344442d8d6703be0df473486671e620f747138deb195640840658933132e207c58e8ae30b9234941788b6b09822d641f3835d110a233c4c48a151af638f46598b6f046228bc6388c73034a37944a8833d091631ec2784d7d999a35f27b1ce3d1966254420e85ca9f473e9481080cb06fa19f427c83d5098e1134346872d1266226c4cb8a2106a62324688885b1ace077c73486671e620f7440f8b1d15c617244c48a151c4e38ac5cd8d9b17ee1fc432b8a2304a63924558835704f605fc7ed817d1f4635f2688cc751a213e5e1f2895c9a232fd46cd8b9b17ee40840658933132e207c58e8d111f2e3bfc32b82531ca625842ac87f112de3d8c1be8f6d04b6068c190802d0d563cb40ef8fa511920d4c3968e271c56368c5b78f09203a288c11f8e4918620f747648ec5007e233464f82db185a30cc7eb8d8317ba280418283371b0222dc0a4856b106a21ec3cb85cf0a02133c2c5816b02fe01bc6f38303144e14346b584f313ca31cc4e8856918f22a847d48255143e068472c8cdf06ba2b744458b5f045a24c481e4c9f9ec6389c1a988c92042032c499899703be3cb47cb8d11103e2c7477f8fa51e12366c5cd8e2b0fe2288c7248c3107ba3b1401f8ec917ee195c1298e5315ea25bc1be8f6d04b6068c64f8a011cde404c31b84b51f9a3c5c6c7856a9e2f00fc46681df1192389c5cd8b6f10f6173c26780b502d609ec0378a270a1a16d46b58d6309e63c5a64fcf770a2225bc5fb8b6f193e21ec3338e6f0c6e12d47e68eeb203e356c7ad4d8f86fa3db412d81a3064200b435589c51b1e20d46c28f4a9dd7340c7c48e671db220ca64fcbf71e4221dc4668d69164a194c0798bab0b9e))))) (q (q (q (ReplayFast.packedGroup 6 0x17cc72c82f11f3a2c6a792d02106fa3db412d8f7d1f46203c0658933132e207c58e8ae31e9a00fc4f585c91cd239bc31b84b51f9a13bc6cd8b83177230c46828f771b0238cc4648e2716de35ac6c384f3051627942b48ead15420c140d0858902922b742608835045a2d6413287971e4a1644591850107aa0a6468b862f0d1a162c73a8ec30c8e05fc64785651f273e4c2d180c49ebb13bc6828d031eba1154132835d09822d7c5b587371bd60bc401581c119b232d465b89eb04a93d7672e89eb0b222c8c7318e551eba39640e085f3181239dc7e54f5d9bd61a4411f888305e20fb47ae8a5704f603a43ee84b11c82018273bc2311fa6223a73ecd9b170640847d18bb9101e0df47be8c31019624cc4cb881f163a2b8c2e48e691cde18dc25a8fcd1e9a00fc7198ca71e193cae66c8d49996a32dc12a4f0d93d63ff2618c0cb1266265c40f8b1d15c63d3401f8e691b0217247b6825b1ca214f42218f931f073d3c7c18eed02920c1269bce1909de33e44d94d739d920f746f58ed31ace216c1788d5319c23a72819c35d16be33627bec6672042032c4998997103e2c741be8ae30b922dbc7138b8306a623240ef8fa31efa25bc43d85cf099e05ac0378eff05e6203c5dc84771b3640cc81080cb1266265c40f8b1d06fa2b8c2e48b6f1c4e2e0c1a988c903be3e8c55180a91efa3bfc4b082f31eee203c5dc84771c66366c6b98ca51c4e0d4c46481df1f4611dc69b81df0cce40840658933132e207c58e837d15c617245b78e270e5a0d4c4648fa51f462a8c0548f7d12de3bfc4b085591eee203c23b8e33186232cc4f5851117362fdc6d18b71119a3ff424f8d2f0d3a1c447338f0d1a8a18ac6a48f630d86348c7318765162620cc0628f2b1cf930c6618885a9a6f21dc5008ed31ace336c42d4d73807e1ebc27c8f691cea323c6ae8ca51fa637ac7e58231199a07044df82f11ae62dac001832f09820b7c6978b59121e127c69b8cb30d861a147318199018a26f460485f29a6f21dc5008ed71da6359c42d85691a6e2a82819c3dd1d923cc45138a011ace143443b885b1a6e3e127e5cdeb1f96109c01582f09a6f207c58e8ae30b923ddc72889d90e6634dc7a84d4993d637ac3d88b5907ea2b742608a570c2e2dac4f382f11cb217f46068bdd0be62f247318591009610dc6514e7d984230345ee85f317922bc44de81e717f616842654f0d919a32cc6f5837d03be3c342368e7d17362fdc6d18b6f11063e142868823164a194c0798d49098203942c48b6b15420bc44af8c6b1cb217f4206869b0d3e40cc3d88e7715ba379430b8c5f19462f845ee833709ed35265ac81a51ec53df633380cb1266265c40f8b1d06fa2b8c2e4880f08ee19f427c87af1efa35f4407803f1ff6349474c8a011da6359c42d8ca519b53df61ee8ec9140221dc1be8ae30cfa13e43d78f7d007d3c26659847f12220772803ccb31e62359c42d896f10f6173c267816b00de289c2868d6b09e627942b48aa1143e16241ae84c10cba2d648038d149efb3cc46b3885b119a3e142868a2700de05ac26785cf10f625ba74ccdeb101e00fc23b8e3310ee32cc65582f107ce2dac1ae84c10cba2d6474c8f631efa1b0a7d1cbf518ea3e8c7d28f092042032c4998997103e2c741be8ae30b92352477f896f06fa3db412d81a3064200b4355872d20423e947158b9b0fe2288c7248d9b17ee195c1298e5301be1aec16d8d83060a22dc0c086df07c2217c46f845715ea032c4998997103e2c7457188c91a22216c6b381df06a6389c6d18fd70e5a40841be8e491b060c147b6825b0346032c4998997103e2c7457188c91a22216c1a98e271e42404c7a68149007e3db412d88351f061e5c280868d089a131c1ea84f91fa63f6c05a827a9e43077c3338f211c7a32cc6528deb103e2c741be8ae31ace2dc45b78f5510f630c429785cf007e133c7b587af02d6131c776806f089a1a54510832902fe0f14181883b1a9a31cc0d284f313ca1a6c245895f07ce1efc5b5835d15ba1304442819514b62b345ac90351faa25447228c7b10aa05142784fd787ba3cc42c986670ad60ca46c08f4d02923f5c1e2803f106a3e0c6598e3d194e12ac41d8d430f2e14bc63988c7034a2c2428089510516162c1ec87b116b235bc0bf835d15ba13041818a5b159a1cdc7ea82551c8a051442a4d49a042032c4998997103e2c74571867d09f21ebc2e489891f460d4c4648d1110b6359c0ef8e690cce3cc41ee83d5098e1134346889b0e5a352401f8d251bd628547d28f091706389c7158b9b1b36329417883ed14ae03a47758f751ace077c3338f3107ba113c15c836b1e4225ba7baca2312de3dd47908e5108863d3c2a782db1bc22ad44358b669b073bb47a78d829dd7359c79883dd186225ba6a4cfa31f4a2e6c6cd8d489f4731d47d14f2d83562aba7d1cbf72042032c4998997103e2c741be8ae30b923e8c77f8af512de3cb47d28f091192344442d8d6703be0d4c7758d551b362e6c7d29021019624cc4cb881f163a0df457185c91f463bfc5fb865704a6394c71587f1144639241798af512de3cb47b6825b03463c240ef88c91a22216c6b38ed306a62e0c7138b7116de37ac6528f211cde36048098f4d0c6e363c01f84b51e463f342218d031a0a386467c80b504f63cf47c48e6710663b642b58f5510f6) (q (ReplayFast.packedGroup 6 0x24cc4cb881f1b362fdc6478d0d202620cc1ea8e67098e0adc22687e30e2228844f58fa705e22dac00183ed09820b7c52b82650f7a03a458d806118160c0c0bf8d751bc2001426a84670aca398c3c78915018a249c26b4c8f83be2fdc4f58f2b0982323c43b8a011da6359c66d885a9d33203c01f8933132e207c58e837d15c6172474c8a011da6359c42d8ca519b535f61ee8d7d1dfe0bcc3e08d6d1932326c7648e6f0c6e363c4f584b51ea63bb47c983050682052420f8835065e1e5c15b85011cce1a342c588330c8e31747c18f9104ca279c2608a570b120fd478490069ea70df41ea84c7089a1a342808797106a05241828cb5197235241b0873715ba13045668f531826273a764cec91402329c43b4d6d9266265c40f8b1d06fa2b8c2e48b6f1afa3bfc3e082f312de3ddc7b6825b184a307c60e8d9b17ee35b473786371b1e27ac25a8f310982162439b8d49060a052441a87970a021a342c5844d0c8e131c1ea8c0b18ba119c7318f930682107c19782b71cce20cc7c889e714ae0fd473e90069e632dbc4b78d6d1b1e0df46c08f6d04b630946cd8bf704ca323c43b856b1e6221ec6b385cf10b6133c0b5806f144e14346b58d8709e60a2c4f285691d5a2a8418281a102922b7441a822d0f2e1404346858b0c8e302c8118dbf1bc23b0c0bf502388ce398c2c889150bde18bc8114f4f940221da7c1ce6318163b8a803c8770ad63cc46b3885b1542357c0bf800516ce13541c085649f23164448a85ef0486408a7c9c4f91fa63e4a62ecf69183e37846ef8dd902fe317421383031a6233dc7c880c4a047408c0bf4ec38bde3b0a6b6cec9183a2fdc3338a011e6221ec43b8d670b9e32cc42d84cf02d601bc513850d1ad613cc4f28569154216242608b591cfa1b0c4198d6d1cce3fee15b87109afb3b244998997103e2c741be8ae30b9239a45008877194e3b241be8e69140221dc3338d7d1ff630948034f5382ea099406b837d1b0230945fb83d5098e113434685010f2e20d40a48305196a335c4628d150a563d4c48a8de11cc6119a7d3ce590bfa264c0628c0b0f1e17ca6b6cc251cc61d940628dd91816119a795cdeb16d61cdc1fc82f1197e39642fe89931e5635b460585f30e223e9a647ccb3184a2d640ba86c31cfa398c3b28d151ada302c3888c8e9e673e8c4078e2717060d4c464902103be38cc23b8bb91efa3d3401f837d1b362334221885b1ace3ccc72880cb1266265c40f8b1d15c617247b6825b1cd23bfc1798d751f053cce3338f3303be23247d1880f1c4e2e0c1a990211c6611dc5dc8f7d1e9a00fc466885b1ace3b4c2218e51019624cc4cb881f163a0df457185c91b36280474c8eff05e635d47a784f920263f4c78c4e999ff635f46928e989e9b032c4998997103e2c741be8ae30b92366c5fb8b6f0f5e3d3427c86670cfa3f4c77f896f05e61f0443d85cf099e05ac0379013137e18dc25a8f191f0a325c74e83dd1d923cc45138a011ace143443b885b1ad613cc4f2856918162a8450f858906ba130432e8b591f26309460f8d150682244420f81dd1a62398c37b8c8e9f0b199c4b7887b0b9e133c0b5806f184a2dbc7c284f91fa637ac7e6901309f23f4c5ac8175186239f46b94f8587ba3b247988a271402359c28688771f0a216a7c9cccf0461323e7718dd901893a7664a8cab10ee280476b8ed31ace216c2b48aa1121e0b7c0018e9d1ea3070448e8a6e9ae721dc5008ed71da635cc6b3800310b60b7c2b4890f15413c663338c25183e3c647288f5113b235d278cc85b1ace3b4c7988a0107ba21dc6558deb1f9a05d45ac89bf0c6e12d46188d0b0682107c6988e7d10ee28047698d6710b63d444ec8f189f9b13045b582f1038208c2809c4f91fa633341184e7d99661b0c0b289509863345466782309efb31d47d1880f177211dc7199021019624cc4cb881f163a23241a98b831c4e366c1be8ae30b923df47a68d8f007e30c473e88770ad6404c734896f10f6173c267816b00de39bc31b84b51f9a3ddc6c08f6d04b6077c6cd8b6f09de27ac65283dd1e62289c6b3850d10b635ac6c384f3051627947568569060a2a840a481a10b1220d456e84c10f2e08b413285010b222c8c346858b0532345c317844d0c8e3b0c2b2901f02fe323c7c95013a042032c4998997103e2c741be8ae30b923df47378d8f1f4611dc73e88770ad6366c5c1872d1772203c7b6825b034630c47348637096a3f3477f896110ce15647a6803f202636040548aa31c66077c7d288c906a6389c5cd8bf71b463a4c396902106fa3db412d81a31efa3e8c40780cb1266265c40f8b1d15c63d3401f89eb0b9239a47378637096a3f3467c84ef12de363c23b8e7d10ee15ac43d85cf099e05ac0378d9b17062ee46188e191a0a3bfc4b0886709b215648098d8101522a8c71981df1f4a23241a98e2717362fdc6d18b7119b63c942868a2707ba37ac7ae8e5d1a8a13b43158c0d17ba15e45e48af11c8a1b2c53582b91466177c1b187df1cee13045b5873707f20bc465f8e59038213dc66c80631ab6308a749c85b1ace3cc41ee8f5d1f963a4a78cce510e663c645b34f2b9e5629bc814806119d633627e5c9eb19f213bc70c8d051bd630345ee8bc91cee13045b5873707f20bc465f8f2b83823caa73bcc0d1cba37ac4f589af04ca328c2c88b0b1cc6) (ReplayFast.packedGroup 6 0x417e7268004a0bb395c1d34e479c8e143a82dce471149416672389a2a0af38ac2e650559c56299a829ce2b0d8d41467158956a09f3964380504d974215b2825cdbd01a541267288682a08f394414b50459ca2065a821ce3902953bce5d989029fc338cc2dd4e6d9c72271a75ace39047540e671c8626a06339842cb4fc79c9a157a74bce6110c93d0e72688eca07f39340bc4fad9c9a0de269cce570ef53bde72b891499d338c42424ebf9c6202927face570b213f6672b8b229a6b390c2244edf9c862c6a801ce4304a93fb672180609aaf38c43814f479c8619025bdcb7b09e140267308b289bdf38e41434f599c72061a808ce610d9d3ffe73080fa9d67395c59d4efd9c620cea7e8ce570c093ec672b8416a05b39340f94d4f9cc20ea26a8ce610f01403e72e8118a07739742f94faf9cc6110269ece6300b13ef672b879a98ef395c01850279cba222a7a5cbfd12a53c5e7158a22a07b309c4594cdf9c8e293263cce4705a5327e72388429fcf37b40414ec59c861f6a80ece270b79403671581e29a77309c5984eeb9baa3baa7d5cbb30ad2383c24581a50c6a3fcc4818fab07b13a4e6598e929d8738f47614d3f995e34fa77acbf704a53e4e71b8f92a06f383c81b50299c8640a26a4ce431a9139f671e8e7c9aa738dc6a94fbf9c9a3efa6bcce3d1af13ce67268f389dff398477f4ebd9c62408a6f4cc691bd13b8e6eb8ee29ccf39847334ee19cba3b8274dccb31d3539be6568e6e9db3383c7f94fdda03e3f7279ece7708a13c8e6598e0f1d2539a65e38dcf1cd1355629a8e2b197232d43868ea89ec305fc51089969a6f309465c8cb51d4e34dc7b084ae9eeb14cc34b4eeb9c7a01ac155864e9a873a3c7ea50419bce41026a6ce3911753d5671c85249d6337ac71b82891d6139fe73f895c9fb72d64790c3e5106d3b262b289970fc6207a780cde5081e233a5bace4702653b3e374830d09e63b3c5ba8b711e013b3e7678ec89e5b217c46f84571e5934be0d18e7584b63db67b680ed07aa39d41978d2f06f93c16782896e9faf0f542634d118ee6360e0538d618bfe3cae2d5871d1f833f042368f2a9af706046c7cd8f1a2635ea7e0c045100210ac7e04ed79dae20043118c51060935ae0ef8c491ad53b5e0ef8c491dad3f0661883049ebf1e8c7af8510989f313c7e08d60989f313c1824e7983be311c6b5cec90a1a35aa6b0c1df188e3b5a696cd611a59407e60f901e9da73f2c76986309f973f2c73c8b7d16e2356a7e5cb791cee2ba26adcb211add39de73b8d5b01fa28741f54d5b9ab6258c49780fc9ab7000451f83ea9cef39dc6ad80010d4e0faa6adc963077a03f273bc0fd033e0faa6a2ce6105dd3596756828b18a2313c3ad8b09141a35945744f5d98963b246b5850d03bd3c966ee83170b2d3a4e71e86c29ae7222451680309f9b32e465b8e9d9c8e1832820ce4d197632d40ae8e1f11d9404e451869b1eed39d627c8e75202641044df4f779c6e37ac7158f7712ad325e36f83e09f0b38e45044d639ac60b9a692cc6118c61a0278cce3105413b0e6ea812d17ca098a7f8cbe51baa24a4225888b04c63fc423c4f0382163c0a78fce4b12d23c7a811c81d1bf22a826c3cb090ce53cc655a87f517b9401e4f485530662125c14e88db04c601ac5e08bb717613e4632a85529f072744479848498bb207c4cb4f93978e09a2776c9bd1e833d041a04efb8196207c77d4f539a1e2dec18281df1dae200431180cb1266265c40f8b1d15c60df2737ce371cdd3b4e5d78ed3025e208c592865301e629a4085896e9af719f427c83d501da096c0d18321005a1aac4e288b7106a0c143cb8d7b0a021724346873908993b2608a84f3130227945b78d2c99372fe47c48d419aba39c27afcf5f1a8135b6311827e9e533ca434a4cdb9c862c6c62c86409da70f1441d82e6991f302c2088118997f32cc71e89509f4f32e465a8cf90dce2312698c6670472032c4998997103e2c74571837c9fd308e43334c3198963b5c0ef4d3f996638f40ab8a609ccf01c46d889189a5f343c68482b71a5e399c69f4f2b9e0a25ba6c0c53307f53dde742895e9cdf23ec6a94d4b97ee38f45f28dcd09fa352a77fc4d71bf629b2734cd7715ae098274ccdeb12be3a146b84d7d9a923a1c6b84eab87ea3aac6b84f339c622e2419d4f4d994a38ac3ac855518ce1c347218d491d0e078a7bece4d197632d479c8b231f1f3e3c1164fa398ea3e8c4078e2717061cb41a988c92042077c719847717723df47a6803f06fa3db412d80cb1266265c40f8b1d15c6172460f8c1d1b362fdc5b78f331afa3ccc7d1880f1c4e2e0c3968353119240840ef8e3308ee2a8c5dc80a91efa3d3401f837d019624cc4cb881f163a2b8c2e48d9b1d3239a477f82f312c227ac6528e691cde18dc25a8f771b0237ac7b6825b184a307c79584c102ea30c46f58cb5196e3fa412a841f01d234c452b8fa707da0bc2618c305029220d43cb85010d1a162c2268647098e0f5427c8f691fa630c46858341083e34c47d382f107ce0fb41ae8a5716be03a458d8061197e0c0c2138cd902fe35d46ef851b000a13542b24e999e663e8c4078e2717061cb41a988c92042077c719847715462ee40548f7d1e9a00fc0658933132e207c58e837d15c6172474c8f771dfe0bcc4b087c1194a37ac1be8c25183a))) (q (ReplayFast.packedGroup 6 0x1a47324d8d995a38c46c64e99995a38dc74c502b9c6e3834815506380d215344f28ae9086a418a8dbc0690a9a279439f804920c13e0e7188e091f0546d66ea8e3d0836193a7f1c5711c863f8a7a5cda51022003c7a551b3979220443658af0a363369432a8b5b1e9546be6d386550faa1d9a7bdcc2502d22ae47bd51ad9b4e03c44eb8766a3572f2407881e715e146a65e48aa714d62bc28d3cd01081e12e406e51a59b4e1c5c02d8766a3472f2438b84d115e146866d286610f663d2a8cfcbc90cc22184578519d984a22bc28a8f7aa3373404457884901b946666d282011e95465e6d281ed1e9546565e482ed15e1464e61283351ef5464661280bb1ef5463e61287151ef5408e1248e31101615a48114f259ba63c9275dccad1c6e38546338deb1c561d642aa89931d760bc27a8cdeb1c6e15c47a84f099c7a231c7844fbb984a1b9c7dd518d99fa397c159500599fa40128c5ccfd1cbe06ca720ce41196e20c28c4ce5b0a8935de5e38e371aed461e720861ea30b38fc4b851839ca625028c0ce55140945fe71d80aea2fb394c65e866ea2f738bc5d28300a2f3375471e87e6a2ef375471e806aa2eb375471e8452a2e7375471e8262a2e3375471e864ea2df31ac7178520a2db38d43f7516b9c6a04c28b4ce350c15459e71e8cb30b95459671e8cb314c1458e71e8cb303b93c3e72d8f0ea2c337ac71b895e9ddf38dc777515f9bd638dc5374edb9c6e37ac76d4cc39c6e37ac1784eaf9c6e37ac2eb4cb1996238ac7574e459972391466188549c97392c5d48af2a2bb01a42a689e50eb6418a6f4cda1115e1ffc6f4515b9b4219946f44d939752364a696cb2113ca2a2c6964fe797fa05a44ff8fe6a2b32ff429986631fcd455e5fe83e504fa3f9a8aacbfd115e1ff47f3515397fa11ac7f34d7b92de080c6bd86df0f713c0e4b78f030405325e4b78d7b192d3cde1ee8f3708ae164a6b4c3dd1ad203cc3294f2d9e5a077a8a8c1df06520f128a7c1df0a1a16d28a6c2e710b61ad42974d6785ce216c41d8d66a2970b9c35a81529f173e2c1a04fd7884e00fc447894e9ed3109c1be8f691fad35b6213803f1ed21eba788cf11084d3c6e78d84269b070df42b28d8315c601927b5c37d007e3dac2634e7586fa13e47eb4f739ee60df2688cd1106ce0df2795c17f04f63cac51081269ac33584151817e9d9705fc73a8eca9a5f34bc382827a9dd309ec7748f2a9e0b0c1443b8d6d1e093d5e1828f5702913e867d0849e9ff73fec0624f6d9eda191c2b251498fc615927b2c9bf1eca08c27c0cf81137d451e50a82309fa73f4c1185145807e13e43d75015807e26244a74d8f9b1e40525fdc81115ce2fea5eec8110cbe2f728a1c81108d145064088478a27f2044027513d9022238289dc6550e7a2fea6ddc655080a36ea89cc65504d544de32a8b10a26b195436651338caa031a898c655010144be32a8386a25b1954059512b8caa0afa894c65504f1449e32a89789a7705a408f8d3a9a2b05a44758d14a24b05a4561814699b305a42f18cd8994705a42898ca2a24705a4398512182d22da288fc1690d5944760b48762a23714cc38d8146a23314cc1038cd896f714cc5448b7a9bcb14cc4288de4a22f14cc4a451158a660e42889c533095d44461f283f919b1443e1f283aaa21b0f9414f510b87ca21ba884c3e50585441e078897d1b754416078817717b92ec6078890917613bd6078835f1de9440e0788aeaa20303c43a250ff81e2097287ec0f110f9308e553896b184543ee55389f917b93b8e55385611dc543e6553828ea1ef2a9c3a04ef38bc21f2c77950f58bc2075c6f250f38bc222a2878c5e1148543be20780271a7543b6207865d1a2943ae207851f028d43a6207838f1de5439e207888516f54396207859aa1c7103c10b50e1881e040a86fc40f14b543762078790a1b7103c2ab503d8e2e0ce481e50d98e2e23645fd50d78e2e0a745d850d58e2e23d2869c717078d434638b89dea19f1c5c43150cd8cc20fcc61150cb8cc2006c6dd50c98cc21a2c5d850c78cc209dc77150c58cc2277477a50c38cc21d82860c66114fd42fe42d82cd069942f642d84ab0a5d42ee42d8acb1acd361e574873f086a062a767cae90e7e361c76750b9915e27dc68a50b7915e004c66c4e03915e2a0c70150b5915e185c65150b3915e1cd46f250b1915e23e2857c8af09c142b645781d8a1572db481e50a991de3b8a853c9fb1dc542960bd8ee2a1471fe477150a18f823b8a84fc105184542760fd8c22a137177c611509989962fea84bc3731b75425613a8bdca12711945ee50918ab22f72847c15f1de942364688ef4a11718fc77a50898cae3bd2843ca1b176142160ce8bb0a107160c5d8508182ea345283fc3771a2941f62ae8d14a0f703240a3507992e6336283bc43b1de541d65878ef2a0e70144779507181122dea837c6c11bc941b649f8ad4a0d7086452f50699266032a833c9770b9d419625581529ad32c946b450618ae64182831ca0d20c311d46964d759c561cdc26080150a6a17326bece431af934ae72186a91cc20d842ea806119ce29b2786ce571e193ff672b8ffc9d5338ac7544e699c6e39a26b9ce571ae53df672b8f7ca05f38c48174ea19c563a827f9ce311c0237ec7f986351a553c967308f24991f39746474d5f9c62357a726ce4d1ae9) (q (ReplayFast.packedGroup 6 0x199c7fc8f2923de49d45fb8d950a6a055c7eb8f4f24d6372c729929b212d49769458cd51de2335c7c5925d1aba39cc7388fe51e524a749458d1319aa3bc466b925d1ce63e2c6ae8e711fca3ca47fc8667047241a462e8f731e5e4a2c6898cd51de2335c92e8e731f1635747388fe51e523fe4333823920d231747b9924b1b0a11347af8a7115ea4a4c7b080ff18ee31145f99174a53b055c905529b97aa422294ccc0d1e154a5e5f29295825a45d2949cc671ca232ec65a86e71e7226dc88985551f4d4a4666a8ef119ae3e2c6ae8e711ebe2bd46e58bf31dd53f9666a8ef11ebe2bd46898d85089a35948f792750a6a055c7f28dcb17e63baa7f2cd951ca230c465d8cb91e9e08e48348c5d24e648d408e92671ec21b9c7f2525d99aa4a2c7788f5f251a4a3c6058f29186235946688ccb23de14d40ab8f4f047241a462e9273246a037c8ed8ddf246d4a3e0ab920aa4ab35fc8a4528d97e633547788c971e5a2d047af8af51aca4a34729925522ee36c46d78dcb21422f6c844824922994a3666b8cd51de23e2c7af8af51a264a341ef928f192e3cb45a08f5f15ea35948348c5d1ee648d42fd91771b6236bc6e5824924ca4532947c2390cce3fe479492751b96433c8bb528d99aa3bc4689928d251e325c7968b411b0a11347af8af51aca32e465a85fb22ee36bc6e48dcb24ea3ca479b8ff90cce08e492e80d7049245349338fd4a51f14d491a528d99aa3bc47af8d131aca3dcc62e90690472199c7fc8f2922a2092429a926b217a372c92d527b8d764a1292accd719aa3bc48678f8a9e5f14d491a52759aca454412490bca5174a2c93a8cbd1862359463d82491902055c797900b24e53cbe62e90690472199c7a78f2f20d208e43338cd71a2248a48ec8fc9201639446b28f5d1b962cbc04d8d831afe027c79a92571cb2495483482390cce335c68892291f923d7457a927b251a1d6493c85fb076e471a946ccb7196a155480152558b3e3fec7fc925524f63ca47bc836b23de2fac89e8bad175e39a2945c535245d4a2625d92879bc24282942cd95173e4222941c5171e854a0660990a0a4ff274c56b8260a4fb36bc844527b9eba495444a9279a2ee2fac7fc8f78a4eb402c93a823920d2317463a8f729fcb15547f25277a4de3e2a93ac6672016359463d82491902497c797526fa4de39ca935cc7504923fe4923926aa4e731d47b952719fee3fec937cc1d1ce149b65f18e68a4d332e465a9268a4d739446b28cbb197232d485e8ecd023a36549198f39136e444c93392698aaa3f52933cb9f15b24222932c0df21122f6c85052638bf60edc930ce711cd53cbe79790bca4bf31d47288cbb196a047459792331b063ce46bf8f7f084549768348e5119ae32ec65a8f951f723ce47b0898d24aa3d0292dccd5245e3bc47af8af51a2233446658bf31dd645dc10e8c9b1fa63f5a92cccd1199648e292bccb7196a34d42968f46a4ab32dc65a8759132634d2929c1711f22493c46d9176a4a33e74661524f8b3e17ec1db8eb8a49b46742ea8ffea497402c6688ccb0bf60edc64d8fd31e2149263338f731df73bec11c52479e524542922cb8720c5490e6288ead189646de6c38b7316ee2de48db524193d6352291fd1511ff23ca291ecbf91fa63f5a91dcca71c22269c37b8d451cfe485291ccbf9246f3f4c788523599a247526a4cf351c4e35227f4d0691fd23fe2919cf731ac148c63e79062a3b334446688ccb23b148be6888cd1228e4052916ccbb196a48ae7118fc6a34f369c8d35229a0d6334466a8f64a44f0ad4757522599ee01fc8ac522398e631c48595221998a3c4280fd01f1aba19f290fcbef17e6482c7bc521d964201a479e90f4a4371cbc2fd90a0a433385475752178e1a414290ac58d22cd484e5178eaea423333c7e9520f9b7a383c704920b1af62f94906c41b22e5482e6c78ff8a413347c694905c9ad731d48764e799eba39e46b590b2a40f453c85d8a8d1ac5433e494821d1a81392e1448a0b217a3b3a823d01b20be411c26a8393219e392a823d01b20be135482352058bde27ac18190031e7222d47cc4fc1a29e358a6c8cd911f81480e55e918aa3ff1d540da8a0b1c2632948ff83a3240547ce6278fc31da647cc8f28ed71daa356c9028ec71e2548168a790211ac5480e6a98df107ce48065e68d4ca3ff329434d8e13141645847db8f18a3fb45446b351fba3ea354a8fccfc91f01474e6f091d2a3ef1b8c7d851f5a1ce0f9a8f9ce7b1d8e3c4c8a751f19d16468c0488f30a0cf419c79491efa2a23b328f6cc0d212147ae65291e99c2a3b6a8f3cca91c2a3ac28f2cb7316ee478e590915c9a2331d468851e1937a465a771c6bb1dc5477e6f19196a3bb02c482a51db882242827b3c59f1ecd47665fc91d7a28e3c6a8eacfd32289474e82f8e4d09aa392a8e8cec71e25473e57a859f220639ac7fd80291bb242a28e6c04b1d15472e6b290b6989b313473951c59e523d5c8e251c998d231ac78c51c79ff63fdc626cd031ce13b3e7678c4d0e7e1d6c0c54c4d989231346b751c58cce3fe2797cf2f22a1470e285856920a2362c78c51c19c1a45828dfce0d194a0ad415291bda2c23a0465f51bba2a23b32732c2611cc946e66558caf1ef239e46b58d871ab53ea672189d91f514186034854d13ca2ba439f82cd11861f0c8304e659642) (ReplayFast.packedGroup 6 0x3e2c6ae92911ce62bd473892751e523fe433382390a6a48d40e280cf258e41a46c2844d1b3a4a4c7b052c7a4ce42247458bd125294b1695e8bad2516314475692c5258e4b2c11c8667248e361c96992bd258a335c68892291f924a2c9658c751ee608e43339247175a3ab46288d871c92394496892bd258a4a2c9658c751ee608e43339247175a3ab46288d871c92394409a8d331dd14b46968915125994b4e3c1922ea5a32e5c7948fe5259e497495752cf9ca617bc8448d9d1ac14b367b98e511aca31ec64089d1217a352492e809f255e35fc2f78d8312463582699ccb7197232d46408c7d1a65491e8328ff9248d4b2e8348c5d18ea3dca964c1c5019e49f2963d2c5257a2eb49458e491ca232dc6288cd519723ab477892ab1ebe317457a90690472199c7fc8f2922a241946408c7d1b0e2fc45cb92a906c2234c74f8e9520b63ba409a92af1ca642246d792b8a55332dc65a8e2720054b1695e8cd520163bc47af928b258a48d40e280cf24fa490c8329151192e38f47248e51256e3f846a48138a4fb2bd45f88b9724fa45da962d00b257a4b148058d131b0a11349458e491ca24a8c5a08cbb196a41a462e89d118f632046a489b7013e35fc8a4925d2586490c85f892325523d82962c2390cce3fe4794915113a24a92961d0692016344c6c2844d19aa3bc47af92bd251639247288b9724aa497c947ce530bde42246ce8f60a4bb32dc65a925ca54b33547788f5f15ea335c7c58bad1aca31447569065217a361c6ca8dcb17e22e5c84491771dd630b46a052bda57a35948f78f291fd24a946b291ef251e3ca2952cc75254a402c6b291ef1e523dcc62e90690472199c7fc52c18162403295fc72525773a5482d523b9d3e1fa2952d2a316824af46b2928d252209248a652bd9aca47bc7948fe91aca4af48f78f29254a48ec805906924e631727f4d1d924b24aac62e8fe8a4774a8c5a08d6523de3ca466b8cd51a263bc47fc920b0cce08e48348c5d1ee6231c91a8635229a026c7a08e112475497692e80d6a57b359495e91d924b24aac62e90690472199c7fc8f2923dd4af69518b41229635948f792bd2576402c8348c5d18ea3dca95ec2390cce3fe479452bba486344c6b291ef1e523fe4333823920d231747b98bf125164aec3c19234a57735948f78f2919ae33547788f8b1a2248a47e48fe515ea4a8c5a089d1229a372c8679176a4ab31f464090691c9232dc65c8cb5026a4004699d05b056249767ca8e2720054abe65c8cb51fa9497e65c8cb51fa94a2e945925f255e308c64b92af251649749518b4124be335c68892291f92394465d906522a23ca463a8fe51ff2361457a8667089a08e48348c5d1ee6402c69989d1217e36546e592b917a22f948448e8b1ca6212c92089b71e7d34ce945925d25464abc8328c751ee6402c6c28c8118f645445a0925f1c7a394491a92b71fc242fc4d48b2f1a664952611ccd71a2248a492e8fc91aca33549218bf1172e49143f887750fca2c7c7af8fe521ee3bc47949151184642f44e8922f249e45dc8ba8daf218a037c56c8feb025a3a2a611d0f71b2a372c86291771dd630b461152b999ae33547788f8b219e45da95bccd51de2335c68892291f923ca47f28af51af24ad666b8dbd1b9a37247a08f372567264c6528b071e5d4ac68679176a55317bc79c52af9aca47bc79492af20d231749398c9724be4a2c92e92a319ae34449148fc91aca47bc7948fe515ea2d048a5924320d231747138bf11ca232dc66a8cb52016344c7788d85089a4a9c8a689d1246a492c8bb8dcd1b923d0479b8c7b19024aa46f3926b20814aa67b08a352292264c6bf92a91a694abe11c86671ff14ab675f8e011ffd4aae6898f72a5533cd404f52a799ae33547788f8b17e234449148fc91e523f9457a8dcb219e45da951cc971e59497e92f8f2925464a9288ed11d14514a9611c86671ff14a8e8348c5d24e641a466b8d1124524a2c92e8fc924be3ca47f287f124164a8c92192a517ea4912952d28b24ba402c64b8f2d1682344c66a8ef120d2359466b88c7254a48d2918c8c924614a9631a923b229a384404d8f40a477325c7968b411b0a113462e8e511aca335c65d8cb518fe31ec6408635229a0474597809b1ec245247a08d7f1c3e206c37d90171d123ce491d8d1b194e459a91dccd719aa48ec85c52a3a51649748058c971e5a2d046898d85089a33547788c5d1ca2335c65d8cb518fe31ec6408635118e42fc91a811d165e026c7b091491e8235fc7088e1f194e48ec40d86fb202e3a2485c91671a363ce2950c5a7082226448e3529f932240ea797ccb7196a494469a529d8fba403a7f2ccd51ebe3bc47fc900b0cce08e48348c5d1ee634246878f66a4bf4a2c6188d6519aa45448f7906518ea31ec6409243172e497c945915120ca490c6b291ef0fe22fd4922525f9ebe3bc48058f7318ba41a411c8f4f0c6a231c85e922f1b2a497c72990c5163e2fd4922526b9c26394428b8f3b160e3afa92ecd11186235946688cd519962fe48ec92591fa6344c7788f731ebe31743f890690472199c7fc8f2922a247bc8329243248a2fc45f38f4f1d1618d485e8d95118e499c7eb5245972e2ebc5d68c5118963c5c7d29244a51734446188d6519a23354665928b1a263bc47af925d182a2fe460d92591fa63dcc62e90690472)))) (q (q (ReplayFast.packedGroup 6 0x36142268cd51de23d7c92c8c9725462d0466b8cb71972419492391510cce363c63f8c8118fa08e44638635194e41a491a90bf1b2a49fc79b8e0d0e1e27bc800905b035a20947ba90171d3e459c92f8e531a364224739907d17b6428437b8dd91e814a7e95e90f3254e4a7c9218a2d246a231c95e92a721e64a7c9218a2d246a402c6898d85089a33547788f5f186235947a7920b04723ca4834915124aa274422190bd1ec2212c942529f99aa402c7788f5f25462d049238d8f118e18d491a90bf20c3365493352bda1e62ebc5d692a719aa402c7788f5f0fe24af45cb906119aa402c7788f5f14e2496466b8f8b259a4a7c56c8fbd1f6639c42088d5ca53f402c66a8ef11ebe1fc491a88c71b1e491c5fa9244a0c33a2c5f38f171f4a2e1c13052bda1e62ebc5d692a72016344c6c2844d19aa3bc47af896114e209bc92c8c9719ae3e2c96692a316823144625924320ca491c8a886671b1e31fc11c88c70c6a41a491a90bf18ba36549338e8b194e4af47998e2724fe418479b8b9b1c1a42241ab80df1ec2357473885a708963acc770810f1cb245243448f2ea57b33547788f5f1b2a329c6898d85089a335c7c58db11b7a374c7a092bd14e22f6c5df8fb323b6350295ed0891ca60d5c06f8f611ce6387c67c86852322405c8b34fe1a2ce3a0491350f3a54e4b349518b411aca43cc91a8c7f23de452c7949243241618d48a6878320163ca47fc8667047241a466a8ef11ebe1fc464b8fe11d162f9c6538e27108e3cdc70692bd253e38345f38cd51de23d7c4b087f11a26361422685951216400466188b90fba3a8c78b8b5917b62ea294fd251253e34cc5ed8ba524b92ea68b38e63201d3f865fa900b1a26361422692591e523fe4333823919aa3bc47af8b9920d21fc466b925d17523f82928d25120514b266618f9d1d8934ce66a900b1de23d7c1f4826f24b2335c72c89931e82374c4c88efd1b7240c27edcfdb20714a7e66a900b1de23d7c4b0925919ae4a7a95ece0d19aa402c7788f5f12c2496466b8fe11e5e2f6c94fce5913264a7c7a0525d9e2e2e449184ba99ebe0bcc1378ba517522e8c77e8db11ba63d0431e8f610a7240b27f0ccd520163bc47af826f0fe2496464b8cd71e2e389c3e788c9108e2e441308f37174a2e8c6558e0d1e5e3bf44c98dd31e8148c66288c4b246143ce9538d65118e47bc7b7d20b1e514a9e8058d131b0a113466a8ef11ebe29c457a8cd724b23e2c9668cb7197238f46408c7d254e48d49258f6f252e3ef47d8927d1c9216dc9219065248e4544333823920d2400482d81ad104a43cc74f8e8921623f8495c8e8b24be2f946a591751e823114820925d1ce13dbe953923525462d048a592430f06402c92c8d6523de3ca47fc8667047241a49518b4119aa3bc47af8af524962fc48bb8dcb229a325c6e48f371b8235ec6de8cd71f164a347a0917514e2344c6c2844d259a3ef47598e27188a39c46ae88cb1ec20ad46528f6f20814976681917ca57341a48058d131b0a113492c8c9719aa3bc47af92671b3a3d844ec92b6a52f037c56c8d5d1d164a5c7384f6f9ede4582953d00b1a2636142268cd51de23d7c57a8cd724b23e2c96692a31682274495392a522a23ca47fc8667047241a495c90bf1846490c7248bf1172e4a347a0925d2016344c6c2844d25794976947853d24b94a9e4e892a3168235948f7914b229a4a9c92152b9a01649649529151175e2eb466a8ef11ebe2bd413792a3168231446258d951b963ccc953906116fe422495c8e532016496495291511e523fe4333823920d2344c6c2844d197632d44258f6108863ce492089b6a5733a2c5f292b8a57b14f492a52a7a0164964953528d9b9a3bac8bb8e710052357292ed25d24bd3bee63a81571df54b36966928d257a3ca40ab920aa57b4af494692cd175e2eb47288f5d24ea055c9058f4d24fe3de2966d28d1a2230c46688ccb259a2fe492c8fe91fa63ca469992c91fad4b3696692c525263ca2962d2c5259a4a3495e928b1c9239446188d6522a2419463a8c7b19023dcc62e906904723d3c31a90bd252248bc5978d831a92027c6bf529398ea4b1e7b98ff9258731749618666a52336545d68ead18a2361c5cb8e491ca233547788f5f2112394c92e81b1255d4b16966928d186234ce63a88c71df73dcc77d8f4ea58741a411c52cda51a4af45d6928b1c9239449518b4119ae314466a8cbb196a3ab48058d131de236147af844d259a4a349618f29118e482a961d28d257a2eb49458e491ca230c46288ead22a241944638d871e9e08e492e92c2a59b48d406792c91e523fe49058667047241a462e8c7b190218d46a489b7013e35fc8a4878d146a2cbc7a08f61217e387c6c38f43172e368484452c9a5164af45d68c511d5a454483287831b0d4a3695e8bf7251634446688cd519964a3460a8bf9183647647f48fd31de23ca47af8af5259249d429a8d951b963f5c84b81c5179e45da964d28d1fd23ca48a89065257a33548ec8ef11ebe49649558d1319a23f4c5fc8bad251634446288ead1996361c9648e491ca24b3469992c4a5934b247eb52c5826a3ba2946d28d0472199c9628ff91e514b1695e928d0472199c9628baf175a39447ae92751e9a3fe493f8f78a51b4a348348c5d18ea3dca946d2c5257a4a2c66b8cd52016344c778928d1ebe) (q (ReplayFast.packedGroup 6 0x4154959ce8322c94b7e6068cd520163bc47af896119a2332c5f48fd31e2226f46ed91972076409c4a5844b2142326a96cc9bd246d4b5e3c790a0a5d73e5c6a2526d99aa402c7788f5f02e233446658e8f24d94b2e91a8cd520163bc47af8af519ae49647c592a31682359496592eb246a4b2c66a900b1de23d7c57a8cd724b23e2c9518b411aca4b5c8f7914b25b24b4496f920aa5b3490c805925919aa3bc47af896115ea325c66b8f8b22fe30349688bf50362482c713884725b14b5e8059259246a344c66a8ef11ebe25849518b411aca335c65b8cd1196a332c8a5914d24864b5c7318c0d17ea06c481d8e591c4e3f4c4668d351e220d844de8f4106320a6485c52d7a2fe27ac4668e27196e32d480184c31f2a3cec13292d6a5d73a2c8f7914b24864bac974920b25a245345f3900b24b233547788f5f15ea335c7c5928d1e820d6c95952eba5462d046b291ef2016344c6c2844d24b23fe4333823920d233547788f5f15ea335c7c5917f197232d49758e8b17ce402c689917f19ae33544f588cd2566482c7078ca71d263c341ec9017257643b2975d14d13d64b449058ca725ca0b442a88fd51ca617bc2778f611ce641fc6f08c0b21421e3c7a0852b0a7a3bda974d2df1f154b9e277907ea5cb405c0d29164a56733548058ef11ebe2bd492c8c9719ae3e2c867928d241e45dc7a08dc925663cda971c35b1e814b866538e92a5bf11fc2bf926ea5b33cdc7068cab1d2600347da8cc31cb2264c785903b1e8230dc96c52dda48219447fa52d197e64b4296dc6a525b31e3c6a052d79d7a321c77b52bb8aa214ac77b52d397e64a32747c51d246d4b2e79491ef1ac948ee91d8ff49df73834749527584723d3a684cff90cce08e48348c5d1ee634246879260975339243bf8eb3110240028bfd17f17523ca47fc8667047241a462e8c751ee54b3606f8c0b21414a9e7248fd4975345fc5d48baf175a4a9c9668c3124ea31f429a8efb1b2a372c92d92cb1d1632a463388951846153c46d912b1e66389c1308b9b218a394c2aa92af1d1e4032965c895259545fe9538cd719aa402c92c8ef11ebe3e2c57a917f1d162fa496992d12576055c905525d8aaa403295dcba924b2402c9538cd519ae3bc47c58f5f15ea45fc7458be925a64b4429a9235175a2ebc93f8ca91a2636142268c311eba32dc65c8f79190231f40ab8f4f047241a463392bb1c921c3c800905b0eb2497295dd2a72016344c6c2844d22fe496466a8cd71de23e2c7af8af51d162fa496992d11862055c7a7823918ce41a463e8c81175214d491a92d514e24b3465b8cb9196a3acc7de8e5301be35747398e7119f2220412390010e4a1dfc95d525da4ba06b296ac5a708223502968cdcb25614b4e66a900b22fe3a2c5f48ef11ebe2bd466b92591f162ea495392750a6a055c79492352416492c6bc929722ea36c46d7812d211239c45ed91db1ab945fe8bf8f2919aa402c7788f5f15ea2ea4953853502ae48d490592671b5e35e28bfccd520163bc47af8ba9254e49d429a8d9524ce48d2965cdcb1b2a2eac56c8b9f211a3bd486290f725962a9c2c752cb815610b44178c2322f23ef47d88efd188a183c9658b5722fd4b2e72a8282a52331d477450299ff2199c11c906918ba3dcc684902897a72bd49338db91b5e45dc8bc8bd3188a486e90d8d40a5171aec6ae52c58b4e10449304d31813a06641ca927097532ea46b291ef1e5231d46988ff8a053343c931525d9d1a403294fd15121793ba67b98ee8974b06fc70d8f4097534a9c9518b411aca33548058ef11ebe2bd45d48ba523de4534794929f0d324a9c29a9234a53f3a2c29a923502ae4a7c9054ba59752402c66a8ef11ebe2bd495392a3168235945d28e8b23de453479481570a6a482c91a929fa496308e5f28dcb22ed2e965d48cd520163bc47af8a7115ea335c92c8f8b254e4b349518b411aca055c29a91ef229a48d4794920b1b96492c7598fbd22f21cbc6228d4097530924953cd65254e2ea45d68baf18ea3dcc62e90690472199c9238ff924863ca48a88ba518464a7c5d492a718ea3dcc62e90690472199c92392431ff231f46408d1119a2332c31a89d124e649745fc8fd30f063f5a5d2d2312179497666a925d1c922e5c65b8cb91a6648bc5588ee920b620941588e9f1f2a4abc9548e531b223674844525d9ebe3bc43c1922e9a672bd47248e8b17ce31748348baf175a3d7466b8cd51de23e2c9468f411c2e389c8108261049a3de4652899324a1308e5d492a718ea3dcc62e90690472199c7fc8f2922a2491c9218baf175a359461192730c6a48c485e4ba9a54e35948f78f2918ea3dcc62e90690472199c7fc529fa54e359494f8bad175e31d47b98c5d20d208e433392471ff2490c7949151175218d491890bc97534a7c9538c751ee6317483482390cce3fe47949151248e490c63e8c81175e2eb46b28cb7197249cc6118e49145a04d4774905b05623e545d48b9f19aa27449178ef11ebe4aa492a8d90975348c485e52559b3a212c844529fa54e359463a91ef1e523dcc62e90690472199c7fc52bd8a72406a939cc311e9e08e4834927318b943ce95592c31ff14a9e95390f3257a4a7c92a92431752231c3c19234975349549058f2922a22ea45d78bad1aca274491890bc97531e0c91a52559c922ebc5d6900b1a26) (ReplayFast.packedGroup 6 0x2ccc51d8d40a623496480586671ff23ca48a892cb19aa3bc47af8af519ae3e2c8bf8f5d1e2630c46b28f4f17ca492c97d8c232622106c6de8daf1b9247bc7728f79217a4a5c38682b511f642245d08f76a5c74b8c85f531799aa402c7788f5f0fe235949238ff925da3ca48f74fb39f663ef47388b331ab94c1e7298c769f4f388c7d386e72627444c8c753058c7a3d1a97ece1b233934de87483d8a5c741047b0530da596402c66a8ef11ebe335c92c8cbb196a41047a093011ce6388c4ec8f42a62b28b49215311a59633548058ef11ebe2bd45f2924b22ed4bbe39790a0a5bf41a49518b411aca026c4c6914d1f763d8297dd2cb19aa402c7788f5f15ea492c8ba53018e5e304c599928ea59733548058ef11ebe2bd43f88cd724b23e2c8bf8cb9196a48d4965930125d24bec66b925919aa402c77892352602398c7af8d1322fe32e465a92df25de319c1b7870d19523a84754905517c239cc3db8b6121da3a7c18c8fd51e82394c94752efa5be335c92c8cd520163bc491a930125d230c49778f4f047241a4965920b1e5227ac98852fb9d164bfc7a092d325a2363c739924726161c346548ea8a5ff4bfc7c5528f9bb2428296fccd724b233548058ef1246a4c049748c3125de3d3c11c90692596344c6c2844d1ebe32ec65a8b9f24aa4b7c94792fb1ec23d0479c8319053234540a05301a59648d48058d131b0a113466a8ef11ebe49646b28cd726024c547459255261a4b8c66a900b1de23d7c92c8cd70fae3d049688e731c4634da971cf6120d208e43338ff91e5245446548d551ce649ec96892e2a61b4c54745900b19aa4b2c7788f5f0fe24c3466a900b1de23d7c96593151d1649545cf9301246a2bd46898d85089a496466b8f8b22fe4a3c7b087d71e824b4c97d8ca725ca4b447398cf925f94b4660686bb25af376496b5315a602402c66a92351de23d7c57a8cd724b23e2c8bf8c311aca4c54633836f19523c34968917f262a4b2c91a836f260a319c6548f0d201633545f493011de23d7c92c8cd70e1a35547508e7317c24c4c97d8de105b642843c7853d1e814b4683482390cce3d3c7fc92d125a63ca47a0915106b642f298ad301259648d498a9305201633545f492cb246a3bc47af8af524b2325c66b8f8b260e4c447949317194a329c79b920b1b924ac298bd00b246a4b2c66a9305260e4c447948ef11ebe2bd466b92591f1645fc65c8cb5262e402c92c923525963354982930726223ca45f493011a2636142268ef11ebe45fc66b8cb9196a302c989920b25ca0b447ea8e530bde3d846f090a10f1e14f47a053179ce613bc67c8fd505a220fc9728f7b2416386c9698f40a62b41a411c86671ff23ca48a888cd26054c4e8058cd518164c0496592351de23d7c57a8d131b0a113466b92591f164b4c8678f4122ee1f5c6d88f6105b64282988ccd51de23d7c3f88d131b0a113465b8cb9196a4544832924325da2e5c05a928f20024afe7ea81510d264afa982d3012016335496592351a2636142268cd724b23bc47c58f5f22fe359465c8cb524aa4c1494592fb195e4b7c7a08e110fae0d6c7498f61001a41a488982391d4e199c7398ff924f64bd6794929ea5bf335c92c8cd520163bc47c592db25bd4c0691a900b1a2645fc66b8cd52602319c1b78ca90e1a4c3c6aa90551b0241f2987cca90e1a14ac82a8ef725e73a342a8528b973e2fa457a90cf22ee45d46d7812d21124a2c7385301a01633549658ef11ebe1fc4980900b19aa4b2c91a8ef11ebe1fc46898d85089a335c92c8f8b22fe30c4979930f25e6402c66a92cb246a344c6c2844d19ae49647788f8b1ebe45fc983923b1ca64a3c2f784ef17b62e5c7b08e73248630746f090651ce242848a8852b219e3ca477b92f524154c3e83482390cce491c92192ed172e392405a923b1ca617bc27790891ce636e46ce8c0b21423cac86781511e9e4bd477b53019d164c04986d0690472199c923930ba4862fd40d89244a60333548058ef11ebe4b2c92a8b9f246a344c6c2844d22fe335c65d8cb526024a3c7b08a111e72050474487e91a7214ac68a93099c463dea97ad2f50aa148ee65c8cb524763f52983c9eb24694bce8058cd5259648d47788f5f0fe24bcc9238667047241a44f59300a60b33548058ef11ebe4b2c92a92350fe2344c6c2844d1aca4c142219234a60b3d8483482390cce491c7fc92ed1e5208544669151250a42f2981cbaf175a359483290bd2462490a946cbe525194c0666a8ef11ebe49545cf8d131b0a11348bf8cbb196a4a3c97c8f60a5ff0c6414c926ea5c74b8c85e52fd9c46464297dd2352016344c6c2844d18623d3c11c906908863d8297ccff51f1f3e3c79c52f7a5ee145c2a88f431dee388c295907ea5ef3a347139052a5eb329c97252f3a48606c49765255973e4952976d24317ce4bc69229242a59748d492c900b19ae33547788d65259647bc79492f125d2482c633836f25d94bc61b78c67201633546b291ef1e52344c8bf8cd7197232d465492ed24164b941688ea720fe16348b2800d1b021c3482a52ef9cc633548058ef11ebe2bd466b92591f162f9494691751e8204b418c8e70a5db35948f78f2919aa402c7788f5f15ea496464b8cd71f1645fc9518b41219e4b445f99177229a36f46e08dc91af63cdc47d92bb856a3a62786c70d034a))) (q (q (ReplayFast.packedGroup 6 0x4bee965869925f62e8473192cb19aa402c7788f5f14e2344c6c2844d186235947a7920b04723ca4834915123de31749338ad924aa36846ca8fbd18ee3d8485e8e511caa0ccc986914908460e047bf8d7ea51f2e8473192cb201633547788f5f15ea496464b8cd71f164a8c5a0928f1d164c5c3c1924320ca452c92391511b1e308c9468d79217e3d0439992b4a62f4a3c74593172562363a947d28f04724b2c66a900b1de23d7c9518b41249628b4480924320ca452c95c9246a497492c79492fb2415492e947823920d231745d08e63259633548058ef11ebe29c43f88d131b0a11346b28f5d22a247bc832924b24ce2b6492a928525e2490c9058da11f7a31dc7b090bd17da0ccc9868f7922920e04935521b9c921c3c7d3900097434b2c5d08e8b0d32486a95cd151250a363c95c90bea4372e8474592cb19aa402c7788f5f14e2344c6c2844d24b2335c7c5917f197232d490d8c67232232bc7dd8f41260235046ae8e731ce233e47958f291ff24b9433382d10a2e08e48348f3f1f662ea472988c49e57335c92c8cd520163bc47c58f5f25962e847458fbb1e824c046ae8e711ce6350490d9191195e319c8bf8d6522a247bc56c9285217a3c8c00687b11b023a243868f2b0efe41527ddd21b232232bc633917f1c223a4c0068d810e1a389c828519197423a2c9658cd520163bc47af8a7115ea344c6c2844d19ae49647c591911e824c046a08d5d1ce639c47dd8f291ff2482c3338dcd17a608e48bc92df188a3aca7ddd00b24b2335c66a8ef11f164b2c8c88f411a822e847458f5f186235948f78fbb17a649d28c8cba11d164b2c8058d131b0a113466b925919aa3bc47c58f5f1862359496a92fb1e9e482c11c8f2920d245448f7926715b249549428db91ec242f49668e1f208239cc0a08cf90dce3dea90dcba11d164b2c66a900b1de23d7c53887f11a263614226925919ae3e2c8bf92d525f6486c94b8f291ff2329c97286670a2e08e48349191201633547788f5f0fe22e8474592971e523fe4333823920d245fc97d921b194e4b9428b92cb1a26361422692a316823844749800d1f6a4b8c606900b24b24b2c66b8cd51de23e2c96a8f5f12c2325c6688ccb17ea40ec7138e5919863f4c79b851d1e214b8e921914b15b2495494292e2a3233d049808f3f1ce63ecc67c8e530a72464294bcd6522a247bc832930aa43733548058ef11ebe1fc46b28d8f2416491c794930b23dd4bee606900b24b24b2c66b8cd51de23e2c96a8f5f12c22bd45f992fb22ee403c6d88c43243546468c88e231ec13cae74592cb2016344c6c2844d19aa3bc47af92671e563684916c6e724593cae5388ad924aa31dc4408f2a9f7733548058ef119ae49647af92cb17423a2c9808e7320d2344c6c2844d1aca45448f7926724aa36547b08fbb21792f4e5388ad917a631da925d2cb249633548058ef11ebe35948328ecd24862b6493e4ba1a596402c6898d85089a45fc78e8ba11c924a5c6548c671f4e1c3c800906904723c349884fa798ce32a48058d1319ae32dc66a8cb901623a8482a8cf90f6e3a3483f8e95256f253472352979742392478e92cb19aa402c7788f5f14e2344c6c2844d19ae49647c5917f196e32e465a9297194e4adc7a08d4125ca0b440d685171faa394c3c1870f2486491c333823920d23cfc8008fb10d26395482d52b79e3a4a5c6538ba11c924b2c66a900b1de23d7c5388d131b0a113466b92591f1645fc65b8cb9196a3844749800d202e444c7ba8fd51ca64b543c1870f2486491c333823920d2317480086931c8e416c4a68e55069241fc7d891490dce28d47b0529797424b2c8058cd51de23d7c57a8cd724b23e2c94b8ba12596402c66a8ef11ebe2bd492c8c9719ae3e2c9518b4125aa1e0c92190652296491c8a88d8f184642fc39992b6a52f3d04946920b1e524544832878324854a3e9658cd520163bc47af8af519ae49647c58c311aca199c7a78ff924963ca4947929723dd4a3e66a900b1de23d7c6188d650cce3d3c7fc92471e52490c93e91ee97434b2c66a900b1de23d7c4b08cd724b23e2c6688ccb25aa2fa45d0917f1e3a4a3c6548fa725ca0b448058cd524b24b2c66b8ef11f164b547af8a711c224c647288fbd1ca649a298cc4c317d2402c92c8cd719aa3bc47c592d51ebe258498c8d5d181640ec72c925697432e847a04fa7a51e32a48058cd5256249649658cd71de23e2c96a917f1aca4c4490582391e5241a48f78bad175e3e9c6338f2922a232a46b28f5d1ca215547a68d7d1ef20e2493690bc9f4f319c9658cd520163bc47af8a711a2636142268cd724b23e2c7de835701be3d846ae8e731ce233e45d48fa69f9b3604828528fa01633545f492592596335c7788f8b25aa3d7c4b08cd119964a3c8bf9317201633549588d8f194e4b940d68d130cce08e483492592596335c7788f8b25aa3d7c5388e111f9a41fc98c8e1b19f239448c88e531f794a3e5d08f409e7f41a47af8cd7197639444c68f611e7e394c3738e7318164a3a7e6cbe919aa3bc47af89611a2636142268d5d191e396c3ee900115921a4c7e65319800e33548058ef11ebe258466b92591f16344c738907f0896386c7708e591ffd4ac65f492cb19aa402c7788f5f12c2335c92c8f8b25f604b40dd8e71191e35725d0cfd31e2230244de903a9a83) (ReplayFast.packedGroup 6 0x335465c8cb5261a3f54392883f1d3e1fa482e852b1ad639c467c8ba51ef54a969178d3325494c56778922f1d72048410e8929261a471c29e923aa5f34b2c72985ef218a4bde6ce92329f07398c9658c7519ae34449148fc924e645fc66a8ca918ce3e0c965927319ae3e2c97b92cb195249cc66b8d55043a39ca97bd0cf245d3e0e778922f02420874494836f1aaa471c0d3853d261d2ef69658c7524924b4c66b8d1124523f2493991490fe23ae2969cd6523de4b2c9498f28a4970ad4954c8fb1eed496e45c87dd193d3cae96592731a2235946688cd519963cac5fc91d91fd23f4c7788f291ebe47bc57a925b19aa3cac8ec8ef11ebe1fc47f48f291aca47bc9658d13249249cc95492cb1e5647649558c5d20d208e43338d1319aa3bc47af8d651fd23ca48f7925524662ebc5d68af522a2306c60a92731eba3c4c65d8cb524962f949698e53177a110c79c85171e763e0c66a8ef11ebe398c07b870d195209bc79491511baa45fc6b28cbb196a4bdc85e8dcb212e368c1308f331ca24be27c1cc2322ee42f46e08de71f063b92969cbe5173e2bd48bf8f5d1e26359466b8cd5197632d49429089217a36846d7824f236a45c47728e3b1f0623cc0d08a1f1d123ce44bf8d6b0e1a4b4a954d1492486392409a92a91dd1496e7eb92671b5e35e2969c52b21d13cae96592731a2248a46b28cd71f923cac96992cb2526496c79592671b2a36bc6d0925515ea1fc4965927322fe35947ae8f2922a2419485e8c751ee6317483482390cce4c547158c670e1a225493c8d911b194b4e7f28f2923de1a6456c8b9f175e335c68892291f923f947949151249e167c6ea92d318ea2b645cf92cb1aca32ec65a854f21ee440c86287071b7236846ce8d9518ee3ef491990bd1caa0ccc7288d83070249ac6bf8e6b0df6388c7448f42a5a74a2c6068bf324da36b46d7908d235243ea97acef5015549168a4924317e23df2945cb9f17ca45dc8ba8db11b5e04b477a908b1fd649ae60990a89efb1f9458f90f71efa431298ad3152291496e9658d6523de4a4c7944f2b99ae34449148fc9259632dc66a8cb91e56392492d8f5f1fca3bc4794922f22a2419463a89a503623ba49218aad02a2416c0d68e8d22fe32a471390529efb36bc8bb525ba5963c7492d92931e51496e7958987042a4b2c9398d6523de42246d7925b1aca47bc92a92cb18ea48cc8a88215250a42f49639065130e39248bf924b261a093c9218f7d026a3f3e0a88ee8a55331d49659255246645fc22181511efa394c93e8e631dee3f3c9544f2b99ae34449148fc9259649cc8bf8d6519aa32e465a8c0d1e5649ac94587f1259649cc5f9917f1aca3d74794915123de4a5c386906524aa491463a924b18ce48cc91792f524b6379c9698dc902ba36347bc4f2b8b3e3d7c7f28eb91de23ca491791ef175e2e7c7958b9f19ae34449148fc91d722fcc60691911f76059c1b5854f2282403c81d844b21b23fac60186bb218d3eee5cf8eb90b3e2fcc93691751b5e04b48468fdf0d76340c7354f2b9e562fcc6ea87750fca468c87b8fba9e574a5c654870d1d5239ac35d8ee324da153c8638db921893b8e35d8b9f1b6236bc771908c9f7743ec6d6926ca3233ae45f98dd521ee43e49369175201e36b44da90faa4d74b2c63a8ff90cce08e48348f7318b942066e59170a5174b2c9398d6519ae335494592cb258e4202945d22f1de243cc7c58f29251647ba8ebc51d23ad4b1e63a92c6a10331d43f892cb22fe359479491ef252e2e7c92a9233261a110c753c36f18ea335c66a8cbb197232d479c8f7d136e3ee429591131d4e420295cc84b1b3a4312925c36f18ce4b2c8bf8d6519ae335465c8cb51e5247bc654870d173e4c3475490550f6e2d847468f271ad63a7c2a88067241323149048c9301314ac64878ebca51f32dc65a928ea62f4c5c6ab52b59d0a458297bcc7519ae335465d8cb51bce093c97b53179e76145a924d249248d3dfe6b2915123de41949765149a4862fc4978530d997a3dcc9674eb98b3e08744948eb898632bd48bb91751b62373409690a1238d4b4e66b8cd51de23d7c7c58f4115ea4b4a97ad2cb25ea3592936c59f17e645dc775821d1d714bd6917925b21e6372c97a4fa7843a24a47f552fb996e32d44f5928f919a400a895c8db22563bf27dbcfb71aa531367c583b70bf631325d0cbeb1b923baa965d17f1aca335c66a900b24b2344c7788d851ebe11349658ba11cc64a3c9378f4125f63a2c9888e490f061c3c95192431f4e400483482390cce3fe479491ef253a1c347398d191d414a8e7318cd520163bc466b925924de3d0474593111c92329c64b8f5f25462d0465c8cb520ca452c8a88bad175e069494e8e731a363f5416890171db232fc85f8e0d24da3cda94ecdd92599486e1528cbea6233344665931118123f4c788531197d233548058ef11ebe25846688ccb25b240ea97dccd520163bc466b925917424a3c9378f411cc64b2c7af896114e23e2c6688ccb181a1a649808d5d1ce23f4c78889bd1bb64784770888d188231da937cf8b0dee1a14937530b9aca41949858ecca51f4b2c8058d131b0a11348bf928f25f63a2c6549311047241a490d92fb1d16402c66a917f251e344c6c2844d19524c4411c8be920d22e847318ef11ebe258438685551f4e3a848008be12539)) (q (ReplayFast.packedGroup 6 0x49246b28ed9246242f27bfd2971d163dfc96592931e51496e8698be70fba496c64788811fd54bde37392f6a52f4b2c63a92492486492c66b8d1124523f247958d6517324a5c3f88b1f21fe167c7f28f2922a247bc56c92b9218a48cc6dc8da11b2a42f497c8517202e3b6294bd2cb258e3ca494b52f9a08248b47fd8e6b166649aa63cc5a708223faa8a4c5a70896403a925cf2b2596359492591491c9231d4924924318f24b2c63a9249248645247248f2b22fe335c66a8cb9196a06c465381a525f2392465c8cb5001a1ec48898f7526063f5297cd16508fe15fc6b5907d0e4a3f545558d4898f348bc8798f2922a247bc5d68baf172e06c463c92cb1aca43cc79491ef19aa3bc47af8c7519ae32e465a800d22263f5472990891b72367491986e71ce6302c8504c799db248c485e514999ae34449148fc91e564b2c8bf8d6519aa32e465a8c752492490c8a48ca7034a31e43f88b1f1ebe3f947788f29245e47bc5cb92f913d63f5477482d098f3452474592cb1efe4a4c794514999ae34449148fc91e5633548a487f125964a5c9498f28a2933d7c778922f25da4522774d01721ab4594976c47f0afe3d9a925cf2b259645fc6b28cd719aa32e465a8e6318ea4924921924b1c9206c465381a522ca00343d891131eea3a247ea8e53260648bc77890f31ebe3ca48a891ef172e42246ce8d95246642f437390411ce61e3c7a0524ba59631d492492431766398c66b8d1124523f24795917f1aca335465c8cb524963d7c7f28ef11e5248bc8f78baf172e452474592ed194e06943ba8b1f22ca434486990d525f2003475291131faa245c77488b90fba496c63c8c3906864602981ce4918ea4b2c66b8cd509de42e495b80b51dd14ade65b8cb90d264ada8a4d2cb18ea49249218d651fca3ca48f78b9722a245fc65d8cb522922c7c97c92b924664c0c79c81411d121fa47fa8d39142214ac9848f66a2933f947949296a607093c981524ba5961fc492587f12596398c8a4922f21e63ca494b524b9d163dfc9498f28a2934b2c94992cb18ea49249218b991e5645fc6b28cbb196a3ca48a891ef261a495465381a5246645943d88e891e72093c9814f839b5a36ac8484f2ba59645fc6888f5d1e2635946688cd5199649cc7958e8b17ca3e0c5fc91d91fd23f4c77892ab1e523d7c62e915115ea41a411c8667229232a43868c6724964b2c795914918ce3e0c7f48f290e1a32a466a91d91de23d7c1798d6523de1e8c9558d131842307c60d8c19182a49cc6ea917f197232d41b78ea920aa39ac5b08e711d3e3f5472985ef259e48cc5ea8bbb212e40b46e68e51174a471a925cfd7112a492a8a4ccd51f0647647788f5f0fe23fa47948d6523de4b2c689924919a23f4c5fc92731a22332c921914925a64b2c9398d651f063fa479491ef19aa47647788f5f0fe2344c92491491c92490c5cb92ab18ba41a411c86671e5645fc65c8cb5262a4b3c7318fd51d3e1fa405a8fcf20b94b4e3c18fd69f074b2c795917f19ae32dc66a8cb91f0631d49698ca90e1a319c8148e491d42415467c87b716c242e474a870f256e3ba2814d02906d6450457a859f25963cac9698c670e1a32a463a8f8319ae34449148fc924e63a2c5f2917f196e32e42aa8ea120aa33e43db8e6b1d2a323c72d87dd1c8e3ba2814d2cb1e564b4c63390291e521c34654926518ea3dcc62e90690472199c8a892731d162f948bf8f5d1e263594925cc2322ee42f46de8dc11b923b949258f78a5a740a4794915120ca3e0c921878325a640a4794915120ca490c5cb92651f064b2c9398f2b1d162f948a492450eea1f9406f90f7252a3faa932cf832596225493950299f064b4c66b8d1124523f2496592731e563a2c5f28fe520522bd48bb91751b6236bc09692651a113e0e96992cb24e63cac7458be51eba3c4c6b28cd719aa31d494992491ee63ca462e915120d208e43338f83251a3e0c9658c752492335c68892291f923cac9398e8b17ca45fc66a8cb9196a4a9472491cf254a39247c192d3259631d47b98c5d20d208e4333929319ae34449148fc91e5632dc65c8cb5172e4c542cf80b51dd20544349905b104a3a7c7ea8e530bde13bc9198e6b1b3a37846058ef52151473e9218ca90e1a319c7508ea920aa2f843db8b6121da3a7c7ea8e531ef6473c61891770b3e37347fd528da45e3bc47af8f8b0fe22bd49468c2322ee45d47a090bd1b7a37046e48e3b025a3b947bc8e7111e604dc15a9039058a3ed473792431a6645227bdc53d174b0c649875315972e3ca48a892cb1e5649cc7458be51eba3c4c6b28cb9196a2bd49868c2322ee3f5485e8dc11b920b447728f791df2329415a8e271aa54a967c18c7525963cac9398e8b17ca45fc66b8cb719aa32e465a92a519521c34633836f1d423aa482a8be10f6e2d8474a90ed1d3e309c2958fd520b6394c2f78ee924661f7480786ed151e4c547f552a59f064b2c63a924925a649cc7958e8b17ca37549219149172e1dd43f28b1f1efa43dc8bb8bbd22e94c566f090c6a50f3d7c9438e72977b36b4096813f1e6230cc7f54f83a59631d492492d319ae34449148fc91e5649cc8bf8cd51cc63e0c9218bbd172e392498a8f83177a392496992cb18ea49249218b9725263ca48a88f731e5649cc7af92a519ae3e2c7af8e6325a64b2c795927322fe) (ReplayFast.packedGroup 6 0x433c81d531b9a263dcc62e9069189e3b5c7e18ec71e26453c73d91e51ab6365c6d18d6f087a3d346798cef19a63f2460a8c1b183e3e2424592bf17ee425c6e58dcf1e0a35a46538bd30d364c6c23e4f1f96c23a243db90e11f8e3c7c81f531d9ece30947c4531b9e4e0f9a7a6c7a31de1495e7068edaa4d33c745ea531997ce3d9c4b08783258a40ec7708c0b1812112c80c52e39b864b8a786c38919523b9c6c652e394923e4a5eacbd520d24b7c62e51b5994e383c7728ee724362d646c48f2119d237c48c04fd797f23f5a918c41b246246d293acf991f59311634d9160998315a476c8cc11d7947968f28b791da94b7e63a8f72a2f33ca48dd4bd38d36464288ece0d194e31cc63881a523ca32fc6b7800d0d363ed48c84d37918e34dc7b150d998ea3dca5eacbd5223a436295acc670aaa1d6495a900ca32338348c8511d9f863b1c7898c751ee634446ca8baf1dae313c745914f1cf647946ad8d6f1736122c88e90db1952319c7138ad71ad2155475d8deb0d3640346bf87b716c200541048e8d1e0a3a2475191230aa22a345f28eb11dde37d46fc8dfb1c0e07042fe802b19da3c0c85b930919fe34146858bff15ea153c7838fef218a394c5d48f4506ae35841818fc6975314d482e8ff5190e2a748734fb3827e3cc26bfc1571afd3ba65958ee89e7f3a1c801511d989e40846ad4f899ebe167c21e8ef11f1241b46838d0d18423e827f7c59f1fdd2dd66778cf1206a44745ba50d99f8647428c8d19123813eee8b0919186963aba902c443240935fe7068f769ecb1f1c12385951c8941ae6678f6520d534ce16b8d3320a1440e633836f0d7235c26c6cc6705ae473c699cd811c1e30c60068cbe9deb39ac0148ffaa39f15546b84fcd9f9a003288fc755075a460488f9070a54b05141568b7aa3031d548c0528d99823c628cdcda7233534260a282ad21cd47468e892bea52b3b4495f52459cf647448a75265994a40a6505869b1aa52eee5058d5299db33cc67690b497ab2f545dd92bf25963c4a7e7c52b08fe4b3a98acb0723814b4e40783571f612e96590906297773f0c7638f131da63b5c62790211ab647948a78e7a987306fc7ef53099b8246d28c0c3ad1a994c0e505902a9f6f282c65285690d363edc75e52cf9dee0d3c69c4bd59f8632f45ea8ec71e264b3c7e18ec71e26319c3868ca918ea3dcc6888ed31dae313c124930304923f0c7638f1318ce1c34654836f20aa2d8400a8d891cf223348115303a29e39ec8f28d5b1ade366c5cd8569101645b475390511ad21edc5b082091d3e42c47488ed91e0a4c0c6c8855513b21ccc8c0930915ea43dc61c828d06ae423261ccf5f18ce32a4386905118721eda984cdc91d162f8c6cd917117720a349848d1097ab4afc9658f12a59f453c85d4fd7a02a19f48a38cc51fad4c267288c39170639367af82f30f463c5480d8e4d1bba3fdc6828f40a30333c46768d0722fa18ca61cd0151de230e48738b2b228d30e680a833d228d3ba619e90e6a60732a4124870d101641443db8bcd0ad23a2c71d841b1e0638241d6930723854be660a8c1b212d4b9e0df8e70a61f1c346338ca906de41547468551261e4b9c7fa52bfa29e358a954ce1325514c368b892318f8a45ca753c80b1952384c80952f1995236f46e48eb11ef147968f28ed4a2db092440590231b16414265ecfc31da6436c73d8ec71e26453a86dd1e51d9d4b2e7e18ec6a47b34446688ccb24794c2e3759242a4971ec43df8e0f1e52335c68892291fd23f247f2896121e645fc7198f231cc640ec72c91d71e6e2c1c6614f2b9822465a8bfccd719a23354625917f1e56492c8ec8d13261632bc96581a50e1a319c86d85552615436e7509055192633e43db82091b02345486d8f271d2232f48b69164a50b0d5c84452cb9aca492c7f48f2923de4c2c8ec8cd51de23d7c8a88d1319a23f4c5fc92cb22fe3444665925524664a148bf930b1e564bc46338db8a50b42f46ca928524ce394c7eb84431d4d4bc62aa930ba496476466a8ef11ebe1fc47f48f2922a233447e98bf925964a5c6888d65196e32e465a8ccb24862fd48f7930b172e4bc47249231016a3f5c948930d257d3a96729919ca4974b2c963924b0e1a3a947958caf22fe4be47139052a4ff1c346578e0d0eb23a6c7419052a3af34446688ccb23ad4be67948d6523de4be48a890bd175e2eb49258f2b1eba08247488e9b1c1a49fc7bc52f99d4a3cac9258caf22fe1c3476c800d1b02389c8294db9995e1c3476c8e8320a945b67068e051a3e45b434053079be2353292dce0f1db233046af4c8f91f6330a752c5552495350e60891de997b00346338e8b1e5632bc8bf8cd719aa32e465a8e7d197e13ec83e9055197a350a755ccaf1e460e247554f7f8e5e376459990c6a5ef30ec77052af9bae424290dce052435492647d8e6f0bee4142925d2cb252e492c9248783248548c65cb8c752596335c7248a2d15624a4466a9231001a0f648898f75255e4adc7298d6b25ee4222918cbaf175a3cac96592971aca3b6491890bca52f41948a892931e5149269258cd71a2248a47e492cb1aca32dc65c8c752492490c94b8e8b1efe1fc43ba87e521fe3f9486890f901563ca48a891ef175e3a9463c8c8f001a444c7ba925b25221a4c2ca905b255e39549834c8f975e2eb479592cb18ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x45765bb8b7316422de48ae5015989e3b5c99d5143a2861002835d1550ba92ea689080e8a5730cf483d4f45975e47168e291baa6633b1c7ab8f4e9e0f34d44fe8feca0c735b48a28d59998a3f4a833c52b259d4c7697e87e91fe937f66fe8f189927370c781528998264a2286cd09104563e4a61cc59f1dea3fec6818c389a533fec6ee8e6b1dea12ec93552cb9bc249aa5eacc670a6a0dbc82a4c7d8aaa319c8e78c7d201948366e0920c9ea73af47288fd0a08f3c5482353159956383c98a8b071a1f3ed44878d5ea69f4d3c6878f731ea53b4e633855520ad48c66e092309ea74d3c7a98c5d20d2313c76b8ed318ba41a476b8c4f269e342c6818d0d16e24c847e191e51ade2f5424580672596436c6338ca91c4e34a47138ca918ce4d3c6858d0d15ae43649344d29a68a15a4124916d20a21edc5b08f2721be43a474f90b10a562b24694855513b23ba4722809922fa472c649931c9da7356c8f28fc316423b4c8338bad1ab2418a98ec6db11894b2e62e906920424afc9658f129a43055c653806709161edc1048f271d2234fc6908d1f263a43a25eacf1d17a9448e29a80f720a549a67638d68a68b4d1485d4fdba43638147ed50d98d363e8296fcca50d3616345e98e0d07ce3a8c7938b59152e347c8b3534fa69e41a496f8c5ca69f31c4639934f1ab647947e192449b7333e4707857f09de3c8c3d88b59233a362488ece011e314d3e63a934f20d23dcc62e528d834a40dc707928ca69745543d853479c4245529a7d34f268e4c847e18ec71e26453c9a58c670aaa2dc40ab911d1b7235a456b90baa6972fcc782534fa68e4c847e1934f1952319c9a58ec71e26453c6cd8c7318e247946b7850b1a2243645ea8b9d24d219c42aa900d0f6e00541048e8d1e4e3a8c89185511e0e31cc63891e51ade142c654867118ce155480682091d223b1c5b8911d1db235a456b90ba9e0f3c14783850b195219c46338555201a00546c487b71a222e746e493310ad209248b68d9126523ba47a2828d2572153c6bc533195ae42ea783cd690d364d2475d8eb1265a3bbc83692071b7a3c0c2fe81c1005633646828bff1e0e4cc45d48e5323f14cc66828d9b173a4cc47a2860924ce41aa7a6ce3b22e14cc69989207051a384c7a65331a2e22bd42a78f67218a2b6499890149bff09246fb8dff23854d3e78e8bd4a69b03dc9948d8b265d46f60d281572379423e0468ad9211d4d2e7e192bf1d8e3c4a9a4c2491d4d3f5e6ed9198a68f4d1c8108cbca02b3f5c80a53479f864afc7638f12a68b3b448a7534398224242984cbe5261136366578d8ca22332ac8884fa18aaa3e8298dd2711b9a45dc775931aa6832cdc52090b6a67f3cec75f533d9dca3c4a99dd1e51ab549e671b8dc924f147e6862908b0a9e3e9c8bb51bd99520a2434d8e0d23794ce68f28d6e9f434034993c0151d1a3a8c77781c1264d33be6798cef013141b66798cef08f941ae6ea8b9d1b462dc4682906b20da3e8499c8c13266747348bb5015a02a4ccc8fc5339876e17ec7d05337981a1a6480751119c1a444299ac8a320194cce6678f44a66333347a2532f9146414a996c1b51c0e3eea995ccaf11463f3490d53298312233475e511f9c12447a993c02b20f14c965168f169ea33ed47a88edb00564462888ccbf001a2d647da8f511db600ac8884d61994a45828e6c16706d6468c5ee4f4d9ea23d12839d03f1f8e1a247cc53219f8649126bfc2490ad232a4033848b1c263a9c34d8eb119220f9c79390e91a521a0288ec157223949a66898f7318ba41a476b8c4f17aa49a46bf8fc31da63b1c789914f1cf647946ad8d6f1b462e747c48569257e2fdc6cd932121b6319c405850b049241cc78e8bd4a0e732a4753806720a235a469987b71e0a3c9c8748beb1b9234a497c80991aba2f246099090a643344c7b98c5d20d23c4c95f8c4f2642356a991c1350a463c5a7f7ce091fdd35fe9348d131ee631748348ed7189e3f0c7698ec71e26453c73d91e51ab635bc6bf92bf2642436c63382492646344c7b98c5d20d23f0c7638ca90492202c633848b20a208247488ed91e0a45b47288b611e264afc6cd8bf71b463e245ea907325f22fac7a691cd1bfe37f46f38ced1ac2212c00887331c9a3bc28e6ce5116c209244058c671b362fdc5ce8da31f120bcc8e18df51bee37ec70b8ced239a394454883131de239346c851cda1222f2485a875d239a33e478f92711ac23774425801120354c8e7538d68a643344c7b98c5d20d2408298fcf8915ea39c48678ec29e9b10f47a68cd31f9141ce7e18dc31b923c0c782868f206d35fe78e8bd4a63700a49304fef8eaa3c627c4cf89183e3fba934cd131ee631748348ed7189e2f54934931b1a1a3f0c7698ec71e26453c73d90bb23ca356c6b78da31b2e3bc47af848b257e2fdc46490db1952319c3388555201a1edc00a82091b023c9c7518e911afe32a4033848b1c662a347828d3f1a42347c98e90729aff49ec6ae8c1518362b5c84b8d691b7a3ac298ecc5b152d4c6e9348d131ee631748348ed7189e2f547e18ed31d8e3c4c8a78e7b217647946ad8d6f173a365c98d848b257e4c744b088c921b632a463386710aaa40345b0801504123a8c56b8d691bd61a6c6bf8eb11dde3c146fa8e59038200ac9038ced19b2422493d8c0d17e634145ff82151cd6) (q (ReplayFast.packedGroup 6 0x42f49058ca725d24b947fec5511c1e45fc7198cd719aa27ac4668ffd2479476612683531da94e3666b938d23b2402c7e49297248635049c6900b252e490c66b91d91f923a2c5f1917f1c6633449c48575141e3ca4905938f1fca329c0d28ed91c1e05c45ac83d91e42362488791d725c635ec479938b0e66230458b928d1be2353482185f71b22462a6a0d22f23ae45fc6b28d4113d645fc7198d65194e4dfc0b88fe51e5245448f786eb217a23347078ed91ffa3a447b389e71f9d4dfe7458be31eba3c4c6b292931e5245449bf93811ee639a462e90bd20d2383c76c823916b2199c6c493869a8349cc23b91ef25263ca26c8cd2721d14e369c68667047241a462e8f731d1e4e34333823920d231747b98d91246a335c66a8ef124b23e2c7c48af502e23a2c5f18d85089a45fc7198d41271a199c11c906918ba3dcc6c8923524b23354778917f1aca335c728904f1e821ccc9c98dcf1e314e4e333823920d231747b9925919aa3bc466b8e8b1ca2413c7a085431f163e240b88be31f260af405e8e2725aa199c11c906918ba3dcc92c8f8912c22bd466a8ef122fe38cc66b8cb7196a45cc6c78ca724de4b942618ec51c923b826a0cd411d162f8c97193891e5235ec1d1925922fe38cc66b93931d162f8c97193891e5235ec1d1917f1c6631447568c4b101e0a3404691b71b1e4e3c9518ca727214e4e8a592430aea283c6c7938f194e49bc9c84d419e8237446a0904f1f2602fc4c680bd1c4e4e3c7b0917324b6363a9c8d16516b236249c55389a2fe35948a891ef20ca4e229c5c8f327154e3e8bf8d651e33453485f9389901e490a827ccd719aa3bc492c8f8b1f120fa46688ccb1ba235048188fd31bb63c426c8c667047241a462e8f7324b23e241f48cd51de23a2c5f18bc71b0a113466b8cd119963a3c6c88e51088614f47b08f411ba237748188d4f1fa630d47888c9b181e375c8274d918cce08e48348c5d1ee627ac92c8cd51de245fc7198cd7270a363c65392e924764b942778551247b419c83f538da2fe35949238ff91e5245448f7880f0dd611dc85e938d1aca3fe4794915122fe47bc37590bd101e3e240b88e8b17c638cc7ae8f13034a383c76c800d16b23cd47908d89247a3e240b88f5d1e2632dc65a89eb119a4e1c72c8f46a47b48d491e92ab1b2233547788cd71cb24e2439980c31e8136469718ee511e64e2c7c483e919aa3bc48bf8e3319ae394446087331b223c647a08df11ba237748218e5f1a9d4e3693992351d1e3e240b88e8b17c63d7478992e31dca38249c684c31e764e1a9c6ce2725f54e2e7138ebca71332dc65a8e271a694e1e5f192e31dca23cc713902e9afb15546be53779aca45449bb90bca70b402c92c8cd719aa3bc47c590cf17e63e244b08af502e233446658dc922e63a3c7c9937d1aba302c813903b15763a2c7e982151e22377c8504e8f99a2332c747537d97e63e2457a90cf22e62584738931f18864df4745504fa09e2e4e5c98b8f2121413e8058f89178e4dcc0b88d7719a2332c1308b83232e3f4c7884d7d9cba35f29b5cc1126d535f66548d7ca21b45fc719870d20a535f6713917f1c6632dc6688cb51996319c8e78d7d002a3e548868ec50a86413a9c1cbe11d414abe8bf93791ac949de5f78699181a4b5481d4ed5a6fe4e041304e759f22236c0b68dd5200e3ecc8b94c7598ea2fe473a92111fa6333493b8ed4a03f31d473a8ed5203e4abc7af4c9798ea3b52987cc75261d492e64b924a9ed731d41878f6aa46731d49194f2d98ea3daa7b4cc751ed142fe79690be9e6f325c79b4d1598ea345283ecc7520f941fe63a907ea1db31d487650b998ea42e28a5cf2d22953e0663a8e74a29b3cb48a64fc99f923e027b9cc751ee5361663a8d84a70335945d691baa6ff35945d791baa6f30a348dd529fa6f24a7a9becc0d204d4dee60f8c21238d4de68bf8d65011a46ea9bbd17f1aca4dd654691baa6e72e8c5d39096a2f335948bf818d011a482c8bc52c79eba4b1c7bc4d4396ba350a9b8c6db22a948967129224a6df1efc66152d798164b5a9b6c2a522cd4dae6ed833f07ee465a9b4cbe325c541ae8358ffea6cf229c3548efe9ab746dc6ad5365901e4a129b1c72f23b54d860e88e92a6bf0fdc6cf85391bc6406a9aec67111463fb4743900ca6b7384c66152bd9b3e00446ee898d25794d663ac8cc2a6af30245f4896102e2147481382bd066e3e4c5bf8f82a6ab32443404c538d4a112c8134d71a0aa314c6b84cdd9a8a33747ff5353831a308a9a8cca905121a6c7774b7990161ae499751e19812376c8f0522997c60cfc9714f399c221d947494fb99c3a1f5c91287bd1ffd48566539214a217442c7dc8f991e71436e7e590da9b0739ec9988f13229d491e92392429dab39d4778867c9d9f453c6398c711cf645747678ed5237a35ba801d145199e3f4a928cc4f1dae35bc8f28fc32489344e9558c5d20d208e433390f31e5245447c483e91a264a5c8bf8e331eba3c4c66a8ef11aca335c65b8cb51956383472491ef034a49fc65f9243001a1bac7da8f35217a4644583925b056a494480192331dca39644c98e51162e3d046c18ddd1b8e21046a74f1b97f248f4831934e9a233444760934f19963c6a7c0c43d1f0233346889229269e451c7604f819a2248a49a78f811d813cb65a08c971e59) (ReplayFast.packedGroup 6 0x2fd472d9001236e1a4c74e914b1caa321c5dc8f52a2f345e470681a5197e00346c08c5d1afa32948bf8e330eb2485a62ecd41271d3dce34c8d7d194a35949228f8912c23614226917f1c6632dc65c9389253e4abc633870d11f6414469987b7002a3d3c74a8ea3047249048348ee11936396c800877f1c8d3d767b78e8b181a35f46528cd719aa3bc47c5917f1c663d747898d6521e63dcc7948c5d23de41a45dc82390cce48b48bf8e331afa329470690f31e52069465f800d1b02389c9be8d7d194a4a5c699924317ea344a9bed217261548b693990cf271a4ddc633870d1c2623ec8288f7716c2005415a8e891d463b949168c8f1b8248cc72c937d1a064a1a916cf6f1d1633547788f8919ae41046f38f41245a4b44739521798ce485a699c1a518ce1c346994c9b8d323e244b08ee1181a33446658fd300c63c4464d8ddf26c53dbe7b790191e3a35f46528cd719aa3bc47c58f8912c236142268fd51ede3c745f48d7d194a335c66a8ef11f163e244b08af5248e433c9c6920d1e523fe46bd86671c0e0ad411c90692626335c66a8ef11f16433c80c8be91f1225846688ccb1b9a4a4c98f81bb1aba302c96c53139e824bfc9898d7d1cb23abc77c89eb0a7a4e2a989d31319ae335477892ff07462fa47c489611b0a11346ae852b026e302c813903b1cb61f747248d3b200228a495b53139ce230742258e731dc233e42778e1b1c924c4c92f524799aa3bc478e90191ede491c6be8ca522fe38cc66b92e925ca475c1689108a48f35949228d7d1b0a113466b8cb719723d3c9058d8f04723ca49239069261648ec73192ff1e824c4472480b520021a4c0a88b0720b63e6c97d523b9e3a35f48bf8e3319ae33544f588cd160e48ec97d84ef06c23cd485c865120cd3f5691a93891a6a350496a8f29271e3fe49058e131db2199c00687b10472444c7da8f751d1242c483492411faa41046f38f41245a4c4485c8e490e1e4adc8004fd5a46a2fa46688ccb1faa39249c14fd5a0d235f46528d85089a32dc65c8cb51faa45f46818e7108963b8438790010d26391c4c58fbaa48335f472c8b0726b54b6696c9026a21345fc7198d7d194a38340d28cbf16b244240068fb5197232d46258fbb13d6490415a85f71faa160401b916f1a6d49fe6be917f1c6603dc93f52a79c8e40029c1d03b181248da7b7c70d203235f4652917f1c66319c7b7870d2032335c66a8ef11f1645fc71993831cc64b5496d92351e820d6c98753839afa384c6528c6722fe38cc47d9051002a3a8c6478e5916c23a7c80c8f1d17d2335c66a8ef11f163e244b08cd1197232d4665938308963f4c7388f111aba30246ef90a12076394c9535383a2fe38cc77090271c924e0a7b7cf6f25c645fc71990191e3a1c346be8ca51f1233547788cd719a232e465a8ccb06de3aa45ea8ea11ce62d845f08e9f1faa394c8508ddf1fa63c427b7d23522f2383474d800d1b02155482a529fa53e35928bccd6522fe45e485e914d22a20a347b752e3a2fe38cc80c8cd719aa3bc47c58e6325aa4b6c91a8f410a7a4c3a80ccbe91afa329466b8cd51de23e2c7c48af522fe38cc7ae8f1321e63dcc7948c5d20d208e4333901924e6433c9c6937718ce1c3495482b5241a3b9280ccbe91afa38348798f29194a45fc71981a5197e00346c08d1326161d6463e4d139eba3c4c7b98c5d20d208e43338d7d1c1a32948bf8e33034a32fc0068fb51f760ad47728d1319ae33547788f8b1f120fa44b08b0724b64d6c9198e5913263d046e38ddd25b6402481d8acf1812302c80c52939f122bd48678ed59b9a45ca963d38d26163b6493952ab960e4d6a9a1cda526854b0e7fc8f73258535f66be92ab20164a5c92192c7049a0d4c76a92931e514aae6be8d65255635f497192352712335491e910f24b2335c7788f8b24ee3cda955d297258e4aac949924318ba3ca483491ef2042093476a4d41a2fe31447568c4b1a8149de7c4896124ed4b8e92c910f1f12258466a8ef1247a35f47ae8cd725c6398c9749385248e303490f9042a5c735f47ae92e3221e3e2491e8d85089a334466591d91ff2199c11c906925ba110c7b08d431fa63c42971cf791e6e4e34971920aa08706c481d52dda2fe38cc66b8cd513d64b7492084ef0ca2419c83e51d99afa3ca48a8906523b2490a9c5d17f1c66335c66a85511dee3fd429584ef20fd475e8bf8e3323ad443e8878d7d1eba4e2c83482390cce491c7fc8f291ef20d4c76a538b98ba3dcc8878d7d1eba4e2c8218c5d1ee635f46c88e0f18ba3dcc8878d7d1aca3a3c79b915123de3b548328fa3248536466c7938d1d1e3cda821d2471ff23ca47bc83531da94e2e6be930b1d1e3cda9c2d25919aa3bc46be8cd725d2363c9c693851e6d35060468a0f1a8134d68bf8c511d5a312c2ba828d1a81443e72c8cd51de235f48bf8e331eba335c65b8cb5221e3de479b92c71fd23fe49c4938d261648d46c78e0f25d223347138d3509863cec80b8ebd190a458a971cd7d1e6e4e249639235261645fc71991d7994e4b947fe510f9afa31447568c4b049a46dc74792969a83452c8db530ba2fe35948a891ef20ca4c2c85e538da2fe35948a891ef20ca11dc921523d9aca35f48bf8e331eba335c66a923d1afa4e3291ecf791e6e4b1c7f4915123de4e248059065246a3bc492186eb08ee))) (q (ReplayFast.packedGroup 6 0x3a2c8ca8b9d181a425273ad34f17f248868bf8e8724423b027d3c1711f4e31942cf8f5f1c8a39ac8808eb92132303c5b98b711b922f1c73a4e459c8a3f22632cd031a0a3f7c7e44fa79b923e4446d89e918423e9c7614e4599a6333c7604ba7811a499a980d3011ebe325a99ac67126693c568568e9f19e22312839c9b705fa41ca5e8cccd199e3da45fc8f41192d4c1618193049ed333147b44d2da1b647941a9824d1a59401e595833d223539d65f28e3d1ce92f665ec8bd1200d470e124880b23853fc671e8e5d1fe13f6e65382a51fb54d3635c880b26994a3665386352519474e78a91d2a0270a2465490129bff202c64a8dfea6cb2e5c9b2523197ca48c2847cb9f1b2a423a647ce13195a323a5d2cf3d174946b660d91aca35f2e9c8d751a5974e46928cdcc6d233533c66788c651c89364e60c8d929d833b0477891469d0f3bc433e51f997e647e29aecca926b94c3e29a930ea49332b49244fa99c623ea26dcca511b713dde6568f76a42f32a490b4d33994e34ca8eecca923b94ad665692b4a6472e649914cc18c6a33028c0ce09230145b6285916ca39f319c8e752a9995a4aa292dc63524b53aae16b8eaaa2932fa48a453659b3a4d929b0ccaf26c14a166ce92849b1b0e246c64bd3994a2f4a771cc131dc54a764c8929ca59b1044966527d88ee49f2909cca52425476e60591da9d6332b4758520d97ca4832965c4bb25953bee6558efaa32332ac8c8521b994e486a8e0ccab238135f66be915ca3c73f2c8f152cf86320d6c4e8852b0ca24b3a6b2c80f21114c1e9838ebea46f31ac6368d4c9ab33e046ac8f6899934d3c6648ccf246d45fe9a78cc7199a48da908cf810cfa48447e98e73199a3bc27f4c59f1fb93b06760934fa7124d3a92ccb591f2e3ffa6aacdcd037e3b0a6becbad2299489e6528e07244d4e2671393891afa32946aa92591fd23ca48bf8e331aca485c8f782091d223a1c939828d26ee4a3c78d53899afa32946aa92591fd23ca49c4930b271a4b1c78d927307b2405c7fe8cd719aa15fc23f8d6a9aab3554805910d1d1a4b0c7944e8d9aaa402c6be8ca51d1a48bc66b8cd526164b1c9c683d9202e49cc93f8d7d194a11fc7fe527f9ad615fc7fe510d9aaa3a34917900b221a3ca493f4e879afa32948bf8e331c1a069465f510d9aaa402c961527f9afa1d64947927f26ee49ca947cd7d194a03dc9478e8722193a366be8d5520163a3469a9273195635049c78f5d1aaa33449258c09228e3442925cd5520163a3469a92731a824e3c9258ed9001a3dd47458cd71f924e247948fe512c245fc94b924307422fd465b8cb91e16396c3ee92910d261654723524b9afa35548058e8d1a6a49cc6558d41271e3d746aa900b1d1a34d49398d41271e4e248bf929724860e845fa8d7d195630349258e8919ae3f247948fe512c2334481d92a1208248cc6a191471a213d765838f5c9d1b35548058e8d1e524a7c957927321e635f2746cd5520164b0a7aecd7d1cb24d6c7da800d1db135566aa8f5d1d1a130c71392fa9d1b389c7468ef91b0a3ca48a890651afa35547098f5d1ede3a2c6068ca519ae33547788f8b1f12258466191031cb2490c5fa81b120764b6c4c98f409b0b35f46aa8e131eba3dbc7458c0d194a335c66a8ef11f163e244b08d85089a32dc65c8ff90cce08e483490cf1aaa3d7466a8ef119ae4ba48eb50cfa4162fcc86789eb160e233497d8f2f0986234c72c8f3b1d2a409c81d902f1cb624f464192a6a1e7329447d8d329aab35549858f2921e63d7466b8cd51de23e2c91a8f4125fe32d466b8cd51de23d7491a8f4125fe35f470a8d5526163ca47fc8667047241a47b78e8b1f163e246c2844d1aba14ac65d8f612512433c90592151a92003265ace71183a39cc67c84ef1c3635248c74cbba2fe38cc65d8cb50bde1f5c7c792cea46b3dbc7458f5d1aaa4c2c7948ff90cce08e48349235199635f46528d85089a45fc7198cb718a232e47568c4b1c9206c44d291b72002452c3498151151a416c90581ad1c1a069480b8cbe9997335c66a8ef11f163e2496d8dd31996335c66a8ef11f164b6c91a8d5526163ca47ae8f6f1d1630347c48d7d22fe35749688dd922964284921821517ea19d4776920b001a38349749214999739c41f4896119a2332c7e98f11137a376c97b90089aab3d747b78e8b181a35f46528cd719aa3bc47c58f8922fe38cc65c8cb518ce1c341b78d5517aa39cc3db8b611b023c9c6b58e9f0ca2019c9048f5d19aa335c8bf8e331de24bfc29e930ea4133d0496d8dd92142394c90452359eba3dbc7458d7d194a359466a8ef11f1245fc7198cd7229a48d4633870d06de35545ea8e730f6e4b446b58f7b1e8148d66b290bd22a23ca48bf914d217e3d747b78e8b1afa329466b8cd51de23e2c719924317ea06c423b920b25d23bec0068eed25b63d046a4c9eb0a7a3522776cf5d1ede3a2c6068f8912c233547788cd719a2332c81d89eb1a923f4c29e8eed1e213d766be8ca522fe38cc7ae923522f23dbc7458f5d246a335c66a8ef11f164b547b98f291ff2199c11c8e2720d23dcc7948699181a35f46528f8912c229c46c2844d22fe38cc65b8c5119723ab46258c9b1afa32948bf8e33242e34cc00a920b1d462fcc920903a993734d49058ed9001a2d647da8f751b12490481d8ee11936) (q (ReplayFast.packedGroup 6 0x322635c88cd071203dc6444b77a2a242f499d52b3975a4c3a7adcf5b0ccd3226657908d1dee322464592b320a5423632887e91b024bca7e4c7a31cea3f22979d389244619c4285905719324cba8eecff525e647728ead1d5269d48e691c934ea1073f4c7c04fb3a7123f0c92290149fd330846138ba19ebe3d9c7224c1da2ea4e246218c1d1d1637545d08af506d6153c9398fe922821134606900f1e9208544c38f57239a199c6d18db51ff24314794908a9743310c30485071baa2e847758dad1f66420c5d7908ca1074e244b08e8b21063a2c5ed8987201d420e606902721222e4c72c91a921062dcc5bb8e2d164201a4845906f1e523cdc7cf92271af53ece9c48dad183a3a2c9398fe9089a30347a48f570cce3fe4794908d1de22ec484290830cf246cc807898721f5494e5b98b71061e0a348414ca1a7123ca48a8906518e631c49118d6f16c2361c3868bd498733de48a78c7318e239ec99c5005a7121efc1f390b5179a318c91b90b2a61f46ec8e2cc7318e24ce27d3cf79257d334e6108c1d1a0e334c739508ba3764cea846ce8b181a36bc5cf908d23461bb47d3908aa11b3a2c5cf8c0d1b5e36b487d9105211a19e47d3c215201d44f68ca90949fd737540b8816d1f223d7c46d8e751c8a49cc7f5913d1d1646547d38bf31d72303493691751b5a141c7988b9f1afd3e9e7d38e591f2205c4939913d232a3a2c7af8e751c8a023c880816d1baa2fcc75c8c0d2076261c8e24fa7a27a3a2c7d38b9f1f2205c4939913d232a3a2c7af8e75220205b46ea8bf3181a471684c8da51e613e9e9a7938902e2167c7af8e751c8a3e9c8a38c97089a3d247ab86671ff23fac6138f67238a3a1c9879145200a3fec6e68c391f22236c6bf8bc117e645ca987c30f051a35fa802d2cf1c3633e414c84ef25fa1efc48d85d520223ffc1ad89072176453c7bc9213244e401289ec1711ebe39d47228eb9269e4e240b8859f1ebe39d47228feb1f22236c6aa8ffb025a2f946138f671a0a451c64b844d1e923d5c3338ff91f4e3a1c0478ec3241a45d46de8dcb176635fc1468477228a0a6489e8e590896409c6048f11166e3de48a792071cf60d6c98790daa27b4e249a781711ebe39d47228feb184e3d9c8a38e871afe0a348a2829908ee2eb47198e1b192e11347a48f570cce3fe479491511f4e31cc638913d217a481c86d91e51e263de46568d6f1dca392c76d850b036a1efc7da8ea31eee1ef400a8ca11ffe4cbc385919ca27b4e246388c7306b63ffc3de80071bca3cec2b48e271d793fae0b88f5f1cea27a47f5913d186630b49298be51c8a3e4446d816d1baa2ecc6bf8bb9177e45d49368dad1f6544f69298be502e23d7c73a89e91fd639147c888db227a3ee46bf899d17ae3ae460590a4a617453c8d2ce7b21b53ee60b88f5f1cea27a47f58fb902e23d7c73a8e45234a3ae49854fb982e23d7c73a8e451f22236c8808eb918163ee4936533da67a453a985cf9111b605c47af8e7513d23fac9298be517ae440460590a897af36c46149172a34b05c47af8e75176a494c4f48feb220237543bc83a5083646945eb8ddf21312f5e880816d21962f5c8544d7fa71205c47af9147192e11347a48f570cce3fe4794927313d23bc486b5253a4a605c47af8e7513d23fac7228c650b3e44047458c131afe4c2c61c8ffb1a5237346ec937924d6394c4468db7208a16148cc9098a08b4d3c0b88f5f228e325c22690691ec23a1c8a28db7088644f44f68057208a0c0c7278713201239644de8f1119ee38947f386d702823e326dbc1711ebe39d489e89ed220240c44de9098a6174e240b88f5f1f4e494c73a9147192e11347a48f570cce3fe496789e91fd63a2c6098f2924e639148808e3d261639ec8a78f791d7236dc5cf80911de22f62985ce8b26162e7499d4bd997b23ee66d890a89b6f4d3c6bf906902e23d7c73a89e91fd63a2c6098f9124e646547228fdf228e3a1c64b844d220205b46ea8bf31d723cc49658db71b4a3d849bc8f11228a2cdc18c8fb8a61705c47af8e7513d23fac7458c131f2249cc8ca816d1baa2fcc7988da326754b3e70b8e15187f42ec947cf79229d35fe9c481711ebe39d44f48feb1d16304c7c89273232a494c7228fdf1f4e37546278ed71f8649149a29269202a47946d18b9d1ade42545f88d7f21b5494e8e281711ebe3e4446d8dcb1cea49b472251c5a71205c49398f5f228e325c2268f49227a260c5469085238a45729bccc1302e23d7c73a8e452202493c39790a89f4f3e9c99d9389269e05c47af8e75228e325c2268f491eae199c7fc8f291b922fac7438e4526f24e240b88f5f1cea440484c91471d82325c2268f491eae199c7fc8f2922a23e9c5908dc917d6391489e89ed1f22236c2cf91ef244617549298c271dd63d9c54690bd251e30e47fd91731bb60cfc61f9008a4a74e240b88f5f1f4e2c8473a9147192e11347a48f570cce3fe479491ef18e631c46f2910121324544722913d13d23f7c7f58c0f1bbe494c5dc8a8d214a42f49678c38a4a705c47af8dc91cea39147c888db24d94de68a2937924a54a3e14c8e1b1c2e0d6c66e5377a28e3d7c6628ec0a4e74e247af9147192e11347a48f451f954cee6398c712675451e7af8e751c8a341c6868f669de346ec8ae4fa782e23d7c73a8fa716e22fac5e38f911baa) (ReplayFast.packedGroup 6 0x3d7c7438e751c8a49cc2cf91a7267a3ae47ba8ffb1c2a3a147f4812d08963b0c70c8e1b02ce0dac87b8e0321ae45046d0915b173618f47ff8e970532346472f9145207a494c8fc8629201e30047f88f109d0b34447af8e751c8a451c7ef8ec1067a076c308907aa45f4cc47a78d83245d47ee6528a0b23f5470e70491c2a693319c9a453519d0a4d42917d22f268a3d7c6888b21228e3b046678b2b18b24e246888b21228e32942b8932718fa232486d4c5995ae35a2607c5711ddd4de63388c7ca45f34442b481891ebe122c62491471d823ba43db83e7245e31f46968d689fe329f48aa510da69e42547468ca51a221a6c2b88eef1d4600541f387bf09163a2c8a38f5f1d0e39d48868c65268e3b047888ee9085215a499e8ff0a21b44347458be51baa2ecc7af8e751c8a451c2cf8f671cd6302c9bc8c0f18b2076c7604c0f9d162f947af8e751c8a167c7fd8c0f1da93fc60968ff0a67b4e24694844d1e923d5c3338dcb1b824cf485d534799f21b6c9a34c0f8b3e3d7c73a8e451ff639ac6ec8d1116420dac9bb8c0f17063d2a9bcce8b17ca37546888b21027e06ec8f9d233204d31669c48f271a22122c5d98b211d163d7c73a8d29089a39148a3859f1ece39ac0338c0b0d0232445e49233271a409c72487dd1d8218448758c5901824034800906923e548ce6d18b7324e61bb454790d717363cc28f9d1f31979470e1d683a30ad232a463382491016470c90b52019952319c8b65181a58e40c27f7c3a31fde37c48c051c3a3861edc6f89200a12b4e246888b21212a2e047138e8b17ca3fac6ea848b1b462dcc7af8d29089a3d247ab86671ff23ca48a89147246639ec990914f20d23c4c7bc8dc926f24da47c990bd1dca38d405e85691c120e8c9bb8ec1067a3ba45bd911f143e0b146d3910d260e45cc7f290cb0a9d48ce9c492331f8641a49c490951c4e3a2c7f58d1109163d7c694844d1e923d5c3338ff9228e358c8a78f131ef249749b487b71dca10a48204d63a12a389c688848b16422dcc8a38f5f1ac649b492e93790f6e42ec2b49040a4db4e249a78d1116422dfc7458be51ebe39d4694844d1e923d5c3338ff9228e3a1c7228f7924da493c6888b2116fe2e047138cd71c4e34442458b211ebe451c46490bb0ad227449948a1f1dd23b0266bd0db195227ac688848b1d163d7c73a8d29089a39142cf8c6717aa35d429a87b716c200548708e891b1248148868f61265242ec6e58c2323f2236c66b8e53227239ac7928cf922563fea927d145249e3df494f8f5f1cea39149278d1116422dfc5c08e27188e3a2c694844d228e167c6338c7d0f6e2d8486f8e9f1eca389c63e87b71a22122c7af91470ad23ba47604f65a1764d4c2a790c51ca60d5c06f8f611cd60c0c67c8f64a53f436c7d287831e2d48ce7138d1109162c845b98c491ebe451c76392691e264de4696914f217631f42b48ec11dd21eda820cee91d8144ae14c92fca65315a4994526da69e11dc146920721b645142b48ca926993df66888b2117363df284ad3891a5211347a48f570cce3fe46688f791ebe453c73d8fc11a222c848a3909527123d7c73a8d29089a3d247ab86671ff239142cf855521b63dd44648fa3259e3fea84acec11a220cf47138b211ebe3f046cd914f1cf639642458e751c8a425485d92071b96232486d8c6718fa4d743db8e511dd238bc895926c9efb1f9487b8f7ca12b344419e8e5909163d7c73a8e450b3e15a477488d31fda1ccc7ba8ffaa4bb31247138d2d1952228c633925ca1833a2c5f493771b4a377c60791a1011e43046eb8e8b082240ec81390c70b320cdc4659095170a4612723c09b1476376c8184edd9bda3b72948ccf1139d32e67af8e751c8a1bdc3428f66a6e333dc70e9370996f451c7af8a411d813b763d88edd248731a46368e02a52f3be483d4fe59a5211347af8e751c8a167c6ed8de31ff605747b0527fa712488c3d88ed89a234e24694844d1e923d5c3338ff91a2230e493f92230f7d3dd64de93769a234e24694844d1e923d5c3338ff91e524acc9c78e271eba402a925d1052331334628e93769ebb4e249118b6118f94e3e9c48d29089a3d247ab86671ff23ca48a8906524e60d4c1268ba498fb32a463e4d41a71234a42268f491eae199c7fc8f2922a242f48e25379a71234a42268f491eae199c7fc8f2922a2419493989d326f134d65c18ba49fe330247f8527f9d1a329493f8a2f1c4e3bba93fcf5f228e3b02917ce8d194a451c7af8eef145e3b02961c477261d3a368a38f5f177b07047604f7d963e1dd47458be51baa3d7c73a917722ea2ef47be510d9ebe39d475c8e44a0174e24694844d1e923d5c3338ff91e5245448328c7119ab31cc8dbd1b71add335e1b591410a9e3d7c73a8e451d723a2c5f28dd51816409c19b93771b4a377c5ee8bbf218d3ff68d087eaa58f376c9bb538da07630249bb50f5a71231cc63890f497b348347724f8d901e3f027dccbf71f7134a68a38d28a51b15a49464fe7867e332275ad38918e631c47808bcd1a0233f41d183ad08523ad2727cd9b051a499a910d221269d4dde9a7917f1ebe4ddc7438f109eb74e245fc8ff91ab23d6a822d14b1ace3b344e98ad71f962e926dbc9d326f32b5c5d24d299ebe325a852d14f1cf642ec46490da9f7327a40b691a31e6138b6463891122c9)))) (q (q (ReplayFast.packedGroup 6 0x47966278ed71f8649148f28d6f24da3c1480a8da317f24ddc6ea92f91b964d146e08f030eaa372493481b5141641043998ca520520f9c7da8bcd121e0e8c983526da4da493c7e19245202a368c8208c4f1dae47946b78ec71e262fe49bb8fc117ee4be465e8635101632bc749800d16b23ed47908d8923ce3fbc6499268997b3e8c65e4cd797ee4be2927cbff1f92308460f86f70d0a4982936cfc31d8e3c4c8a790bb189e3b5c92291e51ade40546d18bf926ee3f045fb92f91b9e49a48de8fc3248a3b1c78990a5202941065fc93771b7a384497c8dd51e0949767e98f80985b433457a8be51b962a348448c2d22ed358e6cb80df011a2e6c84450cb9c1604dc8084fe598e631c463c4da798e631c46f250b598c6317c85a511f8b1a329c8b24f4b999e420a62ccc59199e420a62ccd5917f234a44b08c09192e3e2c7a08e7123c226f46298b5d1d15388671084ef23393fc65b7914f1cf64cea6adcb2118e631c46ad51a5a29e14d48d250c98d52420a801cff9219a05c47898f7926d23b92984d0cd15ea4c228d3cd29089a3d245ea86671ff215c433891a6a14737649818c131de21cbc599809b2146400c7de4f7f98263dfa740ce0d242a3a04909538d81363542847ca3b1de24c0c9398e470136116c89c9003113a423c9c690c9120247da8fcc33d26b9391e6e98e4726ed492e77f86111d8143de6d28c0d17d240ec87b84091296492a81ecdd9218d43de5f48c0d066e409a742cfc31d8d441e7b890489ecf3ffc68e8e969de334a42268f4917aa199c7fc8f29175a3bc27f5cfeb1b9233446bb4e759ebe39d4722831905323d9a935d26b235a441a99ed12113cd469e7bc930aa5a7385490952f59c22485293ad0af1d1249d2629cbe918a53e368ce87be986b34a42268f491b0647126a7d031186a353a886ce2312fe46728c0c6a5230136e67da91c09abf376c1fb91a0a71b4c0c7de8ad91f81400e93981172005433678e9302a18334a42268f491c2238549988d68a007023486b5095a28e3d7c84a534fa0064d3a993d389264d3e869c48fa09e8b4e247a25251a7124942831d063269d360e9c48d82a6634e249985341a7124d02990d389264144469c491109ea34e247a84cbda71232f2911d389244548769c4921c9adb35b49a74c79a7123c028a2d145269d2f569c48f56a0f34e2483c5033a71240ca85bd389216d44669c4911899b34e2466c506fa71241ba788cf11269d37969c48de4a1674e248594fc3a7123f0a782d3891e0940ae9c4902aa0ab379c912807f136e40fa798cb9d17063cc46d991b0a45f42f46964d1199f24672981d3031a222c8456b9389245e344482a9303189234a42268f491eae199c7fc8f2922a242f4696522fa69e48bc65391471ebe3a1c5ea9145118e4bb40d2916516b236249948d10a1ab06944639164a0ab4d3c8a38f5f1d0e2f548a2922f03a2344445192ed194e319c1b7905504123a440d29164a51f3b1c862cf131f812f565ea8e8b26062f8c7af8e75218a334494790bb229e3c4c86a89e902da3e4463c90c1219a023c225902718124dda86ad389260648bc694844d1e92334463381571a223a2c7ab866726d23b94713932aa51f4c0c6888ad7164143169178d1117aa202c6994bd597aa48bc76c83d91a2215a42458f5f228e389c7748ec097ab4e249818d11189234a42268f491eae199c7fc8f2922a22f549818d1115ae2c825ead0bd1a594c0e9c4922f1a222c84694844d1e923d5c3338ff92606383c7068f79229e39ec85d8bd51192436a976cf5f1cea4bb47224bd5a69e3d7c73a922f034a34442458ca7228e3a1c722815717aa4e242cf8f5f1cea391491793031c223fec694844d1e9238346b48ec71f863dd40ab90691a222c847ab86671ff23de47e08d9b1736383c8a790bb1b7a37ec6fc808d01364a84713921723021fac8628e5306ae4a3a5ead14517aa082474890d4a51f3d841818f1ea6074e24981800d1f6a36049178ca71a222c84694844d1e923d5c3338ff91c4e31147bc914f1f8239ec7d190db02ae485a981d34f2712451c7af8e872606451491781a51766329c73a8d29089a3d247ab86671ff239142cf8e9b197e459c63d8e6319723fec7ba928f1d162fa46888b2116e649cc3c1938d0dda3e8c86b528fa1b639ec713928f245e34442458f5f228e1a6c8e083e71dd23b02981d22f034a329c7b1800d1f6a36049818d1109162f545e993891a523444590844d1e923d5c3338ff91ef2453c73d90bb1192436a981d389269e48bc6888ca71ebe39d4694844d1e923d5c3338ff9228e3a1c72293031f563de46b48ec71f86357c8a2852b1ece15a47138db89abf357c9a7922f1a223eac2b48ca7228e3d7c7438e751c8a44347b38fdf0b4e45147138db89abf41a46888b211f82366c5cd914f1cf648bc76c8b591b123eac72a8635034a34a42268d8d0312357c86d8cc11ec23e34728835725ea4b4a886d34f228e3d7c7438e751c8a167c681852b1cd610448a2519ba336380a84ac6a91d8148be9c48d29089a3d247ab922f1a22122c7af9147212a1a6c6528e8d0ae23bbc1f3910d1d1a3294688869b0ae23bbc1f3848b1ebe451c2148ee91d81443688685691dd23b02886d34f221a42547468ca51a221a6c2b88eef1f6a1ef477c83e70f7e37ac7458be517662c845b98c49228e) (q (ReplayFast.packedGroup 6 0x3124794915117f235642268f4917aa199c9bb8bf725f2373c6e190bd1dca1a3c94f926d1a7e34b2936d04123ca41a45ff8bf91ab211349bb82f322fe306460a800d0f622d641ec926d204a3e5c72890112196229c876923919ea46748ac902d9ca601e481650f3a2a62e2c5908da32536493c5fc8d59089a3d245ea866726ee453c7e08e7b21762fdc97c8dcf1b8a35a477290f3253e2e2c5908b9b20822ffc5fc937722fe00343d88b5907b249b48128f970a7a40448659063114e43b4046923919ea3a9484450f38d1e34fc46490daa5372fe46ac844d1e924ddc5ec914f1f8242ec5fb91b925f24cc46e78d68a0832e2c5908da317f24ddc6de8e111c2a4be45ec8bf71f81338646490da974f2ffc5fc917f06320a6483e502597162ffc7e48c21183e386c70e8e6b247239c445381db200d40b68168f60979f38448148cab1db52e2e95791531fc22e2c5e78da317f235642268f491eb64ddc81291b9174e2fdc97c8dcf187233848148e27208133866c191c4974f2f3c6d191b9204a382c94f9163249e49b49b64b8b979e368c5fc8d59089a3d245ea86671eb63ca49bb8f131dca371497c8bf7261d4abe8a78e7b23893f867ad8f2922a23fbe85e91c4a6db329c9b6526d9c162d6480b8f9724d946e65fc93771baa372c97c516397f235642268f4917aa3d3c8e850419c16493c6559040a04b2f3c8f2906917f23564226937705e6306460a8e510c7a3d845c19024979f3d6c794930f22a63d6c7948b77256645448328bf91ab211347a48bd50cce4ddc57a874904de306c60b8bf7175e2e947f88f13179e3d6c79491631e36454c5bb924f1c223d6c79492b322a241945d78ba51fe23c4c5fc8d59089a3d245ea866726ee1d2460d8c1713a61f3c61c91b91fde40a49b0800d1f6a3abc71a8fe11dca37149574bcf97b24cc46e58a8d25f23ccc5e78e5122ee398c5c590291c2a417c9134b8b9dca0f5c6f7cb8b1bdd3f861528fe09fdf3d6c794915120ca356a8b1d1531eb63ca45bb92b322a241945fc8d59089a3d245ea866726ee1d2460d8c1722c63fbc8458baf174e2e947458ff113a63c4c61c8e1519c22fe49bb8ba71d162fdc05f8af51b964d4c97c84a5253533869988ce11dca37145a192af87ae37ba7f7cf5b1e524c3c8b191531eb63ca45bb92b322a241945fc8d59089a3d245ea866726ee09bc5d7808d174a3ccc7f88dbd1b963714789933119c23b92820ccc320bf3ed477c905ea2c7454c7ad8f2916ee4acc8a8906517f235642268f4917aa199c9bb826f1ca2422c5d7808d174a3ccc4e98ff11b7a372c6e28c391e2640a465293311dca493c7738fe0a2a71ccc8a9505f8f7a49b28a9ce1717f235642268f4917aa199c7ad8f2926ee454c82f8e7b23de453c5fb8f131ef22f645e3924f0c6a4be46e18ee511e61a3c8b18b591b12389c75e505fa2a6417c5ec92bf2676471470b92011f46436a5eccf5b17f235642268f491e263de45ec9330a53f1e5435492389ecb47142b48f64a0bf47142b486351db22d646c48f659c4e3af25eccbc717f24ddc6ea8dc925f132f6696824d06a63cf276ec5551d553386653924f19660a948b38b59202e3c847cb926d19c2337491c8cf71db933866f98e1d0fda48e46708f54a4db2ffc5fc917f1ffe3bfc70d813720fd454e8148ca5255647948348f5b1e522fe46ac844d26ee0f9c8a98f6124da47bc7f28b211f6e2e6c71989d1250a418a936cbf91ab211348f2906922a63d847da87bd07ce2f343df926d194a3a2c8148deb1c2e2ffc9bb82f322fe306460a8cbd0f7a243c8148e1717fe2fe49bb917f1be6386c70e907d247218445178eff1cc6493c18c8d2320c63d545ec8f13257e3d9473c4cbd997a3ffc74b8f6720c6398c92790b91c32346485a905f114e0cb491c8ec91926455282fc90f17f24ddc8cd8bd918d23c4c8598f65257d324e51a8e3f20493d969b2902321b52f665fc8d59089a3d245ea866726ee2bd45ec9330a2a73ed43de87bf205237ac70b8bff17f245fc70f8de722a549b69368f652675454e7ff8e971ece42e470c8d1b23360cb493a50559c3e40a470b8bff17f245fc909923919ee489403f905522a61ef43738f6721d93d969368b212052385c8f2906917fe3d6c794915120ca2fe46ac844d26ee45fc73d91ef229e3f9487a8f1307ce07a46478d5b1eca387c70d8e1d1ec241fc91c93650c22324c78d4f6597f235642268f4917fe4ddc8bf8fff1ece493c83f9331053211dc7b2526da3ca41a47ad8f2917f2356422693771c4e49b48f7905f1ec24a7c71989d11ec94a7e6f38e171aae243c7db8da6a4db389c8148e1724da3c4c94f91e51c4e40a470b906917f2356422690411ec2379c6528cc31f6a243c75f8c7b1aad4a7e78d929f1b4640a470b8bf91ab211347a48bd50cce2ffc9bb917f14a24cc46ea92f91b823fbc772529fa53e32f4652935a9ecb499c831505f97f24ddc1798c19182a0044425905ea53f385c5ff8fc91842307c7008e1b1c3a355c7359239073e39c48908f7d8c22324e18c8efe9fdf3fbc3df8fb5197a1ef470d8e1d217248e418c93669fdf40a49134cbd97fe2fe48bf87bf1f6a1ef47ff8f67053242e2814ca41166e48e2820cbf926ee0bcc60c8c15002214e482f526d97f24ddc95f91c524da418c9338e331f6d49b68e289d11f6d) (ReplayFast.packedGroup 6 0x2e8c7ad92a1271a306c7f08ba317fe3f249508c1b1eb64ce47678c39101634cc5c44fe1a176453c7bc90371eb63ca48a890bd21b63f848de8b889d9f2e2481b8ecf267223ec5c48ba317fe3f24950938d25f24dec5fc8d59089a3d245ea866726ee0fa460b8c151d8e3f0c6878d511b8e46fc7724ecf9e263b3a99ccba317fe3f249508c1b271a4be481b8b8926f62fe46ac844d1e922f543338f5b26ee0fa460b8c1521b639ec922914f1f863c4c7bc8d0f1aa2371c7728b07237d343e5c48cab20d2383c5ff8fc917464dec5fc8d59089a26346878f6098372ffc7e48ba326f62fe49bb83e9182e30546e880c320113b5e94f8dd11ef14be681b8b891eb63ca48a892f9217a055c86d538d97fe3f245d1937b17f24ddc1f48c17182a374c9c652f98c6a2e2281bd037171218d497c532597324c9297ccbff1f923d6c79492f925663b5c80a8ff11e262fe46ac844d1e922f543338ba326f6306c6e38ee526723d9461c537598c6318414a4c1b97124be47ad8bf91ab211347a48bd50cce4ce461c8f2925663b5c80a8ff11e26389c60d91bf1dc93d965c49037160e46fa99ccf5b1e524be49598ed7049a4052687cbd9160e343c9554ed7971240dc70792f91eb63e8c794930e989f313c76b932126714a7e6d18bf9253e4dda81bd2f91fc23d6c79492f925661f3c4649014a5f33d6c794915117f24ddc5908da31702232497c8b2106a62e245ff8fc917464dec5fc8d59089a3d245ea86671eb63ca49bb83e922fe305c60a8e0f1f4647bc95f8f131ef232ac7a8890f001a40dc31a868f1eca3a4c7728e511cc6371c6a852f99ace2fdc7d18dbd25f12e265fc8d59089a3d245c48d8326762e045fc8d59089a3d245ff8fc917124cc45d1937b26ea37446b48bd51e9e371c7818d8322c647140da8dd3268a37bc5dd8fb5121e0f9c5e687bf1d1242bc505856926762e6c6de8f0520d24ddc24591ff0746470c8738e3313a24c1c6a6903921b62af48449063024a37cc67393651f32394c91c8f6100fe3f1a8b1cb8922c52f660e0802b24714dd65fc8d59089a3d245c48d832676368c9bb92f917ee458c5c4cbff1f922e8c9bd8f5b1e5245445fc937707d22bd460b8c151b9a2e240908bf3201245dc72c9375237642f45da8bd8a6eb3d6c794937497b32e2473d914f17fe3f245d1937b1b9a37546f78bf926ee4be45ec8da325562c8491187be9b0f3be42618ede97134cec6ea8bff1f922e8c9bd8dcd17f24ddc6d18b8125f1455603f91549bdf37bc5c48def194a3d6c7948e7b229e2f648dd8bff1f922e8c9bd8dcd17be2fe49bb8af5176a04848bb4b89a2ba32945ff8fc917464dec6e68bdf17f23d6c9bb817117122ffc7e48ba326f637346ea8bf926ee368c5c092f897132c8480a8c39018635da6f7cbf91ab211347a493311b0637bc789933b1b462ffc7e48ba326f62fe49bb8dd1253e3f026f7cca51ad14a7e5fb8d9b25f12f768d98bdc97832f048bb51539c2e05747ff4ba397462e048a94ba3a2a636bc5d19015253e2fe46ac844d1e922f543338ff11e263b9460dcbf926ee1d2460d8c17171237ba80acf5b1e5245448328bf91ab211347a491e2a53f454c5d18f5b1e5245448328bf91ab211347a4929f202a40a46c35015a02a4a7c7ad8f2922a636749874d879702478e5d28f4523c52f065e091729adf361c6b75015a02a2e2c70591531b422ffc5fc917f1c3e3a147ff8f671d2e0bf44db907d065a3e6468d8faca53f454c5c08b20a02b40545c58e0b22a636840038f3b253e389c75f529fa2a64a7c80a87551b3a3d6c794930ea053454c6d78bf91eb64ddc0b88e59205230e45f78d76a53f4a7c8a9927517022c8293ad1531b422e2c0038f3b202a382c2ea8e1f24ea010c6748e33249e1ef49129239114e43c47da8daf17f235642268f491eb64ddc57a8e791e264154998878518722fac7a69038a4eb3a2485792751f323d0e2b18f42a49f001c80b8e0b249e4db280ad1531eb63ca480a8b771b2a422a742ce1f1716382c74b9225114e48e280acb8122a52e2e8a98b8b1b3a2fe45c591531eb63ca46ac844d202a3d846cf908aa02b454c8348fc3248a2e0480a4d9d97463d6c794915120ca2fe46ac844d175e366c6ce8ba51ec23fc48348e851e252e2e8a98b8b17022c825c5c15d22a63d6c7948fe11b2a4c3a8a9d15317162c846d18bcf24da0e8c82f51b99c9e3d3a82fcbf920be46e47da8ba720c60f9c5e687bf1716454c5908da3179e49b421490f3036a40a482091e520d22ffc6ac844d26ee0bcc8bf8c19182a40e46a689f108ba347419688a71be242e476492391a36346493a915519263d8282fd1b907ce2f343df8b8b22a62c846d18bcf24da10a487981b5205241048f2906917fe2fe46ac844d26ee0bcc8bf8c19182a417c8a98b8b1642368c5e783a324d9417e82f8e51207209b44538137247242e467a919d205a45528dccb8b21e6454c5908da3179e49b40da90292082389c8af526d97f235642268f4917aa199c7ad8f2926ee49b45fc8d59089a3d245ea937723724cc47a78f131e063f046e28cd6a4db4d1485d91fd1e9e453c5fb8f1325f237047724bcfa1e641045c5924f19562f3c7da800d2537459c63f8e92a1e72e2c5908b7322a63d6c794915121e63de48228f5b21e63de4789915317162c846d1929b249e))) (q (q (ReplayFast.packedGroup 6 0x33ec74b80070baa3cec73c91df229e39ec99d9023257e3e8c86d51df9a1634148ef92711fc23d2c2268f4917aa199c7fc933919fe3de47898b071a0a342c8ef92711d162e8466491e116a64a6481593309fc326f46644cff9a0a342c8ef927126723a2c7898ec71f862e840b88bef1ba2030c6bb8cff1991477e99c8e8b181a3d2c2268f491e263b1c7e1906917aa199c7fc8d051a162e844b08e170e66477c7a5844d1e923c4c3998e171a1634147f092c526624d3c6538a5125d5477e8ef8ca51f89477e7bc8bef25064d3c8b1903b16a6274466491df1ec217bc7139316a5072fbc6068d051a162e844b0869922c640ea736ce6d1eab0cfc6644e6d9a0a342c5d08d4319914ce67a5844d1e923c4c5ea866726722c1c7368ee51eaa3f147b2902b26614ce67a5844d1e923c4c5ea86671ff2342c6828cfd19f63de4713933925063f9c1d6927e9fcf4a0c7a5844d1e924cc467e8d051a162f8c71a8ba102e237247c98fe724e21ccc67d8e091cb23a5c75a81e8a673400c72c8fe724e2385c3998e97000e3d2c2268f4917aa199c7728d051a162e8457a9339266248c4767934e9d6f371c75b8def181233226f7cf4317d234146858ba107d225846648da5137a376c8f09027207640c462983371ce239ac6eb92d721222efc5c291429d6f3d0c5f48f4b089a3d245ea86671ff23ca48a890651a0a342c5d08961181a33244de8ddb1e5640ec1fb81b11ab53d966828d0b17422bd4722920c9eab3d2c2268f491a0a342c5d08af519564cc47f0920c9cdb39b46528fc49cdb3d2c2268f4917aa199c7fc8f291a0a342c5d08af524e232947368f55269e3d949988d4b261d39b670981b5265a3adc7364f55960e384c6398c7111e640bc4878fb5265a37927e2cb071c2633f467d873313263a5c7e28cc2a6733cec31a933921e9458e28e8cc8997b32f486d528397c63d2c2268f491a0a342c5d08af502e24a0c7048e391e9611347a48bd50cce340467e8cfb0e66458c70487bd000e43c47368da6a2c7351474b8e631cb2458c9988ee71eaa2f341ec8ed8a50749c46e88cc9067e3e4c9418e091c723d2c2268f4917aa199c6808cfd1dce3d545e683d91db14a0e05e93311c8a3b5267fcddb067e3d2c22690691a0a342c5d08cfb19fe350c9b58f2b1ec2487471f8de713b24a0a8b1cbe31a0a342c5d08af502e237248b980bd1f253d966598ca51c2637ac6808cfd19f60ad41528f55058a128c5e68fb51c060f646a98995197d39b66808cfd0eaa39b27f0cd0b1a0a24a47f051bf88ee436a7a1cd0b1a0a1a943c78ed69f7f33ec67f8f431f7d35466ed8cc89a1f49148e24c159e9611347a48bd50cce3fe461c53179bce4c5c7df52f99f6a4be260bc7b11df54be63de9010a3c72f543338ff91e5245448328b212566478a60fcf4b089a3d246c1933aa5874b0c9bd530ba61631a46ab530b9b02379462fcc5f18c24142975ccfd19f64baa64acdeb192a327461c8f79183e4c2a975cf390eca4bac5ac4ecf800e3cec3de89d11b4e4ce62b48ebca53334146858ba112c230345f99299207630dc7f0c21d1dad39166828d0b25cf49c49738e44983715a42858ebd121e36041b78c6720ad2f667729331236f11dc98452619ff23ca48a88c7124c23de456b922ea4c3453c73d90bb1192436a94fcca71f4f003486a4b799a0e343476bce711cd540562268f49266130861d9869f21cd40de8668af51f163d046aa8e70a2573cb45e8912b1f9143b65ea86669cfb340c6858e729deb3b2c5ea533da67a3bfa84fcb8915ea37547458c0d17e63bac8bb9091043a46ac84f521197124842632cb8918c9391677a8e44a6374c6c72253199c8a2e2498c4c4d97123132943cb89250d49c69388e449d733ae472252ff97124bfa950d2a11c8949be5c4926ea5d32e249745263a4c63912962d2c51c8934c66988e449ce72e247394ff79fee3912735ce6b1c8942665c49098a2772e2489d4bfb97122fea84ecb8921393e2e5c48f8a9fbf3f7c72251af971246ba84dcb8921353c6e5c4909ea38f471c7224ffb9ff639127a0cb891e8141860469060a71b19d4984518f9c3633e4277918e9eb71a14653916697f338149b6537b9b9a2fc48bb51f78dc647dc4808eb2a3071aec940cdd92501450e4ad8413019e46148a191829747482c79491ba97a32f447e98f8099c32c848a78e7b19c242ea7e4cb89242139165c487a31c892ffe9a791d5199a42e25d0cba117132e245ff8fc917464dec5fc8f5b1e524ddc0b8938d1e3639f4876903718424054713938d1e3630845c49037195e39f45908ed71e4600345ac8d811b122de42b48ebd133e3eaa80ad2b3187237445f780c31aee40546448ed79dae4e3478d8e7d21da2ffc7e48ba326f63d6c6e98ad7253e3e9a76bd38d1e3639f48768bff1f922e8c9bd8f5b1e52454485d8d671dae453a60fc8a320a130865c48bff1f92308460f847f24c140de9c68f1b1cfa43b481b8bff1f922e8c9bd8f5b1e52436c8db8e7b1642453c7bc8dd1253e47ba73ec8c7171143b65ff8b89195638349c68f1b17f245fc8768e7d001a2f647a88cc30eb246da73ecb89195638345ff8fc91842307c77d8e7d24c315fc93050ed87ce3ed40068b89195638345ff8bf922fe3bec73e857f21d946de639903718e23d6c794915120ca46da9c6cbff1f92) (ReplayFast.packedGroup 6 0x3474d4f559a0a342c9388f4b089a3d245ea86671ff23ca48a89065259e356c5c18ba123c23322862d1b518364d147e190692176453c78992cf1e9611347a48bd50cce3fe47949151217a436c7f790c516c208247448e9124363b946e391c5034a3a6c8de8d3f1bf23de47318f551aa2400c7288e8b1f7e39b47b051b5a59e306c7a5844d1e922f543338ff91e52454485e90db02ae3fba862d2cf18363d2c2268f4917aa199c7fc8f2922a242f486d8e27242d3fbe71392cf18363d2c2268f4917aa199c7fc8f2922a234146858ba115ea3fbc74590c517ca46d48ef931b217642f47b28e33229e436c7898ee51d6a1edc90b50c59e9611347f78e8b218a41a49a892cf18363d2c2268f4917aa342c6828c1f1fde3a2c60d8f4b089a3d245ea86671ff23ca46828d0b17420bcc57a8dd517ca46d46be8b771b462e0c5c091df24e23d9498d8ddd1b9a355484b8e7123fa46b47358bb90ba6474a60fcf4f1b06307c9a28d0f21b64ce44518ebb1e8649c29a8cf61259e306c7a48bd51a16341467d8f4f1b06307c9a28d0f21b64ce44518c6719521a6c75d8555256a0c0c938933526a237e46de8f1f0f6e2d8400a8e590bde43847448f951dae4b149a751df9fde4b3c60d8f4b089a3d245ea86671ff23ca48a891b5217a436c6548c672176453c7898b7717022dfc6d18e8b17ca389c6828d0b17422bd467e91df11464c6471990510f6e00547518f9723ce47f49bd8eb5269e400c772853d1cb2491490653199e263a2c7a5844d1e922f543338ff926123b9498c92f11d6a0f9a98cce8b17ca37546828d0b17422bd4775917122ee39c409f93191cd546d67f78e8b17ca37546828d0b17422bd46e591b51d6e306c7a5844d1e922f543338ff9151a481c78992631ef146d698d8c2321023bac8ef813f1ce22c847358da316fe4c6661590909fdf3fbc99d8e271eb93fbe5908d051a163fbc98c92709daf389c6828d0b17420fa47a5844d1e4a35447b0809b1dad35466828d0b17420fa46a89030a6a332b49a893349fdf4b3c7a5844d1e922f548ef8b211fde389c9678c1b1e9611347a48bd50cce3fe4794915119fa33ec59091b51642398461f88a31d7530fe99c8fc31642389c60d8f4b089a3d245ea86671ff234146858ba120d230fc56b8f7918fa481c7e087b716c2005492a91b921c23a247ca8fb6987f3d2c2268f49164230fc2aa906917aa199c7fc88a318ce2e045c18e2718363ca46828d0b17420bcc8fe91b9269e31f46ba87b716c2438474492051ec2212c8238de3199146d686d8e7b217a453c56b8f790d36264c70a8d611f6a1ef474b853d269e46e48dd4fef9e9e360c99c90db11463aea8efcc1b1e9611347a48bd50cce3fe4794915123be305660a8fef1d6f2b5c4e991e2a3bf4cec7138c711cf332b470a89931d76330c63090b30f7d4ce660d934515ae49a27dbcf611daf48149a74c3f98363d2c2268f4917aa199c7fc84b701b630fa922ce631dfd431692290c4a6773d2c2268f4917aa199c7fc8f2925664b3c8a8906518e231cc6b75245983634146858ba115ea3f0c7829245268a2a346e58be5267636547758b9b185a3b5a8dccc1b1e9611347a48bd50cce3fe47948d051a162e848308b7723724d12722cc1b1a0233ec6f48e0297532ea476f5263a59e3d2c2268f4917aa199c7fc8f291d164c3c8dd90db18ce498c9a785352026381c70a8f651dc9498e6828d0b17422bd49319352a18b3f0c76390c49fc3228c95a52cfa59e306c7f08f4b089a3d245ea86671ff23ca45bb91511f46359a967cc1b1fc24d147a5844d1e922f543338ff91e522ddc6828d0b259e306c7f090bb229e3d2c2268f4917aa199c7fc8f2916ee38341a98f78a59f3d3c1a992cf24e239148fe4fe191921f3c8f1cf4b089a3d248f14f439a0a342c5d083e91e863f84792537b973634146858ba115ea393c14692631d1642248ba80df025a3b5a722ce611a0a342c5d08af51c8a11dc9bd4c1b98363edc6828d0b267249c473c91df229e39ec99d8ba126323a2c75b8d051a162e844b08c531812332275bce711cd64a7495f4fb7919a4d3a98ccd051a162e8466483f723c1306e6828d0b267249c47a18e7923be453c73d8ba112c2306c9a7931923be453c73d920123894c6686d931920863a2a60dd1df229e39ec8e289d11836477c95f914f1cf647142b48d051a164ce49388f431cf24cec7a5844d1e922f543338ba112c22bd47158bf506a6410c7458fb71d6e35a493491b51e9e11dc98d4c1ba1b6202c60d504397ea30348215339a3be453c73d8733267233fc8ef914f1cf6471499c87331cf2341468592c525063a2c98c920121b533fe9a78cbd13a2477c8a78e7b238a202c60d5339a6721ccc67f934f1c2e477c8a78e7b19fa33ec8e28a0b1d9e264c74b53398e6633fc9a793391ad230540c48e7923be453c73d8f4b089a3d2466089d12662306c94c81b121b54ce670b91df229e39ec7a5844d1e922f543338e8b267232947e253399ad2305499c90db03124afc2b48cc1205e2f6475a8a1e99ff1ccc73c91df229e39ec6828d0b19fe341468592c50e6639e48ef914f1cf62e844b08c0d0d3240ec5ef8bf51f8a436c9008c1499ff3a2c98c90db19523f1499cd201182939e66828d0b199226f493887331a0a342c66489bd24e2385c72c91df19fa)) (q (ReplayFast.packedGroup 6 0x3f5c99a8f131d1a2fcc9988bd30f7e4d1c7888d5f0bd22dbc5f78bf51ba640728c0d009230230ec7288ee11c923fb28b2cc391ef235a48a793311cf6436c633867102ae46849958c311b023b94707916521761fac847914525da4a7a8d0c5551719391e7af8fd717e62fd45ef8dd91fd23dd4694844d1e922f5433391471d0e30d48058e0d0eb23a346188cc303a20b5c3df91451a824d1c7238f1123421faa7d9cf5f151e48848d0cf5f1fae2fbc5f98bf51bb23fa467c8f7526063034694844d1e922f543338ff91e52454483291471bb6357c76091a116423ecc6ad8e3f16ba30d461c906918ce15547468e0d1ec228bc90986e7256a1efc0588f149faf37647f48d7f1ebe3dd49818c0d1a5211347a48bd50cce3fe4794915120ca3bc493991471fae44046c68db31baa36ac7fe86ed151e023c86991391a9e40247288e5f159e30f461d93771d8246846af8e3f16a6215c5ae8b211f662e9464f92af186a41a46bb8f13194e3b9c8008f611ef23b9451785951376171c3738e231d1a383481f82b5194a26dc28b84231f6a44548788d611a4a40e491b8c5518f140fe81f8f471bf2130c77c8fba9ffb3f5c6c68dab1b6637646bf8f752606303481d902716a630ec9bb8ffd20113f5e6bf8f752606303433c903b16a63f5c9bb4d8d9b1a3d7c6d292209b1b43349818c0d1a5211347a48bd50cce3fe47949273235647cc8828b9f211537666bf8f5f1eea4c0c606859f18ca39ac6ec8d8d1efe36342cf8c651cd635fc7ba9303181a22345a9903d151e40ea7bfcf7f214e34a42268f4917aa199c7fc8dd723e64c0c79486bb2115429e85391b124413dfe6c6859f18ca39ac6ec8d7f1eea4c0c60686792152085481d51f3a6062e746d18c0d219a49cc8d591049b1b36345f991f31fbe34a42268f49219a4cd4789933109164b7a6c6cf5f17e62fd45ef91f30b3e31947358fdf228e3a1c9818c351c1a3a342c6900b1b1a1d646a08cc31f6a00347b191450d323dfc28190a2a66b33ec5fa8bdf228e453c73d90db18ce0a2434d93270aaa4cd28f9c59f18ca39ac8f98fdf1a5211347a48bd50cce3fe48668d691ef230e48a78e7b23e22f7c5fa8bf3234e436c99881571a42473a8f8d0cd0b3e31947358dd726063034694844d1e922f543338ff923e630e45908b9d24e6368c89e8f5f1eea37649818c0d170646c491051f39bb2375c6bf8f7526063034694844d1e922f543338ff91e52454483290cd1de249cc5e38bef1ba247cc5f78bc71bae4c0c60690cd24e627a48f8816ca3e735dc7c98ba5173a2e0489e91391b76402418591ae9aff167c352878f1afd3ee62cf85a7082235fe6328e6a972332dc8f48fb5001a3bee77d8c7f22cd35c667c8d29089a3d245ea86671ff24c0c61c8f79229e39ec86d8c6702ae4b8400687b11b024bf433b8d70a467076c5958a96a18f453c95791a51cf635c486d524d9c361b8c8fb8c771ca2394c92651f1a3e2431a5c6cc672669424e24581a5152d303e34d8c0ea1af4c0c5ce8da3219a3bc493990d7210a46cc8494c31994e3fe40d28c3119f6319465390cd228e167c88a8d81176606946d391111642122c9bc8b8d1e524c0c60690cd24e63dd435292331eea4c0c5ce8da3181a43349398dd117de2e447dc8d7e97232fbc9818c0d219a44545c88f9323de38d45fb8a97052a396c5e491f2a4673de48a792bf1cf62fdc86d904317ea1bb48d19232971b3fec7088e1b0d0a337c84a87b116b2405c9a38f9720f240445958ce3152d4b1e74691471ebe3ed49098ec09723360471391cf19794596653800d22ca167c7f48acf172145966e391651cc63dd49639008a2cb06948b24b919ff6337e70886851d25327e64f8cdf17222e345d24cfd98ea356290ac6f7242933ee67d8cfd1e9611347a48bd50cce3fe4794915118364b3c7f78cb3218a384499d8fef182a46f4997533ba1b64cec73d90bd229e3adc7bc8deb1956264c8f487bf1f6a1ef474b863d1c894cbe7f790c51c223d2c2268f4917aa199c7fc932f1fde4be473191b5269e38f47138d051a162e840b8928322c63a2c9b48c7d27121edc75a8ccf210611347a48f570cce31cc6388f01164208247488d012712333c841844d1e923d5c1048e9118e631c43db8f01179a33f42b48ed91e9e3c0c70483a3075a40e2680cf031dca3d3c789914f1cf642ec6808e0d15ae35a2680ce9b1192436a997cf790aaa4cba60acc1b1e9611347a48bd50cce3fe47949151182a3fbc8628caf1c2232cc7138d0119f637ac4c98cc30f7e380c6348e78a5f34be47f78caf218a384467e8cfb1d262d647cb90110a86351297cc1571fdd46d67f790c51c224b3c60d8f4b089a3d245ea86671ff23ca48a891b51fde43143b28e111966389c9678f4b089a3d245ea86671ff23adc97c8caf03a24d84975800d0f621f5c6c08c951c8946d685e91b521b632bc29e92eaa5f33adc7f790c51c224b3c7a5844d1e922f543338ff919fa33ec86d933b1cf6453c7bc899319564be48f4532f9fde4b3c8a78e7b21b632bc8e28e2702ae3a6c741932ea18b43147f891e31706341468592711742478466450c59a0a342c93890c51d6e3fbc7a5844d1e922f543338ff91ef238347aa8fbf11461a6c95a4fbf9a0a342c93890c51d6e3d2c2268f4917aa199c7fc8f791eaa3fbc7068d519b4e) (ReplayFast.packedGroup 6 0x3f5a5d0cba12496167c7ba8ffb212a32dc70a91471ebe3ed49098ec0a4971ef49255377a12a451c7af8e87228a4ddc590859f1eea3fec65b8e271c2a329466192230f7d3afe6348c6b1d7d4dde71393770b3e3dd47fd90951c2a34a42268f492606368c5ce90d7119247cc61a8fb92606303486692731baa06346e59332986b360c86d8c350d363f8286bce270b3e3dd47fd9095196e385486b8bdf19863ed400693351972459c63f8b90a1af4c0c60690d7234638cc5c19303173a2dbc7dc8699212a38dc2cf8f751ff6390c606927317560c3c444901d041613ac2f490fd21a243e4861931d1e36403c735806319f23e1c2bc8e5323a232e497e8c16a3a334a42268f4917aa3d3c8e850d7a1ae468c9818b9d1b462dbc84a8e371c863034866927317ee203c89e9127203947ce2cf8f751ff6425465b8e15197232ac6618fb5001a459c63f8b90a6ef167c7ba8ffb212a32dc70a8bdf266a330c65c8fb5001a459c63f8b90a66b2fcc84a8d29089a3d249988c351e264cd25c8c59f1eea3fec84a8e1519723a4a86bd0d71baa167c7ba8ffb212a3854694844d1e922f543338ff91e524c3c7e08f132662329465c8b90a3472e049818b9d1b462dbc7dc86990b3e3dd47fd90951c2a38dc7218c0d219a49cc8d19377180647cc7dc93030d32167c7ba8ffb212a32dc70a8d29089a3d245ea8ef124e637545fb8dd71cd633e463290870b3e375c7358c65219a33e46d58da917ee37545c19303173a2dbc7138fb90d323dd47fd9095196e385471b8e43181a34a42268f4917aa449c894912d225e44cc89a91370caa126289bd137203a45ac7c2859f1bae39ac6328cf91b5636a45fb8dd51f724c0c34c8f751ff6425465b8e151c863034778927321fe2ec499286e3264638a45e18bc5230e3d648fb859f1bae39ac6328cf917ee37547dc93030d323dd47fd9095196e3854694844d1e922f548a08323249a32e479851f7a01e30ec8fb81290646434489f8f870af2394c29c8d931ee23b2465c8cab25fa4dba764d0951c6e34a42268f4917aa3d3c61a9345089a3d245ea8f051e9e41a49348f0320023b2434d89c3157e47ea7c2c6790156403c0318c43187631048c38f8518ee3acc29c90491b263dc48bd924d19723cc2843c89d210e493465c8f4f23a147ce8f9913d239a19e405585d30d421f4c160931d1e36449c8078c1d203a018c61d8c411f46461c63b8eb321ae47dc29c904903fa35cc32a82cb209535ce8d78dbaa3ef1b8c7dc8f751c864c0c8fb91071ae53cc67a791d0a347368c7dc8f5f26061a6460690cd24e640ec3768a8f011e468c7989220a12b4c0c7af8c0d1a5211347a48bd50cce3fe4794915120ca451c74390cd1de249cc84a8bc717de33447c890951d72167c7ba8ffb1a5211347a48bd50cce3fe4794915120ca3bc49398e75271e42542cf8fe918522b5c694844d1e922f543338ff91e5245448c9853513a237628c9ce270b3e3dd47fd8e7519f213bc97e87e90f62386c8c98d891d7234a42268f4917aa199c7fc8f2922a234e49a290bd1e9e32f46578f38985339ac6148f5f17de375c8f99303181a33445c1919924413fa684a8ef124e63fa46d98bf7220a2ecc5d8510599a22fbc9818c0d0cf240ec5a9919926ed3fa6981909519a22fbc60691f30cf240ec8138e4916a6269426293030b3e3dd47fd8e751ebe42546688c0d219a451c9bb8ec1231246647f48dbf1c4e33e4277853d25fa34aa9c7cb21174a30d44e9938f16ee32246ad4f91a28a1a647dc903b0dda2a3c047867923463e448828dab1aee2e947989220a20b4c0c6068d29089a3d245ea86671ff23ca48a890651de249cc5e38bef19a247cc8828b21174a2e649578d771fd6402c7898dcf1b8630d47868d40a20f03fc6c991069bb342f465e4d3986b63af46438d389d7333445f78bc726063034694844d1e922f543338ff91e52454483290cd1de249cc6ea8eb91fd637245d28b9d23e64734262867922e640ec8138c39934a310c8c450958b3e3dd47fd8f5f1a5211347a48bd50cce3fe48a38e872606425461c8d6916423b1c7e190691bb243046ea8eb923e63f7c6818e6b25963d84181863d263a45144f58cdb1d8203a430881db16560cf489250c19a5211347a48d6917aa199c7fc8f79229e30e4590859f1eea3fec84a90c1266232e46538c310b3e3dd47fd91471ebe485480b8ec10c22076c59592b898632e846188d710c6a232485d531da606303439790a91bbe4dda7efcda326062e747af8c0d24e643346ea91cd1d72167c7ba8ffb228e3a1c7ef8ba1183a33e4719931d26062e746d190cd24e6375492991a921f54c768a28e7509de27ac29e931c9bb334a42268f491ad22f543338ff91ef2453c73d8c390b3e3dd47fd8bf31bb234a42268f491ad22f543338ff91ef2453c73d859f1eea3fec5fa8bf321b643049988157186137666ec90c126622e841048e91242937665ef8bf51bb13f5e2cf8f751ff639d48c74dd9a342436a7bacf5f1a5211347a48bd50cce3fe48a38e871eea37647f48fd717be2fd45f98bef22ca3ecc7af8fd717e637647f48d7f1eea4c0c6068d29089a3d248a38e871c8e2c8499a8f1326622f4c2b88e8d0f7e3be49a384c31e223b046ed8d5f067a1fac8c093031c8e2c847af8f75181a451c7438dd91fd234a42268f491c86))))) (q (q (q (ReplayFast.packedGroup 6 0x35aa611d147184549ee93d8f749ce733ec7395197a32e3dd28edd1db1ee942268448f749ec33d848344ec3a28e3b0a775d1471dd541f667d907ca0ff33ec83f50b999f642e28e5ccfb239541e667d9078a06733ec81950b799f642da88cccfb2231336667d8cd8a15742ac7ba5001a00241a27c5ccfb1f153c969638f24a12f425c7ba50a1a1423dd2848d0911ee93d0667d8f409ceb39d47994d4ba28e352a7c9d0951f2532de65b8d469aef42546bb4d79a28e35e28bbd14722ed45d68a39174a0634b1c8185173a28e45ca733d2c71ccd40269639008a0373d7c80d4efd9cea3bf25d0cba11fa13ec65d08fb0a01f3f5c807503b9fae40ea7decba11f7931de5d08c769dc33f5c77050279fae409a78bd3771e2d4e2667d8b892712244a943d28718123562943d287043a3f22943d2871f863562943cf7519f6451c745920d16424abc5f492ef1e6e47cc7bc86671af6325c9398fc917aa4a1c7458be9209a422a943d2d721424a1c5e88db117ae3b2c18c813722ee06ec3eb85ef1c663f5c80790271c92396499e8ff4a09b451c7ba8e8b177e2ee48ba9177027e3e0a8c2cfd7228e3dd47458be51baa369481381bb066e45cc8488db1170a465a898c611252e4862700d147112a4d4a66ecfd717d2112c49490269aaf243c3de8d571c0233725c7cb8f226246125c7cb8f160641327e1d0951fae2fbc28e8dc91f263a2c15e9027043a3f22627c51d1ab13c1667d8f751cc240dc73e802923053f066cb8d9b22993c2e2b48a0b20e136ce7ba8c091d162fa46d1851d1706465c5bf8c079b6236cc6034c379fae40ec61b8f0a98ff1e549b8532199f61aa43ca8cd8a0d341a49908c7f1f814c868a393211f8238ec7828c4f1f8640848b88e2726423f047828c4f1f8632448a38c8b00ce319c65488a320a236043288e3b20423a9c8b6926917d645cc9868bff1cc60dbc1ad905d09de4b9a5ffd14517fe309449492b29923481c7638f12a2e32fcc8b84bff97fe2d827e0d3211e0a313c7e190211f8232446799251251e43649345251a6423c149288c4f1f8640847e08da31d162e745e491eca51f4c247198ea7240e3b1c78951ed9eea37545f991ec99e733ec9908f0524a2313c7e190211f8233cc64888a319523c0c1d68e27251e4d1456b8fa124d14a3e62791c326413ac67038eb0a04337048108f029f834c847e18c4f11463f04947914518b6431c78291a318ae313c2b48fc1251e45149908ca9269a313a62bd309240e3b1c78950c786de431a767cecf1ffd43668a3920d043a24a486c4c5ba28e4c847829251189e3f0c7e091a3251e45146548b2b0d36316c62b926915ae4d144e88ed1241a262c9259095228a3b4471c87b716c2005410490e51b123af41ad8397231a38846638d071a1a3c4491492709c4333ec731903319f633dc7108d150a5643ba88ecdfb22393b4667d88a31952319c92587b7002a08247938d8919de40cc6f68cf7194637f66fa8dfca18f32a4715829518ce3c9c3db8ed1218d4a3e8d1932124a2313c9478f04a56733ec5bc92b2a51f451c67d928f16563f4a947d28f241a08744948b7925654a3e7ba88a31b462dc46548e8b052a2e746338f270f6e427c7198e2720a14ace9598e86a1b342549b4851d17f6426a8d1cf752642494462788a31f86368c5b88f0519523c0c1d691a324a23f0c6278f0521b2451c7ba909517ca3c0c6d18b731baa04b405e813f251e3b1c6cd8b9b1e26424461591771c66481c8ff92691f2630045d58c2f212e46b484c4bab98022fec84d51a39d160a545ce8c671e4e1edc71390511c66427a86cd1471f863b1c7898f0517ca45c47819321189e470c9034c079eea42546038c0321b13c3e84a8f751b46426c84e91af212e3c3c7c98bfb0456301c8484f0f98062fea615cf75027e2f946d18dd5251e2e6c8488d9b025a30ac84e91af212e301c89d4fc1a28e3f0c6278f0526423f049188f03204235e49474fc19e0a49447e18f751d16393c7638f131f8140866e58dc9268a49a412491fea61b451c9864f05a0423c12871d0e31dd234247875021a64249446278fc302ae46f4934902104123a4476c8ad7268940867139216a643494499090db20423f0c95f8ec71e252e468a3917122ea373465c9145076e17ec8e3525196424942866c0f70ce23fb265cccfb1e8232e467d8f41184a43349384cb99fee341c743533599f63f049778f291ef246ec34d90db18ce228c1448fa0a5df341c6868cfca4233dd46088e6318ea0c6479692111bbe4bba7d4cfa91d953f867ba925d23c23da26b2cf75172a2b646cd8d64a66726f46ac527398ea3562866cd0d1d0d39366cf8e4c9c5b329c7164c8d952e323437a52b39eb63e2a650cf29256632827adce7d1ce146de76386671c1a381c7a791b71dc9485667d800d242a06947ad907ca52b2fdc94a4fb99eea3a2c6088da51e5636cc6ef8f751fae3a2c34c9091207646ac2d38f1a986b386c14c8ffea3e72c849578ff91ef1435e67d8e151bd633348088611114e42e470c919aa607386c8084d299e923e04226524b98ce228c1b7900ca58f0fa47ba4fd792c23dd25d0ca711ee93d7e1798f74a28f2bd47ba4cb78e923dd284ac1711ee939d61378f74a6ef1fc47bac59f1eea3fec9bb8e75212a32dc8a38f5f0a7a2e849bb859f1eea3fec84a8e15258e) (q (ReplayFast.packedGroup 6 0x389c56b90bb0aaa15a41248dff20ae1edc5b080150412362488e8dfd184227643998e51255e2c84781936b17a232e422691451ebe3d82781d2bf255e2c847818f4f1c9e418a781c249255e15a42858c670aaa415c00a8d891bfa44745b087b71bfe32a48e18ee919da3c0c85b8dc319ee1b6c8ab8e59153a439c71a8bef1f2530867458ca91dd233b485b8c2119ee1b6c8ab52079ad24cc472892af16424afc6cd8b9b229e389c90392af16422e0c6b48e51257e366c5ea86671f4a393c796844d13b23d84425901b1bc6418a7d2d2af18ce37fc124856916422e0c7138e51257e366c7458ca92386485c7728b61002a483491893091b123cb48a28bb91bfa11346768e871f4a3d840ae9068a40f42ec9038dcb21123bf47178d4b229e42ec957850b257e34f4745906126f21edc77491d49a973e048a2844d15b2358c9428f611d1618f45f28d4b1dd6471a834d06919713e9680d8de320c53936728873313b2393263ec6992542303481d4bed97aa453c73d90db17da453c73d90db257e3e9463e4bed9d162fb47a78cbd24d146966f692af16422f548a791a51b1642ec86f914f255e46946c590bb1bda2c8495f8d9b17362b5c6b4933126f2481c00a908924aa394c8408303221622d479f5081a0c23d84796844ca1bf3a2c86f914f21762f949038d3d1b9645dc44a9144a1bf3d3c56b92689b1719c428582492046362c76951a597aa453c73d90db234a4afc8a78e7b1f4a436a8d2cc7d1d162fb47a78cbd24d131f68a78e7b21b64afc5ea866717b232f46b44fa5a55e2c848a788c91f46382485d4deda55e2c8495f914f1cf637b4466920121b63e947048fa29f4b453c73d8ded1f4a4abc466920121b63a2c95f8bd50cce2f6465e8d689c9b39347b04deda29e39ec85d8ded21b64abc3388c7d13d6453c73d8fa5217637b486d8c67234a3a2c9578b21257e366c5cd8bd5252a368c3db8b611b02437c74f865115ae35a49988be5240e42048448c23027e394c731909120ba2f840a88cf10c6537b695788c916413e969578b2117aa453c7d28f4f24d237b49578bd51f4a3d3c93489eb229e39ec4e89329121e06846c092f3197937b656b90ba9f4b27ac8a78e7b1f4a4afc4f5914f1cf64abc5908ded0a7a4abc59092bf1b362e6c285867118ce14d47698d75211a1edc5b0801521c23a246c492052046481c84492551ca63d847fa844d25fe322a6f6d0db1f46232470b90ba9f4b2fb486d91a518ce4abc2858b21257e366c5cd86711da635d43db8b61002a43847448d89240a4ca4903908924aa22347b0844d1fc22f425f6d2af16424afc6cd8b9b17da11dc7d29089042a3c5a69ed14f21764abc59092bf1b362e6c6e5920717ca30b477592b297db2fc45f68d3c978b2f148ba4c219dd23af485b8a9d184237b467b8ca2a2db4acc8a24ea797a24b5c7e44c8ba5de325a69ed3311ad13cfe65486710aaa3cfc8d04faf9f5e340c69e4d6f9e5a3d7c7654fa79f4e3cda639cc7318e235ba648d34124ad45c67bc86671ff140865f4914920764cf620892b2986b3ed43de8ef925de30d483f8f7d21053f0e4698f06972b3cb45ca84110b4e4acc7c052598ad213fc8734b959ab22c845ca8f2d0f062f9c604900f2292368c19b90911bae4acc7c04cdf8d0a496466f53778e5e476a7e8c3f71e5546de85d914f1e2646dc8fe4db98382420a7d3c69b194a4ba46dc8fa69a8f38646f58e151c36466a94acdd51e9e4a52799c5711dd14b1e0e08a2f194a37e463492130f7e0f9c7938c632166122c2b88ee9190a3232631cc6318c211f279ed093216548667458d591822420c7948fb52432313c79e52199e6e329451781c1232248649058bd117e647844de812116a640ea79ece271e7a2c846d34f3d9e523fe43338bd51d1635646a18ecb1e6a2dc45ce83f726d62f44864863d06063b7c4f58bef1f723cb26f2cb2100d23cf46f2506999f600a473e518fa106463c3088cfc97133e0481b9095843a24a49595037a6be40dc86d535fa2a242f46118a8d237540de5f288c923fa451e23b8fa31b7a45da898d20b241a35ea8cecf6925de325c7c0869b1d162fa4604919d1ed22c846eb8c2524e634d45e88a41194a1a6c19e9130a33b39cc9598cf90896409c72c89bd17a238549698e1b0f7e3ed47cf919d0f7a3ffc80890d719ce1fdc6f4848b1e1534d66048e8b17d2368c8f089bd170a409c19b9090a6e736945f1833f1ba235dc5c9919726e634d27ebcddb137a1e3c81850439fae410a961d147258533ee67d90369ac7358c7ba509fa13e3dd25e0d147178143de7eb90f69dab451c76a5281a5023dd28c1d1831ee941868308f7498a73f5c629520da28e48329b9d3731ee92f5e8a38bd6a5af4b5c7ba4d55a28e355260ed1471839393e7278f74a6874d0c7ba4b9397263dd27afcf5f26bd4af67af92bc9e573cac7ba536ba6d63dd26a1cd431ee947868f08f74a66f3f5c99b532799f64c9a9a9d14726a53e8667d8fa0a6d342549b45279a28e49e29a0ccfb268148c68a39230a50b4a147ba511199f644427a8ccfb1ea142068a39080989b33ec6264f839f063dd2945d14717124a2a8a4cfd722914bfe67d92fea4df33ec93752e999f64ba2907d147241d4a7694e8f74a08f3d7c82352cda59a3dd2933d2671ee949f693e8f74a4ab49547ba4d6b99f6) (ReplayFast.packedGroup 6 0x3c2493992ef192e42ec7f2906522a23ca490592e91c593c2685d8fe520ca4544794920b1ff2199c78492ef192e4ba46538cdf17aa340c67c92e925de443462c8eca99bf1ec486a4f09918e4bbc64b92e91c22432429e8f0924e6386c6538cde9e1338447848b59202e3e5c7ff8f7d1c3a41e27f2cfe51e9211349778c9717b642ec6138e7324e61aec295927b217e27444f588cd17964ca479d85511dee4bfc7534bcb97b63f947a4844d25de325c6138e7324f642fc85d88cd13d62744939852b0d76369c3288ef725ae4bfc5e8527b951a49ea613cfe51e9211346138fe51e9211349778c971f16340c7388bcb241e42fc85d8fd921763f947a4844d25de325c7c58d031ce22f2c90790bf13a213bc67c8c2520ca454472b9329034244ac6aa89d1265248644874fd99b4e243c32889d109de27ac4668fd9190e389c75e4c27984e36946ac4c2797b62e7c8f6520f9b962a347754fe59aa641925edd06517b63f9454690bf177238cc74590bb20ca4bbc64b8f8122a23ca49078c2724e633ec67c84ef05324bf40d087e91c4e34e2907cf8b1c7a4acc738852b00ce0874907913111e6351487a848b1de535160038c0b25ae42845e88dbf25fe0d6c6a24bdb889a3d248a88f291ff22f543334d5397aa199c7fc8f2922a1351609b8d449fcb3f946a98f49089a3e04494821d2565354e83291511e523fe45ea86669fcb3a2c9848be5217641946119177217e37244e891511e523cdc6bd8ca5056a47fc7f283e71c4e354a85dd0bb17b611349778c971f023cb41468c4d21124bbc64b8c4d051a2ebc5cf8ad924ce4a2c6da8daf213d42267458be521112f6e83291511e523fe43338f4917a942268bb91751b6236bc09692b301be42245ed90a0a177419485d8d3324163fe433392b11ff2199c5ea8f49089a3cb47a88ff90cce2f547a4844d25de420c7c08c9720c242fc31a8ded1c1e3d2422692ef2106325c5908e27067a4abc5e88733219249bc7838f351aad37b66d38ded17a24c0481192b29ea3329c977908320ca45447a8906522a239d4595848b067a41c45908d9b1ba6023404d8ad71dfa3cdc7138e2f23ea4642838d0bf1db215a40c48e9120e139d66388baf175a49fc85f8dd31b2a023404d8e7519c22e0c7324f5197a2384490a8da71ea22c846d98f36a56335642268f4917a942ee7949150a57f329c7068a2f1f7537b6707873324de389c6ab52af87ee4782699d0651d1634cc9058ff90cce2f548a88f49089a3cb483090bf1db248640064d33a0ca3ca48a84e7b9cf63ca27cecb0725563e747834d879b0e330a789cf13229d39ee8768ff8a29f453c73d8d3321b64abc5908ded257e232485d8e0f1f4534ce6f68157255e19c459092bf173637b40d2914f1a6642ec4518caf256211346598c671da61edc5b08015041236048708f951d2234fc74d8df71bf237ec7088ced19723a245908b9b1b2e481418190731ca6346c84490b9011a2dea65ccf611f9a32e40469284997332e410290629f9b15fc23f90b896f7309c5bd4cb9a28a32e48f0906296f7451465c92d7256534ce957880b1a6637b2958d14f256242ec5bd8ded229e4ac485d8e0f255e2c8473d90db1f464afa958cf81256237b48a78e7b255e2c847138b831192436c6338ce1197238446f68caf255e055c2858fcd1d254ac69578b211f024bbc64b8ded24de32e45c18ce096f74abc6f6880b1a6533868f08d58a67b169c99e4d658a3a2fbc7dc5051914632a48285023981a1a648a44ded9bda3d24226914f1cf64abc841833d2046436c6b28e8b16562e546708189119a15a44e8848b16f64ac2670cce1255d35969578f49089a35948a792af16423d242268d59119242ec7c092ef21062fdc65c8c9725fe415a6b2cd65257d415e3998e170d524abc0c4833d1e0e3cd44e88d5697ef4abc59083f723c1408e9578ded1e9211348418d591f022c848a78671204642ec95f850b17ee0fdc8308f2d0a6a03dc82b80151f2a34f419e8b210d5235bc8664d3da3c232e25fbd2af16424afc5cd8bf70a16453c6f68f49089a35649779083204642ec3388c971f163e046d18e8b19522cac69e8d8f257a4c9c9578b211bda3d242268f811ab2453c841902321764afc74592bd16562e6c5fb8d970ce20cf40468d63250a42249598ecb1d16368c6048be92292169c22590910e1e18a469a9027027e34bc65c8e592156171c31e8e5f1fda43ac46953279e5a14d482b87b7264e3c9c7748e2f085208dc6428f6d1b6630245f48d6921223b945e4813f04561a0465b81db149639c295ece4901ee3cb46b18c0922924aca9a6cc111bbe1cbc8504d6f9e921134728853d0c7a35ba811d2af1e9211347c092bf17ee408c95785690a1609243388ca91dd24d3450f92bca04715a42858671164232a4774934d143e3cb481187331972264469a50539b36499a82bd0571932414a95ed2af229e39ec7a4844d257e359486d86711e5a3e045909061217615a475e89d90e663b2c95e8cb89acb3cb45908b951aca3a2a9a4cddb1fa137b68a78ded269238c485d5349a29e39ec9578b211c264d2486d8fa3257d38c69578ded17da2c8471890a497db228c6fa51a599da33626fac69b18ce4ad46fa82890d3632948d08deb16c233b49934ded9bda46945f6920717da319c957850b234a37b45ea8b21229e))) (q (ReplayFast.packedGroup 6 0x22541f382b517aa2e542b88bed21b63a2c9a98be51f0235e48a687551a1234bc38787dd201e30246ac50779e5a39dc74588951f0235e498791bb172a41da763cf131cee3a2c7968e811d8e199c7a78ff91e52322c7c08c4d259a3c4c7968e811d8e3d3c6458c4d1f02199c73b8e8b24623b947fc8f29172a35e48dd90b52386436a966d30f1af32f946bc828d1b6245d49668f089cef36e47968e77267a3e0273bce7717aa345c8ed8f2d194a1a647da87bd07ce3c9c3df8e891e3a35649a69083145e318c8418d1726662f4470a90ed1f921ccc31e8e1b1bd2435a631cee11a86396c7658c6306064b1c6378e150c7a43b2637cbd126922c848598fc918de1b9c9154e779e26476c79687bf1cee3c747408ec71e9e4cd46ac8bf31fba36949a68b990aea47b460e91b321354cd644a8f2c9fbb3c4c7ee8f130cce3fe47948e811d8e3d3c7968ca51e3a38dc7159335112a35645f99377183a4acc7c04fdd8cce3fe4794915120ca3a047638f4f1e5a436c6ad8e4f23dd476e6528e271dde28bc8414d03994a1d647778a2f21054a6e91187b125354dde6ef93769d033a046818e0d23b64bbc7da9214a3b74b4c8414d039482420a740cbd11ab23a046818c25266630248ed8b2126923a2c6298e711fb9476e84192bf24461efa740ccfd21062f7c6dc8e809cff384497a86111cfd2f5e84a8be919ba409c81092b303762f5c8ed86af22e943ae2e389bb21d530d629e8c349a3711648064fb9945e3f4a876d0831dfe3ffc3088e1b19f92dc68418d59114e2dc46cf90ec96e3453c7fc8f7917062dc45f78c4f1b66400c5ce8fb8a5574aac6078faaa61b2a34987501b8c4a3c5a6f1cde31b3e406a9b6ce11114e4db473fce7f202142d6626935323f9414e830905316ed484e70e8cf70db614f483550ed9d9643b268bcd59229e2f7c9088f2d1a2e420c62a8a411c2a484c3df8fb5216a3c4c7318c0d0d324c3481d8be917e63b8472d8d43269a420c62a8fd119163f246df926f1a364cc47658303258e41ca85acb212445345e90f8e63261a2e3a908cc5505320c6467e4bdf98aa49bc645530d9e26453c8418c551cb24c345ef8bf3242238643428cf91a2e4cc490f8deb1c2a484c3df8ef9216a130c92190b316420cf42b8929ca61b3c4c28e8e591cc64d3434c9083181a31548078e5b261a31a4789914f261a398c34c8c0d201e396c28e8e59269a420c62a92111f021a1495993312416018c6978f79137616546b78e15242628bc65287bf07ce3ed477c90eb1f3a130c453930522b6351a634cb2119163e047e4926f2566386467c93311b1e018c69791f3137637ac70a9213145e32943df83e721d642d445390b318d2351a986ce630d323034807851d1cb24d346d28dd517264c345ce91ed1f024acc2258c1d2352494a986ce630d3230348078e5b210631547c092b30896310c0318c1d261a0a346de8dc121163ca479b8ff91af6484c5178667114e0f9c8758bd5137634ba6d5cec71e252df68a58bd50ccd452e5d68ff91e512eb65b98bad21153f967f2914a9cef39dc5b88b2116fa42ca7e5cbaf1ff23ca27a2cf451f952ebe5b88baea53b35bc7834c559e2631545e8933319163e0494e8f131f0231545ea86671ff23ca48a8906517a24ccc7318c0d208636ac9988fe1194e38fc92e888d16a63da496b8ee120764d249598bef23e6356c61d8e0d1b7215543ac8e671ca2361a94ece8b19f64cc49748f2d1b324a7262acbd12666398c62a8f8119162f4487b92e91e5a4a746048d58a1ef2f44645933319f6482c6cc914f1e5245448328f8121ee4bbc5f48c8b1f164ccc731903b204e314c6ac8fd31cb61f7419b92b31ce236946ed91e11a5e375c96b8d1d203e4dcc4dd8d35177e3de48a18db9194a28bc7eb907b1b7a3aba62ace8b181a31547458c0d1f02322c7a493331cc63f84974925d111a2d4c7968f6925ae3b8481d8ddb1a864d249598e5b00c631045ef8bef1d962c8461d8d2f174231dc80489bb01361e347198dbd1b8e3db498a8d7b09223f6c2ce8db9252e3eea7edcf370f0a3f6c0218faaa62b453c7948f791f5628bc98a4c5598aa453c90f8fa7145e420a7d3d14f243e2f7c73193331f0236ac9058f291f4e454483292ef2666398c8218f8124ba22345a98f6925ae3b849a492b300c6356c6978c6701621d647d04fa7a3c2356262ad03b16a647846ac4dab981a2fcc76a8c97204e085462192d725654aa605892a8a53b2fa49998e631c8640ec6298d590f064acc96b929d1196033c6d58fd69b3330246ac4eaf9df23aba87bd3331cc630346298d592566376c6eb90f725ad33ee67d8d99181639f285fcb5323c2356283bcbed21b52e3e6068699207536ae60491e11b562fa481d90270d320cdc69a8b8f1f053896830930ea66b0a3499a930ea2ab38948aa4c97981a2fcc090903a9b2b3c4c6ca8a8d17724cc464b8eca9f57454485e91c4975f2ebc8454d9997d2373409091730376409a80dd01b1b322dda6d3c9291d8538b610e8c0b204d3c2609692b29b3f367c1028c979bc6406a6a9c6851c22329c0d29167268e1ec26eccdd91b6f3f945d78bad1b6d3f968328fe5089a3d246a950bb9cf645427f2cfe5217641949778c9722a23ca490588c71e1249cc488852b1c5a00347488da71642122c7d59077217e315456b8fa69c5b) (q (ReplayFast.packedGroup 6 0x3a2c5f48c9717a24ccc7408f37210637447c98f69057a302481350659642325c5e8933320ca4d246ac4d8f992e2f443c786a5256543266ec9044a0cb41845904d3f834a34fa830ce8b192e2f449998f8121063da46048c532566375c3c78d34992f3c4c8a78c9720c2482c794915120ca43246c7914b1f963a047bc9331243a3cb48418d5917be3a2c5f18ba91cc6313c6048db3200640ec5d28e27114e1e1438789d31a5e2ddc4dd90eb0e663f0a5d4cf13229e3a0464b906124163de45ef8e8b17c635646c7914b1f963ca4998921d1e5a2ea431e8ecb1b3e232c7c092b3189e302499e844b204d2ea68a78bdf1d16356464b906124163ca48a890651b1e452c7e58e811ef248747968c4f181236cc5d28e271f022ea472490209b3f45448328e510e66367c5bb89d317492f7e64b906124164874796914f1d023de45f78c4f171e4cf47c050619ab241845ef8e111cfe1ec46539167112213ec71d92e11c664bd42ea882521da1da472890c9243a3cb463a8c09184a386c8088e5f1f623e0499e92b30896452431490aa9f63420c90e8f2d19ce3e0499e92b31f623ef472a810f110239247b69059200139fe87690c917be420c6ac8e7f1c3609b463a92f503b6003480392229cff43248418e9f215a4184876863d0e6639447088bdf196648747968e81194e3c7473f936d19fa309467c92fd1ca637a48cd8c9d1d26446c44b81232521446e88d8b711642488a88dcca71c224044003901722ce2244206911a9d273564604906117d243b43b4863d0e6639447088bdf243a3cb4740800d1d2638cc7c0933d25663ec4225810f204e3db46278c051ec23cdc6f1529193764a42830d0ed1ab23a2c31e8e8120c23ca479b8ff9189e199c6a18ef4a0c3453c90e8f2d1d161ccc7408baf20c22c845ce83f71ade35945ea9170a0c33eac830930ea1db43245ef8e1121da175484187bd1e6a389c783833d244548768a78c971d0248747bc920b194e453c64b8e81243a3de49058e1117be14f486490ed000e405c4638e92a43b389c4f590c9243a14f48418d5924222e0c6278db31e5636fc6958de501d23cd48908efe9bcb3c1c19e9222a43b35649088e270a7a43244f58ba9243a37940038effa31e3bfa5d4d0c917de313c6048d771b6236f48cb90ed1c7e2ea2822d0451d9a4572893c0bd1d15325e7408c971d16449c6278f371c7a3cb444a9367229e325c7458e3d1e5a380444a912721063a046278f791ff2199c5ea8f371cb22e548dd8c670aaa47e439991fd1af234a28ddcf2d112a436c89891baa6cf4c3c898cd791f0138f671e90951f0138f68a792111d02449c6278f791ff2199c29e8d591812420c5ea8f371cb2325c7458e3d243e44c470588a70f0a4d9c3de800703d23cd479d90eb1a5e1f7480780b526162c8419e90cca61745448328bad18e632a49858bd71f5543368668f0703122e225ebd30d18454c2e4e883892615449e7c08c971d163a0484a9127089635649598c09230a30945eb92871e59449e8a78e3d1d02487c84a9027181235625c9d0951b4e45cc95981bb1c59325e864914f181a38f4740921f1baa3c7464b8b931ab23a046278f37192e3c746d2912721162e7c78e8c97189e369460291271642300c72193530cce3a0479b8f6b13d6395c8a89065175a2ebc5ea8e61183a38cc5da8477151a2ee46398b77208e385c1c48fa8983b453c7c08e3d1d02487c60e909f1dc64aca5c9d0272076261c5a989a51ab236949a18f2b1726467c6d880eb22e6310c8c45127a29e3a0479b8bad175e303471e921f1baa390c5b78b9d23da44f48d99127228e2e745b78bc11b9640740d884f5178a3c5a8a3d085228e40746e58a8d22ed3dae8a78f81175a2ebc6068e3d1d02487c6ea8f2d1ab236949bb92b3183a3dac146908b210a2e745ee4c97a12a3e029a9d14f1e3a38f4740921f1f96452c7fc8f291ef245445e38c4f1b9241946bb8ba5173a47b48cf80eb187242547c04c39981a409c81d8c3922e5345e23b930e9d033a0468b8bd126a63a2c9998d59192e2d4c8f04e819e264d4c7408ca52662389c68b8bd11d1639dc4f58db9210635645178eef1df2130c99991e11a8638fc76584431dbd345e9a98e8b1a2e39dc4f58db91c2a14f461a90ed21061ef479a8e2722be33ac7f65353994a4d4c6dc9083145e389c77753539e3a3a043df8c8b1f024d4c7c58c3517a23154763933318a64acc738878f129a3f4c8ce9222986b36e473b8e15186933ee5e8933319f53b1e7898bd126662fa46458f8126a633ec6299331256634bc3c787dd204d39de7968ca51cee3a2c6dc8ec717aa322c7c08f8b20ee319c68187590aaa0f9c7518015201a02c42fb8be926a634bc3878d7aa0ef3a0483b8c8b1f163e047638bd51b7239dc7458ca51e5a3134590869b181e2e542b883e71df2436c2618be926a635ec724870f1a5e05147f68ec51ca20c0c7658d591b3e0d5c5d14c4d9d0241dc9058f2922a241946c7914b1f9636e46528c73189a4aac1f38e771d162f9c6458f8b1f023b1c5ea8db91e5a1e0c9a98fb91af531368a890650f9e23245d2514d91921f3c5d25353981235626bdd33d2042403c8a493330fba39c45e88fd31a5e184487550779b7239dc7458f2d246241dc7948d7b244e1efc9118ec71b7239dc7458f2d246241dc7948d7b244e) (ReplayFast.packedGroup 6 0x33347ff8ccd20d633345ea86671ff24cc45c98f7899f33fe467c8f78a55b282c2b492ac9f1b2f543338ff91ef13c2e10e91c699f31a6c67c92651f3e122c7858d071e820cf47604cf9994a341c7a08b2119f22f543338ff91e5245445908ccd26623f049c690da99f33a2c7c08d431fa23b047b08dbf1bbe07047fb8c0f19f21b9c7c651b78d3632948a88b2117aa199c46491b71ace3eec789848b07ce10a4799538d97b2381c8db938d1dc93f065f28bd50cce3fe479491511f8242f48f7920f173630b48e34fff96423a2c80a8ca51c2a1a6c8ca8bfd1a863f447b08dbf1c4e31143df83e71f6a3c9c3de848b20da4d0485b8fff2022435c30887f71a2242e28cacb211d162e746d193311d1647b489d8f45232940565ea86671ff23de2835d06b26623c7434d8e15194a3eec3df8ef909862c8480a8bfd1812461466e821d112a2de48a290b713d614f47f15015a12a30248c2506b97aa199c7fc8f78a55b385c39989932559387667b8e1d1c2e1ccc3ca906a97b33f947d18e871acd2e4e34d8e15194a2f9424589931f761efc1f38ef926e23c9c788923120f22e4c81a8dc125bf0e8c7725231994a1a6c70a8fbb1df2130c4c987bf26e20f9c2b8848b067a3ccc78384290a7a3b949188d6c999b2f543338ff91e52333496f927f22a236dc7d54edd98ce3b72726cfd1174941ae36d906a9b6f36dc8224f4993a62b5c5d250bb9e9242ea73dcf491cf647ba740ce811c9931ce5be8c729e273c4c7a48bd897a33c4c7fb8bd1043a40528a7d003229d44f67a2913c9b073d246c153319e924cc47895279a4f2453a786cf0d1e2546b65be91aca3673d148d951ab9e8a46aa8cfcf45233d3d867408f6097ab3d245ea4f799ef2453a800ce8120012e967a28b7d17493b967728f12a10b3d145be90849d0f2df47a288c91d0d45367a4914f17aa199c7fc8f789d0f1f3c5d24ccda29e3d2496f8fe517aa199c7fc8f291ef238348e251d5a3aa45146668e86a38b3d145be9151238a49fc6a890bd229a31ca683cd071a1a49c27d5cf4917aa199c7d58ff91e514b7e96f926f2429334e7c58d0d19a639c2937d26f1a7e49bc9ab91150a3a3e02937c51d24dd445670891149c3f387c8a953579e3a2c8474593571e9238dc5908bd50cce459c7079260a2cf06946539167001a1ec41ec8b211b663d248bf8f81217631fc6969118a6af398c93793571ee949be7c0926f244134b62458b211892389c56b8d2d1dd215a485e5215a29e3d2465392df1cb22f54333848b034a3fe47bc8e0d0d363b6c1f38fb51e4e003481a8cbf242a31ec7a08f331d814586453807320714b7e96f8b21194e458469f8e6317de4cac60690272076396c7248c91171a1edc1048f271d22424c74d8e351b7a3e4a995cf4917aa199c71b914f02ae319c74586712656400a8b0cf4925be2f543339161245e398c7fc8bef1e522e3c8a8925b25d132467318bef171e301c9744d3f82ae34fc0068d811c4e485a917cf4917aa199c9178ff91e5148be8b09151245e453c7a491511642458471b8bd50cce324460390031f022fe45ac83d91e42354a917d25b1f02384488a525b9d022c846248d4315ae389c7b0925b245d445624581a5194e459c006911519de2d647cb83d90f6231fc88c8b2b0d5248cc8498d6b19c64c0a603cbe3173a368c6038fd09aa73d248a781a517aa199c8bf9003075a10a481c88a7026e4e246b587951aa545865908e8b22c2398c6d98be924de48828b0cf49229e06947458e3716422f543338db320060eb45fc8e0508521ec45ac8f2120723e048bf88a718fe4e22648ce0f219134c688a848b075a10a481a8ee922313e067a09220a5bf453c7a48ca71892311c5ea866725be3c746988f80a5bf3d248a78b2117aa199c74592df1cc63fe47bc8c9117d14b7e96f869b1c1a329c0d29167001a3ed47139160a5d3488497490629df700347068cab1df53e067c08f49229e2f543338ff91ef12fa65f48da31e8248846049027066e112c8e38dd71bbe42445c2919699233a040d2848b0d3638345f48e63194e1bdc9378685192232fc9108c811812409c81d87dd1c9240045ba90b91d821efc52092d2a5bf3d248a78bd50cce3fe47bc4d319a62122c0d28ff91ef2383434d8fbb25be15c43df83e71f6a3c9c0068f3d197e31ec8714f818d36383465381a522ce00347da8e2722c1484e3ca921299231a6c653800d0f623ed488a8c910916069481a4b7d9e922df27a2cf451e933d24740c44d1d023e046c7921f217e3cdc8328fe525de325c5e893331f02363c8218bad18e615546338baf18aa3a047558fab1c4a3c947968ecb192e4bbc5e8933326923562765cba51d9607442aa8c67192e315418184430bde47747fa85510fd2405c78a911f19f249ca765cecb17aa199c4e991f2a43f453c64b8bd125de4ccc6c78c0d1d02487c81d8b5323c2356285fd2ef181a325c5e8933317de42fc81d52efa29e4bbc8a58bad175e3e046c78e8b192e322c67d8f8b20c22fa48328bd1266631547408fe5174a3f2c7bc908324163da46d28e8b1f02435464b8bd126661e0c6ac8c09204143567969065192e315486a4da59b4a376c8f08c0918e6314c813903b18ce155475592b31ce20cdc7d592d7203e374c5df914320613f2e6e881cd1f25435665392230f6243528a5cf811b1e)))) (q (q (ReplayFast.packedGroup 6 0x3b947dd8bf11a2e45dc6d68dbd22ea406c987927d004231827ddcca5056a3eec3df937507cd323e47d8f9f191d48de1f38f27179a1efc5ea86671ff23ca46568dcb1f5623ec7cf8e3322ee45d46e08e3b1dca0ad491b4dcb9b964c348bb506f932641ba6d7cbe51c661ae48bb91751b5e04b49878ee324ce45b29bacbcd1e4e48de91b93752165318609f90909f072f546668c0f1b563d3c8a68cf91cc6199c7458be5241a3e0c5ea8dab1e9e4a5470a8c611cc63854745920d17ca32945ea86671ff23b9479482b51a2e308c8bb91751f564c3c6d68e3b027e04b45cb927d212230cc7138b791ac21efc1f38fb513261ccc9b88f27121e3afc7ce90b7216633946924c6198c233527c1cff91e523b947038c6119aa345c8bb9175261e04fc0968b9724fa471c6198f8298bf39bc47d8f9f9f6a3a8c7cf890f002a317a630cc671cc63a2c9068be5194a37ac5ea86671ff23b9479482b517ae3eac73788fb0f7e0f9c7da8ea31f3e2f34793890f002a317c71991751c7648dc8598c611a4a40d468f90b91c3234648024c0f99f2303c6588bed1bcd303e67c8e63199a2f543338e8b181e47a414488a318ce479c998920d1dca381c75890131f6a3a8c1ac80150a6a3eba8f4ce8b1642398c8f48edb1cb22fa276dd1e917aa199c7318e8b199a4cc49068ee51c0e2f947fc8f291a0e3fec34d8ca51db61efc1f38bcd074610a481c8d1d24e239c409691751c6647fc9af8fc1268e472a607cbd50cce3fe47bc4de7999a379c9988f411a0e303c34d8ccd1bce4cc45908e6317aa199c906938d1dca384c50592650eaa0f9c7da8bcd21ca243c24583a323f64c1c81c8d1d19ce480a607cc0f07ce1a6c65285711cb9348e68e8d232071303e6528bbd181d379e6f393311c2a2c848b0848b1f6a243c1f38f27179a1a6c6528b9d1b46398c5ea86671722282c2b48c851dca37049068bd897233854590916107ce1a6c6528e630ae23c4c72e4bd997e647b48b98bc91c760a52642c3a3207227c49834e5d89163c9c5908b9d1b4639748f68bc908fa0a5468f8c8521c53c4e5ea86671ff23ca485d8bd91e25458634d8ca51f7532c65ea86671ff23de27d7ccb11f5d47a64c98e631d1633345ea9331241a199c2458ca523d20f9c7938bcd0f7e385434d8ee5074610a481a916118fe42da789d35f21b533e66668bd519f236ac8a68f4f1e262e4473e8f411a0e2ef4775914c97233c4c5ea8ccd19f236ac7a7914d0cce3a2c6338b9119a63d047fc8f29244e4d045b087bf249231ca913cbd50cce3fe47948e8b244e3b94826930897233c4c6338e8b17aa333467c8dab1e9e45343338b9117aa36ac7a7914d13262f54333914d1c2a319c7458cad1d761d642aa85f709f6330c74c8e7907ce38cc6358c6d179a4c246a68ee497233fe46838f29172239646d88e33261a3eac70988fb1c5a1f747609001145e4aa2716cc671d162f9471691c71b4e24a46e08ee11dca392495d4b9197aa199c7fc8f29199a36ac7a7904d1b613bae5ea86671ff23ca47a08cad17e63bac7d58e1311f6323c7da8ea31f3e243c00a8c5f1c661ae45c891d525424cdc7c08c4326ee471a775cbf31b964c347758f0b22ed41be70a8cad1c4e330a62fcc5f239241ba73ec9931cfa488c3df4e7d9c2a32b43ac8cc2a49338cc98692491f5531ce7c58be517aa199c9848c731dca39c415a8e7d1cde08746118faaa09b4c347d58c8f24461efa6d8ce8b17ca31cc8e3821d181645dc6d8930f209a4282789cbd5199a33e46d58f4f0cce33545f88f131ff23ca49558e59184a30340d89043186e3c2a612cd17184a3a2a955ccf9229a3f946528bd519aa199c7fc8f291d0e4aac91187be984b2fc463991c7184a3fdc5cb930e9fef3fdc5e88c0b22ee45d409f8f8298e704b449491749e272f543338f131ff23ca2789ccf91fca45347898e8b17322f546668dab1e9e31cc78b8fa299ab3f946388cd49e2f06c47454fa397e23f9470a930f1f4611dc5d28b871e2d3c4e66689931fca2f543338ff9244e3ca47894b999fca2e745cc8d5aa0372e645f2930f1f4611dc80d8ba4a44f489c91187be9e272f543338c731e264c3a6f3c50b1d75387e70f815d1bce4cfc0034cf997aa199c67c8eef19f241e466691951f1a228c6fa4eef9ff23de45f6869b194a2c8466693311e82341c7608e591b463bbc93283e7091615a47994eef9f823a2c5ce8e271dde0cf41f38f2723da122c5e490e7236f321414a4fc1999a4cc45ea86671ff23ca45908fc1236e436a8cacbfd1cb246548f58e59180a4ab28f5c48b23d63ed43de83e71e4e1efc34d8e15194a41b485b8c8d190a3cca646d06d191a48cc671930321714ab68f58fb50f7a243c9568bd50cce3fe47948b2121764cc42b891eb0f7e122c75180151df2130c1f38bfd206e22547f18cd3216e3ba419e91b7085231ec78390db1dca2dcc728863d23de36549844b7396422dcc85e8e4b242e436a7f1cbfd23aa24a410e853d13d62de47f190b6a32b2f543338ff91ef1479e8f38ea3002a4de283cd079199a46546668cf92462405283ccf4124414e3685d8ccd26622f543338ff91e523f049c690daa46339648f587bf07ce3c9c77c8bd50cce122c34d8ca518fe3c44998923120f2425481a920d25bd33e667c88a317aa199c7fc8df51ef133e65ea866719f2) (q (ReplayFast.packedGroup 6 0x3d3c3338ff91e5238348e252c98db600ac2aa8759259141f60cc809d20f945867069160a38347045ea86671ff24cc47bc8bd38d363834653857117a61efc1f38fb51df242b474f90b11e4e00340d2848b1ec640d48888c7b1e6634248198cf119ee1b6c0159155268e45f483f82471a3e4d528e0cbd50cce3fe49988f791df61a6c7da8e27238133365ea8667199a4a5467c8f0b1cc6303c6e48beb24f245cc7fc8f291f022f1c5908c01173a467c67c8f8117aa333494a8f0b1cc6303c33392791b922fac8b98ff91e522f1c5908bc91a0e3d04760833d18022e749a18ffb241a3b0c5c08af91dca39c47c98e090eaa01cc68f8d1d1a463964878907a978f37245f59173178e4c3c5db8bb5177230446e48beb22e62f1c9068ec321224d0c57c8f931806425c84e8b7d24d542768d7909ca1232f1c893813f21223e4a608ce8b18224d0c89e91b3225a42848228609180635dc8b48f9297932f243998d8b1f023f945ea8ccd252a33e46078f0b1cc637245f59173164230046088b9d178e46b489e912d268646cc5b7866724f2393460190451cf632f2726cbeb1b9239347c98ddf22d2182484d4bc997aa333494a8cf9181e3c2c7318dc917d645cc7c08b2118022e749a191ad236630445e3913d0cce3fe45e48ad71e52454493c91bf1ace228c8508bb51a8618246018d72a08b42845da86091ae546b65ea8ccd252a33e46078f0b1cc637245f591731f022c846008b9d027e4d0a5c0cf0b1cc6303c9068bd5199a4a5467c8dc9178e2fac8b98f8118022e749a18af917023e4c6019097235a46bc7618c110cce3fe4794915124f241145dc90a9213930065f58dc9178e3a2c893813f1f262dfc848cc0121213e067c08bd50cce303c7858e6319f23fe479492791bb24c3c1468be120c537665908cf9181e37647458b9d1e16398c8cf4dd99f022f543338c0f1e16398c67c8ff91e5249e46ec8cf9181e345c5908b9d1e16398c6e48beb22e62f1c8f69221136a4bfc99b90629bb34c3c146906325fe48825f0d2ff2441345e6078f0b1cc633e46e48beb22e62f54333920d1dca3fe47949279027e389c68b8cf9181e3c2c7318dc917d645cc7138bd50cce3fe47948e3b24f238cc5e38ccd252a2c841d6835316fe42445f08dd923861ccc3aa90db1d7a122c8f7890f0342287c1469113222e4a9463f8d3121d233c46b68c99044e22843194dd9981e33e47858e631b922fac8b98b2115ae0eb47138bd50cce3fe479491511c76376485e88a326f232a421487b716c23c9c7748c7f206a472a68bcd171eba3352607cccd26613c2e7858c0f1c4e3d72607cfe519f233541a9824d174939365f58dc91aee3932785cb211e162e7467c8c0f17d637245ea8ccd252a471c6d388a3195244ec5fe9343179219c42aa8b8d0f6e3d847938b2b236e3ba27b0d0331a0e14746a1513b97aa369c5908f0b19f2303c5f58bc7199a4a5489d4d438aaa32a45c687b71e4e08245fe8c671f26350c71a8f6120da11f431e932119b233949ae4da799f22c847858da70a3a301a6d3ccf9181e3c2c5908b9d17d637245e391ed1b4e382c10e813f22e5471e5ea8cf9181e2fac666929516423c2c5ce91c71e26304c9a191ab043a24a478d4c13981e304c8e38f81212a38747884c13a176432467c513b973a44ec606913c9e27471c67c8c0f1e1637245908da7043a382c28e8c069c172fec84d51c799f2303c5908f0b173a471c6078cf916423c2c5ce919f199a2c846078f0b17aa199c9068ee51c163c4c67c8dc91d862fac8b98ff91e522f1c94a8b9d017a04fc7c990911c4e32f45c08e59182647bc84e92b30e66393c8d78dbb228a36fc76751c7a33e2f5467c8beb1b9245cc5908b9d178e333494a8ec3238e304c09f9090a1432ee484d8ddf214146fe67c8bd50cce49e485d8ad71ace42f48df519f97d637245e391ed233e46ac07590990a3a30e2785ce8b19f2303c6e48bd5199a4a547858f0f24023c3c5ea8667164242ec67c8c0f199a4a545cd8b2115ae33e25cdcd67217a2e6c74590d91b352e6e5908b9b17d6319c4518e8b1b922f1c93c9173241a38cc1469127027e3b947c990911c1610a47138c0120a2418c91087b716c2484c6698ee923953c2e7858e8b17d637245908bc722e63b0c09f91c716fe302c8484f0b9b4e3c2a900c7332401470e7458bd50cce48348e18ee49e1f2f543338ff91e522c847458c0f19f2333494a8f0f19f2303c5ea86671ff23ca47458ccd252a385c65e91ef1c3e2c8471c8d9a9c3f43647724e1799f22c8460790bb17aa199c7fc8f2915ae376470b8e8b17d637245e38ccd252a49e48b9920d1d86449c09f8ee51f261d5471383fd197a2dfc5c08b831cb2387c8f790911ec238741468bb91802411c7888de125653c3e7878cbd23de3e0c5908e391b353e0e86c8ee49e1f3d0467c8e8b17d637245e38bd5199a4a548b99127027e3e4c5bf9091180248826cdcd9b17362fac7458dc91b4e08747874dd99bb2359a607cccd266133e66668cf9181e45347c18bf117aa36ac7a78eeb17aa199c7fc8f291b563d3c7318e1520de38546568e6317ae3eac47d8daf1f3e264c9ad506fa0de2fcc91b4eeb9e82341c5de8eea97e33e0c7f28bd5199a303c6d58f4f229a33e4731929519aa2e645f88bd50cce3fe47948d1722ee45d46de8dc11c76) (ReplayFast.packedGroup 5 0x30347138b83198240ec10a8e80a71333547bc8fe5049a0d4c5d24d2d97aa199c85d8f791c6e33347458d2d2712030c864914f1c4e3b64660928d075a122c1ec8a9d24b14e267bc90bb2712432467b86db1c4e15a476c8ff3269534b67bc90c91db234b41ec4f799ef22fb48e287591eb92fb68e28bed1ef147168e28ccd024247149618b21195a47146ea8ccd1fa234d2961d2c319a93de65ea86671ff23de2656d1c5195a2f543338ff91ef132b66668cad1732319c6d19099261e2fcc5ea86671ff23ca46e592371c263eaa987ccad18ce368c84c8e8b17e62f543338ff91e52333476a8dcb261e3eac8c18e6f1eb60ad43048ee4995b333409090991b462f543338ff91e5232b47158ccd1b9a2fcc8bb930f051a32848ea4da397da42625ccc029037e3d6a84ccccd2132319c7458b991642368c8f6509999aa048496151ed9d1647b48d5909898cf319c6528ccd024232b45f28ccd1b9a2f54333920d22ee3b947198ff91c0e0ad47948bd718be3eaa633cca50512333434d88a318ce04845f28ccd1b9a2f54333920d22ee3b947198e071eed32966668ca519aa0484961cccd17aa199c9618ff91e512fee6668bfb24423c148424ca5999a048434d8ca50ae22f946668dcd1cc22f543338ed5241a45dc71d8e331dca381c99683e71d462f34872848b085240e479990e720ea349c45a918aa38b471478e914d26623a2c5fe8efb237a32cc8008c451cc633343ac85551c1a32ac6ed89bd23c226947708e3f111a018c9408f5b16f22ef46478d871f5639446e99030988b46f46224efb9d163bec7318fd09df73a2c7068cab1df64a6a7e8cccd1bb626f47e8904316423352622ce0d19564a6a78ed14d26623c746228bd324fe38346a8527f988a2f4c93f8fe519aa3eac77c88c917493bee6558ccd16423bec9a48fb51cb2495a659c0b118ce38346558cb31bd61d6495a8d1b145e2d848d28208988b38346558c4525353d6e7ad8f8a988b38346558efb1f6a389c62251c5a38a40d48e28e87266232fc7da91609d0f2f543338ff91ef140d68a68bd51b563d3c7459035194e38345ea86671ff23ca47438cc51e221d646f592bf18ce32cc65387bf1d4633b400a8fcd239e35b471982d720a64c3a95fd2bf1fa540d65ea8dab206a3d3a647ce0d05ae323a662c7590aaa319c662802b0db64d649648d8707ce3a8c49690dd002a4b047204e8799aa3f94743927f1f5540d66538e0d253532fe77d800d1c1a32ac6248c4722c21efc1f3869b034a122c7938f3d197e40d468f8c7b20fa15c487151c5a38a3c748e051c5a38a45329acc02b26b13be666a87cf1f5547167f28bd51b56))) (q (q (ReplayFast.packedGroup 3 0x3d245f78c7d15ae418c7d592e919113a2e7458f499ef2030c6664e8b9d163de47f28bd50cce3d249b48f0d1f5531269c48ca918923de4666938919524cc40618caf17aa199c7bc8e37229e381474d8f7917c633346e88f93057a2c84451867126d600346c09123266e418a624d331195e3de46668c49188e37440618bef181a3e4c8138e352342396c3db8b611e4e3cf2654cca9234208247488f791d16333471b8bd50cce030c8a7933102ae486a66accd51ef23f94126835317494e269c48ccd1ef237449108ddb067e40c47288e27197a360c85d8cc121914886998922119a634b459090bb1ef233340618bef2192) (ReplayFast.packedGroup 2 0x398c7bc86671dba3eac91f8db699532c8499893891ef23334654936b0f1e1a947055331a66233549c48e63199a39846538e270916432431a8cc11e4615a446683d91dd23f4c9509144a1933de485d90c8a7132f549c48c491b563d3c7f28e8b174a33347bc8dd11e922fbc6bb4e8b9d1633347bc8e6126d6)) (q (ReplayFast.packedGroup 1 0x3f946548ba51e9235da654cf7926622fac6668dd119523d2476a8bc11f262dfc893936b17f6467a654d33102423332998d33119522f546d58f4f2712) (ReplayFast.packedGroup 0 0x1ef24cc45f58ccd1ba2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2200040080049000000000020440040000040400000400000200 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2200040080049000000000020440040000040400000400000200 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have b56 : plus l z d 56 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 56 = true ↔ _s 55 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 55 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j14.mpr trivial)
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
  exact peel_all [9,34,58,66,90,102,106,113,156,159,162,175,186,201,205] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b29,b33,b45,b51,b53,b56,b78,b79,b81,b87,b93,b100,b102]) rfl
