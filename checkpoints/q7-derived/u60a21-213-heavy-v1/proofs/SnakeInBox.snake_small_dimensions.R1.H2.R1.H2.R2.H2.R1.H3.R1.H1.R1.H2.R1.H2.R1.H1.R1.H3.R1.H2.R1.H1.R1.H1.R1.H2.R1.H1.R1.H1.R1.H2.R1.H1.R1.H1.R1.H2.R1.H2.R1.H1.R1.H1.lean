import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 42951385169)) (leaf 66526426767385)) (.fork (.fork (leaf 140202833862871) (leaf 66528305913909)) (leaf 4325657))) (.fork (.fork (.fork (leaf 4276485) (leaf 4227369)) (leaf 138004616012003)) (.fork (leaf 4432411) (leaf 91818415939715)))) (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 4506059)) (leaf 35736342749201)) (.fork (leaf 4587981) (leaf 4424073))) (.fork (.fork (.fork (leaf 4587983) (leaf 4587987)) (leaf 69823350956087)) (.fork (leaf 140204713140347) (leaf 55810695))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 136904298930391)) (leaf 57645927)) (.fork (.fork (leaf 623) (leaf 473711993635)) (leaf 14844413698051))) (.fork (.fork (.fork (leaf 4563499) (leaf 127005338443943)) (leaf 990414901474535384244131266576)) (.fork (leaf 931005867408065628105368862776) (leaf 58384657)))) (.fork (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 4522495)) (leaf 4530727)) (.fork (leaf 53008689) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 140202699514015)) (leaf 792339655980340863884071403552)) (.fork (leaf 437603017411) (leaf 128108474425541))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 3 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 132506252353741)) (leaf 58186665)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 54499815)) (leaf 54431396159491))) (.fork (.fork (.fork (leaf 455724622579) (leaf 130306155323469)) (leaf 4210959)) (.fork (leaf 110511187435657) (leaf 4571551)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 124807791796355)) (leaf 70926621139049)) (.fork (leaf 4292907) (leaf 4506023))) (.fork (.fork (.fork (leaf 4571523) (leaf 86322064891931)) (leaf 970605442699177659059233914888)) (.fork (leaf 101715094462601) (leaf 112705109844037))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 16084238292916330507)) (leaf 58384717)) (.fork (leaf 106115691372719) (leaf 96217938927759))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 577)) (leaf 123709890928845)) (.fork (leaf 101716972740661) (leaf 4587991)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 66524279136309)) (leaf 4358525)) (.fork (leaf 4235779) (leaf 66526963769431))) (.fork (.fork (.fork (leaf 66526426882073) (leaf 125909316690019)) (leaf 435857973953)) (.fork (leaf 54532587) (leaf 4292961))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 4407683)) (leaf 124801482793059)) (.fork (.fork (leaf 107211712913411) (leaf 4309321)) (leaf 123705863905425))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 4555237)) (leaf 445254361817)) (.fork (leaf 137997098901619) (leaf 139105066262651)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 451026428647)) (leaf 57730333810761)) (.fork (leaf 1168683104938148213610415063128) (leaf 4440451))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 121510330736797)) (leaf 846815668756404478836625424406)) (.fork (leaf 593) (leaf 139104933028021))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 123709085573325)) (leaf 46732801122309)) (.fork (.fork (leaf 851768033450251791294590943256) (leaf 4489665)) (leaf 467805692693))) (.fork (.fork (.fork (leaf 51809779796) (leaf 4538775)) (leaf 95115071070253)) (.fork (leaf 136901614297269) (leaf 767577834835439091427274178582)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 76424849481731)) (leaf 46843117578)) (.fork (leaf 4325729) (leaf 133))) (.fork (.fork (.fork (leaf 134702591025205) (leaf 4465183)) (leaf 4268551)) (.fork (leaf 4391241) (leaf 112706183602245))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 42280214599)) (leaf 1183547452611514839355532492894)) (.fork (.fork (leaf 4292909) (leaf 85218258296859)) (leaf 4325717))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 4424089)) (leaf 99513654485013)) (.fork (leaf 4292913) (leaf 4342033)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 109411541508227)) (leaf 693292364427837485998026178568)) (.fork (leaf 4522451) (leaf 53401953))) (.fork (.fork (.fork (leaf 450892194535) (leaf 124806046703747)) (leaf 89620063739907)) (.fork (leaf 52883652708) (leaf 4243797))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 441898509007)) (leaf 134705812644067)) (.fork (leaf 132506789404841) (leaf 693292364427729395758477246472))) (.fork (.fork (.fork (leaf 4325659) (leaf 990414902064898750246649167888)) (leaf 70926889394241)) (.fork (leaf 46734143692805) (leaf 1242968575345848894931856703606)))) (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 119311307448473)) (leaf 53330676293649)) (.fork (leaf 128106594902153) (leaf 4538847))) (.fork (.fork (.fork (leaf 4424109) (leaf 70927023824991)) (leaf 56351433)) (.fork (leaf 24740152582149) (leaf 4571565))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103, 127, 79, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 23 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 1138976170883411369896697168012)) (leaf 68726792233005)) (.fork (.fork (leaf 57465681) (leaf 4571567)) (leaf 43488321625))) (.fork (.fork (.fork (leaf 460020114175) (leaf 4440571)) (leaf 140200686117039)) (.fork (leaf 4325697) (leaf 4243813)))) (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 47830836387863)) (leaf 66526426865737)) (.fork (leaf 57662313) (leaf 106113677893785))) (.fork (.fork (.fork (leaf 476933612333) (leaf 117110136348821)) (leaf 4456865)) (.fork (leaf 55530505150469) (leaf 29140078338053))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 4522393)) (leaf 52229017165851)) (.fork (.fork (leaf 53330676293661) (leaf 109410601984131)) (leaf 139103053717709))) (.fork (.fork (.fork (leaf 4358521) (leaf 70927023808609)) (leaf 1049843277800734667185996464168)) (.fork (leaf 140204578824383) (leaf 4440549)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 45099130993)) (leaf 955748349207967563039883952259)) (.fork (leaf 57105189) (leaf 4571545))) (.fork (.fork (.fork (leaf 4391269) (leaf 69827109511223)) (leaf 4301323)) (.fork (leaf 57449295) (leaf 123709890863261))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 26 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119307817394327) (leaf 1158785629216065251710269030484)) (leaf 4407703)) (.fork (.fork (leaf 58384665) (leaf 7129)) (leaf 4309291))) (.fork (.fork (.fork (leaf 53598585) (leaf 62126769446957)) (leaf 111610833232003)) (.fork (leaf 1228113899115946189564484649072) (leaf 1129071441200555326253214793800)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 85222151577731)) (leaf 4555181)) (.fork (leaf 58384725) (leaf 70927023825007))) (.fork (.fork (.fork (leaf 48453926946) (leaf 4366867)) (leaf 470758843163)) (.fork (leaf 473846227747) (leaf 132506252353681))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456847) (leaf 101717107974297)) (leaf 70926889607285)) (.fork (leaf 44535388905489) (leaf 66528440164439))) (.fork (.fork (.fork (leaf 4407727) (leaf 112706183602251)) (leaf 112707257376845)) (.fork (leaf 56908557) (leaf 1010224359954776731096469012504)))) (.fork (.fork (.fork (.fork (leaf 57731273482311) (leaf 4292897)) (leaf 454248047345)) (.fork (leaf 53823291506) (leaf 106115288703145))) (.fork (.fork (.fork (leaf 44964896879) (leaf 836910939368709853920291733522)) (leaf 1064700371882249584611865968782)) (.fork (leaf 4227373) (leaf 1143923699357457876775989264462))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 11 true (by decide)),(limitC h true)⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 2 (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 4292929)) (leaf 4407759)) (.fork (.fork (leaf 56548065) (leaf 4260113)) (leaf 52228882915351))) (.fork (.fork (.fork (leaf 4538837) (leaf 767577834835439091427274276902)) (leaf 4399639)) (.fork (leaf 1158785629363652716749034520660) (leaf 437737251523)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 841863304062557166928214507588)) (leaf 123710025179297)) (.fork (leaf 464852542219) (leaf 47245819920))) (.fork (.fork (.fork (leaf 53926305) (leaf 112707257475149)) (leaf 455590388467)) (.fork (leaf 4432411) (leaf 99513654517813))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 127004935774343)) (leaf 132505178546321)) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 841863304062557166928214392852)) (leaf 1010224360840251973481186525208))) (.fork (.fork (.fork (leaf 42145980485) (leaf 827006209981051255601953849414)) (leaf 4555235)) (.fork (leaf 56628540153895) (leaf 57252663)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 53286355050)) (leaf 58384685)) (.fork (leaf 1143928535577249675705230868558) (leaf 114912858316945))) (.fork (.fork (.fork (leaf 112706183635021) (leaf 464584073995)) (leaf 55433817)) (.fork (leaf 4309265) (leaf 48933972287513))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(incC true 4 8 5 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 80] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72022508068867) (leaf 53332555735117)) (leaf 4506061)) (.fork (.fork (leaf 4473317) (leaf 871577492225609516479219892256)) (leaf 125907840344261))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 2163392811492445440261135065858036871672676356)) (leaf 30238650343447)) (.fork (leaf 138004481728715) (leaf 4505999)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 4440477)) (leaf 35737953542169)) (.fork (leaf 99516339658901) (leaf 1228113899115955196763739390064))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 693292363247137775041065943048)) (leaf 463241732871)) (.fork (leaf 635) (leaf 70926889607277))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 39058595863)) (leaf 53332690001951)) (.fork (leaf 647) (leaf 43432789794823))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 1247920940039705221737177874552)) (leaf 56138415)) (.fork (leaf 4424105) (leaf 4260121)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 14844950634499)) (leaf 4456879)) (.fork (leaf 88521223381137) (leaf 57826173))) (.fork (.fork (.fork (leaf 118208171532423) (leaf 110512261243017)) (leaf 4506063)) (.fork (leaf 139103053652125) (leaf 66527500738633))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [9, 33, 65] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 119310501748873)) (leaf 4538839)) (.fork (.fork (leaf 4424177) (leaf 1228113899115955198962762645616)) (leaf 4522391))) (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 4325753)) (leaf 461765157637)) (.fork (leaf 464449839883) (leaf 466194883345)))) (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 88521223397525)) (leaf 57088803)) (.fork (leaf 136905641205941) (leaf 4424141))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 125908377215173)) (leaf 53331750412365)) (.fork (leaf 4243835) (leaf 43354087511))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 4227401)) (leaf 68725718556749)) (.fork (.fork (leaf 92918464454791) (leaf 585)) (leaf 69825498701855))) (.fork (.fork (.fork (leaf 4260137) (leaf 53332287348821)) (leaf 4391251)) (.fork (leaf 58399683) (leaf 4243757)))) (.fork (.fork (.fork (.fork (leaf 66528440279127) (leaf 136904835670185)) (leaf 53332555767885)) (.fork (leaf 112707257344069) (leaf 4276553))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 53762445)) (leaf 54680061)) (.fork (leaf 68727329169461) (leaf 452637237995))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 100, 108] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 54, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 72019286777859)) (leaf 105015105904807)) (.fork (.fork (leaf 54663675) (leaf 931005867666333557036501762104)) (leaf 990414902064898750246649135120))) (.fork (.fork (.fork (leaf 42817151055) (leaf 21442020302851)) (leaf 653)) (.fork (leaf 121509793800269) (leaf 136904298930389)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 50064736314)) (leaf 58006419)) (.fork (leaf 1247920940039705221736103870584) (leaf 72022508003331))) (.fork (.fork (.fork (leaf 4440523) (leaf 1010224360840251973481320742936)) (leaf 4456945)) (.fork (leaf 871577492225609516479488393248) (leaf 47782756376))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 55974555)) (leaf 95111849811981)) (.fork (leaf 113811198697607) (leaf 475322802985))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 4563499)) (leaf 18144022437905)) (.fork (leaf 4538827) (leaf 120406925860891)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 970595771292620742025836265480)) (leaf 47833655336967)) (.fork (leaf 693292364427837485998026178580) (leaf 136904835899593))) (.fork (.fork (.fork (leaf 136901614280873) (leaf 737863646672391243276268879882)) (leaf 121510062301261)) (.fork (leaf 72019286728707) (leaf 96216999387271))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 33, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 56695539)) (leaf 96217938911367)) (.fork (.fork (leaf 130307497500845) (leaf 87421711769627)) (leaf 99513654550581))) (.fork (.fork (.fork (leaf 4522401) (leaf 42334217674757)) (leaf 931005867666333555936184696888)) (.fork (leaf 130303739076653) (leaf 4456873)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 1049828770395719859609753681960)) (leaf 45501833335)) (.fork (leaf 34636696870935) (leaf 56711925))) (.fork (.fork (.fork (leaf 43756789853) (leaf 53025075)) (leaf 69827243728959)) (.fork (leaf 121506572230797) (leaf 4440499))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 53331750363153)) (leaf 54876693)) (.fork (.fork (leaf 4227457) (leaf 4456849)) (leaf 698225385127853240133640929290))) (.fork (.fork (.fork (leaf 4588005) (leaf 649)) (leaf 4325755)) (.fork (leaf 112711552868493) (leaf 53188935)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 1257824460501553204927940493436)) (leaf 4276521)) (.fork (leaf 113809185431687) (leaf 131405532487823))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 4506057)) (leaf 56630151028807)) (.fork (leaf 86322065793051) (leaf 467671458581))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 53385567)) (leaf 53778831)) (.fork (.fork (leaf 51407077454) (leaf 4342031)) (leaf 4538835))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 673482905652448238364382052364)) (leaf 52231030431771)) (.fork (leaf 76425118900227) (leaf 792339658304644129070137147424)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 35736342749209)) (leaf 1084509830362490931464203714614)) (.fork (leaf 117111747322053) (leaf 66528306044981))) (.fork (.fork (.fork (leaf 4342099) (leaf 4268551)) (leaf 139104127393965)) (.fork (leaf 455456154355) (leaf 95115071168557))))) (.fork (.fork (.fork (.fork (.fork (leaf 4391253) (leaf 1030033819615609698665949691936)) (leaf 55253571)) (.fork (leaf 457201197817) (leaf 1005262323854377006304043515926))) (.fork (.fork (.fork (leaf 4456857) (leaf 4358443)) (leaf 132506789159081)) (.fork (leaf 935920755438411884356153589818) (leaf 476665144109)))) (.fork (.fork (.fork (.fork (leaf 123709890928797) (leaf 4211019)) (leaf 822024830477183337389646970892)) (.fork (leaf 69827109511271) (leaf 442032743119))) (.fork (.fork (.fork (leaf 69827243728991) (leaf 118207768879239)) (leaf 113811198828687)) (.fork (leaf 615) (leaf 693292364427837482149534138376))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(monoC true 4 2 (by decide))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 123708011454623)) (leaf 1010224360840251973481320841240)) (.fork (.fork (leaf 4325683) (leaf 89619258433539)) (leaf 827006209390692394298373619726))) (.fork (.fork (.fork (leaf 673) (leaf 114912724066501)) (leaf 1188499817268446144018875940960)) (.fork (leaf 4358441) (leaf 4424081)))) (.fork (.fork (.fork (.fork (leaf 112706183602189) (leaf 881482221023039860632889884708)) (leaf 123710025179351)) (.fork (leaf 575) (leaf 99513654485043))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 5021876)) (leaf 74225826193411)) (.fork (leaf 4506001) (leaf 66528440148023))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 140200686117023)) (leaf 132507192058031)) (.fork (.fork (leaf 21441483431939) (leaf 56924943)) (leaf 18143888220177))) (.fork (.fork (.fork (leaf 4489723) (leaf 15971647750865510403)) (leaf 841863303177095435342177665044)) (.fork (leaf 16079734143533146123) (leaf 4555189)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 140204444672215)) (leaf 45631544647683)) (.fork (leaf 66526426865689) (leaf 4227345))) (.fork (.fork (.fork (leaf 4506083) (leaf 57629541)) (leaf 4407803)) (.fork (leaf 80823433846787) (leaf 432904823479))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 56629748359175)) (leaf 668530540958600925356459376646)) (.fork (.fork (leaf 130303739125805) (leaf 1262776220732490710621275799678)) (leaf 58384727))) (.fork (.fork (.fork (leaf 52232104534087) (leaf 16084304263614980227)) (leaf 134705544077493)) (.fork (leaf 4506031) (leaf 139104127590573)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 40266702889)) (leaf 4587989)) (.fork (leaf 140204578660475) (leaf 42414448713))) (.fork (.fork (.fork (leaf 129207851573347) (leaf 123710025113807)) (leaf 4358451)) (.fork (leaf 4424149) (leaf 58384719))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 43891023967)) (leaf 57731273482279)) (.fork (leaf 58203051) (leaf 122610110881943))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 1109271653573455062323789299776)) (leaf 4227333)) (.fork (leaf 4424129) (leaf 5014111)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 123705863954585)) (leaf 110512261111943)) (.fork (leaf 641) (leaf 44025258081))) (.fork (.fork (.fork (leaf 44535523156041) (leaf 130304812884013)) (leaf 119311441764553)) (.fork (leaf 56631493189671) (leaf 4571553))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 51, 3] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(endC h 42 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131404458746023) (leaf 54712833)) (leaf 53331750395977)) (.fork (.fork (leaf 1104319288916514748262704726078) (leaf 1188490447982663666200514658400)) (leaf 1109271653573446052925511303232))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 53221707)) (leaf 136905372803301)) (.fork (leaf 52212482138) (leaf 4391245)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 119311441764563)) (leaf 443509318355)) (.fork (leaf 127008828317795) (leaf 4374825))) (.fork (.fork (.fork (leaf 38790127635) (leaf 1064700371882249584611597336622)) (leaf 31339772813337)) (.fork (leaf 48933703852101) (leaf 17044242358287))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 48934106603545)) (leaf 48934106603603)) (.fork (.fork (leaf 461496689413) (leaf 4473257)) (leaf 4342113))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 123708011454617)) (leaf 452368769771)) (.fork (leaf 99517816021045) (leaf 1064700371882249584611865968686)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 55630449)) (leaf 4522491)) (.fork (leaf 124805644050563) (leaf 4522487))) (.fork (.fork (.fork (leaf 57056031) (leaf 47380054034)) (leaf 767577834835439091427274276886)) (.fork (leaf 792339658304644129070137081888) (leaf 85218258280459))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 119] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 8 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 24 6 (by decide)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70927023824959) (leaf 4489647)) (leaf 827006209981051255601953816590)) (.fork (.fork (leaf 42334217707533) (leaf 4587999)) (leaf 117110136316053))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 445120127705)) (leaf 42336097181701)) (.fork (leaf 1188499817268455153417153937504) (leaf 4260217)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 4243717)) (leaf 114912455172233)) (.fork (leaf 53332689936415) (leaf 757673105447744466510940487698))) (.fork (.fork (.fork (leaf 122) (leaf 643)) (leaf 125909315919971)) (.fork (leaf 123710025162959) (leaf 65428391780451))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 4473305)) (leaf 965653078595662189055595044870)) (.fork (leaf 53795217) (leaf 43085619283))) (.fork (.fork (.fork (leaf 4325695) (leaf 58384737)) (leaf 871577492225609516479488393296)) (.fork (leaf 130) (leaf 54628696190)))) (.fork (.fork (.fork (.fork (leaf 4489629) (leaf 46574649350)) (leaf 123709622509769)) (.fork (leaf 99509359501333) (leaf 39192829977))) (.fork (.fork (.fork (leaf 17043571204103) (leaf 713101823203226734181224775704)) (leaf 476799378221)) (.fork (leaf 114912724033613) (leaf 455858856691))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 5 (by decide)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 3 (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 32, 48, 80] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 66524816023605)) (leaf 35737416605737)) (.fork (.fork (leaf 53565813) (leaf 4292941)) (leaf 15976151900248694787))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 123709085556937)) (leaf 4473241)) (.fork (leaf 4456905) (leaf 121506840682651)))) (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 140203773255855)) (leaf 4522397)) (.fork (leaf 827006209980988204657079271438) (leaf 53746059))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 68727732084829)) (leaf 54122937)) (.fork (leaf 95111849844781) (leaf 4473271))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 4374811)) (leaf 4407731)) (.fork (.fork (leaf 767577834835412069279418597398) (leaf 103916265447477)) (leaf 4424117))) (.fork (.fork (.fork (leaf 54696447) (leaf 58219437)) (leaf 55056939)) (.fork (leaf 100617059360903) (leaf 95119232573485)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 1163730740281207899548793618518)) (leaf 123705863954577)) (.fork (leaf 53330676293663) (leaf 18143888236557))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 4456841)) (leaf 4522465)) (.fork (leaf 121509793341517) (leaf 116008879808643))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(monoC true 8 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(monoC true 30 11 (by decide))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 137997233135739)) (leaf 4301323)) (.fork (.fork (leaf 4538767) (leaf 732911281978543932467369508872)) (leaf 127008828055651))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 67627817787491)) (leaf 101717107974313)) (.fork (leaf 437334549187) (leaf 470624609051)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 65427989127267)) (leaf 53331750412361)) (.fork (leaf 137997233119323) (leaf 58384695))) (.fork (.fork (.fork (leaf 52228882915343) (leaf 812149115899509319876720754696)) (leaf 53582199)) (.fork (leaf 101716973658265) (leaf 140203907735759))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 132506789388489)) (leaf 98)) (.fork (leaf 70927023349823) (leaf 124805778268291))) (.fork (.fork (.fork (leaf 114912723574861) (leaf 99509359386645)) (leaf 91819355463811)) (.fork (leaf 83022322917507) (leaf 950815326183454880137596502112)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 140202833862863)) (leaf 51944013910)) (.fork (leaf 4489725) (leaf 140204578693311))) (.fork (.fork (.fork (leaf 136905372803241) (leaf 54843921)) (leaf 35736342700049)) (.fork (leaf 732911281978543928618877485064) (leaf 679))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 4424137)) (leaf 5014110)) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 132507057823917)) (leaf 38655893521))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 454113813233)) (leaf 114912858317001)) (.fork (leaf 58384693) (leaf 4522489)))) (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 4473337)) (leaf 56171187)) (.fork (leaf 4530727) (leaf 4473289))) (.fork (.fork (.fork (leaf 70925010280529) (leaf 4505991)) (leaf 4473301)) (.fork (leaf 138003407855771) (leaf 123708011454621))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 931005867666333557035696324664)) (leaf 129208120270947)) (.fork (.fork (leaf 123709622509781) (leaf 4407779)) (leaf 66526963769417))) (.fork (.fork (.fork (leaf 56630687899719) (leaf 457335431929)) (leaf 1153833264669796396540917596242)) (.fork (leaf 655) (leaf 84122371432583)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 4489645)) (leaf 4588001)) (.fork (leaf 45636067449) (leaf 1188499817268455153417690808416))) (.fork (.fork (.fork (leaf 40132468775) (leaf 18144022454287)) (leaf 4211047)) (.fork (leaf 132507057627309) (leaf 4538781))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 92919001391241)) (leaf 4505993)) (.fork (.fork (leaf 4243837) (leaf 136904835899561)) (leaf 742796666782183246296282071052))) (.fork (.fork (.fork (leaf 470893077275) (leaf 461630923525)) (leaf 4596271)) (.fork (leaf 123709622509721) (leaf 734096635537178628)))) (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 52642485)) (leaf 43432789811215)) (.fork (leaf 70926889607261) (leaf 713101823203226734181224775696))) (.fork (.fork (.fork (leaf 4374827) (leaf 58039191)) (leaf 1129071441495734758279361364040)) (.fork (leaf 100615985488007) (leaf 140204578791547))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 30239321546759)) (leaf 98416693764227)) (.fork (leaf 4473239) (leaf 57731139051561))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 55040553)) (leaf 85218258313243)) (.fork (leaf 55073325) (leaf 125906229502117)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 107212249784323)) (leaf 67627683438675)) (.fork (leaf 439213826761) (leaf 112711552966797))) (.fork (.fork (.fork (leaf 4440533) (leaf 135805726941411)) (leaf 673482905652448238364382052360)) (.fork (leaf 4522421) (leaf 4465183))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 8, 32, 48, 80] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 4555249)) (leaf 812149115899509316028228730888)) (.fork (.fork (leaf 67626206978075) (leaf 99517815234611)) (leaf 85221614641283))) (.fork (.fork (.fork (leaf 4227425) (leaf 4358445)) (leaf 124802288115811)) (.fork (leaf 129207986053219) (leaf 1193447346517305449837751713954)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 1109252612881106658073752371264)) (leaf 4588031)) (.fork (leaf 4473267) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 48934106603593) (leaf 4440501)) (leaf 473980461859)) (.fork (leaf 4473315) (leaf 4538829))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 673482904471784551806394269704)) (leaf 4587977)) (.fork (.fork (leaf 105014032031895) (leaf 112705378295877)) (leaf 53002939))) (.fork (.fork (.fork (leaf 58384681) (leaf 4342041)) (leaf 250)) (.fork (leaf 70927023611969) (leaf 55417431)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 443375084243)) (leaf 120407194820635)) (.fork (leaf 4374789) (leaf 56498907))) (.fork (.fork (.fork (leaf 49796268086) (leaf 123705863938201)) (leaf 72018749874179)) (.fork (leaf 123709622493385) (leaf 4407687))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(incC true 2 4 1 (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 4391293)) (leaf 457066963705)) (.fork (.fork (leaf 72022507954179) (leaf 53332287348761)) (leaf 1247920940039705221737177612408))) (.fork (.fork (.fork (leaf 4325665) (leaf 136903762043093)) (leaf 53942691)) (.fork (leaf 4407711) (leaf 817101480593356630685620125706)))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 55237185)) (leaf 4440573)) (.fork (leaf 44) (leaf 100615582834823))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 443777786579)) (leaf 67626341195803)) (.fork (leaf 1059748007188411278803332268172) (leaf 4211027))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 70925010280481)) (leaf 124808194449539)) (.fork (leaf 100617059377319) (leaf 4522493))) (.fork (.fork (.fork (leaf 851768032564776548909739212824) (leaf 56875785)) (leaf 4424093)) (.fork (leaf 30238247673863) (leaf 56335047)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 4489713)) (leaf 629)) (.fork (leaf 1005271995260933923337441165334) (leaf 871577492225609515379708264480))) (.fork (.fork (.fork (leaf 35738356211743) (leaf 58384705)) (leaf 35737416605713)) (.fork (leaf 940910596906454227163330347068) (leaf 70926621139033))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 64, 16] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 44] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 127008962797667)) (leaf 70926621122649)) (.fork (.fork (leaf 4374801) (leaf 1105924)) (leaf 132507191861423))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 92919001325703)) (leaf 85214231765019)) (.fork (leaf 70927023825015) (leaf 70925010083873)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 139105067032699)) (leaf 87420906365063)) (.fork (leaf 99515801968661) (leaf 4358465))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 88521357615247)) (leaf 1084509830362490931463398277174)) (.fork (leaf 85214231748619) (leaf 4505987))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 478275953455)) (leaf 137997233119347)) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 4555257)) (leaf 460288582399))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 139104664461493)) (leaf 4571537)) (.fork (leaf 473577759523) (leaf 12645390409731)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 118209782145159)) (leaf 72022507970563)) (.fork (leaf 136905775308983) (leaf 931005867666333557036501631032))) (.fork (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 29139004465157)) (leaf 41877512257)) (.fork (leaf 80814775779332) (leaf 136905775325399))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(incC true 19 38 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 1025081454921766890906921844766)) (leaf 66528440279095)) (.fork (.fork (leaf 453979579121) (leaf 657)) (leaf 130307497681093))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 123709622460577)) (leaf 1109271653573455062324326301760)) (.fork (leaf 4538777) (leaf 732911281978507899821858521096)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 57072417)) (leaf 140202833862815)) (.fork (leaf 1079557465668652625655670014100) (leaf 4555183))) (.fork (.fork (.fork (leaf 58384741) (leaf 119311441272983)) (leaf 14844816416771)) (.fork (leaf 35737953558581) (leaf 124808731320451))))) (.fork (.fork (.fork (.fork (.fork (leaf 65427854876711) (leaf 762606125262424593148619816980)) (leaf 139103322218701)) (.fork (leaf 4571529) (leaf 106115691389111))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 1049843277800703140339202981928)) (leaf 136901614280857)) (.fork (leaf 58384761) (leaf 66527500509225)))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 127008827564131)) (leaf 752720740753933180650568089616)) (.fork (leaf 57613155) (leaf 134702322573365))) (.fork (.fork (.fork (leaf 55614063) (leaf 437468783299)) (leaf 96218610196615)) (.fork (leaf 434515632827) (leaf 48934106505287))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 98] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [108, 104, 80] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 24 [23, 20, 32, 8, 56, 88] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 16 6 (by decide)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 53614971)) (leaf 950815326183454880137596502080)) (.fork (.fork (leaf 88521357598865) (leaf 57432909)) (leaf 55827081))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 72019286745091)) (leaf 673482905652376172523805573128)) (.fork (leaf 29138736029701) (leaf 4456897)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 466060649233)) (leaf 4309253)) (.fork (leaf 106113677861009) (leaf 69827109511255))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 65427854876743)) (leaf 140204444672231)) (.fork (leaf 4555201) (leaf 4538761))))) (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 138004750229731)) (leaf 99509627953173)) (.fork (.fork (leaf 53205321) (leaf 138003542139035)) (leaf 5021748))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 140204578889967)) (leaf 4456953)) (.fork (leaf 53332287348809) (leaf 886434585716887172541300916262)))) (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 56154801)) (leaf 136904298930377)) (.fork (leaf 4571549) (leaf 138004481728683))) (.fork (.fork (.fork (leaf 4571585) (leaf 4440525)) (leaf 732911280207620468745741565960)) (.fork (leaf 1228113899115955198964373258352) (leaf 134702322327605))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)) (by decide +kernel)),(monoC true 5 5 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 32, 128] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩,(monoC true 17 8 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 4555259)) (leaf 54494462076)) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 127005338427527)) (leaf 55024167))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 851768033450251791294591041560)) (leaf 4456927)) (.fork (leaf 68727597867061) (leaf 89619526868995)))) (.fork (.fork (.fork (.fork (leaf 787387293610796814962434359326) (leaf 4588003)) (leaf 107211175518211)) (.fork (leaf 1049843277800734667185862017064) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 106115557138605)) (leaf 106113677910169)) (.fork (leaf 665) (leaf 54893079))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 4260111)) (leaf 4440531)) (.fork (leaf 444985893593) (leaf 4243715))) (.fork (.fork (.fork (leaf 57285435) (leaf 34636696870927)) (leaf 112713566560333)) (.fork (leaf 88521223397517) (leaf 812149115899473287231209766920)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 438945358537)) (leaf 87421443301511)) (.fork (leaf 127007083520135) (leaf 55990941))) (.fork (.fork (.fork (leaf 871577491081897872010833952800) (leaf 137997098901595)) (leaf 57269049)) (.fork (leaf 138004481663099) (leaf 54155709))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 60, 12, 108] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 33, 65, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 4456895)) (leaf 54303183)) (.fork (.fork (leaf 120407060602907) (leaf 56515293)) (leaf 4538755))) (.fork (.fork (.fork (leaf 4506029) (leaf 625)) (leaf 58383297)) (.fork (leaf 4588027) (leaf 58384765)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 26)) (leaf 69823350956063)) (.fork (leaf 140203907735727) (leaf 46732801155093))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 35736342732825)) (leaf 57731273269289)) (.fork (leaf 48934106505241) (leaf 38521659407))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 4456951)) (leaf 4210987)) (.fork (.fork (leaf 4210971) (leaf 140204577906811)) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 55450203) (leaf 85221748859011)) (leaf 4596271)) (.fork (leaf 53959077) (leaf 4334095)))) (.fork (.fork (.fork (.fork (leaf 125909316427875) (leaf 4522453)) (leaf 114912724066449)) (.fork (leaf 443643552467) (leaf 54483429))) (.fork (.fork (.fork (leaf 109411004637315) (leaf 140203907735783)) (leaf 4506085)) (.fork (leaf 56531679) (leaf 4342021))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 67627683438643)) (leaf 29140078370853)) (.fork (.fork (leaf 47834058006599) (leaf 106115288703129)) (leaf 18144022437911))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 140200686117047)) (leaf 56892171)) (.fork (leaf 4260169) (leaf 4456929)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 112705378295821)) (leaf 639)) (.fork (leaf 50601672770) (leaf 4243789))) (.fork (.fork (.fork (leaf 4424185) (leaf 4555261)) (leaf 87421577486363)) (.fork (leaf 135801968320663) (leaf 4473299))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 57809787)) (leaf 134702322458677)) (.fork (leaf 4522423) (leaf 55777923))) (.fork (.fork (.fork (leaf 56367819) (leaf 137996964618331)) (leaf 119309428007063)) (.fork (leaf 4497955) (leaf 96218744414351)))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 87421577420827)) (leaf 122608365592731)) (.fork (leaf 4588017) (leaf 56627600613383))) (.fork (.fork (.fork (leaf 66527500754985) (leaf 633)) (leaf 54335955)) (.fork (leaf 767577834835439090877182820374) (leaf 118210990497927))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [83, 75, 123] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 92, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 3, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 123709622395033)) (leaf 139100905971885)) (.fork (.fork (leaf 123709622493337) (leaf 1129071441495734758279226654792)) (leaf 136905641074869))) (.fork (.fork (.fork (leaf 54139323) (leaf 43435608825863)) (leaf 985462536780692576485103419406)) (.fork (leaf 123709085556881) (leaf 451160662759)))) (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 990405230067978467210733617168)) (leaf 70926620958785)) (.fork (leaf 99509896388629) (leaf 136903761928345))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 34638307581975)) (leaf 4440493)) (.fork (leaf 101716973494325) (leaf 827006209981051255601953849358))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325721) (leaf 124801482776643)) (leaf 464718308107)) (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 47832447000599)) (leaf 112705109794829))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 136904835915945)) (leaf 139105067163771)) (.fork (leaf 132506789388457) (leaf 41743278143)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 57990033)) (leaf 4407743)) (.fork (leaf 56187573) (leaf 140200551833775))) (.fork (.fork (.fork (leaf 4538769) (leaf 99509896421429)) (leaf 4309293)) (.fork (leaf 1129071441495703231432567619656) (leaf 53328528793617))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 11] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 33, 113] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 135805324288227)) (leaf 645)) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 70926889590881)) (leaf 172))) (.fork (.fork (.fork (leaf 4506097) (leaf 53332287299657)) (leaf 579)) (.fork (leaf 4227417) (leaf 463107498759)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 139103322218709)) (leaf 69827243532351)) (.fork (leaf 95115071037453) (leaf 110512261177481))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 140204310323383)) (leaf 136903762026697)) (.fork (leaf 66527500755017) (leaf 226))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 95118293082253)) (leaf 44535388905541)) (.fork (leaf 4276505) (leaf 4235779))) (.fork (.fork (.fork (leaf 4325761) (leaf 46734412161093)) (leaf 53332287332425)) (.fork (leaf 48856629288) (leaf 54319569)))) (.fork (.fork (.fork (.fork (leaf 99516876496949) (leaf 67626072694811)) (leaf 436126442177)) (.fork (leaf 31339638497305) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 1158785629363652716749034913876)) (leaf 812149115899509319876720771140)) (.fork (leaf 55401045) (leaf 475188568873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [8] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(incC true 29 59 9 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 4309289)) (leaf 99517413531813)) (.fork (.fork (leaf 7194383321030331514884) (leaf 4407695)) (leaf 48185458718))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 53328528744465)) (leaf 55958169)) (.fork (leaf 631) (leaf 1228113899115955198964373520496)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 4358523)) (leaf 1143928535060736335292688089166)) (.fork (leaf 990414902064898750246514917392) (leaf 132505178579089))) (.fork (.fork (.fork (leaf 99513654485029) (leaf 53332287234073)) (leaf 123710025162911)) (.fork (leaf 136905372803273) (leaf 1134023806189564056888371396682))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 140204578824415)) (leaf 1247920940039705215139034103928)) (.fork (leaf 673482905652448238364382035976) (leaf 681))) (.fork (.fork (.fork (leaf 435992208065) (leaf 4571571)) (leaf 599)) (.fork (leaf 583) (leaf 26941055115281)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 43431850270727)) (leaf 1158785629363639204299945443412)) (.fork (leaf 58022805) (leaf 478410187567))) (.fork (.fork (.fork (leaf 643768717489364360317315907589) (leaf 4374849)) (leaf 110510650499207)) (.fork (leaf 4424161) (leaf 460154348287))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 58, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 70926620958809)) (leaf 123705863938193)) (.fork (.fork (leaf 4571573) (leaf 53975463)) (leaf 452771472107))) (.fork (.fork (.fork (leaf 4227393) (leaf 53331750395921)) (leaf 129207851311203)) (.fork (leaf 132505178595533) (leaf 1044890913106860332580175134758)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 66526963769429)) (leaf 439079592649)) (.fork (leaf 139103322218653) (leaf 136903762043081))) (.fork (.fork (.fork (leaf 4571561) (leaf 66524279119897)) (leaf 46440415236)) (.fork (leaf 970605443289509498214958530568) (leaf 50467438656))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 78624276406403)) (leaf 52822711)) (.fork (leaf 55528894341157) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 54352341) (leaf 72018481422339)) (leaf 671)) (.fork (leaf 4555177) (leaf 132506789404873)))) (.fork (.fork (.fork (.fork (leaf 467537224469) (leaf 4538849)) (leaf 4342043)) (.fork (leaf 136904298930329) (leaf 134702322065461))) (.fork (.fork (.fork (leaf 31339772813353) (leaf 112713163448397)) (leaf 4342019)) (.fork (leaf 1064700371365736244199323451438) (leaf 1084492905179650891422031331382))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(incC true 14 28 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2194478842b00f9305660a812898871ff457482b69883004461fc3770a0530066008bfd145200dc2c582df05d209b40c486df180d30ee60e852b10e227142d189fb181530f65e088d90d2a14dc61c85a9088230f45fe8a2918022edc136818918561b7c18e8c07089e0ba41b4858b051204cc0b38c3a987b0b7c1d48ae705d130ee3288c3098732edc2f38c32986f09e43c28ba51752230a61ac5e7177230ce3ea8c3195ca0ec2617ca6514d629bc538873298572ff45148b11161a09b40c486df180930b654e8c2d15362db45b88c2b0c3d30b65b789dc9857309c37a8247138a168c4fd4c2992c2184c14f4c27932a309c52f8a6111fa1344045847e984f2fec45980f90f9a022c47e8a6709a1309660e8c250a5627142d18871181627ec123808b16e21342612cc1d10e22a64611cb6d0c3d30763418203184320d41238995183e30845308a671839308661082c10eaa20d4191824713ba022c59c84d0984303e423f88b317f6297c47e8b31166613444ee864b06461d5260fca6314d2307650d8bfb11fa306e3e688b298330b7c1d48440982f299453587330351305621a8357021e1dbc51085c501b225cc07688a4982729945358a1b17f623f403188b30f9a30461fd84d0981b26346064c0f8c8e30363b684129817302c54b8b6f13b9302e5b6861e9813109c584877c980f2c2c5878c05884e2f943be4c0385d22c2c46c8be7084d30064d98bff92862ff6514834497f71b442df4bf98dc6152a5fbc3490a952fd642f854a97e7251c2a54bf1845e152a5f7c54b07ce06f25f6c54b055a06f25f5c54b0f6606f25f4c54b113606f25f3c54b0a9e06f25f2c54b070206f25f1c5b50c5d2f8610a862e97bf1cb43174bdd87a618ba5edc0590c5d2f66509862e97af1ebc363854a97ab1ebc19c854a97a71ebc423854a97a31ebc280854a979f27cc3d74bcd905e1eba5e5c63b0f5d2f263e087ae978f11c43d74bc58e161eba5e1c7af0a7e118a5e0c7af035a118a5dfc7af0c46118a5dec7af053a118a5ddc7af08a6118a5dcc7af01ae118a5dbc7af13c2118a5dac7af0616118a5d9c7af1036118a5d8c54b03aa03825d7c54b072603825d6c54b002e03825d5c54b148e03825d4c7af0f760df25d3c7af08d60df25d2c7af01ce0df25d1c7af11420df25d0c9a70c5d2e7e1d5862e973b18bc01d82aa973718bc4f682aa973318bc18a82aa972f18bc11682aa972b18bc3a182aa97270df405687ae97230df44d887ae971f0df433187ae971b0df416e87ae971713dc0704b8982ca03825c3c24b01c12e1604780e09707266c0704b81872a03825bfc70301c12df61b380e096f722140704b7981c2132c44b4b7781c223dc44b4b7581c216dc44b4b7381c2085c44b4b7181c20f5444b4b6f81c2016c44b4b6d81c2285444b4b6b81c21f0c1be4b6981c211cc1be4b6781c203ac1be4b6581c222a41be4b638de618ba5b0c3550c5d2d7e437862e96bb0df429480e096b70df40cb80e096b30df44ab80e096af0df430580e096ab03dc1be4b5391620df25a8c56306f92d3e0eb837c969b00641be4b4b94920df25a4c70106f92d1e1b1837c968b21fc1be4b4386fa04ec0004b4186fa23cc0004b3f86fa16c40004b3d86fa08440004b3b86fa1c9c0004b3986fa0f340004b3786fa01540004b3586fa28340004b3386fa1b040004b3186fa0cd40004b2f895e06f2596c59503792cae0fa81bc965300f40de4b2793e206f2592c6a903792c8e18d81bc9643260c0de4b1f856606f258ec7b903792c6e23481bc963306f452b854a962f06f4388854a962b0dd40de4b13837a25dc2a54b11837a0a8c2a54b0f837a116c2a54b0d837a279c2a54b0b837a0c442a54b09837a208c2a54b07837a20dc2314b05837a13cc2314b03837a248c2314b0188120aaa57fc09b05552bf632b82aa95f70fb42314af980f6118a57bc98708c52bd63de846295e711b42314af181d2118a577c8a308c52bb623188fb0f5d2bae23185bd0f5d2ba6231884f0f5d2b9e231850b0f5d2b9623184110f5d2b8e0de8135112d2b860de88ef112d2b7e0de85ab112d2b760de820b112d2b6e231862100012b6649482aa95af17ac1554ad58ebe0aaa569c40305552b4615580770c5d2b3e31982aa959b0aac157862e95970aac3da862e95930aac232862e958f0aac2a8862e958b0aac0e1862e95870aac1c1862e95830aac003862e957f0aac06d862e957b10dc1554abb8a6a225a55cc1a3112d2ade4b38896956b186444b4ab3852a225a558c79d112d2abe2248896955b033c44b4aab93a6225a554c6c3112d2a9e44b876501c12a9644b809901c12a8e44b89a101c12a8632a8896953f225c3ee80e0953b225c08380e09537225c2b980e09533225c1cd80e0952f225c01280e0952b225c51880e09527225c28d80e09523225c2668000951f225c09e8000951b225c47c80009517225c2dd8000951324541554a87847a0aaa542c3f105552a0e0008081112d2a060008641112d29fe492800094fb09340004a7b8eb6000253cc001094e0df253bc00111a20df253ac0010b1a0df2539c1ef000129c6000803906f929be00086a506f929b6000882506f929ae00084db06f929a6000890706f9299e00085cb06f92996000822b06f9298e00083e506f92986000807306f9297e000897f06f9) (ReplayFast.packedGroup 6 0x377446c4c078a2e10842fe885b180d37ae2528c05884217f442d8c049bd30a4c3354d9d994e36726f3ccfb0e55348669082e89bcb34841744de385ae1bd26d6cdad05d1378628284929ad31fcc39b4dc18dce37026b7cc3b1ade30846b487a49bbf0a4c4ea4ddd9a3a16a42fe8441094a1be26edc7230eb1376622085a89acb35944b94dd799a223526eac7f30b4935a66088d6906dd30466528c109ba7050c035893c981f33bc6074c0d93b2285a607c3f70ea2303c09b8c0c9ba32934600c2c91807059c6018c010511373e25f87a49b7b02e44328dbd118d373637387809b9710d41ab82d71b6736cc2fb4dc98dce0f5c6e3c5f1092537166c186929b8730cc443803e9b8309d403e4bff87522ffc05a4dbf92ca202a6dec5f11266124c0a886e71b7209d415a807c9b7714cc3644db993de32dc3534db78f4e20726dac9c50a56127449e8db380d622940a187c50a8611526d8c455028601aa6d7c39902d136b65f48bef084e306646c8bfd183216a26b3cd6704cd36ae5b58ba9175e07126d4c0ff12d5369e0b48399040936964b98da38ede03642e28a209b431f5429b4c03841204cc60184409b3f07c45cf4d9d80fe283c6c487489b3729945db8bb9056e06a42cc874b1ae536663138d9793c6089436b84171875365650d88fc9b27346c24e876f1442171406c897301da1d2c0fd85990bb211d43e283730a861e9c22a881d02860f84035817f0bee26ac16b80350dea10d44e281290b46302c48e8c1f13ba27ec1238d57184e0adc5328a1a9b23054403e89330856363e46388649b1b14cc0df4d8b98a633b463e8af394462bcc2e34d898fe60c0a6c3cd3d0e0d361667c853d0baa1d9a6c1c37711d53606260812e9ab32d846ac4d7f9a9a16926becca5037135ee1308d79914a072c3e288909ae735cc52f88fd08fe309424e876f1442171406c897301da22925adcb1707d52d5e6538bb9176e0db4383830113a220442c78c9716ae2d6c5cf4d778a922d241534d7582f22aac12f4d7397f622cc07c8c25093a1dbc51085c501b225cc07688a49ae330744ee4d6f938a14ac24e8d6d8ede229451080ed0b8a25cc06c4d6b966213426b4c2671acf28842e280d912e6359607688a49aab1f9412285fb16c2329c1a7869f1aaa06e269bcd3714b9358e68182b511e232840a74d6198922a24629853d188d35561bf8d55035d357e6a788ea9abb344c30d8a049823332444a4c1f94da304460f4c0b8d620f042d189c50dea302a6adc5fb1129356634f81ae9aaf2cdc59e8c269aab25940e74d5396c22f8c23d830f1011354667f8111140a186c11a4d4f86ee29726a6c7f3138d352e09784c10b8535260ed88b913a21cdc2864d478e1a35161cc84189a8725941c34d418a66156a69fc69f101134f63f981f29a771cdc47f89d112ca22e41c381db195e187269cc6931a6f0ddc0084d35871a13040054d3394ba34c61bb8a509a5f2d0459e89dd14da307c26883fb1816247437a8d2b0d6134b64fd89dc9a5727142d14c1d93f6091a61dc5831876232c0cc8c1c987730ec0d482471a532cd459d8c269867179c6194c0391b22f9c5f58c031a3a1df45848b0f1a4d300e37c84a504da17f416f83a91805349e21382e917fa349616f83a89a4734743be4d2184da0b7c1d48441079216a44e688d914822f9c68fc4a50bfa109a68eca290dbd2ff65fe818897ff2ffc0574d1b90e23072610c8e71841346636889389a2f197c1694d158fc61252689c10d119134462bf81e89a1f0e9c0184d0d94761bb2685c35310d9342629281949a0f25543044d0584f21e12681c42f017d34064de867c99ff0bb44004cfd896e049267dc3b9008533e64fb86ac99ef0c7c4184cf589d60562679c9170bb533c6120874e99df0fd40434ced81e622b2675c55f03a533a61c8801299cf291437e4ce586be21e2671c52f033933864b0861299bf0a343cb4cdd8a5a303266dc19b181933664ad8c0c99af183c6064cd5850a3032669c79118193346606840f0c5d333e60680a30c5d2e865d08c0c999b15ec6064ccb83ca3032664c3a31819331e0168c0c998b28dc6064cc38dd23032660c351181932fe4348c0c997b148c6064cbb8322303265cc2bb181932de60687c7181d32d66068477181d32ce60680ef181d32c660681d1181d32be606838f181d32b66068a43181d32ae60686fb181d32a6606835d181d329e60687730c5d3296606841f0c5d328e4c48c0c994318f46064c9f8572303264ec6d111c9326e36885a099331b441df4c978da213241be4c95878a303a649c049181d32465008c0e991f1ad46074c8d864e303a645cc0f00660aaa644cc0f0dde0aaa643c9bf181d321633f8c0e99070bbc6074c819006303a63fc4b9181d31f60938c0e98f723846074c798b3a303a63bc1ff181d31d61dd8c0e98e7303437f8c0e98e330341b08c0e98df21ec6074c6d981e14c46064c6b981e067c6064c69981e258c6064c67981e18546064c65981e0a3c6064c63981e1e646064c61981a111c6074c5f981e032c6064c5d981e273c6064c5b981e1a346064c59981e0bf46064c57981e282c6064c55981e09fc1554c53981e1e241554abd957a303a628cc0f05363032627c451181d31364ed8c0e98971a5c6074c49860e303a623c6d103bd311633b851f0af21dac12e88c702a2)) (q (ReplayFast.packedGroup 6 0x22940d48dcb1b2604a430f8ea50c8a28e467487cf03b62d7c34c4ec996da2d0c58684271d221d2c02086770a3e15e405086cb162222943be8ec91a3a25ac2fe84a51b693b265b98b7116de20541828a17063a1dac54d81a9118e187c43280b91b2537966818ba9174604e466b88289d671f942fd8e829bff2b9c6ff4e8399da32946708e83111d373e31f837298172b34563814b00e2314c5798c61188d3a765898b11161a3a726b7ccef12313756673825a9d732bac6298c631d7137f60a38dfd1baa0ca2577cd170a2a2bbc36d4d67966e286c53282b70b321d2c6738b350352359c6b7891b06dd3a860878ea106ae10d40948c0b123a2cd459d8b3f184e307c4ee824713f61a246e74ea18352127429589c518421a243d24c33968630bc15b8c3302422c3458887811d4230d4759877d1a3a2b9c6f24ea19d421b9a763cb8f171a078c66585489b2f03b46cb4dab9a0222746d54ec596c22f7434f81af06523b0e6df81ce9d831da465789a498732ba461c4ebf8ede28842e280d912e603b42ec89130f8a1efc2a18c7d1ba53af64fd85e09d770c0c5a54eb9911a31840e48c470a320b2a696ca6114da29dc54c8a1b1846309c2d1824716de34b2554c9b50e8a2b3a556c90109aa0b842118257103208840328aad15522a8275bc5c909a93ad667785dc9d473a8c48e4eb3986a2b9c72c4da5902a285a616cc2d114a36940874eb18ed6231a757cabd044d2ffe5ff82e89d5b333c64f8b630f92076a6c7c0b90ed6363a74cc69507ae17c424986e70f022fb45358a75056e04840d485d91ae61d2c2cc80b910ca231c3b58a1713b20c746168e9911493aae67e8ba5174e0b62754c4b118c219c2740cced1d0134fe5ee8d3e9d4f2a64611810f0ede28842e280d912e603b44524ea5808a13bc0af8c1f1d470f044ee4c398bce12141b480d3043205dc167802b0c0e23743fe8781056e1b9c61c8ea1892614dc2f8869507ad3a7e07c847f116623f452f8bfa9d3b3484708ce591a4530ce5a18bb9185e30c415b836902421e0437384930be20f5c34a844f0a6e0c745f78c32980f301c7084e9b8b3208ea602caeb19da314c5118145136a22f43848c4718da2232615c4a515ba2b845868b111856301433282a9016a32440e04e998f8a0b5c2a18db19b6217da5a5ccf9141e2d2c2d94c23938a1bd46114af399da2af45794dfd994e18e403f4e539ca637f461c4e97974233cc4454e95974e2e8c5f18649101134965898c2b1a4a0ba2749c1fb0bb13a4659b8d7303513a3e5d08cf3026225b2746c06f18c6214a604cbed17d22ff61368bfd1a3a30226d2c0ed1b493a2e6cc88a49d1313041c64e87852e1d72742cb91171e2cd45b88b6d0eba093c36a8cdf0a1d3a0e69b88949d0320cc6084e7f88be32c44bc4e7d99da20cc17c8e709ce733cc6448e729cf71fd431b811a9cf3002c149812f1cef344c5ee8297140939d66898bdd052e2812739c8b518fe1702738cca5112a34dc6144e6f9cc634e46144e6d99ce046a6b4cd6903e539ae48987be9cd309b43324e67831e21644bd4e6597421872731cba3174a084a730ccd108f62f8c46a4e5f8602294c5e24e5d82fe26aa72dccf3174214ea6e4c3771125310e18e8dd1043205dc167802b0c0e23746218781187a372272ccbe517d630662138c1905d1395e1ec87570611360e6c188929cab0e641954e5395ce0ba2728c17b1c69393e6798ba10a120a5c29d8a051c9b36040054d1b893a346c30f4e4b987e29426d6c0270c72283a6ffcae51bfd385e70b8b091a4138760c78e1c97df2fbc46c85a91b5a11026e9c4551ba60dba724c399017536b65f68dac9c8f328447886589b5b36b45848b0b0efa0ba468e8ddd875209b416f4dad9bba36b2722c8f11b79390e64a8a589c7f145c71f4d899b12271a720c4a5084238fe2fe885b181136d65738ae51b6938f63b581089c770b840048b149c7322ec29b4e35974238d271bcbd317ae17a271accf30b4e222a707c06d1c1d385e7088441079216a44e688d91c2e0ba2719c6391b3930c65dc8c03186138c66818a589c5f14cc0e34e2d89d21efa707cca50c3615d4707804a9c5730e429b4e299a2a1dc2713c5f10fbe08d26eccdd911b1389645287c50a85388e05a842717fa19926ceccd50dca3672710c74d1971387e6a286849c3b0b9c02b4e1b8b260ddc0614e19986a14da70bca4117d63856252877d1c27216c2104e118a2e09b416f83a905d137fe2428c030bce0ec45da8dfe9bf334842f3848506d21a542278537063a22ec6fc87589be7340c6f94d998aba36626cbc1b11b2d3006600801a9877099c61d4dd19ba20a62601cc030ca1383e6af82a6980b145c6024df59bea233a706c9cd14820ba26dacbb717820ec446c82e901fe29043ac89cd0e45359e0fd85d908ea0dcc3d3881d07c214446b38db505ae1d2c2d18599056e355c60e8d2e9bf737ec5074e0b856e38262cc874a9c0f33445f18cdb11aa358c1718e0586ee164a701c8491c0313040014b279a1a1bac59381e69bff0ba446c8dfd875237626fdc44b1b1a25ea6fccbe917de109c17488d90bfa1c8c2528a41139937de432842a9bab37543a44df58efa216c3ba4df396062c140024df19942337404f831913ea37be6808daa9acf359c61d4ded86ee1a4a6eecb0f17d22fb45f784270efa) (ReplayFast.packedGroup 6 0x3b24000860306f93b2644b834d01c1304e070817306f935863bc89b5117a3582751ca6f14e23a8c6094c1794de29c460b4e539a2e0a9260fcd57048e2d0459e86b113f6247460f89dc97fb2f0446c8bfd05be394c29b8b431d221d2c02086770a3e15e405086cb1aae091c5b98bf10b9a0c04764831d060a25ac6da84a50cca276450b805d0ed609744638865017210ac0fd85d91c7e3b2c61288a50f8a150c22a814300d617dc0d482d71a5e27ec6e584bf03f6176445287c50a8611540a1806b0bee2d0c0d482d716da2cf45a08d930c3e34b45c0893d0ede28842e280d911221e4c1bd83ad06da333c7568d51152e33cc1148ba917463b4c4b68caf1962330c662867b198e33c41b787a5039602d429c8c0f043e31243fa8d07059a20a40a84ead83f6176445287c50a8611540a1806b170224f43b78a210b8a0364448879319e6204c1b6856b0d02333c769896d18e2330c6628cc70f4a02d41b78793199e2a8c5d28ba3166e09840e58ead193a32645af8cf9097a1f240ed8ca302a2324416685150db6343c3c685b309fa138a756cccf15462e945d18b630f92076c651815119220b3428a8d0f0ef601f44818728984b3b2c5a18e910e96010433b851f0af202843658b731d920c74182896b1b6a129471f837b13d608a43a08bc111b22ff416f8e530a6e276450b876b118e219405c81fb12261764084825d00ba19945f885cd060206dc10283df075a0de42b5893116da2cdc74f8c251aae091c5a08b3d0f7e3ab45a18e9103f6244c3df85d91b6a12945b68b371d3e30946ab824716822cf468e85fd084e22943e2854308aa050c0d4806b093a372c6c985f70252187c16b8ea51a5e27ec25f8ecf00463b52767c7c91b6a129468e85fd084e2ea45d18b011d9e2c8422281511da236e405a8d0719022bba756c77d114a1f142a18455028606a4035849d1b96364c2fb81290c3e0b5c7528d2f13f612fc75688a516863a4448987bf031a3b52756cead19023afc05a4ead892e32245518735116a1e946748eac981f2af4351814b10e60f8c2508c0e97032cdc74f8c25168612740d44d5198e21e4c6678ed29dab02d43e48ed11d7e3b546898ce9139610fc3d2869915ae2a1c7398ab7126a2f746a84ed59daa341c17f88410f4a138c45a8c4b11120b9276acd0d0da614344d68cff0f5208d434c84b309022b5c54389349d7f17643e2876f1442171406c889118e231f475f8c7f18ea32940f185490f4a072c17f8c9f139639fc1db840c9c7f38fc2104ecb999e2f045b98bf10b9a0c041b688d916863a443a580410cee147c2bc80a10d963b2418e830512d636d42528bfd0cca0b7c729853713b2285c3b588c710ca02e40fd8913110e00fc7658b7f1daa2e0468485d904ba10841bc8b6d166e3a7c6128d57048e2d0459e8ed9168602e40fd85d9166e3a7c6128d57048e2d0459e85171a3a27ac4be877d114a1f142a18455028606a4035849d1b96364c2fb81290c3e0b5c7528d2f13f612fc76b4ed98bfa109c584877d114a216c3e2822913d625f438b854308aa050c0d4806b093a372c6c985f70ede04a430f82d714423a9469785c513f6036425f88911db233cc769896d198a19ec66387a5039602d407d8539012a3aa276cc8a5191634243df82c31d9a1a6476c8ac716b632544c881509db317643e2876f1442171406c889100ca3afc63f8c750f4a072c1358e809d9b0b0c56b83dd15763b3276bc6451dae3b4c6628cc70f4a02d407d809507493b5e3228b431d2202e40fd89130e96010421587bf19120b0c24b83dd074a00bc39a8ad71a0e24bc67f8ebf0d3201f43578e6e9da733cc30e4ed59daa15c45178ed29dab109c2fe8d1d0efa25241a58ed38f7e02d4663861c9d973b2c5a18e910e96010433b851f0af202843658b731d920c741828bc111b22ff416f8e53110e00fc29b89d9142e1dac4638865017207ec48985d904ba25ac6da8665094a2fc42e68301075a0db46678d57048e2d0459e8ed316863a440fd89130bb236d42528421199e2db46ab824716822cf468e885b0bfa08a44be84270d1615c451788a50f7e02d43e28cc71da2150c30e845519d2031c3448143035201ac6e58d930bee04a430f82d71d4a34bc34c89fb127e12fc3d281031896079c55a86709da71df458489490696109c45280b50f7e17f43e28cc71da2145c2a1861d098a25f422a8ce9018e1a240a181a900d6372c2fb812905ae3a94697869913f624fc25f8b2702061e92765cb431d221d2c02086770a3e15e405086cb16e63b2418e8305178223645fe82df1ca6221c01f853713b2285c3b588c710ca02e412e896b1b6a12945f885cd06020eb43428ecb1da62d0c0fd85d91b6a12945b68d5716822cf45848427114a17f428b897d0352372c6c981290c3e3a943228ecd0d322d7c69f4ed38efa347476785fd1602109a69fcba7174634fa768cba9174605446518cd709bd3b3e2108ba91746347442d85fd0e2e109c6458b5b18e632540a88ca309bd3b363e7893f005d3b2e5a18e910e96010433b851f0af202843658b731d920c741828bc111b22ff416f8e53110e00fc29b89d9142e1dac4638865017207ec2ec825d12d636d42528bf10b9a0c041d6856b199e2db45518d5717522e8c5a08b3d0d1620e4262842702a217f46dc8ca30a2e3474683897d0efa))) (q (q (ReplayFast.packedGroup 6 0x5042ac8bc49c4305047104b9f828212a45cf502b8282296a814c1410d75409e26081cd178940962608117173d29d6260899314e9325e260879b192d408e2608880a0431304196501f89821a8280ec4c10e71406e2608432a033130421c501786ee0e2c5e24cb986ee020c65c501586ee033464b501386ee21f2808c3770f6d403e1bb8272954303544218aa0a01b03541658c46a01703544ef500981aa1a72803c0d504352c564d4889f162940164d4890b159d2d6e4d484e116b5400e4d48148a00326a434d4fff93520c327fec557047e32e27fdc5570fe22e7a7a7c5570e423d3a7fcc5570342325a7fbc5570fd93fd62ab827a9fe7155c5044e558732008472a4ff1873217345f84fef87320cac7a74fed87321f2c53a4feb8732038a7f4c399099d3f9e1cc84289fcb0e6450f4f238cde174c7914fe38cde095c5504fe18cde23d27efc66f0a413f7633787aa9fb717441c28b1498df174400a8c6e9fb317443338a729faf17441198b5a9fab174445e8c469fa717443d84fd18ba21ada7e7c7a504fa0bca7e6c7a5086a12fa610c7a5138a308275ec9dd0d320f040af4d6b93ba1a6475e8d6a9f971fcc4848bf09f931fcc0078bc49f8f1fcc4c58cb89f8b1fcc2c78b9e9f871fcc3488c969f831fcc2334fbf8fe606927dec82b16b53eee38b8b5a9f73039458a4fb78aaa2c527dac31318dd3ece1188ace9f630fa45674faf89b22b3a7d6c17115413eae27f8aa09f531f5c6234fa78ada311a7d2c071188d3e8e2458e549f43230472a4f9f829a2fc27cec31717e13e6e26e8bf09f33229c5e24f978c8632e27cac3f319713e4e4698b9e9f23185c64b4f8f90ee27327c6ca070eb13e2e0ee896a9f13219405c4f8788ea0dca7c2c8ab0a853e0e08783569f0310d40944c3b944230ea5fdc4ef17f5301648e8bfb87f62fea737ccf91cdd3ae675c8c049c1f33b47074de999da37a26d6ccf91b5936160f68d849aa332446a84e3399f22bac5f08e329cf7339c73d4d7599c235d27bfcd0d00cd391e6738e469c87340c7214f7d9a0a16427bdcd0300093de66898a049eef344c38f4f759a261ae27b9cd13078d3dc668680669edf343419e4f6d99fa0b627b5ccfd093d3da667e87e89ecf339c4dc4f659a0e0a427b1cce10a813d8667089709ebf33843124f5d99c2223a7adcce913f93d6667486b29eaf341c4934f559a0e09427a9cd0702d53d4667781229e9f2a9441d4f4d99c2212a7a5ccef0b353d2667387f49e8f345c28a4f459a06137a7a1cccf03b53d0668188289e7f340c0a74f3d99ce103279dcce7013d3ce6686850c9e6f343450e4f359a0a230a799cd0502093cc667c83ce9e5f33e45074f2d99f2084a795ccf900ad3ca667386589e4f33e42d94a7594ea11f2792cd1714493c8e57687469e432e4c0644f1f99de090a78eccef02b53c6e68b862a9e33345c06e4f1799d221d278acd0d14713c4e673811a9e23339c1724f0f9a1a079a786cd0d0af93c2e68683a49e13340c0e04f079a2e0d02782cd170db53c0e67c809c9e0333e42054eff99f2268a77eccf904b13bee67e843c9df334343754ef79a1a00ba77acce104bd3bce67c85ee9de333e43b34eef95d62232776cce112693bae67085069dd333842f94ee799c205e2772ccfd0c193b8e67e89589dc333f41414edf99fa1e3a76ecca700fd3b6e67c87289daf344c0254ed999c206ba72acb1914593ab66448eac9ca32a942738cc5082a05ec2d38e51107639541b64ed397423b4a75fcad515e530ae6818c2a9d5f33b47574e35998a38d2731ccf91cc539966798e649b172b546c54c1199da30426dccd031b7139fe68b8e7e9da3339c7604c4798a6311a5adcc8b16b53a3668b8e8c9d53339c7544b219a062264636854c9dab33147284df995ce37e2609cc1307b53b3e6818add15c20dc4627854c9d4b2e846628ed29a3b344c1944de9957a320c5114e6182a224cc4634d53962e2e9c5d18d531cc237a421c4c0f898217e26a8cd0312de122452c4ead99e6019413185c09bcb32846f24c23983e168c5a18c2305ae06a2696ccef0ffd364e34f8b61185130d667784b49ab7329467682451ab530960388c49184934c66988892986330c41b48695089e14dc18e8bef1869372e1bb87829a5f138c463872f0ed530966298a89001a311a74fc0fb0206046a6cacb6f16e230a4737870d14cf325c1cc88109bfb218c6898be115d633646fe4d6b8c960b0423f8d6b14ce29846ca4d6b9ad63a7a72ec7a7103a0f8472e4d7380560b3c604c1771bff08646e8cdd101a60da46ff82df181212146b985e69b3336644524b3186d2113a60ec6cb18370284621c5791d17147c33b8e099c120fbc7454c3982ae29de53b8c391d3a310a6b9ce9d063929de5f78c389c1301043a583b51c11305e60b874b0b322d0453b82b6982f305c5998d72982f2cfc0d44e099c12305c5328a1b1ae5382674882b6980f1be460384a4967b2cf47048c1a967b2cf460e82b69837306c5988d7298372cec0d44bfb98362fea765ca6314d2018a71fcea3025210d41ab82d7182d3a8e7518a7794ca29ac53783da983b299453580629d4f36d475385a29b6b36d460e8a7714c23b226daca6d18262772764ca1b184d3a465a18e909827304c76480e1125a0df2764cec9112e21840704ec9800225341be4c139826) (ReplayFast.packedGroup 6 0x2e7c0e75133a26642ec6958b6d208144ce5b68d1aa2631a545728c031b422fbc2f3512f8c363b5a896c61b1ef144ae122891b1f9a35aa894cdf71d622dcc6065127950a292c6ba4f559c623dec7aa845d065e3f7456d4f559c623dec22e8f54a24b30fc84151238ac2240c15a8f2d1b721fdc6f74d9196da346a704ce09001a14f46c84c45988a3822890c5fb1992246c82a8e031ba9444e8898c10a23f38346ed511d9d6238f408e8df6a237325487a5119901e083c7308df6a22f1914785511598fe3c4a889cfed06f1444663e9064a21f3bbc0468aa8a21b2e3c59a89c30e2a415482882f11935442e5b19094a213353c7c95107960238ea85bcd2b090242da882cccb1aed440e5318a692203286c8274c1d96e6307287fc9eb16021a2c2788fbb18c641aa87ecd65187543ee5448c4f1f4930c634a8c311d3a3862720c5171c8143e687490ef17723a746064bb9977243de5728e8aa1eb3dec721845d15b543ce7c190f19aca368a85dcb351b6a42ec5318a69209d43be5dc85e716632b9459850ed978639646ec802317fd43ae5e18bb921c143a66178b351b4a30747588c2d21cf3e246d950e19bb64382872cc9f16da375483e90d0a1c72ee47c690e195ca36a279ac7f71e69437e6198b6d21993e368578b1316222c347c68ddb1d362f9c5f58df4a15f42bc5898e0ca1bb431454e8a9b21ba436c85d50dd9536434a86dcfcd21b32db481f50d799ba01e42b08f3ea1ab2b7456f8f0f0e363c32869cc2116da378a57ecae315ba2bf427a50b9953a2a6c85c8b6d2176346a6d9c1fb1c1617646d990b0a1a3327c79450cf983e42ec7e450c7a18e349a866d0c5153640fc6108fcd1bc6307c860cdb11b9a4302865cb11161a43267348e23218f2f9469150bb967e42ea59cce2d1c4a36c454d8d2b2172368c6b28e6b18662cce5b68de29ad735ac59986990d62057a599cb331672309a862cdcf0fce39746d890c3986643062ec8e24a17f2c846f050bd993e2d8c6088e7d0e2a179484a50bb9ae234a285ccd2b153642de5b69040a16b330c82a507d937641f2859c43b1d1942c654d8c22a007194c56e8adf1e1a19741689003206a3a3457b8ef29a332a7c54e8c130e66087c68c50af96222c3428b8deaa15b42b454d8b6d1bc542b654e8d2b21572dc45b78d711d9137c63f38a9b207e3e0454e8d6b1d7a34ac6948de29a07340c6738df09bf733e46528dfa9a932a8c6678d4897f7018c26888fd13ba1a6413e88070e322fea766ccf31a1a3b3269dccf3174234ea68cca1b00c6346272bc5e319c22b5c7398e57109539c66768e709b3b33e45758d9c9aab33846768d54980b018c26888fd13ba0f0460250a980c6134447e8699008a2fea73eccc91cf9393e6898e4e9c3b13b467c8e1c9abb2f6c6ae50a7957e1d5c31489e49baf2c5c0a089b71bad429655f80d503662792851cc57135216b435e50a1957e26a44ba89e4a13f155c4af8f209e872a8c2ab82c71e8542761cc84431e41426e62b866f00a21af2777cabf0cde115c4f24c5598aa17443848eeea1332c5c3f984ab1bad425e3f987951e41425655187f311723d0a849cc5503763bba848cc57041a1af2847cabf05422792846cb1705c6375a845cb170162375a844cb170cd6375a843caa30ad63d0a842caa30fa63d0a841caa301fa3d0a840caa309063d0a760c20719ce1d4c2738ec09ceb208473a4e67994a33b42768e669c0f2c5c3248e06a0ff2d9c67282eaa0fb2d9c672811ea0f72d9c6728674a0f334540c25077957a33b41f15075957a33b439d50739a162eb406050719502337c2164de795c6379a837ccf1014d41b66448cf30e6941ae6448cf300c941a66448cf307b9419e55e8ced1445419655e8ced0b8d418e6448cf3044141866448cf30b81417e5c78ceb0e7d34066808baf0aa541766798ba10a75416e6798ba112d94166678821ca0af342c5d6843096b3337c5ac850ea0ab329467688949afb33b46be4d7799da32946bb505399da3294153505199da32942a44d5999c2356267dcba719f62ec43cf4adb95b6340454889e8a09f018c26888fd0d623012763cced1d8d3b76575814112223b72826caeb0982175c76e504b95d60ddc11c8edca0932bac3f987491db9411e57581551db930e645281cb187218fc3874d97914a365c0e54dcf914a30e46e74db786de36dc1f0851098770dbc61d80d90b89378e0d48de30c3d346e68d81a89cbb39740d4504583520b5c1ab5043835212742954ddd9bba0ba274dc2e906b60bea598c3b1007e1f544434c0387620c746018b309d170ec401f8c030e0936866d083b09b5336a41d84c1b863a138c60d89d900b9300618e803f1802113a6ffc31d090a2cc2606cc0d0639307660e83050639310e621825d02a137860a88dff1bc13026604865b046938f611a8e3d1d1535ce15b807d1ae6254c0904d99856e1efc74d8d989b9b0adc6e68120a083187c08786f4a07f00d430f503d884e02d42fe87ee9beb37d42134e13816a1df470987ee9cd339a405a4dd19ba216e4271503b8e5e138a6fbc07d1bee38226edcddb11b140e646c804d012140de01f84850e0929de01f88bb110d38b653b8e2c959f1d5c2e78ace988f1d5c2438c46a06b1d5c50850338eae207a818c5c90202311a817c5c90d8940b62e4826e97e305044138bf0978b)) (q (ReplayFast.packedGroup 6 0x2e8c60691691d6236e47c488d703f6377c2ec8e6b1c4a2b4c6e984d7234d46ae5d38ba323532f7440451a78d5e3cb28d2cba517463cc425e8f26a3472e945d186af118a3cc28d0c14b1d6e37ac40c906aa33f335c1cf9136a33b2a1c6ba519b9782376460387411f122e945d38ba3158a3bac5ee8cdf0966389c30d833f1ed6387c404510f95322a1c56b8c89221e2a6454b8a8715ae322455b8ab903fa41a410f813f061240046298eef159e19748cd510f9dda1b343988a19200e40040528ecda0d63b3462f8999221d466e4cc8ef6a3332b5c6d891970e823bd28cbd16521c242bc8c44deb8a2e15c41a58deaa32b2f046ec8c070e822b5c77a51939a4e2ffc66981e32132151c78c518da31e2f047158dd9092e2aec77b868b231946468c7897d13d62a6454d8c8920d641a462f849715763bdc04689990d163ebc8538ae71f6d463e5e08e2b1bb215c41a5918d95ce38446ee518b968628fc6e78e5ca3132dcc5e08c071bb2389471585d91b1f30346c781faa30f45948708c1f1536431459c90af207e1d047c08d5715ae2a1c77a516ba2d635fe5a18b6d183e34ac6f18e251b6145ae56b916521c2383460f8b431c4a36c48228fcd18fe45ac3a0873120023ab470a8d891afe39d28b5ca871ae946165b98c3d07ae371c5b68d07183e2d0c5e08ba917462cdc6ec8dcf180e39743a08a3f173207ec7c48eb1230a2e640fd8f89178237646038b73187a0f5c6838ba9174645fc6d8913920ae1f647308db911ae40646c451859f9a3f3c822903f1aae36c489c8ad7230a40646c4518591ae170c6dc8e61230a3704244818b207620846c49183050231c463a8c7d1b1a3fd461c8db7193609ac82a5185974a2e8c59b8903230a0a040618ff51bda45aa8c2cad716e630f41eb8ba7174620245f18a8717fa3bb42598e2711c63dc26c4cba717462f744108808a0af31fc7c48eb11b9e2f046ec8b73187a0f5c6e38d07174a2ea45d38ba31b82240c82b88d71b7a0b3442e903b23062b4c6db8bdd0aea20246c48f269aaf2d046ab8b3721533af45318a6914da42a28c1c5c3180e27ac37c8ead1ee208045fe8d2317c639a48c0ccd3211145fe3a08dc716862d045d48d57166e41146118f81152e2a6475e8a8720f6370482b88d71b7a45f460281fd1dd545f600690faa0f72a1c54c8a970e823bac0fe821f186f312484e5057920645b25ccce9122df17648b78e6aa2cf39842b78dc0a2f32dcc7488c1f168630348b48eb11f1207ec2ec8e6b22de2cc40818fcd22f741147128db0a2df307c5a18b411782355c6ec8e25180e36c43a089eb208a308c7c08fcd152e3af456b8a871ce62adc776517196fa2dec5bf8b7317821e4c34480c71d263a746ec917122de45d48bd8e9d1a0e2ea45d1839710ba45e28bdcc1b22f6331c5b98e9d22e245bc8ba8d0717522e8c8bb8db922d21f64894916719a62ff489f8b990015459e5b68b371a622ff45f18dd7211a42244a884050de237248b691670a260b6c82b907b186d45ee8bd8e9d1a0e2ea45d18401059a45e28bdcae717fd45e689491691b72235c5ccc14722d945be5e08dd916e630f46838ba91746267c515809515ce2ffc8b78db919ae235c5cc903b1d6237dc0a3916ca2df2f046ec809517fe28ac081899f16e630f41eb8d071cc2310c6fb903b22de331c6698bfd227e45e4005516f9a622ff45f1908d1b9245ba698ccc7119a394c698913ea2f3051c8b65177998e12b45cc8e2f19a644fc5fe4ffd9ffa36e28b8ce9d16e6307c5a18fcd208a36c471285d903f63e247588c0d22ea2b9c5a18c1f1f9a41146d88e250bb207ec7c48eb1178237645b98c3d07ae371c6838ba9174645c47308db911ae45cc6e083470ca640ec7fe8bfea2eb2edc87b5173828e45b28b8cbc11bb22d0c60f8fcd208a36c471285d903f63e247588b73187a0f5c6e38d070ade251445f8dc120762ffc0a3916d0e2645bc6698bfd119a0e7c73f516f998e0e7c78c516d9bbe406c5d28ba3166e45ae7318f2705e23272749cb73187a0f5c6e38b6d183e29e45a18e2b16622b9c749916521c238345b98c3d07ae371c5b68d071d2229e45a18ba9174636e48b58db3219a3e2451580951d62432c7fe903aa2d7341c5d18ba91b72235c5b98c1f168630347588f8903f617647128db1208a3f344cf8df720322e9c5d18bdd028e2022749d169020643347e68c0d208a3ac46d88f891d2638928b4cc3d07ae3a4453c8c431cc2439e8738c0c9ffb335c5ccc3ad023240ac70284ad199e2d04663916705b623345fe908d17323ff28b3ccc71ca52cc62f39165176e2cc28b2ce9114f2369460e8eb121cd458e5d48ba319b63d128b0cc49213b14f47d24f1d98fe33ac1358d7903d614e478e8c591e213ff67fe8c572139457e84a8a551eb945766528ccf16c220cc17c9095210242f452a90250eee3d728adc8b518fe312c78950e197822edc870515995ca36828abcf6722ab40b440c515384d641428a8cbe100f24132799cba9174a3cca8a7cc8320ed45362b088511ee1452e8628a9d153642ac5b6903ea2932b9c72c85e6a28f3a742f351459436018c6098ff8a2871a2c2b88fbaa2833f344e58f42a27f142482e513d96e22dbc64b50ab9f9a42aa89dc94120a144e67168e2497f32fe47b74f2198ae0ddc1458f20a26f3c646c18d1ca26b) (ReplayFast.packedGroup 6 0x37048ba8e2713961e4c8b6913911ae170c6d88db9208a39847e6885d239640ea8c1c1fb0bb239ac71287930d1236c482291831f992b667488ad91c562dcc60f8f891d62303459c8793127e2cc256cc1fb1cd61e4c49f8b309ffb2dcc61e83d717522e8c7588e611ffa40ea8c1cbc11bb23a7467f8d07174a2ea45d18269127e45d48e2912922da235c3898db918860b3442e8bff1836331c1cf8f271cfe3c6418188cd19a63f2a8e6cae7239a2dcc8e08f8116da40fc54d8b43208a36c471285d903f63e247588c0d1c5630f41eb8dc71b9e2df45bf8a3f19e645c467f918315b22b4c6db8bdd23560a047fb8e0f1f122dcc61e83d716fe341c5d18ba916fa45c467f91ab018638146dc8e6116863e0482289cb1f9e1f6482b4e0fa2ea3c5c4978585199237047078e26a3072f045b991c11f022db481f8a9b168641146d88e250bb207ec7c48eb1181a38ac6ec8ddd232e27ac8b8918322ea064c05e906920d615a424b8c631f763842707c9f91c1d460e5e08b7323823e045b6903f15362d0c8228db11c4a17640fd8f891d6230347158dd9187a2df45bf8a3f22e233fc68389cb1f9e31fc82b8397080240ec8d59019230547366ab8e9114f247347c48eb116e630f41eb8dc716fe373c6ab8ad722ca4384706917119fe341c53c8ba91746437c6ab91711c5637a45e08dd9180e3e245b98c3d07ae371c5be8b7f16da355c56b91c122e233fc6838c1f17522e8c4e591c7239e2f046ec8c0713d6377456b8c7f20d63ab46918e590046415c63f8f891d622dcc61e8ad719fe341c1cb8e75207636048c151cf9f9a40fc1348dc122da235c6dc91c91cc137a649f9174a1bf471460690b1215e36c44f58e250bb2437c7c48eb1238a45c44e5893f1661437e86f8c7f20d6064c5988de91b8245b446b85c31b723dc48b4885d20760ef40888e26a39b07ec6d985d9239a45c45e08e2b1bb238946038db1238e272c49f9174a39b47345e08dd91c4a301c6d891b5184547367128db1168641145b98c0d16fe355c8b88cff1a0e307c5d48ba304d224fc0889129166238f44e58fcd22da235c2e18db91886217460d91cb877a3dc28dac9eb0e822b5c5438f4d156e46f483091271edb31847d24d5d974a2e9c8e291750c3635747b688e317f937a68b290e11f123ac460690af029642c467f8d0709221f642008de922d2432c6db8bdd19ae46d28e4c741150e3d348de912721f5471e4f5874115ae307c5a1904518463f347398ab7150e3d328e2ce9d17de30328e1cad7232147065a18dcf1cb946fe7c48c0d1d6146f65408b41166e2a5c0fe8c04a377186c7b54ee99dd22b1477551b9a2ca43845e08c07215e37647128e2b0bb207ec5f4cf891d6230345f48bed1c8146de6398c8d17fe46d666581e3226d46ce22291b1992a3eea731cb61235545be5808fbaa2e7312410f5185a0d62b4c7128dd2a333377c1cf91a4a33f2fb45f48ddd234745e469351af9c4639a48bccb091a45461e6918d1ea2e345948708b7316da2dfc5be9171230e10fc17c91ad1b6244e48bc8db11b9e2dcc61e83d717823a746ec8e250bb207ec7c48eb1181a45d457391af15a636dc8d180c31a7d45e67158ae7166238348bc8c3d07ae371c6838a7916862e945d48ba31f123ac460690cd0206267c04a91691b82432c6dc8459073e467c46b517983f617647125187a2e22dcc61e83d716fa2dfc6838e91183e2f048c389cb22f22d0c6e78e5d16da2dcc5e090451b6244e481f8a9b1c4a46242ec89eb12fa07ec7c48eb1181a38ac8ba8dd9231e46445638ad31b6e2f74664918d20da318c640914315ce464a8bccf811aae45e48b290e115ae46645439194a3332b9c5988e0d150e4664611910f1bd61d0477a51799cd644e459c81fb1b623e246118eb1181a38ac6ec8c070e82466c8ce5187a2e22db48c3917116fa2dfc5b98e91168645e48c28e2b15ce30347588f8903f61764735916b1aae45ec7c05179a2e22dcc61e83d716fe2db46838e9117522e8c78b81150b1234f46dc91791c5645d48b98103133e36f40fd916ea2e72d0c5b98c3d07ae371c6838c1f1f9a41146d88e250bb207ec7c4917322cd467e6ef8f26a3473e246e38d0717522e8c6f68e051b7239842b788bf1b82468c5ff51af96e63a7471285d903f63e247588c0d22ea463c8cb89eb1686373c72e8b6d183e41ac63f8fcd232240fa8d6cd071d22307c5c08b43178242c48228c231f9a46b48588c3d07ae371c6838e911782040c4cf8095235e469c8948dc11c5607ec6ec8e6b180e31fc8c789eb12fa463483651afa2ca43847488b8117522e8c8d78b811b463a445e08dd90df2301c4f5919f17823764603814b187a0f5c6e38b81174a2ea45d18f891b823ac47308c0d1b72235c6ef8e63097a1abc7938d0f1bd2374c8c891389cc7135c731519f83f617647358c7f1ce63ab4835919103d615c48b491291af2432426b8bdd1982467a8d7ce2b15ce30348b491291c1a3ac46dc8f8911ae07ec6ef85d91cd6389463f91a1234a343c6f485751ba546b659891751bb230346038eb102963e240fd85d91cd638948d4912909ae46ac0618ded234a343c2ba8dd315a637a28d4cd0717522e8c3ec91691b72235c80c8d3ea34f2f045d38ba3234e38ac6ec8ae717fe0e7c8d283031a9a135c8d451a7a1623a445c08ba51752)))) (q (q (q (ReplayFast.packedGroup 6 0x38928c9d1c116863e048228b7316da36c481f8ffd9536469a8c5cc831e25466e14b8f729a674174699915297332db45cc9175233624fc5bd8b7f231646648e08a3f1686355c7c09045207e36c489c86891f9e38ac5a18d571f0241146d88e250bb207ec5f78c3d07ae371c20e8dc11c562b9c5a18d571f0241146d88e250bb207ec7c48eb115322a5c5e08dd9180e08a45f78c3d238228fc5a08b371d52069c4448bfb207631245448f131f4a321c0068bff0d7e3ff28cdcb7d16f62dfc5cc9175231638ac8cc91c1147e2d0c8cd8f81208a40fc6d88e252272176434481fb1f9e3e246ae8e2b1b6238942ec81fb1f122fbc61e83d71b8e2f046ec8c07232637048bf8a99152e2f047158dd9180e25f41148ae7238228fc5a08b371d522ad40d388891e1e2fec2628c491ffa363a8cdcd5716fa2dfc8c58e2b17de30f41eb8dc71782376460387411b9e46648e08c1f150e466c6d88e252272176434481fb151a38ac6d88e250bb207ec7c48d5d1aad2a3681f8fcd151a370477a8ad51b6e2f742ba814723561e2c6df8d1ca3372f046ec8c0704521d048cc8c1f16864114611916d16fa2dfc74886891cd607ec5e08dd9180e1d045f78c3d07ae466c8ce50df990a419a8dbcc6d1e21363e6c78f12a2ff3ac45e08e2b1bb2301c4be8ae71bba2fbc61e917ea3272a6454b8229238228fc5a08b37238e2fec8d4cc491c1f2a2484e51c7834e3aa26c7cc8717fd2a3654382290e822d0459b8ee91d522a045468a7b186e30128bfd17f0c8a11e4691903b1cb21afc3458bff145e3be28bfcbc11c563764603897d17de30f41eb8ae71bba3c3c78a868b098a39647308d230b5e25245ff516d9f9a39b67748ab11d5135765e08dd9180e1d045f78c3d07ae2e945d38ee919be12cc7139183867e186c8c191aa9733462c5cc91991d22307c5a18b7f13961e4c735913903f636c48228f811f9a355c7c48cff1c562fbc61e83d71b8e2f046ec8c0715ce2ea45d182691aba37045ff8c871cda39841e58db922da235a5ccd18b1c562fbc61e83d71b8e2f046ec8c0704522b9c8cc8c1f16862dfc4e58793173244e40fd8db11f1241146118eb11f023f346ab907b22fe363c6e04e1b83c6454a56cc1a7043d39b61148c4b1cd9398e89c8db09b1f0f2c27e84c71cc240ec5ff8c4b1112321c788518b96da462c8ba918f178238ac6ec8c0712fa2fbc61e83d715ce37748cc91c116862dfc5be91a519fe24fc6ab8f81208a40fc6d88e250bb2161441c81fb222e3c2c7c491ab1a46342c7138685052e363a8d2d175231e2f047158dd9180e25f45738ddd23823be478a91a51aae3e0481f864522b7348c3458e58a34b463c5e08e2b1bb2301c4f58ae71bba2b5c8348b2f1a4643fc72c518b9c562fbc61e83d71b8e2f046ec8c072332470451f8b7f16fa272c8c58db11c4a17640fd8f89234a33fc8ad8e2b1782376460389eb15ce377456b8e631aba2ffa8adcd571f023f3c81f915b09322b646e081ed1c4e46ac30d8d8f0d09456e7c48e2b19fe2f046ec8c0704522fbc61e83d717522e8c8ad8e611c3646aa8d2ce2b1b6238942ec81fb1f1246947588bc11bb2301c114874117de30f41eb91c1147e471c7c08fcf207e456c73082532076222475451a59b6238942ec81fb1f122f047158dd9180e08a43a08bef187a0f5c8e08a3f17522e8c8e38f811f9e40fc8ad8e611b72235c80c8d889b1f35147554d5d99fe3e247588d0d17de30f41eb8dc7174a2e8c13481111b82389c1cf84c71e4e03444098dbf1a8a357256cceb1178238ac6ec8c0713d608a45f78c3d07ae2b9c6ee91c1147e131c27e83cb17fe40ec7308c811cc62b5c6ab8f811f9e40fc4448c4b1e21398e6408ead20d6348c0118e58a38f355c56b8a871de9462e5a19045238e462a8d3cc0d1c4a473675885d922e33e240fd518b9f02355a8cccae716e63a4460f91991c56462c8cc8e2b22ca43847068b7d16fe2db45b9917119fe473421f82f9166224bc8d38c3d07ae371c6838a7916862ea45d190cd0206398c8b451a7981a44a47588f8903f617648d38e251b61462e8c58ad9018e39ac59c8d8ea34f064c6838c1f16862ea45d19045234e3f344f58103012a145c8b48e691b72235c6ef839f2349398e7318e1b9c3636e28cccb73187a0f5c6e38b7f22e2341c7488c1f16862f045d48ba31d3a37648cc8bc11bb23a745be8b7f16e645c467f8d07183e2d0c5d48ba3239a10fc17c8e0f03f617647128db1208a3f348d481d90ad231fc5e08dd9180e27ac67f8d071702064c04a918517fe332c5ee9193236e3eea8d4d175238a46a489491ab018637b470291a51b720e7c82b8c42a333462c56c843f05f2031c735913903f636c47c490451d623f346069175125e040c04a8dc11cc22ffc6dc919911ad415e1668bfe9c1f3a7461e83d71f123ac4606917519fe2e945d385851c4e472e8d5861b0152460e3428d451ed5469e6798d07183e2d0c8228fcd18fe040c04a91a720d5462e5a18f81208a36c46838bc116e62db45bf8b7b2316373c89c8e5d0f261a2481f8fcf153638942ec81fb1f123ac46068e2b15ce45d46ec8103145602547fe8bfe95b345c48e68d5715b22b9c5bf8b731d22307c5a191831d3a2dcc7c48eb1181a3e247588b73187a0f5c6e38b7f19fe341c60f8b4317522e8c134893f0222) (ReplayFast.packedGroup 6 0x301c4be8ae71bba2ea45d18de517fe474472c8d271a46336c7a08d0711e22c9c20e8dc0a3b3350c84251d796c62f745d28ba717460cfc7b588090f4647561fc8bfc9b0f2a345738bc11c5637646ee8c0723a2396469189491a4e2f6c4be8bef187a0f5c8b191c1147e3e046c3903f1072161488b8e27012a186c7e78f791c9a3a926c3ca8d15ce2f047158dd91bba301c8e88e591a4625244be8bef187a0f5c8b191c1147e2ea45d18f81207e19148ad8ef7012a22fc6848fcf1cc23a946c38db8a3a31a2c5808a2f23a1474e5d48ba31946335c7a051d1991a3eea8bbcdb11731460e79c8dd711fd455647f8bdb19a6375a8b9cc41185136561908d949aff34ec79c4dc5994603d46a451bba37602a40c08d411ec12a3654691749e4f0e7c68e8dc51e4d472e7178f431a8f32bc7695161950e09a477a51cf96c61f246c48f1da03242028cbccc31da52a368b18e1f8f922d8c5ee8d8905021e2c7a18dbf196e39d46eb8bfca33338bc7695141983e2d0c8228fcd193e2d8c3e49141050246aa8c5ca99152e462c7548c4915b145b654c8a970452471c8d4821ea33f467c8d34b99a08a3f328b1d16317322df45bf8b7322da46642c28cff1c3e439e34a83d71d2229e471e8e2721cd387e69f8e1f237546668b6916316e646645468db1232e25f46f48c0d1d623e240fd85d91c492a368b290e115ce38348b691631732031c6c782f9233242c46118a8d1d623e240fd85d9236e3c746f551b7983e2d0c8228fcd18fe308c8589181156a41ac8368f15158e125c559810b0cba1f8471d902d0d1646dc5ad5181827e400432e8f151df219143458e3a9e3b2e6417c80c71b1e2df45bf91990d3e2f7469f82810f1640646c68dbf1e3a0d2c24785711ef2432414b918117f945b68b18b99018e363c17c843f16fa2dfc8cc8bc116623a746ec91c5180e3ac47c481fb0bb238946d88c230d3e2f7469f82810f1640646c68dbf1e3a2b9c6ee8f79052e2ff4691916d21113c765c08e25183e2d0c6d890451f9a27ac63f86a30452368c8c2906b20da3c7456281eb239e307c5a1904518463f3454b8a991d52069c8b0821ea39f35e48948cbd0aea41428b6c18d19a62ffa8ddcba5174e02a48dd5163973210fc8ba80c716fa2db48b18cff22da38ac5f78c3d07ae371c5e08dd9180e25f44f58ae71b9e46648e08c1f0b0a20e420e91cf1c4a44e42ec918f03f63c2c7c48dc11c4e2ad455d903f1f9a31fc8358ad31b6e1abc6a351cf9c562f048b18b99087e45d441c8585018e33fc8b68bef187a0f5c6ec8c0712fa27ac8cc8e91183e2d0c6d8904518463f348e78b7d16fe2e645d28ba72395473e7138f8903f639ac8c78c7f239d2aee41c8bc11bb2301c4be8f0b13d6377488b8abb1a4641b42b48e5918c6450a55acc1f168641146118fcd157631fc83651cf9e162aec8364d47974a2e9c054861b1db2351c7b551639732031c5e08e2b1bb2301c4be8bef187a0f5c5738b9923322dfc5bd8b7d087e45d48b18e25227217648c781fb1df23e2434584c51a7e349c73091cf0185458e5cc843f22ea2dec5bf916d178238ac6ec8c0712fa08a45738ddd23323a4460f8b431b6241146118fcd22b6463c73581fb1f12458c7878ab51d51458e7158bef187a0f5c5738bc11bb21a2c2628d271cc2336c8b1811917b6375a8b6c2f91731456e78a8ef90c8a456a8b5cbdd22592e665b68b98a32b13147184b999732464c6ab919522d62e648c98d57232a24fc543916d239a2cc48b290e115ce38348dc82290e822b5c8cc91c1183e2dcc4e58ffd207e35fc7e685d903f63e247588c0d153a2a7c7a691151d5229ec8b9516d95ae2a1c8c99199183e2d0c5e08db1208a308c8b68db1236a308a8b6cc071bb22cc44e58fcd22da31fc55b8ab120c24554754516d9e9a395c02f8ab3205a3aa28b5cd8f127e2a1c8cc8c1f16862f043c98689166237648e28c071d6208a47c481fb0bb238946d8904518463f3454b8a991d52069c10f8c4914963e927fecb731ff946568ca8f8903f61764712916521c22e648c98d5722d646547c48ae71c1a2dcc53c8e911b6630348b68a872332307c5a18db1208a308c5bf8b7b16fa1a2454b8a991f9a39b428b91830d9a286402f9007205a02947548ab5034e22247878f15043e306c34584c518923f5468f8e3b22d214f44a49163225239a42f69176a3072e945d38ee919be12cc8c18e3ca39f38148b151959732464c6ab916b22da46648b290e11d622a345738db11c1a46e44be8de916e630326f4cadf15ba3c3a8b6d16d238a1e4c598516d9d623e240fd85d922da1e4c5984e6d8e8208a4736516da332307c5a18bc11bb2301c3a082291c4a36c48228c230d1245b28b5cb992326355c543919922ca43847488a791b1e2b5c8b58de922ca43845738e0d151a36c48dc897d21aa2dcc6064de99d623e246d98ae71c1a37a46d891b90e823bd28b5cb992326355c5438b992326355c56b916521c245ac6d88ae71c1a46e43a08ef4a2d72e648c98d5721622dcc5bf8b7d181a3ac47c481fb0bb245ac8ca8d56a2d72b9c59889cb22d537a68b290e11c1a308c6f48deb221d37a654c8ad719122a1c3a0897d1dda2ae48de910f1e1e314c1a5857113323ee48528fae951b42c45b98c0c9b1f3a4460f8e6b167207ec7c48eb116e630328e6d1c5239a)) (q (ReplayFast.packedGroup 6 0x378a56cd1631c3d3a4634a83d71b8e3a4453c8dc11b6644a2612c2bd236b46ec8734d87951a363c6c38b6d1686307c6958d25151a467c6d88de3180e464c8da8d56a18f37741a58571218d361e5af8c071a4a2a348cf91630d3e2f746c38b5f16da2d0c60f8d2b1b62378c54c8a97208a052c1148b73151a458c17b85a51a8235346c98d3f132245a48ef8fcd18fe312c6128ad91ecd361e7bc829717fa0fe469f82810f163d0c65b8dd6a3872b4c63e8eaca3bf2e044198dd315a631f457951e58f922d8c6a44abb84c23a5a8bbcd0716c6194c2b7917717fd2a367158bc1151a2f746ec8c0715ce458c5b18abb23ca39e47698caf1962331c5ff91d11a4e0fe48ef51e595762db47158bc1151a479441c893f19fe34346ec8c0712fa2b9c6ee8bef22c647045a18d571f02411481f8db11c4a470c2ec8bff03f647448f68f891cb2361c6918d07222d2aee5b18e2b151a47942c2893f19fe2fbc61e83d722c62aec7c08d5722e2458c8f28cff151a16147158bc116c624fc55d8f811aae478420e883917de30f41eb8ae71bb2377460391bb1c4e37dc6ca8a8d231e38ac5e091e5107233fc6ec8c0712fa27ac7938d070d1e3c2a6cacbff23a2365470851719b6238948dd85d91c4e45c2785cab51e1547867158bef187a0f5c7488e6b03f647847c44abb96c62db47158bc1151a47945ee841d19fe2fbc61e83d71b8e2b9c6ec8c0723822d0c822903f1b62389489c85d9231e2aec0fd8d071f1237047938bff23a222fc6938e951cc147967158ae723ca36c471285d903f63e246ae91f1151a2fbc61e83d7178237648b1869f23c63d045ee8cc71da6393c3838bfd07f247a27a0cf4117fd47966ae91f116da2f047158dd915ce458c60f8d2b1686378c8f28d5d23e22a345e08e2b1bb2301c4be8bef187a0f5c5738ddd22c647b45d4915aa3cb2ffc6638ed31cf3002c80c8b611cf147c65468bc11c563764603897d13d62fbc61e83d715ce37748b191f117fe47448f68e591a4647946d88e252272176464081fb20da3e2459791e31ded47c65b68b61151a2f047158dd9180e25f45f78c3d07ae458c8e091e51b62389489c85d9231e07ec7c4869f2376478c7138ef71df20af481f91f0a3cb2db45a18c1f1a56378c8228b61151a2f047158dd9180e25f44f58b811b463a4434f91e503f617647358e25231e46348c8906d15a631d463f8dd31af23f341358e7c9abb35745ee8a8d1a1a2f047158dd9180e2b9c5f7916316c6470c5ff91d11e823aac69351c396c62f746638ed3001640648e18cc71da629446e490131b96002c810901f203a3604717870716c62db45ee8bbd17822cdc0a3833f0bca2d6484a91e9196e32a46518c9f1f3a0a5c284899d1ee6078c82f81131ca63e8c7a8866d1ec9470e72791d5235535766ae8bdd151a2f047158dd9180e25f45f78c3d07ae2b9c6ee8b63238607ec7c491eb238607ec7c48b6316da35745468d0d1c562fbc61e83d71b8e458c8fa8db1227246946838f2723a6459a8fad1c303f63e245b68d5d151a307c6958b431bc647d47938d0722fd47d65a190451f02355c5b68c1f1a56378c8e181fb1f122d8c7158bef187a0f5c6e38bc11bb2301c3a08dc123ea26447748e6123ee46f28f5cbff23a2349c74a8e61117e13148f551f792de43ea6aeca8d1a1a38ac5f78c3d07ae371c5738bc11bb2051c2f2816316da470c8fa81fb17fe3e246e086531aba469473151f59c562fbc61e83d71b8e470c0fd8f891b822db45468d0d1c562fbc61e83d722c635746d89139234a341c2b79176a3872db45468bc11c5637646038c1f1a563a445a185d91cd638946d890451bc63e048e18d56a2ef474c7304d5d983e34ac5a190451bc63e046ae8d569e4f2e945d18bdd1e4d39be324908c97532d7c60f8b431a0e025432988bf175239847c48df703f6135c2ec8e6f1c4a0c848bb51f39c4e37da8f8cf8916be371c68391d31cc215bc8ed84d71b8147be61f90d097532d8c5d48ba31322472c2568db89a17307c4cf856f1a163f328f6ca2f129238428f5cb271df2348c5178e589d2b336c74a8649203242228f4cbdb23cf334c84c4d95951a25245af8b6d178238ac6ec8c0712fa458c60f8d2b16862cdc7c48df703f617647128db1208a378c88b8d07012a3652755cd091d56472c84587071e6732c47694f41951a2b9c5e08e2b1bb2377460391d11cb2348c4a48b6d12fa2fbc61e83d722c6470460f8b271dee025445f8645184640fc6d88fcd1c4a327c75285d90e0e07ec69e8f891e82398273cc69f1a7e39e48ea4eab9a121a2c84a8d27196e2f6c84c4d0b9bca39828b6cd09098a42546518e60a3cb458c7158bef187a0f5c5468f8923c62f046ec8c0712fa2b9c6ee91e50d3e3e247588b5f151a38ac5f78c3d07ae371c5e08dd9180e25f45738ddd22c645b48e98e6123b63c3c6858479057a40ec7138f331d5547965ff91d11cb2348c4a486451ded478e5af8d09098a34fc730828119463d0a755cb271a453cce4668f330f46025c6078eaaa3a7328c4c891dd23a547868dd8e26a3bf375c84251dd9e8612b28b6cf891d622a347158bef187a0f5c6e38bc11bb2301c4be8c1f1a0e45fc7878dc108f245b481d80531f99476e5af8c1f16862cdc2b781031b8236566ca8fcc9e832a347158bef187a0f5c6e38bc11bb2) (ReplayFast.packedGroup 6 0x3e240fd85d91c4a36c48228fcd193e33148a04e63a07e378c7e68db1239a2cc42788d8f198a327c5b18a8d19d23b4c00587071b0242542f283f91cee2ff287dc00d21f545065b18a8d0902363c6748ed300161c1c6c090950bca0fe473b8bfca39f470460f91cf104245047fe8db0a39f40fc7e68a8d19d2473a5a0ca8d2382307c6958b431682398c8b68b409cc745d427887cf207e378c7e68db12272327c5b18a8d19d23a9400587071b0242542f283f91cee2ff26a4cd0d101e327c6a4516d951a33a48e08c1f1b1245b44108a8d0902398c8a0516da07e3f348e7cc9f239d36265468ce91b112d0654691c1147e2d0c6ab8f811f9e411481f8db1152e2a645578aab193e2d0464f8a8d19d2473a5a0d175058644e46628e2b15ce2d0c6ab8f81208a36c471285d903f63e245b18bef187a0f5c6e38bc11bb2301c15487ad151a33a48e08a3f16822cdc5ee8ed300161c1c6c0909522da17941fc89911a3a3de45fe8d271cc234443d18b0123a2325471391b117fe161477d8edf10d60e7c3d08e311b82313c4878bfa9d272a3460f8d2b168641146f18f810aca355a53ccd1d1a1e3bfa7f0c61b1c4d327681f8ffd1b613fd64b7856f1dfd437e3fc909395fe424a546cae715192e1e5c38f3ca05f2d840bd86611ec2073c6a18e8e9d2b2f046ec8d2717ba3a52708ccc51daa392c7234ab59066414a8b2c65d1df1361e6dd8e46a34f2dcc54f91a6951b2a3473c8d8715192e8e3398eb8974f2e9c5d183f917c6202278ecc39157732ec55d51d5a3aa3c726cacc8320c9476e79c91db1edd458e642877b20cd361e6c3916320b63b4c2848caf17fa0fe478e4a8d951a36548b29193127e355a5d2c0951e2545965b68a8d232636548b290e11c1a307c6958b4317822e945469193156a355a5d2c517180e46e46ec8db11bc6355c6c38a8d22c62e045d28ba3166e2f7470887311ffe40bc74881471e16374c56a90df1a3a0bdc4758e2f1fea37b47528c9d1db53f4684a87149e17330c2ba8f0b1da540be80380a500be40bc8168a191fa21b347f08a9916c62dcc5a18db1208a2a1c6868a8d14f23a4c02f902d14322dcc5468c1f1946327c8b491e11f993a4e7498d0907f2264468f9169160225bc2b784f51dfa3c3c0968de69d272d0c6d890451b0e458c60f8b81212a1c1c7698ea519863f34749918b1ba538466c38b73170238448c78dd3198646aa607c1470aea347255acab5150e1d046e78a8d181e475c6e787411b0e35745b18b73151a179419f90e7151a36c454e8dcf0e822a1c6c391631dea3ba456a8a8111be36dc10f8cc30a7a3b4c8e48fa49abb46ac6618db715aa45828ebd1d723552ad65b98741151a307c6958b81168641146f18ffd1c222ad46e951d7828e3a42607cd87198636dc56a8ef4a3572f746c38b6322c63b4c727800b17fa40641fc91aaa3931c1c6289094a1bf2e046878575073e374c86f8e68953b2dcc54e4d9596da2f046ca8b311bb2301c8e48b6d151a464c6ab8c1f1a562e045a18bc11b2a2cc46ec91cd180e36c43a090451bc638446e98bc11bb2301c5f78ab49e17393468e507ba12a0c0a8e4ca8d183e34ac5a191c9151a464c83d8d56a393378c6d891cd1b2a2cc283dccff151a2dcc13481111d22439c5b18a8d1ffa2dcc5ee8d8722c641ec30d8ad51ef2472417b91691322472a83dcd8722c62e0483d8dd31e160bda83dcbdd1702374c2ba8d1c956b361c6618741151a458c5ee918f1da6002c6c08d1d156a361c3a08a8d22c6307c83d8fcd1dd23a9466f84b30016439c80c8c0f23ad2ad62ba8e909c232b548ce4f0b998646628c7ca8d067e463a793d1d91d49463e87384b31dd136566c391631b132d8c3e491cb050236228f0ca99152e25bc62587d91faa471c10f4c5f98be31747d751b1980e46c46934e8390663a0a8b8d0a12009386e6d18c71190231d463e8e691af2386c6e94c2596023ef28d6c48f1a3a078c86451b59b263b0e7618d1ca31331fc83050b196f242c2611cc69200942c685891a6a33f34948cf51bb9a6e415254eca9d234d476e2469072a21f2f046ec8e1f1661450e58091429b0f2b9c6c350bd906642f256cc7d912de2c826c3cb73151a458c5e08d871bb22d8c56c8b31221e1a7c8ed85852376439a8edd16521c2361c56c8bc11bb22cc48878e0d151a363c8ed869f16c62db45b98a8d22c645948708c1f1a562d0c64f8f1d1a120fe44c891691846145c85791891bd6347c6d88b01192a2d6c6f1865d1dee0af48da51dba3b642bc8c48deb235946de7fe8de2a35b36c48d691b6a3b72dcc54691631a7e45a459891db16da363c8e08c1f045230946d88ffd207e3f3463f8c4b02063c4a69fcca313223c72612c97d0d3e2d8c5b68b73151a458c60f8d2b1686378c8d68c251e1d476e5b98a8d22c634242628f1d194645a28d6cc1f168641147e68b6316e62a348d68103132245a2611cb73151a458c64f8f1d132245a434f8b6d0d2a0f5c6e391c112fa308c4be8b73151a458c64f8f1d132245a41fc8bfd1a121a7c5ee8b6323760a5c8738f79057a0bdc7878d410ade364c1908e909847308c81f8db11c4a17640fd8f891d62303486a8d0723b53c765b18f1d1a7d443e54691931b1e355c49f8a8722ca43847068b6d183e34ac5a1910f15ae1d0477a510fa15e46246f58db1221e))) (q (q (ReplayFast.packedGroup 6 0x410c6958c41184e3b247538d1b16c640a48d49129249e2a042fd84ed24a235ac3f284d71db200446a785751af9492674e8bef181a3ac47c48b3d182e07ec2ec8e251b6238fc7058d651b46410c6958c411d920f249248bd717a62f447068b03160e2c2c69091a922522db4925525394aa34f43868feb1b573d146d58f3ea4a313b48d482290e82312454485651f4a31e467a8a4b1b2e39b47758cbd1a0e12cc82a8e3d223a3634289844b1e59493e114874116c63ac47c48b3d182e31047648c491512309c7058ea7190643ec7d28e7b1886341c4c88ca3249a35ac3f285df09ae3b648af8011018e37b46cc8ad32361493656a9126a053390458b8d20958736bc1bc524b9d623e2459e8c17208634ac6208c271c16346c6678b6324962d8c0a587411d623e2459e8c1718823b246248a8918a6309c7058ea719063ed487d8fa515863224621912720ca36644c88ca31ad633ac06390850fca40a41ff524b950232942fd84ed1f8a1c5427c88171c3a41543ae8cbd20b1492637c8dd8a48f330c6bb4cb39966425291ed23d1ef149167e292438b4a3472920cccf193e2d8c80f51e5993e479291fc9f9101e489291ece4d20b9402e80580a4a4772f742268ed6a473373c72e4c6598ca3f5291bcb8d1722334491acbe31f8948ce6678b8d17222f8c5de9025196e42228d6cb11161a267c86a8cff17ba2ea48d652318fb23b3a6f8cb3f16da37c280dcb8f1c02482c80d4e139626384c74d5219989e4862917c8491e7548b66e9922b999217ec82a8e0110924342914c39d1f49489e6838eb107ae0d1c2b7903b1cc227d46508f3aa3af475c0a28af2a44b2d8c3e491eea44717ec82a4e4b89ce3b547258ed0a3df327c8f79082a1b31a541eb8dc7218a2dcc6064d719b9a1762620cc4114da35c2862ca9b218a42b46d88e250bb2373475190d91f0140f65728da89c27145c5888b0d1c262f9481e522196e6303454d8e25243f36c4599521b96c20c3c90d870d1ec148765b88b6f1882309a70ec5fb241536b62768dad1c3a433a8eccc491d2e4764383921923c347fc7304f3590aa3bd47879007014948661b88ecf1e9f403403a4f379f123ac41eb8dc71b823cdc1eb8dc71b82341c7a792190e0e416a79bcf49149e40ec27e8f4f83f2167c7a74b33966634aa7a7cb75101a486c7a783df13021d8479b8f350ac234027bfcb630f921e4c1de90950e6e3dfa731cc8316de47fc6f88e61150a398a71bc4151d2e29446e5800b20420db438390b91b463e247588da51f1a29dc90d903b24323d246728a4f1af238dc8f08be308f632ac84c521b83f2167c7f752199a0e34f47e08f891d620f5c81d8def10ba39842b08dbc9c6f10541d983431fde38dc25d8fca99532d8c74b8a511b961c1c85c8da31b4a3e3453b87c91206425465492191a0e13f47a4903b19ca293c8f08d78a3b32d8c7588da5133e1f6453b8e610f921e4c72d8ca323b148665b187c90f2635fa90bd19316e6303290accd117c640928ddcb6109ae1abc8dd8ed8a0372e3c59a8e012036326c85a520b9986482a859c4012165450651391409f1f34e47964d21980e145c1e48dd91a423e3c5f38beb161e37d2909ca331aee48466c690469c2f145c70b520f97ba3f12905d20b2169483682a920b85e24142904cbdd1f8941fe26b907ea40f328c8098e64a0ff330c3578e70a01f2e4c5c78b3504c232ec55d8a51201e372c61a8d2d016e41fa891c3cb224548161228cc31d65480e6418ebea4033cfc44e8f4498f331e429c8f66a3ff2d8c6518991212947f645a853922af31fc8ab9060a3f73cac3fb8c1aa3f30a1c7ae8e89198a002c74b51f79a3e008c73451bd952e46328bfc4d71851459e5f086391db9474e2bb8b531e5546967e78ea31c1647d687890bb21e63f32878d0f1184147ae7688b531e593d965a38f3c95272a4c0fd85d91c4a36c471f8e0b2391417e6628c9f0d12404c7324bbd96c60fe45f1901f973e4212809cb63171a2e445d0800b0e0e4094023909494eb04741328a74a3af313c8eb4eab998a09843558e971cfb392c6ea51918d1233142fd91e31a9e29447324c9d83f617647c38f8121e6382c6178e3f1cba327284bcc57212d303e5ee8c0e9a932d8c4e587c9120635227f6c11d04ca3fb28c6cd651b4641025d4cfc50b49456e69590f1a1e2410a7a0c91b0bf630428f1c91b182147c670089cb193e2d8c3e49080a39335b468d4a819aca30ea873c3711f4935765eb8bd11f89301650d8c04a3af0dc47ea51ab97ba0cfc68e518f9d6e017a8c5c18d1c29379e8758bc3180e376457390ef1bd638328f0c3431a5946c60a58fa520ce33d46878f2e9cc7313c731516d980e0aa46f98e3119222ffa8a0c2e71fd943b65e18dd91bba2ffc876818d1a45473e5e190ef1bb2301c0a5859720cd398e1b88fd5028a2bca6c4cbdd1a393a0e6648e829aaf1d4c6648eb2a3833f143834c41a20635c2760c2070ea63b046208f5c9ad7440c6b551939ada42e286dd0c51536436a749c3f921292d065468b411d2636c48c98b411d2636c454691c11aae36c454688b501f644e46c491749aaf40fc7c08d57123e178c8ba8d892271464e8c991cd1aae247c2f18b311b12363a5a0ca8d2382307c6958b431682464c6ab8e631682473a731ce63151a307c5a184810f9e363c59891c51d62) (ReplayFast.packedGroup 6 0x387438a83791b1a357417b8b9d1fe149ce6e082690a7a3f548188c471432280c31884f524622b1c5688aff1cc23f7c6d48ca3132233a45da8cdd1e86421c8458ff0a4e339ac2f18ad71fbd2e765f18575028e34727efca8914be3d3477a8111149641c47ef8fa6a423009c9084bf19d62369467a800d071239846d48ca3079603d45da8cdd1e7e12b408c8f4317e22e746eb526f98922a247c48eb11b4a3e2c6e3873114323ffc9338fd51cc233d429e8389194637046d48bb519ba45c481c8dd31d36009c6fa808917be3b7431a811924ad49b61a585711c7539167c48e611b8e39146e04e738aca322456b8d751e9a15a455b92691ce545c66418af2a1e32cf460b925d18823b245308d6b21e2497459e8c1718823b245328e0b2326309c622912922e246445408ad524da14f4544873114323ffc7ea8c611d7d49b69248d1b1aca368a8b8d2651b313ea662e8af2a3bb009c7cc4dad927e3bb2733ce97001629447008e671aee009c80b4fed8bf6478c6c6844b06f21c542898fed005236b2932d26515ae322429e826923262a246298a611dea1b343988a1920023f5463090a11d5a40145808ae71c752e8e29e8a8915fe2e8a622cb3d182e49746208ec914ca382c5b99193181a2a246228cb1198a36648ee8ce91f5147766b18c43001a313c7d3919314c629847d484811fc5311659e8c1724ba31046138ec914ca382c5b98c451b3249947d44d6396c6327c4c891dd1ac53ea656b8c8923262a246298a611f5232245448c5314c21b343988a1920023bbc5548b01058a3f546308ead15ce2c527d4cef51e9a292c2b4926924d6418463091711f5149ae55b91c8a4d304fc1848eef159d31160ae8cf9232630343448c4524ce0514344815d193e46447558a811b2e31dc75f4c4596c63112933ca89001a313c7ea52658902346c6b28da2a44b272c91252358e2a48d492d5225901e4892931c48120c131166218c4523dd49863448cc516c614f40069129188631140ae91eea4bb456c7058c9d1d4543c65308a651c1643c48ae8d6b14ca382c92e8d651b45497e5448c5314c20b1489387312142401292ac53d188d49765328e0b24962cf460b915d1882309c8c98b73181a31245448d1b150215942fd925d194a2d8c6678c0d18922a2450c805f1faa40b467a853d001a31e48948c431b2e13b44c88ca3197a415438a8fc11a7a35747e58cdb24ad49768ab8ad71b32330c92e8ca516c6333c6068a6319ea292c29e800d1dd244a462184b31c3a26446518e3d0e2a36346a785131f8234f46ae844b1f3e36b466d9254a4bb311c3008c791b2e098492e8261198638746a78a5120b9497689482691dd2337c2598e3d24ba408430d899ca4bb002c72d525b8e2a353c6ae8f9ea2af17ec2b28c4914ca382c5448c53249246747a69127225215a466f8ab715623ea462391570c02366463c8f671c3a365c62e837904c240146d79259957e093a92bcf3f24ab3d142f68deea497472487acad519063124544856521ea320c3988fff1d7d43d67a6924d1562311c3008f66a2bb2994705915aa4a30b147ea4e59840e139c03084151992355c2fd8d5b172a0de46d78fef17ea17a2924ca8704d235d25f7cb6d1d3a2fbc6068eb11f122cf460b81fb0bb238946d88e3f1c1635946d190431a5631046138ea724922d8c72c8a8124a23a745f78c0d1d623e240fd85d922ba38946d88e3f1c1639645408d651b46410c68d8d2113d61d0459e8c171a5631047648a89184e49242fd91911ace36641bc848115ae36bc88e8e3d04ca220c4ce8cf10d9e418463a8d96a4a335ac17c8d56a23b04442598eec9cb33a745f78c0d1d623e240fd85d922ba38946d88e3f1c1635946d1904316c6492464f8d2105522cf460b8d2b18823b245448c53184e3a9c72c8d651b46346c690814b0e823a745f78c0d1d623e2459e8c17208634ac6208ec91512309c56a924d21f635d47d28c4319fe09a40888c612252311471e911d20ce057415a88831e5a343c0688bdd24a139666b5875305f240a46cc8c8915a61f948af8d091322310c0068c4f1be639645808c9521ea3ebc85081b4a0530be464f90291605385e65f8e1696073314732502996c6002c3838e89212a179461452519b7e3b5a8aecb6d1d3a2fbc6068eb11f1207ec2ec8e251b6238fc7058d651b46410c5b19249193e333c68d8b3d182e34ac6208ec91512314c6138ea71a421d048ae8b63193e3a745f78c0d1d623e2459e8c171882309c7648d2124a22a24690814b0e8249347d28c611d7d49466b587530fca0be48af899121f6310a8aeca81194a17ec8c88d671b321c546a78c891aba3f2c5f183f91f26457455f8d6b15ae3ebc2b48d74a49f3d3455b9060a2072d346ea51ef932247ba5d4cbdd1752303a70bc6ab1ba934866908b0b1c2d492674e8bef181a3ac47c481fb0bb2305c59e924917d638946d88e3f1c1635946d190431a5630846208ec91bb2301c8d4912916da08a47588f89167a305c8218d2b18823b246248c271c163a9c8818d1b16c6493c54085fb09da49446b587e509ae3b648dd8a55002231c46618cbd1bda36646cb8dad116a14e46838f10a4933a745f78c0d1d623e240fd85d91c4a36c471f8e0b1aca368c8218c2124922db474e8bef181a3ac47c48b3d182e07ec2ec8e251b6238fc7058d651b46)) (q (ReplayFast.packedGroup 6 0x3e2459e8c1722ba31046138a651c162a243a0917d18863e946f4924b149647fc54087151c3a36642f18ad71de937a66248a891f4a33d45328e0b1946333c59e8c1722ba31046138b730e8233a45bf8b7d2496292c5408ef5194a2b5c6cc92839c3a1c5492d8fc11a7a336c6d550f1a1e243647588f89167a305c92e8acf98823b22878c69507ae371c5328dcd0bb229848788acf1f123ac46d292211f16485c90e928315ce2d846f48a9b161a2c4481e8e25207236c474d8de30fca37d41fc928516222c347c48eb11b4a40f47c590391d3637d41fc8be30fca2d84940830f1ec229546a09095196e422a940cc4916222c347c48eb11b4a40f47c590391d3637d47c68dc714ee4a0462487e521722c445868add15be2d845448dc719e648146e98afd07f22d842ef917f22be073c6578d431da52bf66e0853d24aa267c20e900d05a205bc1e8871d1e1a3bfc57e877b080d4a067358c7f02c235849408dc124aa267c74f528598421d4c64f915e9bd32b3c7c48eb116e63032939cfd524e54a0e87882f914c22b3c7c48eb10d2a0f5c6e38a651b9a1764910921d242e43c49418ce91f123ac46d285d914ca3e3406390cd1c4a10fc7358a771ac24a046e0899f083a49541688de8a5072dcc6065281a07a3e3453b87e521722d842ef8ed90e1a29540088d4f24fe374c2fd85751af949fe63f8c491f1640e45318ad3223e3c4c7b38d07012a339470991411c66433a93ecc41184d489e70192269b533b648eec0111a82353c6be818f23b949566248a8924a9447e641894b1ffe2bca81ecf8d176a40f26b0cc49151233fc26b8dc10a7a267c80680a51bd13a7e3008f12959f43c459e8c1724ba31046138acf05f21d4c5b08b73193e1f948af8f5d07f21c340088daf1fd230fc70b927520b23fc4659cbd717a6024a93acdaf198a37545a88ff124f72f5c5e983fe959f1a541eb8dc714ca37342ec8f871cba28fc8d290f1167a305c92e8c41184e382c5b98bef159e49ec5738b610fca333c8c98c0d183a49d465980fb1a3635946d14cb399662d849028a8119061f946248e9f1886328c8ff899122be1c1c2ef8abb2252365c6b08c789967346c6b28da2a4eb49d48eb830f0f923d8452a8cb31ab949d693a8b61223e39045f183f91b5149ee6cc8acf21e22cf460b925d1882309c5328e0b0fca333c5b08b73224a2a041228eb91d663d74657870d22be0fe47f8527998fe2b4c83252778ef24452892cad322493a7e6248e9f24ce1de293acb61061e1f247b08a55039e42546a18caf1da536a634f91cb1ec2422c52a8fa7996e4252892cc831892464c5448d651b46346c8fd91290a7a3f540a28af2959f43c459e8c1724ba31046138a651c161f946678b61232630745f78ce9018e10fc6cc8c7f159e475c75c8a8115a644945738c89189236a47d34acf94ca43c470580c71b3210fc674925d23262cf460b8c41184e2b9c8788acf17e22a0275ccbd317ae32942fd8d5d09f20ffa892cc891512314c530912497e317ec12287e516c21a7c6aa8d5923de1c346be82711cbd2b3e63f8c89189230745448c5314c22b4c6d48e15223e3e9c892cb010ae244927d3ca8918a6298471d8fb91f6e3e9c85282c5159d4496934906aa23f447c53b4da995a631fc6d491c2a407327c90187c92249399e6618e66a3df353c0088f218fca3b628ebcbb51b8538863f28f5ea4df061c65e920ca3f7177c6418b5f1892303426b917f14aa00448ff8ded1886499c0a2877920ce39ec6878d0710ba47ea6d4c30920662bca878caa321e1361e6c384ac974714f48b08eaba062017a939c14515e5480e0ae880f1da143c68788f891d6243648788f891d62485c6d2869507ae371c5308a65151237342ec92211ad6480c5538adf15362b7485c8f8d1c4a333c90e8db11bc649cc6108c9f16c63aac2ec8e2521722a6c6d88de31842368c0ae8b9d1ba617ec6088d8d05ee303a755cdc11d5609a45b18c9f16de333c7588da51f1a2c4c5888b0d15123e2c56a8ba31f5236a49378ef5176a329c81c8e9b1bea0fe466c9095210a3d0c8418707095a38847358c7d09e2475c53b8f211cc13aae6e98ca51992246c8c885fb1cd6304456b87151c02496c42483f9212a33a44e58a77244e3cd2901d0f11f123ac45b98c0ca47348e451f4f21841e435a710ccc515763c847104b9d82ba2d8c64f85d915123ac46d28ad51f5249bc5ce920302ba2d8c64f8cc51d5635e463b8bf123dd480e735920319fe24fc088856914ee389c40787c9023a42541818f2d1e5618e46878eb91b51480e63e8ad51d623694544926f1dea2fc42788e6114ee358c658922497e3499c0a28ebe9f532b545448a610d9a1cc450c8eef1ffe3ea47ea8c611d7d3ea67ff8a8918a60b147d49004a4234864730526f99d2272c77a893f14ed2e765448a4b173a33a477a51ef9cc223c48f74b9d9d62369400683891cc236a466e8d62a4e73e247588da50d2a0f5c6e38a651b9a17647128f8d21722c4c5888b0d15c62b7454d8aa7151231245b1927316c631245308f891d621a541eb8dc714ca37342ec9221243a333c90b8b9d18922a247c48eb11b4a286493792671faa2b5456b8e6119ea0e246e98e6b1b52387466e8be124212e765ce8c4915123ac46d28ad51fbe33a448f8a7717e231247ea814524052e766e99271194a) (q (ReplayFast.packedGroup 6 0x305c6208c271512314c5308beb19ea00341628c4324d2494c8c48cb11956337467881eb202e365c51389af186945867ea814515e5455e8d28c9f05f240a484a8d631b320c946218ad318fa499c0a290671a1e3b6c5a982e71baa3e646589166a49743647588f8914ca382c91c924b234a455c6fb8b3d182e45746208c2722c249946cc516184d22a24344919115022c0c56a870723fe310c62792671432492493a8ee6a497436475891571bee14f47c48b3d182e43c48ae8c41184e29947058a8914c629845498c4924aa3f5450c924b150245842fd860104d2464c2848cc31f5a464c5f6856518f23bac6cb8cdf09662ac471e8ea911060e5c4ce8c1b107a02ac46d8dcb1e9545866cc8ad70bc645828abceb11f122a4c91c9157188a46928abceb11f1243645328e0b22ae35946d151579a3643646248eb11f122cf460b90f122ba31046138a651c16464c54490f5150239f46cc8c8915ae497c75591569cfb142470e8cc31a9e294482e50f196da43c2799ce2f1e6642628d8d1d7215e052c579527f951246c493f4e3582f638d46628e7c9e6f1cc47ff8af2a01b09a429e900d0e3a13d2892ccd9209149465448c5314c24942725cc891512314c5308c491c964946366873114323bbc92890049c6f0ff479f4d8ba3ae42bc0a58d8a9e9f24fc2788ef49c9731242f18fdea4eb14f45448fd50b2e49d2708ced514a230fc66285a709ce2a240ae8e111c9637547308d0718a200347a75273904234725bccc4916f23e247588c0d1b4a2a24552869507ae371c7d48c83223e3f7c674891f1c8e49cc6418c4916f23e247588c0d0d2a0f5c6e38a651b9a17648928e36a4e7370429e92729c6f240c67c817b082a42e46d18b791c6e32ec79b8d789c8f475c857814b15e53d3e7a78b20a3d7343c75751d7a3ae376c53b527594be0cdc4338d8520e140f60628f069f0f31247d24ba395122e8a92ecaf11df943c687890d9a1b23ac47c48b3d182e3b2492e8c409d372a2474d50f18d2a0f5c6e38a651b9a176453090f11f0e485c9108e0b207a49d46b58b7316c22984910921d0ea63e2454482a90d2a0f5c6e38c0d15c22b7417c8c9f0fca3d748af80110bca0c944c88c3f1bda39840068c4f1642427468391eb1b8149d681e8a651f0e485c7058f8914c21a541eb8dc71b9a1764910921d151243c406f92751c8e246c6648e93175a2ec42fd8c1106f238046a28849169a43c434a83d71b8e29946e685d91f0e485c705903d24ea391c5309221243a3a4c48d8baf1756332487d8e44969b3704134853d213a31448908f2913ea2d345a98d0720763bf411b8e27067e3da2749c91b194a333c64f8b630bf63a4c6084e4794c2488490e86951c8e3e24544846107ae371c56e8ae3217238946e990fb1cc2358c6e082690a7a302c27a4e4796e630326b1d1ff02ea05746b18cb11c8d49d62ec922124ea2dcc6648a61243a246c6528ce9242e2a246298741199e2d8c3448e6b0bf6322456b9055246a2afc7d785691de949d690b92750bb2052c85c8e250d12374c6c58e6aa4eb2dcc606503d9f0e1a541eb8dc714ca37342ec92171c1643c481e8d3921e21a541eb8dc714ca37347c392171c1640f453085d9244248749419275048a2d845328a63219a333c8d48dc10fca17ec26b8eb91db229540088d4f1afa063c01390cea4eb2dcc6064d3994c2488490e869507ae34e45b08f8914ca371c86691a91b82177c8bf90fb23c2295269ccb73181936a626b8da8a50729842ec9221243a485c34a83d71b8e4a0c6748b610bb22a2453290b9219a031c71291a91cd6374c6e087e50bbe135c76c8d3923614a0e5b98c0ca07b29842ec9221243a485c34a83d71ad640f42ec922114c235ac5b98ce91f1229842ec9221243a485c53287410d2a0f5c6e38c0d153642e48668e25199e2dec5b18b7f189246a48be8dc11cc23f7c15a8ad515ae374c7358ca5250540f69388b73181949c67c485d914ca1d046e38a9b217243347128c49235245f46e08e6123fe1c548928dd309da17ec85a9270a24b052c56a91709b0f28cc4a78fc89c8b33e47c48e611b0e39126f4cadd15c2341c4788b211cc13e1e7588f8914ca2cf460b915d1882309c34a83d71b8e37342ec8f871cba28fc5b98de9234a327c8928b5f0ea60be43f28f5d22be1c340088e8907f236bc7f48c3f1c2e40f464f9274a07b41646598f9aa24b3ac47c48a651c161a541eb8dc71b9a17647c38e5d147e37a48d28c9f199e2cf460b915d1882309c5b98a6121e235ac5b19125207a464c544814b24c246445408ad51f4a3184579503d9b3240f45408ca50bf6478c749c7151d26496a81ec14b1b1544965328e0b16c6333c59e8c1722ba31046138b731512314c87889eb0e8233a43448d9919122b5c8928a81194a17ec8f19235157e3ebc162903c9d3709a477a503d93d61d047a68fa524d63184830512598fa3d3493590609bd33ac47c48a651c16464c59e8c1722ba31046138b731512298487891a9225237a46b58b5f0bbe135c3f28ed914aa00446a79125018e47fc87d8c42a24b36648928eb11f1229946cc84d722ba382c59e8c171882309c2ef8b5f0fca3b640088ded1a9e29546678ce923622a042fd8eb91afa063c0138fc8a24b449454085fb0aea35f28d8cc7f189208a456991151a0e46c26f4cc491d62) (ReplayFast.packedGroup 6 0x33a485c8b61243a126c7058da517d62fbc7c68dc10bbe135c76c870d14aa00446f6927f1502374a93fcc7f15a649fc7234f8d98922a2461b92551f1a180453b51d796c2135c7b14e99a1e23d645f690d9181a1a541eb8dc7218a29946e685d91c4a42e40308a9f244236c490e8415242e2a6c6d28bef1d32475c74c90f11eb22fb486c8c0d0d2a0f5c6e390c514ca37342ec8e252172018454f92211b62487420a92171c163e245448add15362b847c58dd315aa3ea45bc90dd09ce2c0c7288e1100162fd46e0902104d226747738b4924ea314471a51d79cd62b5c72590dd09ce475c2738ad700c210545448fa91e9e362c25d8fef040a39d28ebcdd30bf6478c1bc8daf1fde2fd44ce4e99a1e23d645f690d9181a1a541eb8dc7218a29946e685d91c4a42e40308a9f244236c490e84151512314c6d28a9b242e3a645f78ce923ae43c45f690d9181a2a7c34a83d71b8e43145328dcd0bb248847128db1243a42e490b8e0b15122b8c56e868921ba31245bc8dd31cfa34e46e08ac72019475e7358ad71c964374476829723ae3ea46e985fb1586478a8ebcad719122a7c54d8f4f1dea3d348eb81110ad241c48574ac3958626725bcd0f117da4364606869507ae371c8628a651b9a17647ac8a9f2442487490b8e0b17de2b545bc4f8b9eb243c45f690d9181a2a7c34a83d71b8e43145328dcd0bb248847128db1243a485c7058f8915122fac6d28f8b207221347338cc31b823994134800b0e0e29447008c3f1aee343c6c38e1321ba139c48d8dd51da2328468392109c2714f45448c49186e3f54709833708023bfa69ccce90d2a0f5c6e390f117da436460690c514ca37342ec8e251b622a7c910921d242e382c3448cc321ba31245d191571b8136a65f582971dae218c3bf8fc8a19b1f942fd91dd1eb93d6686c869507ae371c8788bed181a43145328dcd0bb22a7c9108e25243a485c7058f8921723d643f290cd1eb243c45f690d9181a1a541eb8dc7218a29946e685d91c4a42e454f9221243a1f945af92171c163e245f58da90d2a0f5c6e390f117da436460690c51eb229946e685d91c4a42e454f9221243a485c7058beb1b4a3e2c81c8bef1a72485c34a83d71b8e031c7358c7f0bb210fc5bf8b7b19d231246738a9f244248743f28b5f1f1236946768ad3223e391c94191151ac249dc04a899f1cc2384c6e082b519ae177c9298ed89a732fc46e94da99b52339c5f68c0d0bb22a7c910921d0fca2d7c7c492170d2a0f5c69c923118922a245f58da51f1640e456e8ae107ae47ec730800d188e18c45908f7b1a0e21741668c73207634c470952319cd62b4c9158e6123fe295434f8f609b53374c12285fb1eba36a452a8dc123fe49547308631246143368668753193e40a48b0924b1cd6374c4c88ad318fa3984933814515e548ae933814522e149de6249267020649da7acd0d90d2a0f5c6e390f117da30348628a651b9a176454f92211c4a487490b8e0b1f122a2485c8da51d322fbc6b58f59219a48ac2ec8e2521722a246d1815d245a176471290b919d21a247358c8915ae37a485c8a8918a6368c54f8a9b1f522e7477a8f4d1f1a04442b490709bd3374c6649156a45b358c730800d189e43ec6238f8d0c622e746f4922ca457370491590b915122b7456f8ce90d12272c7358ad71d361d047d490af1ba6475c48d8cc90bf6489c79a522ba45609a45448a9b15aa3ea47739275189e39848ff87070b4a2c0c7358f4f1cea362a915cdd3123617ec91591e31a0e1c5490c91e0a44f489c8f15071a0e23ebc8508a349eb34364878869507ae371c5f68c0d218a29946e685d924422a7c6b58a9b242e3d648788bed21b2303434a83d71b8e43145328dcd0bb2389485c8c4924422a7c6b5921d242e382c7c48a8915c62b745f7850923b21764712850916c631246738db11f122a6c54a8da507ae371c56a8fa91906447c7ef8ce9123e49c472387c920b61c1c73190951b8232bc65451d99ba6330c8ec8cc322ad47666e082690a7a30dc8188f8d1406476427a8ce9158e2e8a7acce6b15ae392a86ccb6d21b129de67484c3222a267c53b4a9380c2073c6a18e8ea2af15d46bb8d8d05ee303a724cd65187545865af9160a39307ac8e45239852e3de26cec68f1b39385e61f8e16a237111488d4a818bf636a2925cb5f0ea60be48af50d9a1b243c47588f8914ca382c8ae8a61249635ac5f58a811d623e2486c915d14c2492c6b58a65167a305c6208c270fca2d7c91c8e4921b23ac48ab8df70a7a43c47c4915d14c2492c6b58a6515262a24624925519063f54300812b028a0cdc7ac8ad315e53d666418eb11f1236648fd8c430fb239ec7898f59083a165c7fa4e49a34a1d4c64f82f92052457c6cc899115a631f46219267028a2bca540ca811d623e2459e8c1722ba31045f88c26a2c30be46ab520596be031c90251fb8a12031c8ff870720b5455e8788eb11f1243648ae8a61249635ac5328b3d182e310461387e516be48e45f585df09ae3b6452a8011039e350461f8ded22ae43c47588f8921b24574530924b1ad629947058b3d182e310461385df0fca2d7c26b8ed923262a245f68c49190647ec2ef87e516be135c76c81cf1a86031c284905aa3f736645698d651b46346c8fd8b7b16fe458445a8c890e1a39240088eb11f1245745328e0b167a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3d9a7aacca31322481c15a9083196240447028daa9be737cc7aa4ba397de30cc2ec90bb185e2e3c5c88b350d2a0f5c6e38ba3154e2b7c5718e9d217230b46d990e91f12438c3a0814b0f5a38946d88df1150e483c62f8ed516722b5c7a790ef11da3b7c6e98cc9104248fc6e082691dce337c6dd8d1911be389c30d916b1b4e0ffa62fd20f186617647128db11be22a1c55390e921c627ac35182290e822c445868a9f153642ec61790dd18be05ec61985d91c4a36c486e8df1154e43a4871814b217232746e98cc32036002c72d4ba396da2e8a6ddc8ed21f642747308c51041e15846dd4edf95ae31f45794ed59daa05ec0059021049e1d7466f85f51a22389c0888edea41f30cc2ec8e251b6237c45438aa721d2438c3a08e9d21762e345e18b9107ae333c5b1920f193e3f9464f8cc50d12404c7324fe596722b5c7a790ef13961f247a1908709a63f946d78bbd24823a147ce892117f1483e61985d91c4a36c46f88a87154e43a487189eb0d4608a43a08b11161a2a7c54d90bb185e437462f8c330bb238946d890dd16c642e46678df1150e2a9c87490e302961d0459a8c2d185e36cc6d18b8d1722483c5b18ccf150e052c5c68b8f1722371c61b8dc1193a374c9058379246a3f946d78f36a41f34649078c330bb22b546ca906514fa35e47a68ce9201d483e6e98cc3241e443262fcb39191231fc7258ad70bc63d3c830906b1a323bd47a68c5f030629f453d8eef214e3d9c754825502fa31643b1906f0fd63c7a64ecad522e12cee6408ead20d6008c71d4ee181be1eb477887a11dc1419663b906497472e8c5f790bb1a562cec59a8c27185e2cfc5b98c0d1d623e247058c9d1d4e46f48548733150e395c3a090f320be36645c38d651b4543ce72b89eb0e822fbc59d8b35184e2cfc7758db10fce28fc5b98c0d1d623e2464e90a9150e30bc70590bb1a5646948798d9918fe493c8c64b8795ae34ac82090b7170d395e5f78b3b166a309c59f8b73181a3ac47c48c9d21522a1c5d18c2f1c163a9c85d8d2b237a1ccc60e90eb15ce35947068da3208207f472b905f1b322b5c85b8f4d0d9a1cc450c90072002029476689cb16c6327c3e490950e6e13e40348ccf171a2e445de92411c8224845fc8e849d9b2b5c6448d2121de379c7664e5797de2cec59a8c27167e3bac6d887e7147e2dcc6068eb11f1232748548ba3185e382c75390bb1a5646f43998d651b4641040fe8ae7150e46948798565034e36646448c7f15ae395c73984970d9a1cc402f8e3b1dde40b45808c231ecd3bae5f78c330bb23892879cba117462fbc60e90bb1a5630bc5c68b9116e630347588f891c163a9c8de90f30e6642ac5b18eeb17d22b5487e8cc3221a2f747e24be98e822a1c85d8d2b1ce641046b28da29dd72a1c85d8d2b1a4235946d190410aca07f477587311ffe2fa4661910d17422e345c88b6317ba3f125f4d0fd15aa45c2775cf4d1dd62b5449f90fd21de1e4c5f4506590e6419262fc2290e822a1c7a68ef514f615a47d78c5f18d23d9a739c565170f07f47a64ba397463e247588b7318192e8e5b68ba29b773ce42e184d3204236ec5c3824e97472fbc5d18b3b166a309c59f8e7317de30bc7058f851b621f9c51f91a517de30bc70590bb1a56417c6cc91f121e241046b28da2a3e32b5c85d8d2b151230745c78d2115ce35946d19041216e3f7c87e8cc923e232245448c5314c21b3439892511dde400463090051d5a441a8f8cf4f249243bc89491f1241943c64f5874115ae3224544925f1eda493e56b8481249d3f7e56b8c891512314c5308c7d1f5235d47a68569156e49a48304ba397463e247588b7318192e8e5b68bef16762cd46138b3f1ce62fbc6178ba31c9636645f78c2f1c16339c85d8d2b17d243f487a918c97d3330c80d800b1cc92e8e6248a8917de30748758b3b166a309c59f8ce917462fa47c48eb116e630325f4cb6d17de30bc59d8b35184e2cfc5f48ba117de30bc7058b7319d2339c59d8b35184e2cfc5c68b8f193a42a45b18fdf21fa330c906910d246e0de492d8fe51b5e3cda5f4cd991c9639ca5d1d129186e2b9c7068ba317de30bc60a8e0b1f123ac45b98c0c974742a45d18ad515ae2f745f48ce717de30bc5c68b911c16366487e8ba1198644345be8fc49ce732748544e4b991231245448c5314c22b5c9288e731c953cde2848e849fbf312456a8c8321ea3cdc7ef4bef8d2a0f5c6e38bef21e22fb486c8da5242e303454f90b9218a29946e68e0b0bb23e249108e251b6248747ac8e991ad6126c5b080611f1a396434a83d71b8e43c45f690d9181a43146248f8d14ca37342ec9221153e3a646b58e2521723d640308b61243a126c90b8e0b151249e434a83d71b8e43c45f690d9181a43147c68a651b9a17649108a9f1d3235ac5b08e25217248747ac849b242e382c7c48da517d62fbc2ef84d723ae43343868a5500222a4c6e98feb1a7a37b47358ad318fa48ac73091231c8e058493f52799b8214f47ea8145052e1a7c7b0870d152636bc735899d19d617ec93c8dd29cb3437427387531cb23b048fc8f5d1ba6341c735870d1b5e3fbc25d89c117ea389c4ce8ceb18fa2b4c88891b11ffe161432e90d49f1b1a541eb8dc721e22fb486c8c0d218a29946e692171eb217649108a9f1d3235ac0988e6b1c4a36c410390dd0986) (ReplayFast.packedGroup 6 0x2e928b8c26120b93db60a58f6d1d7d4356544909d18da2a9a795cf2b1e3130b666a8bd9226d462e57d90769d0731247d24b3985ea3a32747c4c51bc1438e6649052a32b313c0068c91117e4652874cd771ba52f367b08b451851394e7298bcd1e312a9e0d59092a0ff14746668f18a09f09142fd8d7c94db1d4c3088e20a327331c7694db9a02238146f78db89ad736d46b54c1d9a5638fc6d190429bb737fc6ec85e69c732cf460b8c2715d23104705915aa1c30f242f38ae51b4a43845f78e39176a368271ccda521c22fbc6ed8e389cbb28fc861c7e71b62430c6e78e5c9b4b36947588f89183a36ce5748db3232529a65348a63143629b482750db9c322f0c6ec4e19968638645f7510997ba186c91e4acf967a305c5674f2ba092151a6b8ca6f153243068608b329c7f38b46b28e251cd636c471f8dcc97472e8c5748d709e633cc44868f2aa37b39ac6b24ba39bc638946d84f859f0a2ba47054bef8d2a0f5c5f78ba3237a42ec88490db05f241fc61985d91c4a2a9c87490e3029642e45c78b611d1e2ce43308e832316374a747cb8d171e2e447475109a17641fc8848b39154e43a4871897d166a30b46178db31f123ac45e18b8f1722371c5b090d51866176471290b9154e2e345e18b8f172219848b88dd30d5e44d45c150d59b82435487c86611d3a1c3452a8daf246e3bac7e550d5883a267c86a5135a26a1c346d78eeb1fe144265c68b8f17223a3a83fd0bb20fe2ce48848c330bb2389455390e921c6052c85c8b8f217a462c6e95109986617647128db121ba42e461985d91c4a371c6678b5f217641fc59c91711ba62a9c87490e305522cd46168c2f1b663e2456e8ae1171a2e448848dc115b239846518991210a2d7c6678aa721d2438c4be8b1321d6383459a8c2d185e36cc7c48eb115ba2b7c5c68b9119d210fc87c91ad083a3bda842d08517ba2e7a884cb5f199e1abc8845171954e43a4871814b15a645c283fc0c720fe327c8098b02a0ff371c61780c7186617647128db1154e43a487182a9166a30b46d98f8921722b745708b8f21ba41fc61985d91c4a36c486e8dc7185e031c55390e921c6052c85c8da3166a30b46d9900f1af2481c61780c716be333c55390e921c6052c59a8c2d1b663e245c68b9109ae3d5473090fb1a322f744398fc5229e16946878d1ca40f37048d48d1910e6165c8a7507f9ba641fc6618dc1240e2b647304eeb80c2093a89acbe319a22d8489a8b82a37b2db48de512997c633445b091351b2545568fb91551e7146f65f791bd185e382c7c48eb116e630328d9cb012365462e63e8ad315e547de28b91f71cd22f948c551bda37a44a45f78eeb17460be464f92171d623e2460e8c2f171e417c6cc90bd18be31f4569918d199a32fc6cb924102962bca920cad318fa333c87590bb1a562e345c8851715ce35947068da31cd241048b181eb1d6e2ef440c91f720c546365698c7d231a052c579518da17634ac8c690eb15ce383428b82f916be327c6678b93171a2e4463e8ad317ba2ef49208f931a3e34243e4899119722c048e78de7188631cc5ad841d058615bc8b250bd85f242f28decba31dd60c8417c8c9f17de2e345c88b5f199e45fc52a9095008e3f128dfce691922347c8fb84451849325664a8c24a0ff2d7c063907e9dd72db47754e9d96c2130c1878f609707135c5b0917f17063b62775ceeb1b621f9c51f8e9d234a2dcc8df520f9a0e040c6de5109971a2e3c5c891089d3b3a745d1920f17de30bc5b98ccf16be30347588f891c1642ec69591bd1d4e2e345c88d651b4641045d4912923521ccc5ee869f1ff60bdc8968d1d1ef238f46878d1103da19e44878ee097532e345c88ba89d3b2e8c9078bef183a43ac85d8d2b185e2e345c8851715ce2dcc6678b5f1c1a30347588f891c1635946d190411d3a2d7c66780c71986470274ecd9918fe22d474e912917ba367c7fd8fc51b5e0bdc38a8ec71cd210048778b8f172233c424b875d052e3852877d0ef087e1f2473a92331c8143be60e8d2115ce379c877906d083a460274ecb5f199e2e345c78b910d5e44262ba8bdd221235f2747c66116c22e840bd8e8f049e24846d78d9ea41f2db49074e8f8cc205ec0988f61039e350c747520f98be483c7758db10fce28fc5d18bef185e2dcc6068eb11f12382c8d28c831d3a031c5af8ccf171a2e4459a869f17ba2e7c0e7878719313a766cc8ad31d3a052c5794e9da17634ac60e8ad3190646f47538b5f199e43ac617851715ce3594706869f1b46410445a8e9d1a1a10fc6f8906712023adc7ec881918862cec6e287251cd1317e5f78c2f21fa2dcc8df8e0a99333264614520fa41e3e247588b731819483e7758db10fce28fc60e8ba317de30bc5b98e0b234a303487e920f17462fbc6178e0b16be333c85d8d2b237a3a9c0638c5f09ae3d548078c4321f61ccc0a58b8d1722365c439914f1a1e2f749224c5f97462fbc0638b5f199e43ac5c68b9115ce383426b8bdd23823fec65782f7177a39dc720520f9b3243f45698c83241e052c579520f89ae2b4c6418b5f199e42ec69591bd1d4e30bc6b28da3208222d474e8d0d087e37c48338fd918860f2c6e24df1971a2e446878bdd24893a7660e90eb1a422b9c7068ad321de468457951c1971a2e447698bdd23813f6662581451ffe499c7ec894b034e)) (q (ReplayFast.packedGroup 6 0x2ab6431863920993fb648d8a691fd92b265648ac5155935fe3c98aa31afd486e261849b243540be34f8131205d2c2e5858b0d223548ce5b183f92465343668689cb23c93ace1228eb29d8b33846898ec49e9f2b5c5438f4ea2d70cfc8b550ff95ae15c487f4bfb9826286c5fd50df991e06ac86f4ab599922ad2602cc131809487654f921c98af315c84f4b07960e428a848cb072121426e547909a96d72dac6e18d00a12f2da484b4bd597aa2d7467d4b0595c22c1456d4dd99bb2179a70dce251c35442619f91089bf733b46fd4c2d8a3a30b27bfc8511efd2ef66688bbca3a70e848e9515f96be457a801c3af200534ee5518d3aa36b1a7c8da507f99aa41fa925cc9f2495480e4e58b6324054476543911ca3fb07ac8fe517f96c245fa736c5651cd943e62f190f8a1db320c5794c95888a325286ac67321a93e1e5428f869c3343b470c50aba1562e9e5d38a68a20336d48804bf39b6a4872738cdc30d1e2fac7388bd9052e3dd42d288eb1f9237245f94e719b8633343478beb1ce23ddc6168e5e97e7161c73f4f77840a06dc7bb8bf31cfd39c64eb85871eee360c73f4e87971e2e447434b4196823e02885cc9f07f2442a60ccae71bfe44c42f38bb51831364e28b8d1f1c1937e628b90e11bf139e61eb8e6097df370c5f74b3785860584546cb411f992e9e7e68a9716832db48615153997a454a6e1cb6d1b862d045b08ba7151a33a459b8e79199220cc6c98e710e1a00447f38c3f04d6327c8b9907d1ba939e673c8a8d19d2307c6c791d51b62387c5db921f0586430c7e64d8f9cf22a3467491391b1e36c45cc8e9c9cf32e9c5a08a8d19d239e48cb4dc38d3e2d025dbcbb71b8645d48e64b4196da2d025a1d1cb21152e6660f8b4317312ff64fc90e29d3b387c8ba517396be2e9c5468ce9199220cc8b990d0974f3a745d351f397ba34748d5814723e52e9e5b68b409d3b1a7c74e51d5983e2d0c82291d51f9946d65ee91b49d3b3a745468ce916be30a452a81cf1a9a36fc5af8bdd174e2ff414b8f78987b47b46e94e9d9d3a0c8461e83d71b8e2a346748b8116862f047488dd31b9e42c457390451c5634846ec8e2501be17640fd8f891b823ac48b48d531c56348406f8653075e10745b94d5397fe33346a991391d4a1c1c528836d1a7a37246858de51cc210744b790fb1fea3bf48e28d0f09ca40ec0298e7f1e32233474a51699d222b9c8588e2b178237648b48e91216245d474e82ff1a7d45a65ff90b122ea2e046e98e2b1c4a17640fd8f891d6230f41eb8dc71d3a0c846e08d2101be373c69f8d07041e0ccc730903b12de43ec8e284e5075e3c0274accd31fe13fd620e8ff49aa72a3460f8b431aa5378e6698bdb226d3a4674e83211d2238ac61e83d71b8e378c6e081fb183e2d0c8ad8d2102963a548b48e6a9bc7165c7158d21029647b46f18b43183e456c06f8bc11bb22b9c61e83d7151a33a481e841d16e645a473581fb22ee3e2281ec5971c5634840a591ed183e2d0c8ad837b1782376457391751a7e40f47c481fb22d239aa5b9cf031dfe20b429e91c49a7f2a3467491e4a07b3ac461e83d71a0e0bfc107833317fe398481d8c85192240f26f1ce2b1b6234840a58a8d19d247b489c8e791d4947168e28de3043d3a4674e83211d2234fc5b98d25181a3ac47c481fb0bb23894603814b23be2a346748d8f1cf23a9269fcae71c1a34fc8dc8db122d2363c5468ce9183e2d0c6a9910e9bb72dcc6ed525b96e6496a6e1cdc31b49469672e91a4a15f2f848984c0196e62a6c1618c00a28f2dcc34a8c01228e40da601cb731805438685790e09f9f39747e74bfb9cba2fea861d0c3207d373e6e78db69f372dcc7cd4f9f96e63e7a7cecb731f393fc65b98ff09f972dcc7e54dff96e637fa706ce0d21c130f65b98c3ca2d32a346748e791d4934fe69f8597151a33a40a5906718fa363c73c8ea49a7f2a346748ad31b1e39e47524de3983e2d0c54b8b32a38b307c5a18a9916654276544909ca3db31f456990669d2b31f45698af29aa70b0c5994b9997322a3460f8b4301f62cca74ecdcf151a33a45c08c1f16862f0474e8ae71c5637646ee8d531ba636dc71290450bb23f340fd91d51f1244e473c8abb1da6416c61c8cb118e2331c2848bff1d2a348a8eaca8d183e2d0c45a8b329aa73a746a98a8d19d239e4769905b195e14248ea4d539aa6487c8ba8a8d19d2387a6a9ce2b183e2d0c690814b1f9a41146d8913918fa2b4c579521f983e2d0c546816101f644e490f4e9596e62f047158dd915ce2d846ee8d2106f630f41eb8b091392349c74a8d531cc245d41668c9123da3c1274ecc1f16862f048588e9d1a4247146ec82291d623e240fd85d91c4a36c48228fcd16da320c7128db1183e34ac5a18de316e62a3445a8d8f19d234fc73c91691da62b9c6258cc720ae39ea74eca8d19d2307c6958b431d3a41147e68b6d1bc603ec70f8b30a163373c60f8d2b17022d0c6e98db7216246da74ecdb11d3a2db487090c316e62b9c8cf8e0d237208a45468ce9183e3ff48d38a9d1a7e40fc8b48fcd189643ec10f910f016605847a48d8f06d639e478e4e9d951a33a46388c7d1b1e39e476950f995ae2a143a08f8714963bd28c9c95d232544d631c9048a2a333748a84b838baa0ebc781521399963354909527397ba49ca5d2cc87123e) (ReplayFast.packedGroup 6 0x208468e82f70b4a363484c8cb1221643a26c1c2c3049238ea7b2cdc3193e44f47b290d0a1d336c48228fcd1842410c8748bf29fbb34ac6b54fd397de3d5c6038dd90a3a2b946d051bf9f9a35aa620c833236938ee6e1814b180e43847ab8ddb07ae371c5748dcd0bb238946d8910112022a3c7f14ac197de2b040a58c0715ce43844808e3b1c1a38545ae8f571bb6376428b900918823e248df8dc317de31047c48ac10296301c57390e1120238ec86d8f571bb60f5c6e38ae91b9a17647128db1208a37640a28fd31fba360c7ff8c9524da40dc26387251b8239844b78b0b189e42aa64acdc317de052c6038ae721c2240471d8c411f12360c7ff8d0715823d5c6ed83d71b8e2ba46e685d91c4a36c46ec90db1d6e1f848048c951cc21c942d7892b206e3704697841d0d163c3423c90d2a37f47dc73491bf190232347de8c25206e34245398a8b1ea6007c697820110423dc42e18d811ce93d4e5f7814b180e43847ab8ddb07ae3e247308dd9206e2a2c5398dc7206624140278dc11ea6240c15a8d050cd236e479288eb1a1e2f7468e4a8ba06624145774a73a06624146838aee9fff2fbc0a58f57180e37648708ddb07ae2b9c706900905fe04e481b8e611bd632526c1cdc30296301c8708f571bb60f5c6e38ae91b9a17647128dc30296301c86d8ad11582364c5738e0d1c2a3d5c6c18bdd03c60a5c7b982f70b4a23ac6c68dc922763c6466a8fc89b07052c6038ac115a2436c6e990431b063082764ca1b17e5360e5f7814b180e2b9c7068e151eae37645ee82971b062b946d04d838a3a41fc6c18f729b2733346658fb79842374c8214c419b86052c6038ae721c2240471d8b011d6e44048478ac115a2436c6448b3d182e2ba4705915b23ea39245678c4118a62a246138fb315ae45846b54ac19b86052c6038ae721c2240471d8f572202376c1eb8dc72066180475b881918fe43045608c6d163641b45748aa31b9a17647128db1151e3f8c5598f6695832a8c5f78dc30296301c75b881918fe2b9c70690e1120238ec7ab8dd92202376c1eb90db028a32247de90371582370c0a58c0721c23d5c6ed83d71b8e436c5748dcd0bb238946d88fb715d232240a28c7f1b263b240a5910121c23ffc5398900958341848368ac123ee2a2c7f18c6f18a2312c6248a1b1c723e247308725159131be0a28a8b206618046378c7921212a3e60390db1f6d43066e1814b2202301c8708f571bb60f5c6e390db206622d44cb8fad14e243045344a8b95162a3c6374fb7952e3eda539cfe3156607ac5398bef02963d5c6038dd915ce43844808e3b1f7a40dc63f8e0d2066180484d91f71bf2341c8e34df99b86052c60390db14be286c71c8f8914d63d5c8708ddb07ae40cc3008df915322a5c7ec4df99ece39846288ac8a137370c5f7814b180e2b9c86d8a5f143638e47c4890121363adc40c8c7f1c1a3d5c6ec90e11c763ef481b8e151bb60f5c819860120120514644906b192a2b047308c6f18a23aa46e18d07180e2b9c86d8a5f143638e47c490e11eae376c7068517104215845648e6903c234bc1008f71227a170a539c5ff14e5364e0a5910121c240cc4808a8f212207ac7f14ec998a631246374fbd9602052c5738e0d201237ac3458fbc95932fbc7ab8c071bb22b946d0851d21ae454446b4ad182962b44880cdc3180e43847ab8ddb07ae371c86d8d711b692b460a58f5715a1468617f907e9eaf2b9c7068be717d63902568cbef1b862ba45728ad31d6e423c0a28c89157a2b445548a871eae286c63e814b180e2b9c70690db21c233cc6ed8dd907ae36846e38be11b9a17647128db1208a3e048d0903722022ccc54b8b7116de2b24764901523ee3af4475851d061e3472880cdc317de052c6038dd915a63adc847814519122af45688aa915ce2ba48708ddb07ae371c6e685d91c4a36c48d0903715ca36845f088b70c9e2a1c7ab8c7d1c1a40241e88cf314d22b3c8808d6b15920c3c8fb851d19aa34742d290490c7237042cb882d1de1468663e8ad30296301c5738e0d21b643846798deb23420b0c5648fb7966629a2568cdc317de31f4569814b180e2b9c86d8eb710324384819890115a22c0457f8fb71b2637e47568be707ae37646e38da115d237342ec8e251b6233ec66c8c7d15a63adc40c8ead19d2208423d90990e6e169479c8d071672147468e4b3982962b9c7069033120a145c8fb8e6903ee2ce267dd037058609245998a691fc53d5e5698abd15ce3adc6448a61211e2a247d982c51eae298c5308ad3157a052c6038eb721c240cc0a289011912423c5448fb31602364c71d8df917ce0f5c6ec8e0d1b8e33ec5f78dc318fa2b4c75b88191d5a33a40a588b5092e0b0c831903723ee208423d9155098e0bfc6e091a499f73eb46268fd4a2b337648ac4b5d97ca38547064f5794c6298463e8ad3157a40241e89033009e3adc40c814b21c205144808c89211e2a2429e92671f663f545808569189a31242cb8e3b1dfe3bc47f18ead092e1fec16190631eae4384011818d1c75340664280951cf5428e3bf84ed10b2303c6af8d7ca13f2c348e88c071bb52b8e56e8ae309e92a7e5868b11230d3c862ef8f209a9b2f6c68e4fbf9f7e35348f2cbd51011495e46b82b124ad432e5ff90cb1bb5446e293873723b52eee5f78bbb176636846018d251bb1))) (q (q (ReplayFast.packedGroup 6 0xbd47ab8c071bb236846398c6d18d6319c6318d13161e2f8c1d78d1715ce383474691f7164a252481b847b2116423467d85a5183e40247fc856904d222dc8808fe7028a0cdc7808afb206241dc847833109f53fe650d8ff8a01320848048fe7066e3bfa804cc0715d2405c1eb8dc71b9a176471290db143645144168d4d20123bcc1a78dd3108a1bdc79151d595d2405c1eb8dc71b9a39ac68691f49b1f0d3c68e4c1f99ea4134825507d9cd647d28b9cc071eae31c48b98aeb22b145ce5ed83af180e2b9c5ae8f571bb2368417a8cd9069e3a346bb89490e2a40dc23d9098964709c42268f7298ab2bfc62a4b39a02e0f5c6e38e3f16713d1e7a38b231e0d3f9e544853d1fa93dde6278d509ea733e46038ae9202e0f5c6e38dcd21b630848fa90431ea639aa56dccdb115e426262acc8f035631525f7cce71d41477609c8f2a9b87370c8ee4d719b8635c271ccdc31c713e166e18f84983b370c60e4e3f9b8638fa5d1cdc317452fc66e18bf0a2bb370c8ae51a59b8646928a2cdc3228944f66e1913c9d173a2c5f750159b864052533cdc314cd40de81b8bee97732ee45f74dcd9b8637327cccdc31f31397e6e18e5e9f93370c7e450279b86409a5e2cdc317893e466e18f909b4336845f74c979b86325a6b9cdc31ae53f0e6e18fc29c17370c7054d999b8636628aacca122a201e446b8f3e9673368c8044cfb97c642627eccd651b4636426fccaf71d19426e65180f522bd425e84b8fc6a123165c6f14ac98ea635aa637cf57180e218c8ac4db9917e3c12545cd2b1ad61f945454f539b862ba480b83d71b8e37342ec8e251ba63ef46f14a8b9a5630849258d6a9fa3327c8f189cb1fa1444e48d911294e709141388d591a6f34dc8274c2589da35f2892cbe30c7244927decdc315d2405c1eb8dc71b9a17647128da31ba635942cb8dc11c1539066e18c0715d2405c1eb8dc71b9a176471290db1a5645748218dc10b2e374a6f1cac118fa419a738cdc31fa6301c5738ae9202e0f5c6e38dcd0bb2389470690db1842364c3478e711bc63902585c14717ba360468e4b65994e2d927f0cbdd1c9944d65f08cd52269393614b913f1c9a3dca5b2c70716ae2d945b48fc6a477051c91d518f97c233748234da99b86073c6df8a5509ae301c5738e0d21b63d5c5ee8da922b2390466c91669b37370c6cd5009980e436c8218d2b17e53fe66e18c0721b62dbc5b88ff8a2c70d3c8ac4d9b96e22dbc7fc502f980e436c3e78d90a09b370c28b8c0715ce38347e98e69178e0d3c4318d0f19ea405c1eb8dc721b62ba4826902f0a7a38246e08e0b1b3645747248d6b16c6328c4c8869f24a62f340639162a05f370c5f7902f152e292c60390db15d2405c1eb8dc71b9a17647128db1208a3e047ab8dd92202286c6c18c051ffe370441686f7190a41dc80483d11e06341c3298401206e42ac4108d0ca05f370c8268c0721b62ba480b83d71b8e37342ec8e251b623ecc6e1901707ae371c60390db15d214f46e08e0b22ba35947248d6b1b46346c81791639b3247b656091eca09b370c80b83d71b8e301c86d8ae9209a370c525864f180e436c574901707ae371c6e685d91c4a458c6e1901707ae371c574853d1b82382c7248fa92499458e50d8d831ffe370456a9163231e35d2826d04d0a7a37047058d651b463642826cdc3180e436c574901707ae371c6e685d91c4a36c47d94c959b863e2450d8c950aca312480b874104523e1c67a8a4b07123ba46018ab115ce2ed45f08f671bb6321c5ff8cd50a3a413264ac3d71b8e43d46ef9021235243e46e08c9509da30ec71f8dc3143629946e38dcd0bb21594624874104523e1c63c8a4b1af635e477483431fc132562b28a1b0e823e1c67a8a4b1cda3ba468384b31c4e04742898f2ca02f3d5c80b4fe199be12cc7f0899ca02f301c8708dda979f24040a28eef15513ffe6e990431a562fca855d0452155442e7e68bf2a1832a5c5ba4d2995ce38325fdcdc31c7d43de87b8bee9a4b34945728c0294d7370c6b58c331b9a35c45328a6b14e22fea59fcb35167e42a46944d839b862ba4705915b159d45668ac8bee961f2c3c58c926d9c82383261ecac1106630f25bacb3317e52dde5bb8b7524f943a63e88a4b1ded2b465878b0917ce349a7d9ca1b16662fca847d08f1f652b065f7814b180e2b9c7068ac1163239045f190e11eae37644808ad121d249b48fb903719a611ec41090990b4a3472874c14b15ce383428b90e917de2b446c18ac102963d5c6038dd9218240dc8858c711b86052c6038ae71c1a2c647208cd317c63d5c86d8fff07fa17948f4908d0b4a151c8258f731e362f3c80b4fff82962b9c7068b191c82334c75b87e11a3a378c2d28d072132342488b8aa31c75442e5608d831d6e20648368497154638ea874ce691b062b0475b8819190241b424b8aa31c7543060a58ae71c1a2b0458c8e4115a22f8c23d882123d2169468e4ad19b06052c5738e0d15823adc40c85171fa647dc7348c8120da125c5518e3a9b072fbc0a58c0715ce38345608b191c822f8c7ab8dd92066241428b8ce91b0640dc23d8ad11a1e3f4c41091f71cd2320417a91839e4a3a346398d0723052b465f78dc30296301c5738e0d21b62b448708f571bb60f5c6e38ae91b9a17647128ac1163239048608dd91b0640dc23d8ce917c6) (ReplayFast.packedGroup 6 0x38946e98c85157b0dec55e81f71f6a3c1c21d8b069fff2ba46b985d91c4a312c80b822918623ffc6e98a1b208629846958e7b1e262a8468d864d0a12486a913cbd9069e330c726521ba43635aa889cd731cd5396e640802315dd46f657481f7075e30ec6b991bca4872f7c4108b1124853dc68da8d6aa2972b946924c2b9856313c625914a9a97208473a8d4b1ee1461e67a80791bc212245904b1199b211ec84c4b0d95ca3492601c82117ba30c40f18d1d1b360bda8bccbdf08f6422a7eed043087e3f7254fcd251a522ed45738a9f1bb630648bc8ddc9a4b2b9c6928c031c1a45645868b1117ce2fac8c350e98dca34945738e0d22b22f9c5f58ae5153e300a931cc7503d6498a7e8cb630f923f42689cd13206e42e46ff83d71b8e2cd45b68a1b1a36410c5428a6504521d0487890fb1b521f248748c2118923e1c2b291a918f20e247048a4b1dd237046d08e6d156236647058d071ece39246cb8c7104c2396a874c7c916c6286c5328dc71b9a2cd44e59095210205d48198f891cc2083c7b28cc9198a39ac7245033943629948194d13a17237fc1eb8b351436410c5b68d1b150a299487890fb1b52344c4c88e091cc23e1c7c490331841344e50d8a85217237fc59a8b6d1a361f3c3a090f1127e3ba455c8d13143643ec1eb897d17c60fe45ea8fa519ea38243e88cdb19463c3c6eb8d071821344e5588cdf16c629941eb8dc71b9a410c4be8d1321d22d8c50d8a65217237fc1eb8dc71b9a2cd48218d07107e444c6249226a227371c50d8a651f4a383c67a83891c1237046d08d991c162f8466e8e491a523cfc6619213095a46bc717913ea1d343a47c392269a272d8c50d90fb14ca371c6e68b352086333c4be80df04523c3c75487d11842344c7938d991cd63e246e08e491cc23bf42fd8eb91992246c67b91e322261c547008fc1212a21240148d0315da3f22819cd991c1646447244da998a2328c7048fa4a44f30847938d991cd63e246e08e490bf6332448d92269e4f3a847934d13966a410c61088d7095a38047a18ea11cd63d047244c1182323cfa5eac3f916c60f5c6e38b351436410c6288c4918422f541fc83d7143629942fd891b232230446cc87151f12398466d8cfa97ab30ec71f8689198a42543838ed29d93301c86d8d9116c6410c6958bf307f23b245448ae716ba2ba480b83d71b8e37347068ce10d3e1f945ea8a8b189203ec6898c4917aa2a245738b5d202e0f5c6e38e0d15d2145c52a80111b5247a46a78e69206637047058d6523aa30ec6808fd50ef1344e76c8f21179a09140638c470c020c2468980fb202e0f5c6e38ae91906470c73d8d99133e3702689ce491cd637ac63f8c67892e41b28ead163209d36a66378da897ab2d8434f8bdd1eae301c6ec8cf50712368466c904d1dba41243c583650b4a20248978bd49e4b0ff468e4ebb9f12286c80b83d71b8e3d5c6038dd919ea14f400683891b8239846d08c6f07962f6466e8ebaa0fb2ba480b83d71b8e37346648cc320f9458e7ab8c0722c545ce6248a890a7a3f528c7c079231d31ae7838af71e0129b63d48a6c97971a247524bc999b62f6c0a386491a9a36048444b69a09623aa7e3ccd916c9396e66e8ca71742396c00587071c0234f47e38f3f16d22f245e58d7716ad457e2ef8ca3018e1f948af52559b8230ec7058d64955f3be45578f0c9cdf272c7b24c1f857e4222547cae9202e0f5c6e38dcd0bb238946d88a8e9d77412475d503585fe3d5c6038f1919aa45627a9d01707ae371c7a98dc1234931563a987e516be345e17c8f5ca277332c89d4df9998e44fa686c8211a19378e5698de29faf145c5738e0d20662d7468f8c8d16020ebc5178653083a1a2c7eb83370e7a37e477950339eae301c6ec9033206e10743298b0f075e345c39e8c551b42241481a8c1f0a7a3bfa60fccd917c6301c86d8ae9202e0f5c6e38dcd0bb238946d890451f02440450d8d8321823e24602882d1de625bc60f8e6f1cc12b6e1fe904aa0672c3c7ab8c071bb20ebc68b873d18aa368466c8905206a40cc5f18ae9202e0f5c6e38dcd0bb2389486d882108f633ec2d28d8f15b6320459c8fff1876286c6b2916b1c163e246c28e2695b72c3c5f18c071eae37641d78d170e7a31546d0882119b211ec67d85a51b1e423460f908b1c5e241481a903315b649545878be3180e3d5c6ec83af1a2e1cf462a8da11042336423d8cfb0b4a363c574901707ae371c6e685d91c4a436c6308c851fce31aa92ad18b180e2ba480b83d71b8e37342ec8e2521b63ffc6e98c3b1436410c71f925518421e4c7524b3995a62bca8c5d18b1e0131ae50d8ffe9a2f301c7ab8dd91a2e0ebc329894905ea3a3268bd0371a2e31ac6038b0f17c60ebc7ab847b15b63d1c6388b390f263b4c383909919b2456259cc3af18d63d1c6428d17161e405c1eb8dc7167238fc8b98c3a95b72c3c23d882117c62ba480b83d71b8e3734683840109122b6c3c98e6b1a1a47d256dd01707ae2ba479c84d30e6e38bc56d90991cc232c47c48ed31b31345e63583af1a2e2b9c70691f719020bd47924c6b980e2c3c5f183af1eae37646318c73191e368417a8c6b1a0e194c200841b206e208423d8cfb230616943c98d8f23aa1e4c60390db15d2405c1eb8dc71b9a17647128db1208a272c21f8fcd1ea62b5c6b54c6b991e)) (q (ReplayFast.packedGroup 6 0x430c5dc8ddd1d0e348c5848d2708f620845c48ae721862ee486d8bff180e37747438d2310422c24693847b17b6320470c837b213231cc78285c31b02347468782f523053c1657390c31772436c5ff8c071bba3a1c69188211612349c23d8c81185e446c6b28e0b1f1238641bd8c311e723dbc683848d1e0a1a1c6974b898a4e1cdc2d28b8922d6476a5c4c4f90e6e2e247b74e8795ce30c41eb8c2f21b6446c6b28e0b1f1238645f28d27180e46cc73090c3177239d48ff85a49b4f39d46d38e86a1872b9c86d911b18620f5c6e390c31c7e37746038bff23a2349c5f28d2317b630bc6b28e0b1f1238641bd8c330bb235347698caf1ff631c465d8e611af227246dc4ffb99a22e345c88cdb0c92422c8468ffb202238144ff8daa9b7332446dc4d4d95ce2e4486d8c0717fe47446938bdb171a334400590251b021c1c6ee8be51a4630bc88d8d651c163e2470c837b18620f5c1e181632132353466d8d0f1cc222fc69650c395ce430c86d8c0717fe474469390bb1a5613c4161816120822a348408ae721b62ffc617911b1aca382c61985d91c4a30c41eb8dc7171a2e448948c3d06420ebc6e0508196822cfa861cae721b6301c5ff91d11a4e2f6c6688c2f223635947058f8918620f5c6e38b8d1722430c04a8653117e37047308cdb0c92381c7e7908115ce42ec7e68f83028e2f6c88d8e1921b62ffc61985d91c4a301c4f58c3107ae371c5958e3f1e1641e46e95081967e2d8481290889657320456b906a9e2b2b9c86d8ddd180e2ffc8e88d2717ca348c617911b1aca382c7c48e1906f625f461883d71b8e3be478a84c5165639847468d0f075e2f246e050c395ce436c603897d1c3237745ff91d11a4e2f94691911721762e345c88b6d2186420457390db17fe321c6038229171a2e445de8c511e2542067e68c9f1779446e57390db1bba301c5ff911b177247446938be51a460fe45c88bdd171a333c5b1902511ae0ac46d190bb1a5641048408e1912fa27ac61883d7185e48cc8448ce919b62dac88b8d070ca622fc6de8d991902319a88bc645222e20e478a511b95ce333c5c68bdd17222d8c7e285a51b4642ec8128b6d1f063e0486d8bff180e052c5e188210f9239d48b58d1d1f36446c6879089087e272c6588b3f1f9a44346438c3b15aa419a5c4cb8f17222e245c5824ea1032f748408ae721b6368c7c18f8117fe301c85d8d2b23a2349c91990411d42031c04a8b3f127e39b2840cbb917422e345c8879316c61f2481290810016351a696c2f51d1945be646916e9e8f3e0459f4e1995ce386461883d71b8e436c7a38e3f17fe37746968be51a4625246558bb89e8f2b9c86d8bff1bba34b45f28d2312922ee47a38cab8f2648ca83ccc8521b6301c0a58ad515e53d1e5738e19185e36647c48da31f062b9c69690db17fe37745f28d2312922ee423d882117b63344603837b18620f5c85d8b8d17222d8c91990251ff6272c84482f71f9a31cc66d8d1d190e398468782cd1e8d34b657390db17fe37745c68b911a4e2c245178d2317722f7473a85a5199e2d8c7e24c35986a34b405b9078a0832db48204ac996662b248694df3994a3e4a8bfc5df22fd39e68a38df31cf1372e7068a8918a629844f585171a3e2c049344e0d95ce3832936cae724d936b65438daca4fb2a1c49f8ef4982f26448404b3d967a305c8ae927c96af24fc7744f4580f23d12701ce0321a13e8e03c90489f431a247694fff999a04e478c4abd9d7a309a71bc7e513222d7c8ff8f4314aa12b471b8f60a44f031c7694ba795aa24fc8ce4d15a08634ac5f94d3384c234ca794cc9f0ea60be479451218d56448272ac2871da5440e54387cf1b59345e3a98c9f16be3b4c0058a511d1230fc8818d169fe32f843868a55039e36fc73a8b111fe134165e88bd922b1432e66081131e3534a65728d25176a2b9c8658d28a333142482d4c8b90c634728a4d149104235fe3e48b631afd45266e383d71a52405c1bd8d0706662104246825309fa37846158ae51a4a2b9c5da8ddb17fe32448a48c8b162e2a7c5ec91991a0a2c7c5778c71052e1424726913f1a1e0db47468d151ca934165d08bd915ce210468383331a5230ac5da8ddb17fe324427e8d05202e0dec5748c31174e2f6457388411a0e0ccc6948c2b176a376c5ff8c9109fa1234682901706f60aa46438c4b1e122a4458281b50a8a489c55e8fff075e3c1c68a82970a123e847d18d811c5e3de449d905a974f2e9c6308c4f143642ac6d88e250bb235cc1d78f071a2a10ec61c8cbb126e41745288b6516ae372c6558b671ea1466680b837b15ce34a46158bb51bb62ffc6488e5b1a0a0aa41148ae91862466458f8fb5227236c45748c3118c2321c8b691f521560dc48894fb59f6a312c7848a91160a151475382a91aa13a9e6b98e6b1d4e456c6b28da31cf63c4c5508d1b0c9a018490d8b769f6b44e46d88ae9186247d48558e6b189e35cc1b8916ca33346cc80b51499bc2371c1eb8ae71a0e34a46158bb51bb62ffc6ee8dff183245246918bdf19b232446838d2918562ed46ed901706f630c49218d0f069e3d1c6388c61190e32146408c211b9e410c8558dd3001a44e48b68d0921161e4c8cc4ba7986230848218ba715ce34a46158bb51bb62ffc648901705522ba47849227160a06d47da9017055235427dacd730bb2) (ReplayFast.packedGroup 6 0x405c1eb8dc71b9a17647128f5716c638747908dd3208634ac6b58d1b0aca3dac67e811123562d8c544901707ae499c7ea8e6119ea26447df51ab896628647744f6b9c4e0474132861b1ed6159c76d8b49133a14249368dfd15da397a8d2ccf317ba405c1eb8dc71eae46946e091ab18de051c67e8d1d05ee16941028d811c5e428c5b18fbf07f22dfc8cc8f9aa3572f0c574901707ae371c6e685d91c4a3e246e08e2718de051c08e91ab05ee23ac1028ded21462d2c76d880509da3eda8d2d0332349402e93e90369def43d45518e3a970b2f0c8218ed320ba2fbc5c28c2121ea346a7f1c41502f626727d8cc3b184b17ec61250a397862d8c574901707ae371c6e685d91c4a3d5c31c83251cbe472c8518dd31d413eb650d8ba71f5235aa547c2c3151e44048708deb1f5a26642b48aa31f623f8c32284971dee402c8344fad9bd632245448c53220249a4834849715463eb27d8c13f02163bdc59790689f5b2a246298a8f220243847f18fad214e3ec27d3c3f916c63b4c5a18fa70e0d2c2e6378b0a96872f8c5b183f916852c265878be300163b4c65883f921112aee5e1913d018e002c55d4d159786345271ccbc31b8e38e47c48dc11cc22f0c15a8b089faf145c7eb8e689b3f367c6d78beb17ce17ec6678ca51f2e2df492d90b5168a49ea7cbcca5203d367e5e88bd7199e32945b18d9ea03f2f445eb8ca3199e2d8c4c8901e98af330c6528c57178617ec6d78f971986333c65287151c02002c89f8d351f962d8c6ae4f97a16a44145a28a33129e49ec72f4c5786f24414519894f18ae333c5eb8bd116c6367a62bcbc306da44fc5b78ccf1f32409c7cd8ed322e2334c5bd8c571f2d40765728d249a6b38040058ccf1a6a2dec7694d359c02002c38a8cd320ba098484b4e219a6a3882584d13d1322328c92b4d379a6e3c825c8cc7d15a62bca7c9cca50aea1abc7c98d7d0eee3b625c7c6f70b2e41da87ecc4901f631e2763ce01241541ee5e185651b21498e56b9262a1cf313c54290e6974f2e9c6b551d382ba2d8c64f922524061f2483d91d2a1a333148684e55998a3952868c68921a144865e190431a56327c8908bf2a107272c5b19082967b2f0c59e4c2f978643ec7d950bb875e0dec06f896f192212246354c31875e321437b9076a1b72f0c6cd4c339c7e368a5c9cbc317a22f7c8134c1f8016446c658879323323e6c5ef8c1ea237002c3c98ed29a3f2f9c5f58d231a3d394e81b8e8b176a376267dc32519f540ae5e182ff199a212419d902b2342394c8134ec39d8638825f2cbe51a4d48565ee869f1a392f0e5e19215223636047008b931866176486d8e25180e1d0461883d7217630bc76390fd178631f456990db2236408460389eb1bba2e3c5c88b09223636048b59215203a2cd45b68b589613093c1ff8cf117ee41846918ce9161248cc69350fd9ba643f47c18e0b22d63e047c48b3f1c4e2b5c54390b702223bd25e1d2151786446c6c08e01172630c41eb8dc7217634ac6198c2f1c7e36647358da31f12305459f8a871d8e45ac61d8e2715aa04447439040a42b2d8488d8d8121b6377490a8d271612348c5c68b9b0d3e48e25c6cb6122362e345c88bdd204930ae6158e0c96bb2b9c5ae51f7a3ee3832863cae7218d46be8d78e0c9c37386c7064deb9bd63832693cae71a4d388e7118e0c9a3f347c7064b1595ce2c526eecae71bb9385670a8e0c9f732b9c7dc4fdb95ce3f6a864d0c91c1939a67348e0c97ff2b9c5ff5215a2362e345c8921497872b9c5e18ba12236408480e90db1bba2e345c88b7d018e409479b8be323452f0e5c98cc71da61c1c5d0911b1b022e345e18b9117ba40941e1816323ce39dc7e54e87a1b6301c3a08d74a2372e4c88d8cd317c60fe4844511b97863e6c5b18b6d199e2e345c78b91166a2f7414b8b9f1f8a088c27c85a507fe3de48b5869f16b138668a18d98977f334c5f1847b21112e4e5738c330bb2436c60389eb18620f5c6e38ddd17262efc5c78bff1c32446c7438ce91ff638fc640906d19e22cb45dc8f47230a30d457390db165a2ee488d8c3107ae371c7fd8e3f17fe32047438ce9180e27ac70c8bdd104236047bc8d111a3a40848368cf1185e35947058f89186617643d68ddd171e2e448c285751b4e093c8968dc11a46337c71381ed165e175477d4c359b4e09dc36e8d230b0235e465e8c349e8f2b9c5968bb921b6301c4f58bff1c323a1c674911b18620f5c6e38ffb1c7e2cac7c1843f1e8d2cb657390db180e2ffc88d8c3107ae371c7fd8e3f19023a1c67489eb1c3247446938c2f1aca382c7c4837b20da37745f28d23165a36e47308cdb186617642c08d79092e33445ee90bb1a562e4c5c68b9116f62df48209025230a32f47ca4ffb9d0e3fec3c98bb89ff72b9c86d8ddd180e2ffc8e88d2717ca348c5ee8e8719d230bc88d8d651c163e2470c897d18620f5c5bd80c71ff6398445f8f15222e24fc84050c3997645c2743ce8721861f245dc4e87a1862ee4410911b18620f5c6e38e871c7e2fe42698b6323952fe6573911b18620f5c6e390db1d0e38fc8618bb91bba2fe45738c31185e436c88d8d651c163e248618bb91e723dbc2468d2f1a0e0f5c6e38e871c7e38645ff8c0706f62c243438d271d1a2f6c6878d1d05ee3ccc2d24bf99a462fe482d800b1b0239d2743cae721b6)))) (q (q (q (ReplayFast.packedGroup 6 0x37ac17b8bdd1eae301c73a926d08f640ba6c1cdeb05ee2f7480b83d71b8e2ba46378fe11fa637047058d831aca1a7c6d18f791d920a5c9364d8397862ba46c18e0b22ba35946b58da31f513f4e7e98f57180e37647eb81ab209a36827f0cdeb05ee2f747ab8c071a3a3dcc2f2829724da40be8ac8cd921153ea656a902f1f5131be6f582f717ba31bc0a38d1c9f533ea493e4deb9786366c5e18d8d15d2405c1eb8dc71b9a17647128db1208a37ac7f08ac123aa2f0c574901707ae371c6e68ac11bd635046c68ed922022ba480b83d71b8e37342ec8e25211d44068218d2b1ad644048b18cc91aed44067248e0b1b8244049238e6aa3ab30848fa8fcd2086382c6e98dc123aa458c6bb8d6b20fa440650d8a8918a644048708c8918ca2b5c74d86cd0e6228649288eef200231845548ead16023f6a560cfe11bd6286c6a08ac118c231346278f431db2491c5e18ced202e0f5c6e38de3202e0f5c6e38ad51f5242446e08597249238ec83350919f522b5480b83d71eae301c6ec8ae91b3242447a79037223234326f1cd6b183a39046f14f439786286c6278c5119da2ba480b83d71b8e37342ec8e251b62411461091f51f9a434c8218e0b16c6368c7c48e6113223d0c7a98f57180e376406387931f5a40da7a9ce3f15a63d4a560cbc31fc237ac50d8e2f1a822ba480b83d71b8e37342ec8e251b62411456092471f9a2e1434f8b0a970b405c1eb8dc715d22e147058dc10a7a165c7f38145066e41d25c2cbc322b635948fa8d6b1b4633145c24ac19786286c5608a8915d2405c1eb8dc71b9a36647358c1d1b8247d429e85971faa051419b8ed920e9491e7178cc51f4141d66b5826915aa3bc457d90749db31a7c3a98ed89fc33f847ab8c0715d645627f0cd8d1bd6286c6248ae9202e0f5c6e38dcd0a2e3f849238bc314362ba480b83d71b8e37342ec8e250a2e34ac8ae8c1d208637045608da322e6374c39e9163220a454c73491f71af20ebc8595247a48e392c6cc8e3f1cd637046d1917320f605143bc8c47193a39246bb910518e239a42008f12a48f3f847ab8c071bb237ac50d8d4115d2405c1eb8dc71ad62d8434f8bcd248e36348b1904ea48f491c5608e49087e382c81b925d1b81491e80b83d71b8e3d5c6038dd915d236646e0843f206e497620e925c9fc337ac6c68fe11786301c50d901707ae371c7ab8dd915d233fc410869f206e49746e08e0b22ba35946b58da320f6311c9238ef69fc32f0c7ab8c071bb236846f58a1b1b1a2f7480b83d71b8e2ba47f08f57180e37646d08a1b15d2405c1eb8dc71b9a176471285171b4635947058dc10a7a45cc0a283371f7a343c1a78fd31ba639a4641840123153ef650d901707ae371c5748da31aca382c6e09173066e051429e8f57180e37646d08bdd1b9a176471292471a3a374c7de8d811906307c8c5899f206d3f868218d2b161635ac83d8c47248e34746c08c1f206e24fc92e8dc11c163bde7248ef71939497629e9173133e0cdc92e8efe988f3d5c6038dd91b423124544901707ae371c5748517069e3f4c8268e69188e3f546438601028a32747248f131c1610046e04b0b9a822d840638bcc9bd72f0c6c68bdd15d2405c1eb8dc71b9a17647128f57180e376463781471bd634ac8218da3161630946e98ac11c7e34742d28fe11786051c574901707ae371c6e685d91c4a37ac695904318de2f746d18a1b1a8246946a48bcb189236346128dd3158238fc68e88eb1bda08146418b0b11ae0ac48ae8cf915123fcc7ab8c071bb22bac1c48e5f188e113451386011fc62e8c73d8d071afe2d2c81b8325056a2dac9074fe19b4218e46fe90491f3632c47f04ac195822e4270dcb611e4137ae6a091a5028e35ac5b08f2097972f0c0a38ae9202e0f5c6e38dcd0bb238946d890451f9a35ac5b08f209a932f0c8d28147143638bc6a08d8d15d2405c1eb8dc71b9a17647128db11eae301c6ec815d1a9240dc76c8d6b1a56410c6d18f4116662f2c574901707ae371c6e685d91c4a374c28b8c891bd6386c56982c3151e46145ae8dca97972f2c71f4ed996c21f9476c51a5978646940a38c6f14362a246298d8d15d2405c1eb8dc71b9a17647128f57180e376488085171f622c2c389814718de2b5481890351eae301c6ec8a1b1f5230cc81b8ad515122ba40a28eb715823bdc5e788e91b3235d47ad8ebb189a3f5281acaf318e22ba480b83d71b8e37347ab8c071bb2145c6428c7d190639a471f8e6b1b4647d48179035206d40c650d8ad51f522a2462991011dea292c2b48bcf15e6317463090309f633ec471f8c891c962b5c6328c251ba6410c6108e711cd247dc5958d491b9649a481b8b5d1786410c6958a1b161e15a45668acb202e36445478ec91ad635d450c925124ce2f52632cbc31436392c574901707ae371c6e685d91c4a36c424090d31b22423e7a08dd29867405c1eb8dc7205e3d3c6195031a062423a5e7c56914962a246299101028a31945e751a5828e31bc50d8e2f17ba3d5c6038dd91a3a36048d28fa915aa446c56a8fa91eae301c6ec851718e2331c73481f720ce2c24674879320152c26005814b1612052c8cc8e14a2373b4c88d8ce9201546965748d8d18de3ec46b28e0b1f122db467c91a5178631bc5ee81471a3a08146a288eb1bda0bdc6a08ff31b1a169450d8c4915d2) (ReplayFast.packedGroup 6 0x39228aecfd7192212241d78f06a207301c8814b499f1238ee71d8b611692458c8ae8cf11c7636647c28b3d14ca382c81987e519d2418456991011c912d265a49163178638ec5b0915d19e236647c28b3d14ca382c81987e51d6633bc7c28a651c162cf46cc8e3b17ee09147248ad31ada47f25fbce3b16c23e148ae8d99167a299470587e519e63d7438681cf1fd236fc5fb8aa5226635946d14bf7a0b22fdc7b091f52496011c2f28f789d6741845698e491d6632b475c8bf0a2bb31bc8ae8e3b1b323e1459e8a651c1640cc7048abf172e2e543f28c5319122a245eb8ce91aae39245698faf058a3a0c8fa87531eba073c6df869f1b062b4c68e835923d5355e6748b951aae3d848fa4bd7978636647c28e3b167a299470590331c122afc8ae8bd71b662c745698bf11c912c768b18c6f1512314c5318a6119123ebc756906b20c22c740f58b1515463eaa8aece3b1b323e1459e8a651c1640cc7048b951b2e45745a4908f23ea33ac7248d5b0d3e47ba675cd8319d5423e17c8e3a9693360c7c28e3b1b322cf45328e0b22ba365c3f28f5d0022353c5a48f85167a385c71d4b49a3ea356c7248ceb95a643b26adccbd1ab53d865e188b51b2235946d14e099b06458c7048e3b1f0a2cf43f28a651c1636645b0869f1ec2360c3f28ceb0bf62d247248ad31d5e343c7624f61849e36bc3868d591ec209143a98ce91c9247d48478ad31b2a263c8c44d1f9a3e3ee46ec51fd8ea647d48998c4923f9382671d8f85167a1f945328e0b1b32365c1a1824f1b5e1c346ac915d9b0609143a98e4923ea2b4c8764e178ea6315464f8e17002140ce63f8c7d23ea45847244d999f0a29946cc8c6f178637ac71d8b611f0a2a2459e87e514ca382c90280c71c9240cc8fa8c491d06320c67a8d651b46364473d8d0722ba40741eb869f1ec21c3452a80111b5e47fc6f6927b1c122d545a48f2ca2bb3e1471d8b3d018e2d848cc8e890d3e2f328ccc00b1da646646588b431f3540ce7778d651b4538ee71d8f8514ca40cc5e18f8522ba35ac74b8a651c163f7c8b18bc3180e31bc74b8f8522ba35ac56b8c89150a29947058b3d18a638ec6528f410e2a2db46678b6324122f0c6038f85167a38ec7a08a651c1645746b58a851d2e2b5c74d8b6d0bf63f446c682f7190247249358eed1b5a04448a3903707ae388c0f191f2a393301c8b18bc318de40bc6408c6118c63e1459e8e3b1e8238046298a651c1645746b58a851d2e2b5c74d87152392341c6678ca516c635742fd8fd1199232245308ce71b6641a4864868f027237dc6b28da31b22497c8528c07205e3ea42b489991dda39e455c8f0ea14b3ebc55f90a51f8a40dc73c8be31bb22c7c6935209a0c249ac77685691f5e2afc9044fdf9c923f7c7ec50339b321a2481951c997863e1459e8e3b1e823804424891b199245746b58ad71d2e2db45e191631f0a29947058b3d193e3cec3558d9718ea472483050c9a2c641848348c811c4640dc1a58571219140866c791589d2f2f0c6748f8522ba35ac5328e0b206636642408d911aca368a819cf85167a38ec679903317863e148ae8a651c162cf471d8d651d2e368c0bd924d1a353a5e6038c6f198a3a5c00590211ad62b545428c5322b631746308c771f4a365c52582c506863b9c7d78cdf24b1456e6c18ebf1ad538ee5e18c071bd631bc7c28a65167a457471d8e0b1ad639248fa8ac1189235946d1907b22b62f0c7c28a651c1635946d18aa51b21456e68d8c7921e2365c1c48a4b1b3232f47748c5715623d9c6438e231a6636840138d129f0b3e146d8915b159d38ee6c18bc314ca45747058d6b193a47d28adcbc3208a456c7c08ea31c1549465e18ccd1996373c8694e2397fe388c5ff8b1724a246ba711ce2317ce3762848cbc315362cca646cfd70ca60ebc7464e5b9fae323472d4de39afa2d5476d4f438bb238945804c4d869e0bdc6c685fb1af92c065e18d911b62374c5998d6b16022bac8a54b019aaa349280ecbb52039380e48d8cc91c06488a5d2cdeb18922e927edd16309e22caa554ce011e813e9e8008cc50d123e9a800cae5153d3bbe68a8689198a345a926cc0718de2a246b5924d1ed93d1666e8f4499b72ffc66d8cdd235e3684928cbeb1bb131963448cc523fe1c1c76950e1998a1a248ff87071f413e765e18fa92086308464f8d2b1d4236446638b631f423c9c9238fa70016294468487c90bca3e747448c3f176a2f347b2901d21ee35ac68380530f9e24fc78784791a5d41f66378a1b001a33d48d48f891b8e39846e08cd722bd305e5b18ca3182d457e5e18c6f208634ac85c8d91194626448af9257192a35aa847cdeb1892320c7b3510197862d8c6678eb917e13b664448dd0a2db313c8b64e1999aa1b948b34fb99bba2f965f28d22a14b31bc0058abf214a3f145f18f9b163244fc70c8fb8a3ab2f0c5b88b6f1f852b8e92a8ae295832f0c637915b23ea3e1c6b5504d98de2f0c50d9043184231247d24fd786f631ba7d4c97d18dd3b263168c6ea05f0aa4637526d8f5a31ba92ac46118dd3f4e06f8c6ea2c727ac63750178d4631ba6c1c14b18dd37ae1148c6e980f1d046374f5789ae386a7f0cbc3208634547ee8d2b179a35aa637cc6f1fc23d5c6038dd91bd640dc6c1901707ae371c57491631fa649526c1cf57180e37646c190371bd7)) (q (ReplayFast.packedGroup 6 0x31847074b11985a2c42750d1011afe374c7508cc71a522ba471285d91b9a345c6354ea19d422bac5c94ea195d244046bf8dd31c4a17646e68ea1162234a468b8c6a9f5336047d44b119a4a2f645dd918719aa393454f8cfb1707215c2a38f191e361f6c7144cfb99f64122750cea11a4a2f6457491011afe374c71285d91b9a345c8b8800b0e0e36048b58c09170633fc2518b109d4334a4616cd2519aa461c8b88e2f1e492c46727914716222a7a64bc2610c3648f2635c53d075e383c6368c6a9a2f345c6e34d7f95d235fc71285d91b9a371c64b90d51a4a165c29e8e0f18c241dc8c5835915f6341c61c8ef1197633fc20e8c2d228e34a48a4801f1ba1325e6bf8ba11436325c6388c8518ee34a461c91711d422e4a64bcd7f0b2e2e3c64b800b20ee0d6461c8cbb22e13a865ec8b509e4b2f6417b8f25208d35fe6d88d7f1d4242ac6418fd31a52286c86090ad208641147c08ba1226232745ec8b51244e2af2750cdb11afe286c8609043208a3e045d08ea118c6321469491930ce62a9a8c9cd2517b22d447528e55232633a455e9147127e2a1c56a8ef49d4336c48228f811afe286c86085971436405c5c78ad5192e2af40058e549aff165c29e8e0f18c241dc8c58afb1a0e3bc467f841d1afe451a821d04518e2331c6628d290ef63f4c8558fcd20ce2b5483b8d6b15f614f434f8ef11e0210746838d7f228d3f4e3bd840120ee462c57d846f1e05345e00f86531ba245248a34abd96e22dbc55e4b5199aa2d92880d0b9220234a47be8d15143637bc6108cc5215e14f45448d2b230e491c17b8d1d19fe2d445f78cc51a2e34525a8cd6b20c235d456a8b511c7631bc5e18fd31436410c7508c2121f6057464f8b631cca3c9c923800b14a2264402385e505ee30fc6f08f651b82341c53c4b51978634546638b6320863a846108ed3193e3c9c0058a51008e17947008c3f1baa2d446b38f891c9e3e72880cf7d1a2a286c6f78c2117de34ac8808cff04d235ac3a98e211ca9440668a8a1b075e3df46f78c2117de286c6f78c21198a14f4752800b14a230fc77f8d0722013bce1d7865323a23bcc68f8af71adb25247464bf79ae61762759cc4f1d6546fe8738def237d33be2ec8e251b613ace2228e42a30f14745c950e98a3a44d42d290e89e13313c6488f089f5345ac6044ba790c62e4a8b1c3892125438e48d90e321fb0d3c5c9514b804e452a909cd25242634a2609cead1a3d360e50d84ed14ca35cc2ec8e251b62246c1228ac11b0613b477d8dc707ae407450d8cc3219e37844c88bdd17260d3c66e91511c9a304a6c1ce6b151244ae50d90451236298c7d28c61189244ac92790d2982742247cd523b8efe48ea874cbdd028e43a468e4c979436018c6098c969723360c5c84b8f9b062e3a6f5cdeb21f9498e8b19262a1cf439c6374c07980e2e9a617cc2f18dd42ee85d8c6e9863360c618518b9b063f4c8c551179f52445a557cfa9155d2cae8b18b2aa05f40bc8c34f77a05e3dda6dccfd71b713f765e18fdc9cdf2f0c7374dad980e36b2833cd8320cd48a69148c6e9673360c59c4ac997862b228b7d16f18dd2d5e6038b56a4fb301c93e4c6b9fae3f4c6354b4997863642697cd2f169144065e18f649b372f0c6cd50c1978643025bacbc316e941865e18d909f672f0c7d94d939786364a819ce3b192a31ba855cbc3215546ce8d98c6e9d073a0c6375195a05e465286ad0d518dd424e8498c6ea1bf437c6374dc39786370a8bdcbc322f52e0e7e98b829edb3db46374aa7954e31ba927d163180e493a64ecd83193943e687c8c6ea1e343c4637509da13a31ba7a7cc071e9d4476603911ca493301c9244e0b9f0e31ba599cbc3166531e66f58c789c1f383c6374defa35231ba893cc07224d45165e19144a33b301c8ce5185a2c646128a1d14318dd47468e88c6ea27b2f0c89e50ed9b0643b28e3cdeb238d39b67368c6ea2fb45f4637501597864052533cbc314cd3e967d28c6ea19f43ec63750ffa1fe31ba730ce61169142fe8178add15c2341c09c90be9d5b458c75650ad978642b268dcbc31a3529a653490ce9f332f0c7cc4e5f9786397a7e4cbc31f91409e5e19026978b2f0c5e24f9197863e42605cc0b18dd325e5e18c969c4f389c5a44efb9b8238ea7e1cbc31f853df65e19042a08b2f0c82250d39786434a73dcdeb1cf53eee7dd8c6e9aeb301c6ba4af39b062bca75fcd831d7d2bbe7eb8aee9d5f360c7574e43a05e390a593cfa9164d3b267648f7c9ecf37ac7b350779b0641da836d16320d941ae8b1906aa0d3458c83450179b06419a7a4cdeb1e91418e8b19062a4ab495427a4d6fa02e35ba75ad0171d693a367eb8e8c9c6340bc7184ea99bd63aa2789cdeb1e253c466f58f109e1f3ea47874f0d9f523c32784d02f1e112c868178b209e0f3f5c7834f039fa63c0a780cfd31e013bfe7e98efe9dfb3f4c77e526da4da3bea77ccfa91df13bd66038ef49de73f4c7794ef19fa63bc2774cc071dd13b969368ee49dc749b47714d859fa63612767d02f14ca37346b98de11d9e313c1b88c19163e390a5efcbdf17254876848921c97272b946924fc780162e4c7e34f9f97a60a5c7cf4de3804e378c6bb830319624122539c7e514e5378e2768de29e8b37bc7a24b3da05e318c6308e309f0b31bc64290ba9b331b9489a4cf19cd6) (ReplayFast.packedGroup 6 0x40de81b90b91bfe0f5c6768f7d1a5634548b08d6b1a263bec68a8f7d1a5645846b58b63194a3d0438a8ccf1aba41843e7912116ae3fb42598e269a27345467c8d1318dd2a1670d8d150bf62a1477d8d1514363df47e88def18412a1670d8d150bf642e47258dff07ae3df46958a1b237635ac5428fd120c24574610904d0aca40cc5588389001a235c7548da11cc2341c65190d69c97386c7be8e4b1582345450d8cad1c363e0c7c08d1509da392c4818a1b18923a8c6e68f7d1a5639b470d91bb1a2939b66b590f920f6382c5a48e6b19ea292c7368c791a0e365c2fd8575197a37ea656cdef1df52b066108d150bf63f42881cd151bde286a8ddc7e52375346e7cf8f729c97392c70d8d1514363df468d91610fca46ec6108def1df5346e70d8f831f0234542fd8b6d1a36286c7518dcd1efa34ac6b5893f220639ac560893f16c6333c6528d1514363d0438a8d8d1aba0bdc5ee8c0f16463bec7e4853d1de60d3c6568e22958330845608def174a39b467a8efb1c46341c2768ccb118a051c6fd4cad99aa3c92881c7cf15ae43fc8818d1f156e0d2c83451bb8bf62d848dd8cad048a17ec6e18f569c97386c7c18f811d4637347258e6b1efa34ac5528cb318da3bec6b58d1b1a2a286c2fd91e31c362a946598c6d1df6451c1eb8d1514361c5470081151c06345466491569c073c5c8be91ff1cc1478e8f1926f1842365c624856518f1448664f8cc916c6333c6528d15143644846b18e03212a425c7308d071a1231cc6278e3098db32cc8a383d71a2a286c7be8d2b1ad6439c7308d1b17ba37bc707853d04d230846368cc912362aa49118c171b1a33a417b8ee90966389c19f912f1a1e0d3c8498e8a9967345450d8f7d22c2308465985fb16be09146678dc31ead32ce6f78efa9b87329452a8d5d1b852a965528b4896fb18e46f14e4b9c362db47be8d2b1a2a392c6838b7d1a0e32cc7598dae96fb35ac8b08cb29c97451c1eb8f7d1a56345472591611ad62b5c7598ca51a2a332448d92230e2a333c7be8d2b1a36380c5be8d5d2492447477d8fed1c4d392e7be8d2b1a2a286c6108e4b1bde35ac77d8b6109ae15d469b4eb3890241826d7cd071a2a286c8a383d71b5e39840068eb31efa34ac83091611ad62b5c8738efb1a3e1a3c24b90c8a2673df461088b5226532ce7be8c2118fe345450d8c491cf644ca70dcb6d1c3536be81b91471a0e23c409c816d1df6388c6978e5b075e031468f818d1d19386e70d8f831f02345468d8f7d1a5636bc6b58cb324923bec0ae8b551d4637342ec8c071f063e047be8d2b1b5e35ac6598d151436346c7518dcd249a345468d8f7d1a5636bc6b58a1b1966449c5428f6d1c363e0c7c08d1b1efa34ac6d78d6b1a2a32cc9248efb0d1e33340ae8b55193e3a8c6e685d9187638fc2409263223a35e435583431e7549367118b111b7e39ac9268e48980f301c61d8e3f0902498c88e8d79197e1aac1a19225173d301e68a8a1b1efa34ac6b58a85180e35d481b8cff1396474a79dcf3b109205d419d8ddf14ea44d47988e2705ce0f5c80e8bc4973f386c68a8d1b1efa34ac6d78d6b1966492477d815d193e42e46ff903707ae2e7c713868f14ea48ba5aacf7d1a5636bc6b58cb31a362d5470d8f831f023df46958d1b1b5e35ac6598d0f1a2a3de461d8ea31b9a176471f92631af232fc0ae839f244a2e7c81b90171c452d569248efa9ef3345450d8f7d1a564932659cad715aa32ca80bcb111efa34ac6b590171b7f12045958ead20b3008c68f4b9f9efa34ac6d78d6b1a36301c3e78c3b1c7e2b5c8648ab72205405e73590171c91329e6538be1173d3d8e36c82d51ec53fa680e8dda9b5f386c68a8c5514aa339c6708f7d15160fe417c8e170e1a36bc3f28fe920b23f2c0e78dbf0bca011c14b8f78996738fc61d4e31801a38c270dcf831f02346c7be8d2b1d4637342ec8d151436308487a8c491c3630ec71f8c7f116a37bc3f28efb0bbe135c7ab870d14aa073c6d78dbf19663e0c7c08ea31b9a43d47be8d2b1842346c68a8a1b1bde3bec7ab80111bda1c347f48daf14aa1f945aa8d151eae073c6df80111bda1c346d78a550fca3df4695834324f63cbc31c923b14d12d565aa8d150bbe1f948a08d1516a6339450d8cf11a2e341c5448def1d063bec67a8f8e99e33e0c7c08d15143631247518dcd0bb230ec71f8d79116a31e25aad05914d218e47974cb39e22339429c91411af20d0c93d8a6917c2322a82ccbeb20b232ca797cd0709ae34542ef8f8f1e5e0b9c4318fc89c373e0c7c08ea31b9a43d468a8a1b1efa30846248d1b190639ec68a8a1b1bde3bec68a84d714362a247418cf51a0e1f947c78e1b16aa0b9c38680111b5e37b493d8b4b10c6397a87acf7d1842346c6958d15143635ac87a90f119e145767be8d2b1ad6345450d8c2120f6382c5258ee89f1f177c26b8f8f1ead345e6248c831e912c466428c8119e144065c98aeb1d4334945ec8d7f198643f47268a9f19b23c9467d8d8d1c5e1694828905d003a3dca6bfcae51a4a2f645dd8d7f1b9e3a848568dff14362ba48808dd31c4a17646e6901d162234a468b83af22e230e463d843b1d1a3c1c8ae8b1b18b631cc6f08c191a3e1924594908b1ade3ad453f9144a2e32f645d08cbb22e21c1c5b28fc71f962f1c7264b1195ca331c5884ea19d42))) (q (q (ReplayFast.packedGroup 6 0x30846b183d7228e491c17b8e75194230845f78ea50e0e40045ef82bf213233645c94d639b8e30847be8d2b1ad6328468a8a1b1ac63bec87390e11cc1358e6108d1519422fbc50d8d63219e398285ccb610d3e2f32610cf7d184242e48308d1514363df46108c4919c241ec705915d1562433c6f78ea91ece341c6438cdb194234a471d8bc318de345450d8f870712331c6c8907d07ae34946378cd515363254389851d1e31336e1eb8dc71df6345450d838919ea328466d907d1c75336e7308cdb22be38ea85ccf7d1a5635ac5af8ca1018e418468a90b922fe0f5c6ff869f179a073c84a8d43228e489c07d8cc721ea34a28bfcd15143637bc5448f7d1a5635ac65080c71b8e3bec8bf8a5523fe39840068e82995f03ec87a5095839e350c52a8b610f924254657922695b72f8456d4ca19efa345450d8ca1184231245448fa51efa32846108d151436312470d8dc707ae34ac67a8389149634945f08f832426321c6aa8d6b169241ec7748ab11ecd3e0e70d8dc707ae3e0c7c08d1514360e246928f7d23523a8c6508c211bde35cc62490b9203a376c7248e6b21f244cc63f8f6720c22acc7f0906d218e451a724ce1b1b8e0f5c68a8a1b071234945f0800d1bc2337467a8f7d1942308485c8dff1c9232746418fe1228e29b48308d07012a37ac7118d97230e33047954fe19efa34ac6b5869f16c2386c6e383d7203a3fc47f04ec3848a1ea45ec90fd1d8529b668a8a1b189239ec8304f5d8fca3d72650d0b91c36371c1eb8dff1942388c68a918714da1d4c9004a6da172386c6e383d71bfe29b48988ca11c4634346e383d7230e345450d8b19200245548678de09a1b347c8c38cd5228e3e0c7c08f7d1a5646a47518d0d1ae634546b591dd21fe39ac7928e491b1a3d02900c2f92369328670d8dc707ae42e48988a6d228e407468a8a1b213e465460c8de11942343c8aa4ca19c36371c1eb8a6d228e42e46ff901d213e347c17a89491d1a386c6e383d714da451c3708dd11a2a286c8ca8de1194242e4898901d213e306466c8bdf0c9201e49008dd7023145566508cd90c9245448aa82b111ae05b47a24a6da3523e0c7c08ea31a1a35cc85c8e1b1b8e0f5c6ff8f7d1a5629b46b58e6f18e233246668e231d7e2caa737ce6f1c36371c1eb90b91bfe3e0c7c08f7d1a5629b46b591a91d4634346b991311d66405c70d8dc707ae42e48988d771a29405e83090172056388a8eecdc707ae42e48988bd91efa34ac6b58d1514362a246ff8ebf1eda433c6428cf51bc247747114eb39c36371c1eb8d1515ae2b547358e491aef43f46bb4e6f9c36371c1eb90b91bfe3df46958a6d1ad646a468a8d0f1cde388c8988eb31aee46f456b91a91f063e047518d0d1ae642e470d8dc707ae37fc58891bd1b7e41826bbcbd91aee36346a782f71ee63e7c66c91789d6746a485c8e1b1b8e0f5c6ff8c7119923acc8de4b2b9c9239ac759cad71d662cac75690589cdf386c6e383d720570bfc666901d217244c466a91a1205639bc3894a6d95ca34545368e1b1b8e0f5c80e8ff11a49343685c8e1b1b8e0f5c6ff8f7d1a56345450d853d1a1a35ac7798e1b1b8e0f5c7be8d2b1a1a35ac5458d251a2a286c83f81391bc2313c84e4ef39c463bcc7ee91469de71074779507f9a2a41fc3898e8918a92a2e6e383d715d62c32686d0b91c36371c1eb90af1a2a286c6ff90e704d237846868aeb161934367078c610a7a349403c91dd1c463bcc63591471a0e34328eeccdd199a14748ee4fdd99c23f7468a87e50ea6339c85c8dc707ae37fc50d8f7d18aa2a2c84d80111a120afc6f08c3f1832313c1b88e431a0e12247948ccd1c4546a670d8dc707ae46a45c950838f92420a7ddd1951bc1324e57f8c930d163eea87ad01d213e025468f8949222d46a670d91a921ea371c1eb843f228e34542ef8ce9217237fc50d8f7d09ae41845bf8b7b05f230846248c8f1bc200348ca84c50206388c59e8e331e221afc76c4c8f97c233745568c8ea1eb418470d8dc707ae46a431c8be11efa34ac6b58147217237fc80e8d1514362dfc5bd90f51b3a345450d90b922fa40cc6478de09b3b30846ce89cb1c46451c84f91951832381c6f051a9828e46a2790cb5f1e4146a685c8e1b1b8e0f5c6ff901d1bb6345450d8f7d17c218e487a91a91c96292c0ec916d16c618e45f090b91b8e0f5c6ff901d1bb63df46958d151436382c6b58e1924ae3784651899119ba305c929901920463d8c8f2516d9842358c6ce8de11c4645b48ca8d07228e3cb45a992029c9718e483090b91b8e0f5c6ff901d1bb6345450d8f7d1c96341c4318edb19ee04743fb8c091ba202149368af51d9222245588c211dca358c34789690f4245b46f0526d810a341c9368ee315622aac4b48ec91e1e03148a384c71c45392e31c8e4b1a29386631c86e51c323b6c0e78b4f1ebd495e71182cd22d946a668a8a1b060647fc8be8de0a1eb2db470d8f7d1a56345450d84ed0bbe05748678d6b184243d46f08cdd1c762f0c637899119463e0c7c08d911a2a286c75190b923523e1c64a8d7319ea495a725c8631695323e66e898524ad458e64791629c37386c7258f7d150a40dc61091031efa386c7258a85206e308485c8dff07ae34ac68a8a1b237635ac705906119ea0e2400690331b423984651899119ba495a881d1031df5) (ReplayFast.packedGroup 6 0x38942ec8dcd1bc2332c82c91b3163240048578d81177d42be57490d51c4a17646e68de1199641648c390af15c607b46048cff225d46ce57490d51c4a17646e68de119963fa46ee91b320b2461c8578dff15c607b46048d1f1a4637243d18f72a3672ba486a8e250bb237346f08ccb15d2435471285d91b9a37848d98ae3083a451c67f90af20b230648c38bbf1b023472665cae308de2b8456e8ccb16422a24627922895c743547508d7f22722ba471285d91b9a2b8c6ff913119ae347c86f8b3d15c6416466b8c1919a6461c8578649211245445c94b3d9bc225bc2b784c5167a2c845938f0d155e2a441248b2f01e2418c5828ac7158a151492a8a831541335e5c98ae320b22ba486a8e250bb2373489891b31bc2335c58b9001230e42bc8d085a500f24122898cae320b2461c8578fe921aa3a846bf9139218e437c58b9001226233548d085a51b9201e482451a1a0b2461c85782971ee5372657490d51c4a17646e68de120b22c5c8988cd520023fa47508d7f2272431c8a391871b8e0bdc4758dc92342432c61c8c75163e341c0c58e7f119a374258fcae921aa38942ec8dcd1bc225bc58f8b171d4233e47678e43228a312c5c78dcf2155437e8a38ae320b230648c39243226141666ff90d51d4235fc89c8d2920b234a486f90d51d4235fc89c8dff15d238942ec8dcd1b8e427c8a38d1b162e45bc72d8a9f1a12341c00f8dd10402352a68dcdff1a52427c8a38b0d15d2435471285d91b9a3a846bf91391902346c6f08cdd075e42bc68f8c1905ea22bc746908d1a0e2084702918316f6435a8c1cfd7230541660c69058a13f407484f8d1f05ea3232571cccb1bde3a84544853d15c62bfc6058dcf21ba349457490d51c4a17645ee8a9b1b9a42fc7078ccb1bde3a84544853d15c62bfc6058dcf21ba34945638ae921aa38942ec8add15c235fc89c8dcd190240bc7bb900320d637848a38ce919ba328c4108f3ea17f34a466a90bf24a201e46178de09e7f15841078f3f1ad23ce2707cccb1bde3a84544853d15c62bfc6058dcf21ba349457490d51c4a17645ee8a9b1afe44e46e68dc71c1e433c77f8c511bc2341c66e80791de2337468783af22a234a43898ffe9de33bc40a985d51ba230249288d29091e451c86b83bd1a7a1cdc8a65251a30e49447954ccba1aa3a846bf9139215a2e446e74ea197262bac7508ccb1a5243f457490d51c4a17646e69139190242ec6f08f25075e194c2478f0315ee3a32792d14716d32f6466e807916d249ca665ca3319963c945ec8cd517662ba486a8e250bb237346e391532336412467a8d6317b22bac14b90c09ac73dcc17b88eb1b923c6c78c87db1a0e37446b18a5f105a286c77e841d1806451a6b1c153228a3bf4867841d1ac6378277fceff15e23bf2860ccfb153d466e2d2919b17053c9666a8d8d1e49435686890d51b6241147c08a1b21822a64602882d1c5a341c6608da31c5a364c68390d51b6241147c08a1b21822a64602882d18622e4c66a910114663c946c68f4f1862435450d8c029e9f451c20e91c71dfa42ac4b78ab51bc22af47a78e3e9983374c2cb8f029c5b43446188b9319aa38b46188b9319aa36c486a90451f02286c8608a99180a2e3c6388fa09c5b374c6658fa0a38f41147c08a1b21822a648e38c049b27341c86a8db1208a3e0450d90c11532301461887250272451c85591c79f6603ec8e350d5a1a230c486a8dd321fa37bc6c9853d17262bac66a8e2d1e4a3e845788d8d1a0e44146019147083a3bf2716d0fd1a4a33547928fa11b1a341c8828c03228e107477f50d59b4614f488090d5213a34946308b910b2e3354716907723160d646838d7919823e82618d0d11b4634a458683af186214f48338da31b6230c46f78f011aee35b48a3853d14c634a486f83af161a41147c0834f16ea310413490e72492383c77f8ad718a2341c9398ea10b4a34f486b8de117f5419e6bf8dd3213a32148338f8518a231ac56990771a0e194c71f8afb228e378477890d703da3ea446b4c41957a272c6204d77a08a442a780cda31b6230c46b691471bde2a2469490df161a41147808d07003e0d3c6bb8c71198633247e68ec31ad6434c9278e3f1b8e490c3e48dd11a2a2a7a780cd7718e231aa761c43f1d8535b629e8d29075e194c20e8efe9863434469483af1b6241147c0901d143642b48608dff153230146188dd31ada2c341a78a1b24e6366c17b4d6da28e194c84f8d1f05ea35b254cca991f653c0e781846f1e01358e39291469a2b08046a54d1b992212245774bcda12248748568bcd1ad643e487390dd1bc2083c65190d6979b2d84187843f179947a638a8d8d1a9e47a417b8d1a99432ba46e685d91c4a36c48224c2197c237f47269000a2cf40748a5916717893e868c38bdd226e3c641fe854720922e4a6d1cda321a343447d08c211942331468a8d631efa34ac7778d6b193e41843e78bef168e3cf4683893f16ae2ae467350d19a2a3bbc6b18f7d1a5632846108cc51ad641847d08c9f17de43446ea8d0713ea24fc67382bd08f234bc7d385091ba244247134ce7994230846b18f7d1a563bbc6b58b63193e41843e78ce71e1e34247934fa199423084662833b1a863e82777cc211dde32826b1cc211942358c7ae81cf1a8639527aecd63194230845f78d150ea62d847ae4d639942)) (q (ReplayFast.packedGroup 6 0x43f45c9927318e232046428dd3184244e2939d0d124e6451c5c98d07174e051c5ee8b911a5243f45748aef172618e45d3814717ba3c1c63990490b4a3472783cb911a5207dc6838f0715f241da577cdd31b9e38942ec8dcd15de2e4c31c8ba7028e2f7463990490b4a3472577caef145e37f45708add215a322c78485a51f463782939cda321a22e4c57586391a0e2e9c5ee8b911a5243f46b28ae924e643441e5880f09fa2e4c31c8d07174e051c5ee8b911a5243f46e38de11ba2324461580c51c5e2bbc78381f71ba637f401191391a3a16948248cb1184149ce6e685d91c4a374c64281f724e6490c2d28a9f209231cc6588f071c9a2be47358ad31d5d37f66fe8c189c5f43445ee8b911a5243f46388c81190a374c89c8d1d05ee38bc3c98ed29723368c5c990d515d22e446b291871cd643a46b9518797262f7466391871c9a2ecc5758cd5153e33ec5c14df999aa2e0e3838cc7218637e45c14b919722434488b918721fa43545748dd31c4a49cc2ec85a51ae644d45c95117a22e43f46e78c7d15a62bca88bd147230e2f7486a91171436334c863871b1fd2400493e92151d8a1d4c17c91b49d8b169486e8c490fca3b142ef8f131df6040c6f08fa3172549f68a38cd3218e3fa4848871b1ad62b5c93e4cd3a22e451c8c38cd321a2451c87e90d515d22a6c6008dff1632347c8a18c9318c634945fb918499a740046698ce909e205845998ac91ee1334e86890fd21aa2ba48c285d91ae643a45c95001a1a243f486a8ae918fa374c71285d91ae643a45c95117a1a2451c87e90d515d248747f48dff218e2dd46008b191a3e450c6498c631a4a46145fbd0e917ed2c667f490c71632125c88b900120da341c6698c711f4143f687e8aeb172543f66d190fd22a649cc17b90d515d2452c6b98c7b1aca39ac5ec8d9aa297454c8a592731abe326c8a5905319622e4c8a58be10c7241242d28c0e99371abc4fc84ed23aa326a8a9d0fd22a6363417b8c0f1b46451c63d8d6521aa2ba46b98e6b2042338c2788da321aa2ba46b985d91c4a36c463d8d651cd63bec8a391531b1a0bdc67f8e010e26338c56b8fdb1b5a41a48358d29156e31c463f8f1921a6341c09c8e8f1df140868a98d8d05ee451c80e848f218e2f748108d290bca47a2671cda319c6454c6c682f72429338e2ec8e251b6241147c08c7b1aca39ac8a391530e2a338c6768d6b157a42445ec8fe91bfe324c6938d1f07f22f7c8f38f42a2a7368c8a38c7b19da359486a8ae922a643fc670904f156a35cc2ec8e6b1c4a35e46d88b0118ea48747f48b75218e2d8287fd153228e31ec86a8ae921fe36c471291391872176463a8d7317fa2cdc86a8ae91c4a17646b990e917252cde694848f1fb635ac59b8b9320d62bac56250ff9b46454c8a38c7b1aca435457490ff208a3e0454b914718f630946a08abd150e247c49f8ae5158a3bd287fcd730bb239ac6bc8c7521fe286c2fd8bd9151235f41c4912aa1ff41147c08a97157a487456b84f121fe304c6ff4b6183d641b255acab516c231ec35784d720a635f4658894122ce2e4c0e78be10c7230a47fb904699ff33fc6c44f199e3233545c94c9b938616946078c9a98f731ec7dd8cc317423294699913b203a1c54700800b1bf234d47e5513ba27644145c98aeb19aa2f845a88df921822e0a7ddca33172531ee63d8aeb172531ee6928cc321aa2ba463d85d91ae6452c6104c7b9b4634945f08bbb1a52330c86a901d1c4a36c463d85fb1a4a330c1a790511f7531ee90e8fe91bfe37741a78e4d22e2308454f8d231af23bec92182f518f6451c57189491aee36e48aa8de09a832ff46128d769fef3fdc6a08b6d1b363c8478b4f9b9b023e6a5eccd2517b22df46928bd9158a463c1a78d24a31f463c2478b69228d463e640906b19d2463c5b48d8d1a82451c87190b91fb62cdc6b54b7d9a5228cc8828d251b1a463a5eccd25069e34945ec90d51f7636348828d2916fa286c86a800d232a360c8a38c4d24e52df66f08efb028e2df2562cda31a4a359486a8ae9158a0d3c5ec908d1b1e0bdc2d28adb17b2363c17b8d4f0c72378c6cd4adb9df635cc2ec8e6b1c4a36c47d18de11b36286c626800d22554236692834f211a23ac6d18d6521aa2ba4410814715b6451c6b98c7319b2335466e8e6b228634a46048c18a11b34945ec834f1ee634945ec834f052e2a7c66c83fd209617948464d4f97b20d3c7008d8d1a9e0bdc7b98d8f1f3e33642f290889f77286c6928bd905ee363c1a790d51042463c60783fd228e3bec7dd921294c735946d14a719f66371c1eb90d514e22fdc5314fb394c617645388dcc94c72a5c7128db0952f2a5c5318fb299c7338c5318a1b1d963f0a54cca990bb229bc6da8dc707ae43546b94a99953238946d84db59b6a2f0c6b84a9994c22a62828cd8d20a1302656e8ae121aa2ba477d8d731bc2176445f8f091c4a36c48564ae3995e2dd27a1cda31a5235942ec8e6b1c4a32047ed8b0120da125c7a18b7496030b0c5808b7495ab2b5493e50d595d2435471285d91b9a2b8c0f68c09083a451c67f8ea11afe44e47ba91871a522c3482c8c8117b244b417b85a51a822ce469e8dcf17993dd657490d51c4a17646e68ae303da302467f8f7517ba16946658fa316193dd630d8f749f4733747d14ccb95c610748a38ae921aa) (q (ReplayFast.packedGroup 6 0x37342ec8eb91c4a374a6e7cdcf1c7e33246588c7f23aa16946cd8cef116a2dc471f8ad11bba2f7434f906d1c7e2f9490a81e317fd41b683684971a460a5c76b834f04e23e625b8cb7116de333c89e8a6723aa29546648cb119de305c38a901516be2ba46e685d91c4a36c472991c71df6135c5ee8f92982f38fc63f8b5f061e10fc3e48c171852421c73086af18a239ec3ec8efa9993475438a913d109218146648e8105f220cc13590e49d73333c3f28b5f1d7229ca7e6cfcd1b9e2dc471f8ae91b9a17647c88c27194229ac712910b15ae36c463f8b75233a22dc9274cb19f9e32c27c8cb6f16e2475438a8f91193e2b445438bfd031e009c5e24a879df62dc471f8c2714d62a1c1348b411c7e2b5c6ba4b4196823a8c75e8dc6993f2dc45b78e3f15d237342ec8cc9193e475438a9015184e32847128f811b6242a45ba8ad724c635e4135920d1df6467442a90831ca533be5a08ea31b9a33bc5ba4ebd9b9a33ba535cb6f14d63af42ec917b1f013f3650d8a651b9a17647128ccf1f9a374c7a08ca516c61c546ae8bdd1b1a0bdc5918d4f1f313f3671f8a1b14ca37342ec917b1c4a36c46e98fcd1c7e33cc5b68a1b14ca37342ec8e251b62433c73090f91bde31246b58efb166613b445a8c791af249bc38a8e011b1a3f0469e91ff022a112c8918f169f9b3f3486990f11ad533ce6798e3f9c7e2fcc64e8cc50d1244f40058ed2993b32746508f80993b38fc89e8bf3193a031c60b8e6115763a0c7518db5196237342ec8c4b14c6320c6638e3f17e644f46bc836b1e920b345f39198998f38fc89e800b17e6331c7694c9d96e22dbc71f8c2714c62ba46e685d922f63e048858c9d21513a0e5b88b6f1c7e2fcc613913d14c629946e685d922f63e048858e831bde433c7308d65182e337467480c70f263a2c56a90a89c7f38fc50d8a63219e39846328a1b14ca37342ec917b1c9a3bec6f78fcd1436393477d90cf1cc226445b18a8918de14f45768f6d213a35ac65a8cdd018e407c72f9086a13b286c7268efb219e398484e8c61151231bc29e85971eda462c6b58d07018e38da726caed143639348678e61028e2f746bd8d0f03ee2b9468e8bc917ce14247cd4d7b828e2d8c5328dcd0bb2433c73082b51af631dc1ac90769c9b333c5b18cc717ba051c1cf8e4d1bf234745da8d810b4a430c36e87131f92357465a91371e361afc7144bf3983a2fca6e7cdcf235e41147c04a6395d237342ec917b1f02298c71f8e1d18ae3bea531ca63235e39ac661913d00162ba46e685d922f63e046538efb1c4a36c45ba9227227a002c1348ee91bde439c6588c651cc13ba66da81fd1dd233a47695227a44e2af2653cb7116de366c5768f91202a329c66191d50e2a44f4005920b084a4172653cccf16c6329c6f98bd11f31315e50d8ae91b9a17648bd8e251ba6315c9028def0a7a46447e691bf1ad639841348ca31dfe341c6cf915917fe0ebc329801f1b0a43547138f7f21ee2f846085159a2b23414608cca31322337403c834f1dba304270ecccf16c62ba46e685d915da389471f8dd3194a387438a8e011aba3f240058ccf194a330c8cb8ec7227e2dec84b8cd91f9535ee5ee8d791af632ec8618c97247a393c3838fbf17a619247e54be5804606345f24a73848a29cc6aa8aeb1ab12f965f28ddc95d73f2452a4ec7a18609ac763800a9ca7394c57590f69b8f2b5c1348d7516e93a0e54483891d05471e6f7899f238d32866e38ca0957b3ecc55e4d659aca38e2637cd651b5231ba535cdc714d5435686a8d2e983b371c5e18c1c9c7f371c71f8da29cc335947304ebd9f663af26e6cdc71b99374e6e990d09c4f35947134efb9b8e3bea6dacdb51f6630126bccd791b4535ee6bd8da2a35f371c8688ea31b9a17647128dd297cf2f9c5f591ae9963371c7518dcd0bb232c46bb4df99b3237e2658ce251b612b466ee8beb15a2348a5dac00b0e0e36646c04ae59b8e343c57285971df62ed46588cc71c4636845f08639028e412c4758c8a976b371c2cb8efb15da343c82e800b0e0e36045da8be1224a39347e54d819b02409c5e98bd11ee53ece6e38fb29b6b36d46e3cdc71acb0f5c86ad0d11b462ba486a8d6521fa2e446948b931ae617647128db11ba632148b18a71243a424475f8d6b1d5e434486a8ae9172635cc2ec8e2521fa374c6d88a7121222e446948c851d7e35ac90e901d018e466474490b89d5f39ac5698eaf21da0d6486e8d7905f2385a538cda321a243545c990fd15d235cc2ec8e251ba6458c6b28a7123da39aa8b1d0d121fa43545748b931ae617647128dd3172207dc6944a71a1aa2e4c80e8efb172234a45388a1b22c62db45b18d25228e434487e90d515d22e4c6b985d91c4a374c5c88d29190a29c450d91631d7e34948e88c1921aa2ba45c98d730bb238946d88a7116662e446948a1b1bfe411477d9195195e37848708fcc983330646b58cd9018e2d0a8a3d14710421f243c98c1f229234ec8e58d811ede28f48b58e7720e529c68688b9314e243545748d730bb238946d890451f022a645dd8c0521fa374c5c88d29190a1bdc83b4bbba1a2368c86a8ae9172635cc2ec8e2521fa374c5c88d29190a40748b18bbb1a4a45c46bc835920ed2e4e5c98ba7028e2f7468e863924e62e9c0a382f711d637b45a590daa4e743445d38b911a52) (ReplayFast.packedGroup 0 0x31f47e68af31f9a2b4c71f4c7d9f9a31f471f4fcd9f9a373c7e68a1b14ca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x10006000000002000040180002000000000000480000020000400400400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10006000000002000040180002000000000000480000020000400400400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
    exact Bool.eq_false_iff.mpr (fun a => (j4.mp) (eq.mp a))
  have b29 : plus l z d 29 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 29 = true ↔ _s 28 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j10.mp) (eq.mp a))
  have b38 : plus l z d 38 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 38 = true ↔ _s 37 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j8.mpr trivial)
  have b51 : plus l z d 51 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 51 = true ↔ (∃ i,(z i).2.val=50 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 50 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j0.mpr trivial)
  have b53 : plus l z d 53 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 53 = true ↔ _s 52 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 52 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j7.mp) (eq.mp a))
  have b78 : plus l z d 78 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 78 = true ↔ _s 13 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 13 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j12.mpr trivial)
  have b87 : plus l z d 87 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 87 = true ↔ _s 22 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j2.mpr trivial)
  have b88 : plus l z d 88 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 88 = true ↔ _s 23 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 23 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j13.mp) (eq.mp a))
  have b93 : plus l z d 93 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 93 = true ↔ _s 28 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j9.mp) (eq.mp a))
  have b102 : plus l z d 102 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 102 = true ↔ _s 37 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j5.mpr trivial)
  have b120 : plus l z d 120 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 120 = true ↔ _s 55 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 55 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j11.mpr trivial)
  have b121 : plus l z d 121 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 121 = true ↔ _s 56 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 56 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j6.mp) (eq.mp a))
  have b128 : plus l z d 128 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 128 = true ↔ _s 63 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 63 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j14.mp) (eq.mp a))
  exact peel_all [8,34,46,58,77,103,106,157,175,176,186,205,241,242,256] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b23,b29,b38,b51,b53,b78,b87,b88,b93,b102,b120,b121,b128]) rfl
