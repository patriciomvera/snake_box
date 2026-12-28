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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 35736342749209)) (leaf 4587977)) (.fork (leaf 792339658304644129070137147440) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 4506057)) (leaf 112713566560333)) (.fork (leaf 4260169) (leaf 112705109844037)))) (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 4342041)) (leaf 4522491)) (.fork (leaf 70926889607261) (leaf 4456873))) (.fork (.fork (leaf 53926305) (leaf 35737416605713)) (.fork (leaf 123710025162959) (leaf 1158785629216065251710269030484))))) (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 87421577420827)) (leaf 87420906365063)) (.fork (leaf 100617059377319) (leaf 140200551833775))) (.fork (.fork (.fork (leaf 51809779796) (leaf 4260113)) (leaf 106113677910169)) (.fork (leaf 4555177) (leaf 4292961)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 112707257475149)) (leaf 101717107974313)) (.fork (leaf 31339638497305) (leaf 26941055115281))) (.fork (.fork (leaf 66526426882073) (leaf 172)) (.fork (leaf 66526426767385) (leaf 30239321546759))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 4489645)) (leaf 98416693764227)) (.fork (leaf 53330676293661) (leaf 141304224768245))) (.fork (.fork (.fork (leaf 470893077275) (leaf 633)) (leaf 53331750412365)) (.fork (leaf 583) (leaf 116008879808643)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 4358443)) (leaf 138004616012003)) (.fork (leaf 4325729) (leaf 732911281978507899821858521096))) (.fork (.fork (leaf 4571561) (leaf 85221614641283)) (.fork (leaf 54532587) (leaf 124801482776643))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 53328528744465)) (leaf 4530727)) (.fork (leaf 575) (leaf 442032743119))) (.fork (.fork (.fork (leaf 56367819) (leaf 53975463)) (leaf 72018749874179)) (.fork (leaf 85214231748619) (leaf 1138976170883411369896697168012)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 124806046703747)) (leaf 55056939)) (.fork (leaf 123709085556881) (leaf 55810695))) (.fork (.fork (leaf 31339772813353) (leaf 66526963769417)) (.fork (leaf 54494462076) (leaf 451026428647))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 33, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(monoC true 7 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292957) (leaf 136904835670185)) (leaf 48934106603603)) (.fork (leaf 4243837) (leaf 56711925))) (.fork (.fork (.fork (leaf 455724622579) (leaf 137997098901595)) (leaf 132506789159081)) (.fork (leaf 70927023611969) (leaf 140204578791547)))) (.fork (.fork (.fork (.fork (leaf 141303956250857) (leaf 99509359386645)) (leaf 436126442177)) (.fork (leaf 112707257344069) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 129207851573347) (leaf 96218610196615)) (.fork (leaf 4391241) (leaf 53332555735117))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 4358445)) (leaf 693292364427837485998026178568)) (.fork (leaf 647) (leaf 66526963769431))) (.fork (.fork (.fork (leaf 114912723574861) (leaf 7129)) (leaf 463241732871)) (.fork (leaf 55204413) (leaf 693292364427837482149534138376)))) (.fork (.fork (.fork (.fork (leaf 53332555800661) (leaf 812149115899509319876720754696)) (leaf 99513654485013)) (.fork (leaf 4432411) (leaf 125906229502117))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 452771472107)) (.fork (leaf 5014110) (leaf 4506059))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 54, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(limitC h true)⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(monoC true 14 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 4292897)) (leaf 4522397)) (.fork (leaf 1010214688548219814063071363096) (leaf 470356140827))) (.fork (.fork (.fork (leaf 4563499) (leaf 141303419248833)) (leaf 57731273269289)) (.fork (leaf 48856629288) (leaf 112706183602245)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 65427854876743)) (leaf 114912858317001)) (.fork (leaf 53332690018391) (leaf 41743278143))) (.fork (.fork (leaf 134702591025205) (leaf 132507191861423)) (.fork (leaf 55401045) (leaf 16084238292916330507))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 673482905652448238364382052364)) (leaf 4407743)) (.fork (leaf 4292907) (leaf 121506840682651))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 47832447000599)) (leaf 767577834835439091427274276886)) (.fork (leaf 1059748007188411278803332268172) (leaf 4456895)))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 4456841)) (leaf 4596271)) (.fork (leaf 121509793800269) (leaf 827006209981051255601953849358))) (.fork (.fork (leaf 107211712913411) (leaf 124805778268291)) (.fork (leaf 4506061) (leaf 65427989127267))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(incC true 26 52 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 4243717)) (leaf 54876693)) (.fork (leaf 58384665) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 4538837) (leaf 4374849)) (leaf 4227333)) (.fork (leaf 132505178595533) (leaf 132506252353681)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 649)) (leaf 87421443301511)) (.fork (leaf 1079557465668652625655670014100) (leaf 4391245))) (.fork (.fork (leaf 4440523) (leaf 673482905652448238364382052360)) (.fork (leaf 57449295) (leaf 92919001391241))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 123709085556937)) (leaf 107211175518211)) (.fork (leaf 132506789404841) (leaf 54483429))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 54499815)) (leaf 89620063739907)) (.fork (leaf 4555201) (leaf 4571553)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 53332287234073)) (leaf 53942691)) (.fork (leaf 4588017) (leaf 1010224359954776731096469012504))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 18144022437911)) (.fork (leaf 812149115899509316028228730888) (leaf 39058595863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨(endC h 11 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 33, 65, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 55630449)) (leaf 965653078595662189055595044870)) (.fork (leaf 141304224751841) (leaf 110512261177481))) (.fork (.fork (.fork (leaf 16512198461460668643) (leaf 66528305913909)) (leaf 4440493)) (.fork (leaf 88521223397517) (leaf 123709890863261)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 72018481422339)) (leaf 140200686117039)) (.fork (leaf 1143928535577249675705230868558) (leaf 4243757))) (.fork (.fork (leaf 4391269) (leaf 38655893521)) (.fork (leaf 4227373) (leaf 127004935774343))))) (.fork (.fork (.fork (.fork (.fork (leaf 65427854876711) (leaf 62126769446957)) (leaf 955748349207967563039883952259)) (.fork (leaf 140203907735727) (leaf 134702322573365))) (.fork (.fork (.fork (leaf 4587983) (leaf 138003542139035)) (leaf 56630151028807)) (.fork (leaf 871577492225609516479488393248) (leaf 123709622395033)))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 119311441272983)) (leaf 139105067163771)) (.fork (leaf 52212482138) (leaf 4538761))) (.fork (.fork (leaf 88521357598865) (leaf 460288582399)) (.fork (leaf 645) (leaf 139105067032699))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 113 117 125 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 1143928535577249675704961974350)) (leaf 124808194449539)) (.fork (leaf 42334217707533) (leaf 4374825))) (.fork (.fork (.fork (leaf 53598585) (leaf 1158785629363652716749034913876)) (leaf 871577492225609516479488393296)) (.fork (leaf 112711552868493) (leaf 124808731320451)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 56875785)) (leaf 4456879)) (.fork (leaf 66526426865689) (leaf 4342033))) (.fork (.fork (leaf 4342099) (leaf 15976151900248694787)) (.fork (leaf 4309265) (leaf 138004750229731))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456847) (leaf 42334217674757)) (leaf 35737953542169)) (.fork (leaf 136905641205941) (leaf 871577492225609515379708264480))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 4342031)) (leaf 54680061)) (.fork (leaf 121506572230797) (leaf 42951385169)))) (.fork (.fork (.fork (.fork (leaf 57731273482311) (leaf 4366867)) (leaf 30238650343447)) (.fork (leaf 4522431) (leaf 4260121))) (.fork (.fork (leaf 66527500754985) (leaf 139103053717709)) (.fork (leaf 53331750395977) (leaf 47830836387863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 4 (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 119311307448473)) (leaf 70926620958785)) (.fork (leaf 70927023349823) (leaf 138004481728683))) (.fork (.fork (.fork (leaf 4358521) (leaf 4309321)) (leaf 123710025162911)) (.fork (leaf 4497955) (leaf 48933972287513)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 34638307581975)) (leaf 85214231765019)) (.fork (leaf 53823291506) (leaf 57252663))) (.fork (.fork (leaf 112706183635021) (leaf 990414902064898750246649135120)) (.fork (leaf 139103053652125) (leaf 101717107974297))))) (.fork (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 127005338443943)) (leaf 114912724066449)) (.fork (leaf 44) (leaf 1193447346517305449837751713954))) (.fork (.fork (.fork (leaf 70925010280529) (leaf 140204577906811)) (leaf 121510062301261)) (.fork (leaf 100615985488007) (leaf 132506252353741)))) (.fork (.fork (.fork (.fork (leaf 460020114175) (leaf 57629541)) (leaf 599)) (.fork (leaf 4506031) (leaf 99513654517813))) (.fork (.fork (leaf 56548065) (leaf 693292364427729395758477246472)) (.fork (leaf 57645927) (leaf 55237185))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 11] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(monoC true 14 5 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 4440477)) (leaf 464718308107)) (.fork (leaf 732911281978543932467369525284) (leaf 4424141))) (.fork (.fork (.fork (leaf 475054334761) (leaf 29139004465157)) (leaf 4424093)) (.fork (leaf 4538777) (leaf 47782756376)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 136904835915945)) (leaf 4358525)) (.fork (leaf 50601672770) (leaf 437737251523))) (.fork (.fork (leaf 4571523) (leaf 812149115899509319876720771140)) (.fork (leaf 437603017411) (leaf 56629748359175))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 46574649350)) (leaf 1143928535060736335292688089166)) (.fork (leaf 141304358985951) (leaf 70922862583841))) (.fork (.fork (.fork (leaf 55450203) (leaf 1188490447982663666200514658400)) (leaf 67626341195803)) (.fork (leaf 95111849844781) (leaf 54155709)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 57219891)) (leaf 653)) (.fork (leaf 439213826761) (leaf 120406925860891))) (.fork (.fork (leaf 56122029) (leaf 742796666782183246296282071052)) (.fork (leaf 35737416605737) (leaf 1030033819615609698665949691936))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 29 59 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(incC true 4 8 5 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 51, 3] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(monoC true 25 5 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 19 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119307817394327) (leaf 53286355050)) (leaf 134702322458677)) (.fork (leaf 1064685864255900868649226977326) (leaf 100615582834823))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 437468783299)) (leaf 473980461859)) (.fork (leaf 83022322917507) (leaf 134702322327605)))) (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 1049843277800703140339202981928)) (leaf 461765157637)) (.fork (leaf 113809185431687) (leaf 58384657))) (.fork (.fork (leaf 95111044505613) (leaf 136905641074869)) (.fork (leaf 72019286728707) (leaf 931005867666333557035696324664))))) (.fork (.fork (.fork (.fork (.fork (leaf 4391253) (leaf 67627817787491)) (leaf 53332555767885)) (.fork (leaf 4530727) (leaf 4440565))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 103916265447477)) (leaf 4309293)) (.fork (leaf 101715094462601) (leaf 123708011454623)))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 4268551)) (leaf 250)) (.fork (leaf 58384693) (leaf 43354087511))) (.fork (.fork (leaf 4227361) (leaf 698225385127853240133640929290)) (.fork (leaf 457066963705) (leaf 26))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 108] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 6 (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 45099130993)) (leaf 98)) (.fork (leaf 47834058006599) (leaf 47245819920))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 58384705)) (leaf 56138415)) (.fork (leaf 132506789388457) (leaf 4473299)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 34636696870927)) (leaf 67627683438675)) (.fork (leaf 57105189) (leaf 139104127590573))) (.fork (.fork (leaf 450892194535) (leaf 141304358985919)) (.fork (leaf 86322065793051) (leaf 4489647))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 4555237)) (leaf 1084509830362490931464203714614)) (.fork (leaf 55528894341157) (leaf 55990941))) (.fork (.fork (.fork (leaf 4407727) (leaf 70926889590881)) (leaf 46440415236)) (.fork (leaf 593) (leaf 455858856691)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 56302275)) (leaf 52231030431771)) (.fork (leaf 464449839883) (leaf 96218744414351))) (.fork (.fork (leaf 4440533) (leaf 69825498701855)) (.fork (leaf 54303183) (leaf 88521223397525))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(monoC true 20 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72022508068867) (leaf 123705863954585)) (leaf 4309253)) (.fork (leaf 673482905652448238364382035976) (leaf 136903762043081))) (.fork (.fork (.fork (leaf 4260137) (leaf 89619258433539)) (leaf 1084509830362490931463398277174)) (.fork (leaf 55073325) (leaf 467671458581)))) (.fork (.fork (.fork (.fork (leaf 66528440279127) (leaf 4440501)) (leaf 58383297)) (.fork (leaf 127007083520135) (leaf 53188935))) (.fork (.fork (leaf 138003407790235) (leaf 48185458718)) (.fork (leaf 4522421) (leaf 55974555))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 445120127705)) (leaf 4260161)) (.fork (leaf 1049843277800734667185862017064) (leaf 4456897))) (.fork (.fork (.fork (leaf 55941783) (leaf 4407779)) (leaf 435857973953)) (.fork (leaf 66527500755017) (leaf 54712833)))) (.fork (.fork (.fork (.fork (leaf 85218258280467) (leaf 4440525)) (leaf 4571537)) (.fork (leaf 4407711) (leaf 4440499))) (.fork (.fork (leaf 130307497500845) (leaf 4243715)) (.fork (leaf 827006209981051255601953816590) (leaf 4588003))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [9, 33, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(incC true 24 49 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 18 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 1163730740281207899548793618518)) (leaf 132505178546321)) (.fork (leaf 1252872095844639916863203786938) (leaf 4440451))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 54843921)) (leaf 70926889394241)) (.fork (leaf 58399683) (leaf 58384719)))) (.fork (.fork (.fork (.fork (leaf 16512136888808595571) (leaf 139104664461493)) (leaf 629)) (.fork (leaf 53008689) (leaf 470624609051))) (.fork (.fork (leaf 48453926946) (leaf 54335955)) (.fork (leaf 80823433846787) (leaf 713101823203226734181090525200))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 72019286745091)) (leaf 4587989)) (.fork (leaf 457201197817) (leaf 931005867666333557036501631032))) (.fork (.fork (.fork (leaf 435992208065) (leaf 931005867666333557036501762104)) (leaf 139104127393965)) (.fork (leaf 4473315) (leaf 4571565)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 86322064891931)) (leaf 473443525411)) (.fork (leaf 57613155) (leaf 5014111))) (.fork (.fork (leaf 35738356211743) (leaf 130307497681093)) (.fork (leaf 139100905971885) (leaf 4473305))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(endC h 38 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 57 61 125 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(monoC true 9 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8, 32, 48, 80] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(incC true 28 56 7 (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 98] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 970595771292620742025836265480)) (leaf 35736342749201)) (.fork (leaf 4210971) (leaf 713101823203226734181224775696))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 57432909)) (leaf 4473301)) (.fork (leaf 30238247673863) (leaf 432904823479)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 68727732084829)) (leaf 985462536780692576485103419406)) (.fork (leaf 58022805) (leaf 55417431))) (.fork (.fork (leaf 4538769) (leaf 4538755)) (.fork (leaf 56631493189671) (leaf 48934106603545))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 53332287299657)) (leaf 464315605771)) (.fork (leaf 99515801968661) (leaf 134702322065461))) (.fork (.fork (.fork (leaf 476933612333) (leaf 112705378295877)) (leaf 55433817)) (.fork (leaf 141302345244833) (leaf 4424137)))) (.fork (.fork (.fork (.fork (leaf 467537224469) (leaf 66524279119897)) (leaf 1153833264669796396540917596242)) (.fork (leaf 110511187435657) (leaf 4538829))) (.fork (.fork (leaf 67626206978075) (leaf 681)) (.fork (leaf 53778831) (leaf 4358523))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 8, 32, 48, 80] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩,(incC true 22 44 5 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 6 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1163737994057486516208356474966) (leaf 57990033)) (leaf 44535388905541)) (.fork (leaf 92918464454791) (leaf 58384695))) (.fork (.fork (.fork (leaf 4506097) (leaf 118207768879239)) (leaf 69823350956087)) (.fork (leaf 473577759523) (leaf 50467438656)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 990414902064898750246649167888)) (leaf 123709622509769)) (.fork (leaf 4407767) (leaf 792339658304644129070137147424))) (.fork (.fork (leaf 58384741) (leaf 55827081)) (.fork (leaf 792339658304644129070137081888) (leaf 673482904471784551806394269704))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 92919001325703)) (leaf 114912455172233)) (.fork (leaf 57662313) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 871577492225609516479219892256)) (leaf 132505178595473)) (.fork (leaf 48934106505241) (leaf 119310501748873)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 443777786579)) (leaf 129207851311203)) (.fork (leaf 129207986053219) (leaf 54628696190))) (.fork (.fork (leaf 55614063) (leaf 112705109794829)) (.fork (leaf 58186665) (leaf 881482221023039860632889884708))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 49 true (by decide)),(monoC true 17 8 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 100, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 6, 102] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 16516702610843853027)) (leaf 69823350956063)) (.fork (leaf 444985893593) (leaf 56498907))) (.fork (.fork (.fork (leaf 4489723) (leaf 87421711769627)) (leaf 53582199)) (.fork (leaf 58384761) (leaf 85218258280459)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 4505991)) (leaf 55958169)) (.fork (leaf 55761537) (leaf 1064700371882249584611865968686))) (.fork (.fork (leaf 57056031) (leaf 4309291)) (.fork (leaf 114912724033613) (leaf 95118293082253))))) (.fork (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 53332287348821)) (leaf 58384685)) (.fork (leaf 95115071037453) (leaf 451160662759))) (.fork (.fork (.fork (leaf 4407775) (leaf 4473257)) (leaf 1064700371882249584611865968782)) (.fork (leaf 635) (leaf 72019286777859)))) (.fork (.fork (.fork (.fork (leaf 673) (leaf 4465183)) (leaf 91819355463811)) (.fork (leaf 141303956250817) (leaf 17044242358287))) (.fork (.fork (leaf 1104319288916514748262704726078) (leaf 55777923)) (.fork (leaf 99509627953173) (leaf 109411541508227))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 113 117 125 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(endC h 59 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(monoC true 17 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 112705378295821)) (leaf 132507192058031)) (.fork (leaf 54663675) (leaf 53746059))) (.fork (.fork (.fork (leaf 4522401) (leaf 464584073995)) (leaf 112707257376845)) (.fork (leaf 138004481728715) (leaf 140203907735759)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 15971647750865510403)) (leaf 1158785629363639204299945443412)) (.fork (leaf 117111747322053) (leaf 58384765))) (.fork (.fork (leaf 139104664330421) (leaf 119311441764553)) (.fork (leaf 970605443289509498214958530568) (leaf 4391293))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 127008827564131)) (leaf 443509318355)) (.fork (leaf 58203051) (leaf 133))) (.fork (.fork (.fork (leaf 4588005) (leaf 1105924)) (leaf 470758843163)) (.fork (leaf 140204713140347) (leaf 96216999387271)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 88521357615247)) (leaf 53332287299617)) (.fork (leaf 128106594902153) (leaf 4587991))) (.fork (.fork (leaf 136905372803241) (leaf 4325717)) (.fork (leaf 141304358772929) (leaf 1238016210762704572061983604852))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨(monoC true 11 3 (by decide)),(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 4522453)) (leaf 55253571)) (.fork (leaf 21441483431939) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 110512261243017)) (leaf 4456865)) (.fork (leaf 101716972740661) (leaf 452637237995)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 137996964618331)) (leaf 4473241)) (.fork (leaf 45636067449) (leaf 4260217))) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 827006209390692394298373619726)) (.fork (leaf 732911281978543928618877485064) (leaf 123709085573325))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 130306155323469)) (leaf 123705863954577)) (.fork (leaf 99509896388629) (leaf 56627600613383))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 473711993635)) (leaf 4407803)) (.fork (leaf 136905372803273) (leaf 4555249)))) (.fork (.fork (.fork (.fork (leaf 123709890928797) (leaf 58039191)) (leaf 1049843277800734667185996464168)) (.fork (leaf 137997098901619) (leaf 4473271))) (.fork (.fork (leaf 53565813) (leaf 141304358969537)) (.fork (leaf 4407703) (leaf 1049828770395719859609753681960))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 3, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 56154801)) (leaf 58384717)) (.fork (leaf 51407077454) (leaf 46732801155093))) (.fork (.fork (.fork (leaf 42817151055) (leaf 836910939368709853920291733522)) (leaf 119309428007063)) (.fork (leaf 16079734143533146123) (leaf 95115071168557)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 4563499)) (leaf 53330676293649)) (.fork (leaf 4571549) (leaf 817101480593356630685620125706))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 476799378221)) (.fork (leaf 132507057627309) (leaf 1025081454921766890906921844766))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 114912724066501)) (leaf 43432789811215)) (.fork (leaf 53795217) (leaf 136904835899593))) (.fork (.fork (.fork (leaf 57285435) (leaf 53332287348761)) (leaf 125909315919971)) (.fork (leaf 101716973494325) (leaf 118210990497927)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 1010224360840251973481320742936)) (leaf 4596271)) (.fork (leaf 4456905) (leaf 476665144109))) (.fork (.fork (leaf 4424109) (leaf 14844413698051)) (.fork (leaf 96217938911367) (leaf 140203773255855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(endC h 37 true (by decide))⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 92, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 4489713)) (leaf 57088803)) (.fork (leaf 461496689413) (leaf 4555183))) (.fork (.fork (.fork (leaf 54696447) (leaf 99517815234611)) (leaf 455590388467)) (.fork (leaf 46734143692805) (leaf 4538781)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 117110136348821)) (leaf 931005867666333555936184696888)) (.fork (leaf 693292364427837485998026178580) (leaf 84122371432583))) (.fork (.fork (leaf 40132468775) (leaf 56859399)) (.fork (leaf 24740152582149) (leaf 132506789388489))))) (.fork (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 2163392811492445440261135065858036871672676356)) (leaf 46843117578)) (.fork (leaf 137997233119323) (leaf 466194883345))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 4489665)) (leaf 110510650499207)) (.fork (leaf 4424149) (leaf 4292929)))) (.fork (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 53762445)) (leaf 4555235)) (.fork (leaf 68727597867061) (leaf 123708011454621))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 475322802985)) (.fork (leaf 66528440279095) (leaf 50064736314))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(monoC true 23 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 66526963769429)) (leaf 4210987)) (.fork (leaf 72022507954179) (leaf 136903761928345))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 125909316690019)) (leaf 53332287332425)) (.fork (leaf 100617059360903) (leaf 4211027)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 827006209981051255601953849414)) (leaf 454248047345)) (.fork (leaf 53332689936415) (leaf 4571551))) (.fork (.fork (leaf 17044108140551) (leaf 113811198828687)) (.fork (leaf 123709622493385) (leaf 53385567))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 4325753)) (leaf 4555181)) (.fork (leaf 4473239) (leaf 114912858316945))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 732911281978543932467369508872)) (leaf 1129071441495734758279361364040)) (.fork (leaf 55530505150469) (leaf 475188568873)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 141304358904033)) (leaf 134705544077493)) (.fork (leaf 88521223381137) (leaf 56335047))) (.fork (.fork (leaf 44964896879) (leaf 125907840344261)) (.fork (leaf 1010224360840251973481320841240) (leaf 762606125262424593148619816980))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 140202833862863)) (leaf 52822711)) (.fork (leaf 123709622509781) (leaf 53401953))) (.fork (.fork (.fork (leaf 56679153) (leaf 4292941)) (leaf 846815668756404478836625424406)) (.fork (leaf 56908557) (leaf 4407687)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 4587987)) (leaf 124802288115811)) (.fork (leaf 124805644050563) (leaf 4440549))) (.fork (.fork (leaf 49796268086) (leaf 1168690358751333830316596461656)) (.fork (leaf 940910596906454227163330347068) (leaf 478275953455))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 16084304263614980227)) (leaf 120407194820635)) (.fork (leaf 464852542219) (leaf 39192829977))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 109410601984131)) (leaf 4506085)) (.fork (leaf 665) (leaf 4407683)))) (.fork (.fork (.fork (.fork (leaf 4489629) (leaf 643)) (leaf 95115071070253)) (.fork (leaf 631) (leaf 29140078338053))) (.fork (.fork (leaf 57465681) (leaf 4342113)) (.fork (leaf 4505993) (leaf 119311441764563))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨⟨(monoC true 22 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 26 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 140204444672215)) (leaf 57731273482279)) (.fork (leaf 623) (leaf 132505178579089))) (.fork (.fork (.fork (leaf 4325665) (leaf 70927023824991)) (leaf 671)) (.fork (leaf 53959077) (leaf 65428391780451)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 46734412161093)) (leaf 141304224555201)) (.fork (leaf 141304358969569) (leaf 734096635537178628))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 4522391)) (.fork (leaf 80814775779332) (leaf 4522393))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 625)) (leaf 140202833862815)) (.fork (leaf 106113677861009) (leaf 44025258081))) (.fork (.fork (.fork (leaf 4325659) (leaf 106115288703129)) (leaf 732911280207620468745741565960)) (.fork (leaf 57039645) (leaf 66524816023605)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 46173003905)) (leaf 42336097181701)) (.fork (leaf 4325697) (leaf 66527500509225))) (.fork (.fork (leaf 118208171532423) (leaf 53002939)) (.fork (leaf 99517413531813) (leaf 1109252612881106658073752371264))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 107] (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 107212249784323)) (leaf 56171187)) (.fork (leaf 113811198697607) (leaf 4571545))) (.fork (.fork (.fork (leaf 58384681) (leaf 132507057823917)) (leaf 970605442699177659059233914888)) (.fork (leaf 4424105) (leaf 141304358969585)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 121510330736797)) (leaf 136905372803301)) (.fork (leaf 1005271995260933923337441165334) (leaf 12645390409731))) (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 55024167)) (.fork (leaf 434515632827) (leaf 43891023967))))) (.fork (.fork (.fork (.fork (.fork (leaf 112706183602189) (leaf 58219437)) (leaf 4391289)) (.fork (leaf 140204578660475) (leaf 4424081))) (.fork (.fork (.fork (leaf 43756789853) (leaf 841863304062557166928214392852)) (leaf 57269049)) (.fork (leaf 455456154355) (leaf 137997233135739)))) (.fork (.fork (.fork (.fork (leaf 4227425) (leaf 99509896421429)) (leaf 123709890928845)) (.fork (leaf 4227417) (leaf 4505987))) (.fork (.fork (leaf 4374801) (leaf 57731139051561)) (.fork (leaf 68725718556749) (leaf 40266702889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 57072417)) (leaf 46732801122309)) (.fork (leaf 4276601) (leaf 106113677893785))) (.fork (.fork (.fork (leaf 4506029) (leaf 47380054034)) (leaf 467402990357)) (.fork (leaf 56482521) (leaf 54893079)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 457335431929)) (leaf 51944013910)) (.fork (leaf 99516339658901) (leaf 70925010083873))) (.fork (.fork (leaf 52228882915343) (leaf 56351433)) (.fork (leaf 68727329169461) (leaf 42280214599))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 4227369)) (leaf 58006419)) (.fork (leaf 4276505) (leaf 131405532487823))) (.fork (.fork (.fork (leaf 42145980485) (leaf 4407695)) (leaf 136903762026697)) (.fork (leaf 4243835) (leaf 1143923699357457876775989264462)))) (.fork (.fork (.fork (.fork (leaf 125909316427875) (leaf 1064700371882249584611597336622)) (leaf 111610833232003)) (.fork (leaf 69827109511271) (leaf 812149115899473287231209766920))) (.fork (.fork (leaf 136901614280873) (leaf 4538835)) (.fork (leaf 68726792233005) (leaf 57809787))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(incC true 24 49 6 (by decide +kernel))⟩,⟨(monoC true 21 4 (by decide)),(monoC true 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(monoC true 20 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 118209782145159)) (leaf 53332690001951)) (.fork (leaf 851768033450251791294590943256) (leaf 42414448713))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 713101823203226734181224775704)) (leaf 74225826193411)) (.fork (leaf 4538827) (leaf 69825498701903)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 58384737)) (leaf 673482905652376172523805573128)) (.fork (leaf 443643552467) (leaf 95119232573485))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 4522419)) (.fork (leaf 138004481663099) (leaf 53331750363153))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 141304224686305)) (leaf 136904298930377)) (.fork (leaf 34636696870935) (leaf 57826173))) (.fork (.fork (.fork (leaf 54352341) (leaf 585)) (leaf 4268551)) (.fork (leaf 101716973658265) (leaf 57596769)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 693292363247137775041065943048)) (leaf 841863303177095435342177665044)) (.fork (leaf 4588027) (leaf 1183547452611514839356069363806))) (.fork (.fork (leaf 4424177) (leaf 1010224360840251973481186525208)) (.fork (leaf 668530540958600925356459376646) (leaf 841863304062557166928214507588))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 32, 48, 80] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(monoC true 27 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 443375084243)) (leaf 4440531)) (.fork (leaf 453979579121) (leaf 4358465))) (.fork (.fork (.fork (leaf 88520954880137) (leaf 141304224768237)) (leaf 136901614280857)) (.fork (leaf 655) (leaf 70926889607277)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 112706183602251)) (leaf 822024830477183337389646970892)) (.fork (leaf 4374789) (leaf 463107498759))) (.fork (.fork (leaf 4374827) (leaf 4325657)) (.fork (leaf 56531679) (leaf 141303956250849))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 454113813233)) (leaf 639)) (.fork (leaf 4587981) (leaf 106115288703145))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 136904835899561)) (leaf 792339655980340863884071403552)) (.fork (leaf 138003407855771) (leaf 1084492905179650891422031331382)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 106115557138605)) (leaf 56892171)) (.fork (leaf 29138736029701) (leaf 141304358985967))) (.fork (.fork (leaf 69827243728991) (leaf 5021748)) (.fork (leaf 4407759) (leaf 466060649233))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 15 31 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 67626072694811)) (leaf 66526426865737)) (.fork (leaf 106115691372719) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 1129071441495734758279226654792)) (leaf 31339772813337)) (.fork (leaf 935920755438411884356153589818) (leaf 4342021)))) (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 5021876)) (leaf 4399639)) (.fork (leaf 66527500738601) (leaf 4334095))) (.fork (.fork (leaf 109411004637315) (leaf 54431396159491)) (.fork (leaf 615) (leaf 4260111))))) (.fork (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 53331750395921)) (leaf 4276521)) (.fork (leaf 58384725) (leaf 4243813))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 4456849)) (leaf 35736342700049)) (.fork (leaf 52883652708) (leaf 4309289)))) (.fork (.fork (.fork (.fork (leaf 16404050496141025379) (leaf 123705863938201)) (leaf 452368769771)) (.fork (leaf 57416523) (leaf 38521659407))) (.fork (.fork (leaf 120407060602907) (leaf 4235779)) (.fork (leaf 123705863938193) (leaf 85222151577731))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 57 49 113 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(monoC true 26 6 (by decide)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 16408554645524209763)) (leaf 137997233119347)) (.fork (leaf 4292909) (leaf 4473289))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 737863646672391243276268879882)) (leaf 85218258313243)) (.fork (leaf 53332287348809) (leaf 226)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 577)) (leaf 110512261111943)) (.fork (leaf 53330676293663) (leaf 89619526868995))) (.fork (.fork (leaf 55530505183301) (leaf 4506063)) (.fork (leaf 1129071441495703231432567619656) (leaf 67627683438643))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 4440571)) (leaf 69827243532351)) (.fork (leaf 4522423) (leaf 478410187567))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 127005338427527)) (leaf 87421577486363)) (.fork (leaf 4506001) (leaf 4465183)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 16516641038191779955)) (leaf 861672762837928402911926845468)) (.fork (leaf 99509359501333) (leaf 54319569))) (.fork (.fork (leaf 44535523156041) (leaf 117110136316053)) (.fork (leaf 124801482793059) (leaf 78624276406403))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 57 49 113 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 57 61 125 (by decide) false) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 438945358537)) (leaf 121509793849421)) (.fork (leaf 812149115309177476872504115208) (leaf 66528306044981))) (.fork (.fork (.fork (leaf 4227393) (leaf 4571567)) (leaf 69827243728959)) (.fork (leaf 4424129) (leaf 53328528793617)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 125908377215173)) (leaf 445254361817)) (.fork (leaf 4235779) (leaf 4555189))) (.fork (.fork (leaf 55220799) (leaf 52228882915351)) (.fork (leaf 4424165) (leaf 140204578824415))))) (.fork (.fork (.fork (.fork (.fork (leaf 55384659) (leaf 461630923525)) (leaf 45631544647683)) (.fork (leaf 990414902064898750246514917392) (leaf 91818415939715))) (.fork (.fork (.fork (leaf 118211661586583) (leaf 56924943)) (leaf 41877512257)) (.fork (leaf 473846227747) (leaf 56695539)))) (.fork (.fork (.fork (.fork (leaf 4276485) (leaf 140202699514015)) (leaf 4325755)) (.fork (leaf 437334549187) (leaf 66528440148023))) (.fork (.fork (leaf 123709622493337) (leaf 96217938927759)) (.fork (leaf 29140078370853) (leaf 124807791796355))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 14 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 15 3 (by decide)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 99, 75] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 76424849481731)) (leaf 134705812644067)) (.fork (leaf 53205321) (leaf 72022508003331))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 455321920243)) (leaf 54122937)) (.fork (leaf 99517816021045) (leaf 128108474425541)))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 55040553)) (leaf 4342043)) (.fork (leaf 56187573) (leaf 4456929))) (.fork (.fork (leaf 122) (leaf 43488321625)) (.fork (leaf 4424161) (leaf 140200686117023))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 53221707)) (leaf 439079592649)) (.fork (leaf 4473267) (leaf 112711552966797))) (.fork (.fork (.fork (leaf 4456857) (leaf 657)) (leaf 4301323)) (.fork (leaf 4432411) (leaf 53614971)))) (.fork (.fork (.fork (.fork (leaf 99516876496949) (leaf 140204310323383)) (leaf 990414901474535384244131266576)) (.fork (leaf 4358441) (leaf 132506789404873))) (.fork (.fork (leaf 17043571204103) (leaf 467805692693)) (.fork (leaf 141304358985975) (leaf 990405230067978467210733617168))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 33, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(incC true 16 32 4 (by decide +kernel))⟩,(monoC true 8 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(monoC true 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 4211019)) (leaf 123710025179297)) (.fork (leaf 44535388905489) (leaf 4227345))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 56515293)) (leaf 4456945)) (.fork (leaf 130) (leaf 460154348287)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 53025075)) (leaf 4210959)) (.fork (leaf 641) (leaf 141304224751857))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 58384727)) (.fork (leaf 1064700371365736244199323451438) (leaf 441898509007))))) (.fork (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 70927023808609)) (leaf 72022507970563)) (.fork (leaf 4522451) (leaf 139105066262651))) (.fork (.fork (leaf 94018647187587) (leaf 141304224751809)) (.fork (leaf 35737953558581) (leaf 4555259)))) (.fork (.fork (.fork (.fork (leaf 54139323) (leaf 18144022454287)) (leaf 18144022437905)) (.fork (leaf 76425118900227) (leaf 1134023806189564056888371396682))) (.fork (.fork (leaf 7194383321030331514884) (leaf 43085619283)) (.fork (leaf 52229017165851) (leaf 52642485))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 80] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(endC h 42 true (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 8 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2bea5aec37f15f52d6e57c866d15f52d6657c832315f52d5e3e58afa96ab2bec2688af896a72bec4488af896a32bec1318af8969f2bec37c8af8969b2be41fe8afa96972bec05d8af896932bec47d8af8968f2bec1678af8968b2bec4998af896872bec12a827896832bec3758278939f273c57d4b3f95f609b457c4b3d880e2bea59dc90515f52ce63098afa966f0b5c57d4b358c8606fa599caf915f617b41fe84d105461bbc3264b318bfa12f428a86cb0466204c0a087b510720f940354b0196020462597c75513ea0a12596c3ab07c12cae0078b298672128a576caed15d225440198525055a0ae4121816d0c9e2bca592cb0909921efc479853d124a2bda593caab104a184426b8b230a860fe45938ae912a22bb4553824302da2c5c32782e915e6101415c832b0a4a0974090815316492c9e156836f13e60ae2592c5df16392c8e553857b163d2c862bd8aa9163f1cd458ec9f106ed2c6e4c2898b131e264434d4b1795d2254450d8a17048605b43278af0963326c458c89af14da29c458b85b4963329bc4834b179626198410f88f30a7a249258ac88f0b5209ba589c8bf162625fc4c0884508e601e42154b1395ce1ffc073872d00f221144c3847296232c2458884c911e614f43df8af7124a087c03c8a7108e52c4658487bf135a2c3e53685b49613180c0f18b0d8f16087c45f8b0b161a26044c38b08961b2c3414686b50f160bbc10f890700f228ec2394b0d81ce10ac3ff8ae712fe21145198a3508e6241c2ed82ef0d692c2e4c189891613250c5738845160f1cb43ff4b05855a0dbc1fc4b03930a262c34d818c96030fb418d80ff0d9e25242ac80c9113e03743f94aff930a262c4a18ae7108a01543ff872d15fb0eec2394af9916e2be257dc5d715f31b341e84af795ee26ac537890695ef29b42da4af587c2284c36e4af3942a2864578c3e115921b72577c2b9142a209456583e095db238c575c87b15d325441864ae78c861552572c7af09c92b8e2ca84e495c309142724adf8dae139256ec3df09c92b6e01b84e495b3245c2724ad78c42139256ac20d09c92b4e27283a7033d2b46272827b033d2b3e2728711033d2b3627287e9033d2b2e27284e9033d2b262728343033d2b1e2a685c0958b07d42e04ac38d2a1702560c3930b812afe49d85c0957b1c3c31c84e495771c3c18184e495731c3c3cc84e4956f1c3c25084e4956b17343874ab38e3e1c3a558c41f0e1d2abe33c870e955b1c3c26e841495571c3c0c8841495531c3c0638414954f1c3c4858414954b1c3c16e8414954713940da80ce954313941ab80ce953f139400a80ce953b13944b480ce95371c3c38c833e95331c3c20c833e952f1c3c06b833e952b1c3c3f7833e9527235c2e04a9186e21702547c5c10d4e09e2546c33f01421c3a545c33f11c21c3a544c33f0be21c3a543c33f05561c3a542c07d019d2a0e46180ce95030d640674a7f8ce2033a53ec329019d29ee3ea80ce94f3033c23587e494ef033c42087e494eb033c2a787e494e7033c0fb87e494e3033c1ca87e494df033c02687e494db033c49e87e494d7033c390833e94d3033c210833e94cf033c06d833e94cb033c3fb833e94c7197c2e04a618632170252fc7bd0b81297619f84c7019d296e19f817f019d296619f85a1019d295e072833e94ab1ff419f4a5389fa0cfa528c1b7067d293e00b833e949b25ac19f4a4b8cde0cfa524c325067d291e3e7833e948b0cfc093800094870cfc41d800094830cfc2a48000947f0cfc0f88000947b0cfc347800094770cfc1c6800094730cfc0248000946f0cfc49a8000946b0cfc31b800094670cfc17f80009463113c0cf4a2f8a5e067a516c1d7033d28ae48d819e945322b40cf4a278502067a512c717033d288e0cf897909c928860cf867f09c9287e19b819e943b067c45184e49437067c13984e49433067c20784e4942f067c48884e4942b067c17184e49427067c3bd84e49423067c3c78414941f067c24a8414941b067c432841494170f1c13c4a09811609e2503c3ad082928160348414940722c420a4a018e3610524ffc41b082927f606c841493f71fc420a49f9882a210c38749f7882a154c38749f5882a1e8438749f3882a12ac38749f1882a0f3c38749ef833e048c3f249ed833e20dc3f249eb833e15143f249e9833e07b43f249e7882a16dc00049e590d209e24f1c58104f12786360827893bf0f1413c49dd8b8a09e24edc27904fa17024ecc2790e2617024ebc27909d617024eac279034a17024e9c279068a17024e8c279019617024e7c3ef04f1273626a87e49397061c3f249c9912a1f924e3c5af0fc9271613387e493871bf43f249c187fe1f924dfc0bf0fc926f647f87e493771f9436280ce93731f9404480ce936f1f9446680ce936b17943f249b38fca1cf406749b18fca03d406749af8fca143c06749ad8fca0d8406749ab8fca008406749a98fca12e406749a78fca11bc00049a590b209e24d1c21904f126861d98278933f00042e987e4933b088c000499b8d7600024ccc00108920cfa4cbc001103e0cfa4cac0010a4e0cfa4c9c1d1000126460008035067d263e000861f067d2636000877d067d262e000847f067d2626000884d067d261e0008561067d2616000820b067d260e00083a5067d26060008063067d25fe00088a9067d) (q (ReplayFast.packedGroup 6 0x2b3c66dc4470dba33663d583dc99af12d412182ad06de0ae2663c43315de15ec1bb8aa5198d33065fd857b08660cac308840509ae0ba44038cc10d71283e5ee8a0e98d313dc6344c67832a319a576caed0031301611e8c04993b32741354aef95de177a66acc2b04e932ee65d881c99a723e44b182b8990b2a9c5558377104a0ae407689630d7223e43464c3383ba15b421183350e0e1dd41d084af1866321415386ad0a7a14cc1428c2516123022661ccc3126d33461428ccf8a661ab2666c3390a59332e3cd8cc988c2000a515cbe70cb228ac0e44cc785722094662c36f1949330e2008c5d114933065668ad307c20ae441285930d1a111c4b188f8997f23f40ea8c2e997b1ed41f24cbb8dba32e63d586d2941f28345078004996f2f6c63d4c339866301265ac3390c1d32a650c8acd15a22b4c1f086dd19522092579c4b507ba164c3d58af295e3111c1ee85930f562bc2637cb8b18dd32ce5ea8692986b22bc61a4bfb97f60ae2658cbfb057132be153866098fb31f415c4cad894a10ea61acb8b15f21ecc6374c8f8caa323a61dcc0518762c3461a8704995709944804ca997ee150c2c983f9088e199a653c68d0d7132961fc8542986330c444f4c35961630d41984b0b97122c2a651c35f05393286099805b10e9327e481893e993b25bc576c29515df054c5778aed04b9326e22f8704991702ac3da8c8b1025326632a86e0992f0fb418d82a71907320c2c64c958caa0e5c649c5870875315662a860e99232c7c3eb8038991f09340354aeb86de2bac0534c8d91261d8a645c58710de10ec0a0865515f60934141806a9913134c31d4afb92322bec3114c878e0e1dd2642c8f30992110c43a8c8380b61fcc099872309c21022640c4090266016a63fc35f02a931f65668ad307c22c164128ae9160a150a619cc33047931ee5358a9b1542069a63cc0ed113131de44f8c758d9e03242ac894898e71cd426b4aef83d6048457783f898e3074c5484c6f80da24dc62c86aa98db26145538aa9050a063429986ad187d31ae037835118d316ec633c90d040619241ea8c0498cb250c4224c6397ea110c36789490ab2032444f80dd0d5a0774299856d08461c8c19a84e10e0e10243ba81330742016c0b3858d11ba0a9c018866107da23cc08c853d15ee217c57e8907124a087c6128b13050a26144a14c61828201ac43783e518bf204c3da4c5d89a6068262dcb41178e2d8c4ffc94b13fe156a62cc74f05a5315e5e984db0ad21b1a62ac3391065314e230811c984f29846134c519712066a627ca6514d229ac5cd8781189b1abc0988108989708dc624c7f303561c8c3f04c3f987e25fc422842b1622110c36789490ab2032444f80dd0fe5311e51083aa988b2e2c5548aa7065e19d416888fd0ed614a45bd8a5914b62a42621c4e3149609d2620c163137a08d261fcae70ffe039c58884430d9e25242ac80c9113e03743f94c3d9612241a61dc8f30992110c61cc6cf0fe6252406e8559113e032261bca3308e530d611e8c3392921564064889f186303743f94c238e8608742c88a6117160c5430d8c2303353036606897c985f2f741418839170a04fa616cb37134a2d0426d8b3498470d046118192985730844194b0b97521f8a57ec98d15fa2c2a57bc62b070a14f4479866115ed30a62c887e2984f186c0c94c25947228fc5894c23912606b2610c33912f9307e3a788f4983b19ec60dc35f07ad30664498348982f134c27a4c158c361d82609c2d318231d3c0ea4c0f8c1e303619c800e981725f419c89729813290c51f8907131a2c2c23983bb15ee217c330862b180f23cc29e4b09924a087a602c51f180a205c0c08b08980b2c940c6821f180728dc51e8b12963f15ec58f4aef904a2b2c5678aef17ee1b745098a1918012bbe33384470486164c156836f15dd30061f082b915d22ffe156836e97fb2fdc36e4bfb84860ab41b783f90712150c47c882512c62b2c5fcc4470b260f825fbc9510c9d2ba6574816c95d72bac0514bf58f7e2c22586c82f16192fce321887297e3026c46d4bef8bda0a8a5f6c0fd10292fae28d81ca97d30dac0164be792be196a5f2c3170f752f8e262817a97c322242cf4bdf84a21b925eec3e901612f6e47585fe97b30afc3ac4bd788ae044a5eac37d00792f4e490862697a30bac3c34bcf891a051a5e6c85b0add2f2e10d86b097930edc03a4bc781c21fea5e2c4f903652f0e1aa80129783259c3354bbf86421f225dec88f0b512eee13086f695f3132c57c4bb983062be25dbc88d15f12ed62d28af89767096457c4bb195f20f342e04baf95f2025c2e04a9395262be25d6c51715f12eae0e38af897530d9c57c4ba780522be25d2c95b15f12e8e32b8af897431ee457c4b9f89822be25cec17715f12e6e1448af895f72be43928afa97332be42128afa972f2be406f8afa972b2be40d88afa97272be41a98afa97232be44b28afa971f2be43348afa971b2be418f8afa97172be436885c097132be41ed85c0970f22cc57c4b858b9e2be25c1c28715f12e06321882c96ff190c29d4b7d8c860e0a5bdc64308d20cfa5bcc38715f52dde4948afa96eb18bc57d4b7385e62bea5b8cafb005e09e25b7cafb0cba09e25b6c8ed15f52dae3008afa96d30b0457d4b678eb62bea5b2c45915f52d8e08a8afa96c314dc57d4b5f83c2) (ReplayFast.packedGroup 6 0x1d7458a4b2d8dba2fdc3d585930d060f845b88b7914162cb26c3cd871b1a29146a486ad007617f425e8515012a18f45398d8305d20b5444c8aab104a2ba41568c85088e2fdc2c983e1031a345c26b8903127e1b2c40987b5015607742b687f30e461384204813300b616341538c25043e3024492853d192e117c51f8a430232357c5b883dd0f561a0c48a8bf110ae1f5c2f98ad50ac60b44302850515322a545318ac10ec2282c30d8d6d165a185438e8b4f1a6a278c02b4d8d8dba284c1f087f30b261c8c25a84e1114e1024099818d00b6325c631858d023216d41538d5f0baa3024492845f1b12185452f8d8d178603a46c54d8d97e22a6c54a802b06d22f645f08d8515f605026c5c1bb17061c126c4c72f10ee00aa6c3ca451a921ab401d85fd097a145404a863d14e6360c17482d51556209457482ad1a2e1f5c01c84d7120624fc36588130f6a02ac0ee856d04662264642844715aa158c16883730a0a2ebc53689b7184a2a6c54a8a43147e18243c8846507c205042c98afb170e12d45fb8be1114e1b743f9818d192e318c08c85b51abe17544ae8bc30e5e06ec52f86149b0b2fc454b8a951b0a142c405806b014e02442a54d85952e2a5428c836907b221dc074806b03e6185417687049b0729b45228a1707c23524356803b0bfa12f428a80950c7a286c3f986dd1b062fdc44c8593088e32126c1ca7314e229bc3b782d5127e0ba436589af031a204c2da87b50156318a658c7430b2234f2663c9f3198d34f65e38b89177a34f43ef4d6d97e22dc417e8931014e00e45b98609188d35f65f68bbd0b6202740218d7d0b71326e2e8833495ef276c4eb813b00c22d044ff8b4d1669355e50e8a1b142e355a61dcbc1046135d64fb8b41169e35d24fdcbef096627ec3264c339472250c4c282850a661ab45e08a37031a30cc61d885d0661356e07f8d5b06360fb408c8af710be28dc51e8a4116262bf4483821f124a181c64d4d5b831a110c26488f3161a181c3824b1f948a2c6c1428b1f0222285c50d86e11ab62c846b686dd17ee27cc6584d5b9ab619526c0ca89150e070c5d584e298cf03746334d7f97de2d545a6894c98f72f6c3f58c7a9afb32340d64d7b8d922e4c4694b2393ea2c8a6bcc9250ae935de1698d4c9aeb1f745a681a9166a12dc14b4d7391ca1aa44ee4d718abe11da6b7cbc90ae135766ae885e9adb2c844f98d1c9ad71dbc49f4c7796321fcc63b80fe9ad31b2c4094aeb95d60ae26b3cbaf1706298c39481ba9a6b34d45874c5f81561b2c62f4d4f8c220e5c2c3843b0caa1b84568898b132a0a14088818d0ada30fc356853301561ed440986cb127e240c1748b191a9e1fca6b2cbd7152e2a641544d6388a22d342fc4d3b978e34ea60acac1182935864d68b0f01fe1b3c4a485590192227c06e87f29abf00fc248814d15fa35761c28906964715ec219832b018607e40b0829f004e167441487550dc20a1432a8b231ab710ec26b85870c220e5a6acc0e708561ffc422897f15cd355e5fd8cd79a3a2ff258fca4515522c6c58e82850656044437086550876161c1cb8611080a135c1748ad3163d2bce5798cd69aab1adc1cc4d538a66085a6a8c9f7178e2d044a5813511ca202433b8b3516aa1f726a7c723054e1384640cc810b1935365e98937149a152a587c8f30cc22c3a4ffcbc7139e27fa662cbc7139e07645b582049a2f345c6628b2297ff2a4c5e687da962f287458b8bff0571352e0ee856c9a9328e461f818c9a8f017c5a787a495eb2b445668ae984862ba45fb8af498ef037463b4d4598d21fca6a1cc7f0cf53506230834e9a7f2a2c5448a3714e229b435e82250c8e2eec2564d3d981a1f8a69dc789161527065e68b6f138227342ab4d39978e1e241658d309a672f345b78d329a6f1d442e4810a9a6b298c5d789b717861cbc27f80390e0a1ca45c181ba9a6720045b285569a632e243f18c0d162934be6918c0f162934b65e0810a9a57215c38e4d29848617ca693c1730f522292692ca93025a1f6a691ca95152e07ca690c2d112ea2aba68fc16711b932565e68a9306da1f6a597c2e9193a07e40b0829f004e16744148b2f0dc22c9c64a4d1d95922b3c582c3e1160a0ae2659c985130232ca68dc3990d6e0b6a68cc35f05e9345e4f982b89a2b059467d4bf588862fd42da4c4d989a2e6a689cb2912e5344641c8b8506761a04001834105a223f4132889301a607543cd80c115f6024c0f98bdb02de31ea63ec0230b9624da663c9f1198d337666e8a1317f5338e0b98ce295a72b4c412854318fa0fe2650c40919420cc2687c35f015931f65688c7c9a1b2e1441c85e698fb31f45098a150dba0ae45fb8ca986de090c1564c7d995231f2685c839191534265bc897a9a0b12d46824c5998b223d2683c44707ba34162c987ab15e932164f989f11909340e36580f89a030abc0038a1e99ff201c26b4cfb952633ea67ecab9157a15f267dcbcd0a821f6a66ac05d19a9337666b83f90712150c47c882519ba0ae267cc5cb19d12c765548aef163933de5ee897a99eb122c38e4cd5971216c42888cd5008533ce59184d699e3161c39f8212994b32944124cef8fe61c8c2704ced814e0f8457485f299d70db44a24ce99766194c6374ce78d5e2e6a672cc1b0c09338e15a804a99c314b419c80b299bf2c8426b4cdd92c6))) (q (q (ReplayFast.packedGroup 6 0x34ba6a8cd751aa133565e38cd4965b2f1c5964d8997ce362263ecbd318f9313e5ee8c4e98af073c62b4cf997a627dc5628cf89a6f2f0469b4c41977a3102675cbe719d534365e08d0c9a132f746844bdf97be14aa708cbdd00092f5e5eb82a89c1f2f5c2224e0d97ae1d1a705cbd7103138265e088e69c0f2ef426f4e05977a2272701cbbd0b7138065de87de9bff2f0c4934dfd978618b26fdcbc30f1937e65f082269bef26e43c94df5977a1e726f9cbdf003937c65e485349bdf2f043a84ded97de12ca6f5cbdd090537a65d781ba9bcf2f743c04de597ba04fa6f1cbc1079537865e080929bbf2f9c4a24ddd97be20326edcbdf01e537665e9838e9baf2f4c49b4dd597a607ca6e9cbd3009537465e085e69b9f2f4c2a54995932a10a26e6cbef1299372e54680b89b932f240a44dc797861f126e2cbe10b55370e5f3895c9b832f040854dbf97820aca6decbe7039136ee5f385189b732f9c1b44db797ba068a6dacbef0c9936ce5e9808e9b632f4c1e44daf97a623426d6cbd3045d36ae5ad87c29b532f5c1fa4da797ce19626d2cbe70055368e5de82349b432f4c2c24d9f97a61b1a6cec9f70fb9366e5de88709b332ef42534d97977a16226cacbbd02c5364e5eb85a29b232f5c4454d8f97ae1bc26c5cb8b00d934d65e9869097db2fb40214d19977a064a5fbcb6f17ed34564dc8489174a0f4c0b285411a2a1e4c68c832e9adb2a7c5f286e69b1b27844ff4cfb974a33ea691cbd31a4534965e68d2498b7278462d4b0b978e2c2a57dcbdd15f5311e5e08d7a966b2d0459a4b7196e2311a6a3cbef1a8d358e5e08d629b0b2f743f38b5509cd359e5d28d14998327cc6604d5d9aba0e6a604cc091ace1c3c41e84e49acf359c0cf88cf09c9359e20a80f70e1d30266048d67082a203c3874d67833e02342724c098e1e04a42724c6397ba27a44f68333167a139a596c9cf16d2252a514c14110de204a540c4610b1d2fde5e680570472155a587cafd0a7a291458782a70319325e5e487569a2f186c5308b1496432f2422a4c2997122f1c10e8c28963b2c741958611080a135c1748ad316412ba619c86e2946708a414d8d86999f121c40986970d95356607480f1021531965378a71162a34bc33d898796f60d7c3b54c378bb60a342158c37130e26046324c37986e356268fc7070eea0e8468f4c6b804e0a7c57ac161198f07e464ecc9d01860cac66382ad15ea10cc635857a98d331a43f94ae786561012592c9f1164a2a9417b807f15ce141c1bb4b25964a18c44124b25918a2c9261fc63d16130254597c5151a8b12f42fe8997932e0ec46a24b23828a2c6658c8b231aae2cba635cd5705d12c665698b22964b0d6c573c5b315ce04ac31e80950a2a12f42fe8b25146e265c1d881af113e03242ac89490d9e03fc58c4ae794e60ba4095863d012a145425e85fd00761ab45738c6b057a05d40e288d508da0c1a635c91f18d52c960c68997076206bc44f80c90ab225243678443164a087c58487f318d20dec1d8499780761ab41bd8ae696072c0c35685331486265c1424b03960628d461f4b0394820632573cae7160626144a18c3e95cf35241424af38cce2bcc2234b09984a0a144c2894316122c4a51fca3f199e2b9a51fca3f16120a12573cae7146630fa573ca3d03192c1e5838ae69a0b2bfc08c83ed06360a9c5814aff95fe265e4c2898b131e0e6a584c985131601526b0cc851ac214f2642cc851612265c4c08d82990b26346ae89069b07250c5894d49948a35226aecd5d1b06033c435833e9b07360c3f287b1019d360e0008883067d35766ae8d830002166419f4d838fca0c4c0674d5d819e057419f4c2d8db223944048c2c95ff263c4c88d5d15fd2c0e4c7899116052bf6612821f148628fc315892510be2bf44834d879b0e24c46c38a451a921ab401d85fd097a145404a863d14e6360c17482d5113232142238d05067a2454555882515d20ab468b84d7120624fc36588130f6a02ac0ee88570ada08cc2f98ad50ac60b441b9850514da309410f8a43147e1c7464b8a451a92077442b871d17e21ca4642844717ee164c1f08a9b152a282c5408a2907f605045968afb014e2f845b389fa992f1b743f9872309c21024099818d00b6325c631858d0b6a0a9c604892508be2fc46b38b670f2e029a6b3c43d16de26dc34e88010e0a2f0c6b34b11947235645888a4508860632682cd0507b9357e14789e3073a27346c44c1595322a5460a4b2d95362a540a08b87176a120a540c3dd15362a545fb87ab0b261a0c1f08b71188e2d6c5bc8141170e120a6c3cbf1148a3524356803b0bfa12f428a80950c7a29cc6c182e905aa2aac4128ae9055a345c3eb803909ae240c49f86cb10261ed405581dd0ada0f941198899190a17cc2238ad50ac60b441b9876d0a0a2ebc53689b7184a087c5218a3f1b0e2fc45228d490d5a00ec2fe84bd0a2a025431e8a731b060ba416a8aab104a2ba41568d170fae00e426b8903127e1b2c40987b507ca02ac1198899190a17cc22383dd15aa158c168876d0cf629b45f18a7f150222ec0a08b2d03ba15b46428447184a087c5228a43147e284c1f087f30b261c8c25a84e1114e1024099818d00b6325c631858d023216d41538d5f0baa3024492845f17c62fc42bc8d8517c214641b483d910ee03a403586150e0a) (ReplayFast.packedGroup 6 0x2aa470f8f3993e231e26eec7531bb93cde58f8a6d1e49387e7848a1d1436285c70f8ca71aa62b2c5678cba9e133c2450e8cd29e6b3c744d889af1e6a3ccc78a4f35935e3caa799ce571e6329b475b4f2f95f2019c27d8de49e5b27a44f58dbd0d0e36ea795cb0d14da32ba789c9b1135e3c4c5368f1517e9320e0ee8cd10ada320c7854f2997063742793cafd1e2a394a78fcf1f18013c9678e89af1d6e2c3472b8caf15fa3c666408c991e313c8e50d8a171e4334a46768f1f95922ff278aca411e2928ee67a8cef190226bc6038f1318ea30c46958b1f146b29b46574c37986e28d430a862b029928d651a8a3b16253c7664d87451a3e320478dcb1f1e3315b46774f179706298c5858d390d0215e477a4f15987a300a789cc07135e3c465368eb89e1f2e8c7644ee591d23b92786c3f31a8d302e5d18241046e3b246058bfe9e1726bc5874bf3936626c46ae869b03fe2fca784ca1b142e12d45784f079e0e26bc5368cae9e0f26c46038f0594e229bc61e8d829e071d144d78eb71c2626c461b8d79180e300c6574d1197a62f746884cc397a62e246614b0780aa11cc42289070c2a094c3af8685160d357e5e68be71abd31be4fb8bd318dd2fce4a1805517e5346e2bb8bbd13c634cc68d879c9a632f1c6984ce997a627dc6744c3593ee2afc61a4c23977a2f1c6114d7580aa11cc4228907070a35d2780c05508e6211430a803f160d34e65d48d3899c7123c5e98ce29dff274435b85bd121d3bf64e880c5032e243a77dc9d111b222844874de9936e13c41498de89df327442fb840b121d36ae3a786651b553bde3a786f51b953bd64db874f100a37a26cecb4303523672779cb43033a3672778c9d104e2243a777c5a71b953bb64db85051bd13bae4db87331bd13ba64db80eb1bd13b9e4db84311bd135ee0f48bc10d6612246bd4d2797122f1c2478d2694cf299c5df82ba9dcb299c5df810e9dc7273c5e383a29dc3273c5e386a09dbf273c5e3894a9dbb267c5dd83e69db727a45f184ce9db32dbc5e6869c9daf2dbc5e680569dab2dbc5e6839c9da7273c5e3894a9da3273c5e3855a9d9f2dbc5e682009d9b2dbc5e6855697b72f6c55084ec9d972f2c0fe4ec997122f1c3f14c51978e3142621cbc71712310a763cbc7171209d24d3cbc71712138a613cbbd184d2f5654c8bd515461bfa4f3c9e717b6269c4894ec580aa11cc422862b1ae936065e38d80996727bc6594d8b93ee04c442a8d8a9d8727dc230856b1b153b064fb874f0d56362a75fc9f7075e362a75ec9f70286362a591c7f303562c8c2e8867c98cf1fcc63381aa99371fcc5918c9a990f0cc464383a1095d30161988c0501921562657c18d195e16d25facbf50319347e68f818c9d770634153831a964b063422184c899730ae41f080a70dba32e4592810509992c963b38b24995332a415c4d5385720c741664ae786ee00e439a87d695df0ddc1748aef15cd35161bb803915de19ca639cc7306ed31e663c837696130ba42438b091206013a576c2e900722bb42024cc785d210cc5734c9f993e0ba261fcc3f05aa0ba2597cb2f04660502656c141198e32b257acaf50bd2084a681c2131a063512635c28500d631ac443811098d30a1438e8d5318d132661428c9902213ae62da80ff0cc13ade01885b49d6b0f8405385930e9532ee65d83e099b3029c36e8cd90e9534a669480a6993b32742a884869d671a5c2434cbd80d632f44cb4ca7994e2092758c825008a01fa757c039086619ca58cc039100e1f5a67acb1919e9277635b856513b92cd635b843516693ab635b89389d571adc3bb4ea98abe03bc59a4ea78abe081a752c55f048d2b56098877f15a92abe09884f3155d339e0988ce6952304c42258a909d4704c43194ea188c2041c548499588c222f44ca4b7b88c21bec5bd4e9f88c21f4274ec46105f13a6e23083ea9d3311841f84e9786720d345574b9b867201c45cd4e95867202f45bd4e9386721f32748c3390e293a3e19c824a9d1b031414b8b349d1703144844e89818a1862743c0c503f5287e46c87ed143d3a1646c885113b92dc646c848516e13a0e46c81389d03236430b4e7f91b20b7a73ec4f10e9a2a426fbc4f10d1637da73dc4f1030a2dea73cc4f10e9139de278892e9ceb0d7c2b18ad49ce70d7c17a8df69ce30d7c39589949cdf0d7c0be4e6d86be034a735c35f08e139a61af83e29ccf0d7c4a349b58bee08b44da4e658bee20fa731c5f7097d39862fb870a9cbf159c1a38a1e9327159c2fa89929cbb159c1088b709cb7159c4048b349cb31c1412982c49caf1c141f6845e961b1c144798b0c9af3241c30a8385029930de48386151af230da72ac74f109e2b52729c74f001a2aba728c74f116a2e6a727c74f0a522a42726c74f0c1a2dea725c74f082d39263a781889c8f1e0c5b84e458d062dc2721c0d5143d39062778a1e96af0b945ab4e3f841e277271ec3a913b938ee23e89dc9c73056c4da4e37893e26d271ac737166938ce2848b349c63018459a4e2f827a2b52716c2e715a938ae2408ad49c531fd45574e27876a2e6a712c8211521388e2d68b7a9c431f1c47c4e1f925a1ae270ec1bd1131386e3da80aa9c33108c19a4e178ff2138270ac0ff0635384e1f68118980b25246024b0789222c1a6bac85f160f0eec5834c4d97ba313409f4d2f97a6)) (q (ReplayFast.packedGroup 6 0x3fda7facf0b1a922c4454b8a9b152a327c7da8d6915f6386c41181dd195615b46958cef13be328423c8ff49ff32a6454a8ff795821d827fac6291ba93fce54b8a951bb211746e74ff1952e2a5431488111bb13fbe09d8d7115e21dcc76b4fed934631027f5caab194a2bcc3528e1b152e2a6454a89d51b322b045dd845319e216c41848e0f19ca1d825a5c9ad1346278c5b78b4b135a26ac4d189e316de27244e581df1daa07fc09782db1d022d0477c89dd0bd63faa5a5cd9b0c7e1a644a08e871d0202646afced71abe2d2c7b7c8c11edd3fae4608da49fd3278c6408fe70d4a368a7f3cfaf1e723c247ec4af1896a14341888af09fcb2aac6528af30d4a278c6d14fe398021afc5754fdd9fbe2aac6798ca5087a27346d286091fb93f867ef88a7122a26b44d78b6f1dae3b545a5843d139a369403d88c10c1238ec77f89f31c813f7e5558cf3194a14341888fdd93e6335c6544fdb948a258464d8d1e9fb329cc5558af3194a33bc679856d18bf327c62f81dc9faf3ebc79c8afd135e3c7451d8f091d6e1a947098c2513c6268c6d14fd39fa63f565228a6d15fa301c6578cef19013f4e4f18faf1e72334c57e8a4519de320475d8e5716ca3f4c35286991d022fdc4658cda9fa7268c6204fd194da2bf45228aab194a326c5798d1f0d4a24544b08fd11f86077470d8aab194a2bcc5398b27072e2f8454d8a951f8a32047c48c590e7228a457d88231d323f3a7e8ce571cb23aec75b8c2519023e244f189a31b3627245f88ed49f9f2a6454a8ac10ef21d8262ccb6519362aac6528a73164e0e5c6498be1152e2a6454a8c8f10923f344ef8c87158214443b08c591b9d30965218c2514723c066bc8983131226347804fcd95e624545f88ed69f8b1a946498a4514862a6c6128a391d762c3c70989ab135a35e44d18fc9191e3f144118c8b1f9635d40ef8d989f97002c7ae4fc9934626b44d586a51b32077c0ff8fc7966e3ea27e2c84917013f0e6a48fb18ada3ec46954fbf9452142c6474fc194e6352457e8a45193e3ed46b48e1b03ba15b46958fb11e9203c472b8fbd9d7633bc6404fb195fa29145218aab184a32946778af319021a9448a8ebb161e384c72b89ab1af2278c4d18d331392366a6a5ca7d14fe29cc55586f30c0e02dc6a58ca51f623ef47dc8fc10bc615fc6c34fc19f82355c5f08a9b152a0f0414c8fbe9f8327cc5754fbf93ce3ed457d8823026e2e027dec9f3155632940418aeb0bc615fc6c34fbb9f662bea7d8cd5714e62bf45228e571d763204677856d03ba386c6b48c9f1f7227cc5228afd1cae3aec6408cef0ada077470d8d69155632945398b27072e324c5f08a9b152a3ec45148afb10463edc647830f0bc23acc7d98aea9f732a9c7a94fb7826e2e027d8caab194a291457e8e571d763204677856d03ba386c6b48a73164e0e5c6498be10a1621f44058c8f1d662bac09b8b81010e3ec440d857f1b0d2e066558e9b152e2a5451c8d231b9e0b0c5c04d4b94e62c9c1cb8c9314da2bf44cc8a4519e63d244f98d4b1f5e3ce46698a73164e0e5c6498a6d17c235244cc8a4515362a5457d8fb719063c9470d8953010635a47918fb31d653ede5f08a9515362bec4118a7315fa291464f8d691c3607742b68cef19023aec72b88c9197a3a6454c8a95158204dc3b04d4b9f6a03c47928e57193e3aec6b48c811c36352c6774fb5964e0e5c6a48999165e28a47a1cf43193d3ece1b98ca31f62206c2bf8d869f63376c570857f1b0d3d262bd8faf154e3d227d7cd49133235ac61f8d691e853eb654d8a95177237aa7d5cb371f53136c7184fa796ca2f141208c49039a13646e48b471b7d3e9677a89771c013e8e5c48baf14c21e241658ef51dce3c5c4bb8ea10daa38027d0c80116ca2ce46e04f3995562a9c79c4f9f93e231ca7cece091f373a943b94f998482269a7cbcac500ce3b0a6edca9b152e376a7cacb691dc53e4e59c8dee9f2327cc68e857a9f1f355c2bd4f8d8c1214347224f8b9cae23dc6f44b7b94e229bc5bd4f059cae3c127c4ccf519dd372e5a2833904be372a7c3ca9103593e167c28f15180e29b475c4f8594da2fd27c1c61113e22bbc6398ad30af53e062d88bec9cc3087442e8e57186d279e65e8d6914e6327a6fcc9a112da3102708ccf71c2237e420882fb1cc2279a6fcccf71c2210446fc4f7f96523ba27bec4fb10920a0c6ea8afb0ea632da630ca6d17e9265e4cb800b09b63182598cb31132d3dee2c88ba910ba3b246658c3a9ef3334c6534f779ad2340c0868cbc9eeb17546dc4f7396ca37027b8cb631da13dbe77c807b1ae53db65448a3711e21a0476489a705862dfa7b5ca631de93da66108e249ecf282c6804f11980e10b47884f659756310a7b1c9831312250c7624c3f94e630fa7b0c915141618242498e45169e3b5a7afcc3118093d764d28b3d1c612c763088b1d1aae337a7adc09d1c09341e25a8d069eb32fe450c8bfc9eaf3d147a58aa91aae327a7aaca6d180e3d3c6188e5718ea03a475c4aa995523d4e4f88d449ea33844684841113cd3d3e70a8f4d986231d278aca37190a3c544c189891d893d2e554857b1e9327c45734f47955a2aa479c4f45963628dc6b58c3f1ad231dc7a1ce1b19053ce66538f389e83245425a8e8b17f234a400f8b731c8d3cfe5c18a6d1e7b30ec7728f289e77) (ReplayFast.packedGroup 6 0x3e240ee8c811c363aec6b48e57193e3ee443680f10106323c5148aeb15f63fa44114c5985322baa66acd57164e0e5c70d8d69193e3ee45ec8a97153214846788a339ff216c404e8fcd8c0a306c7074ff5979a2f8457e8a451d76395c5b280f101063fd476b4fdb948a384c75d8c8117c22aac5398a6d14fe3f6c64d8f891a3e1bcc3038eb71cb226bc677856d03ba386c6b48c9f19e627cc7dc8ca501e2254c0418fbb15d527966a59015184a27944f98a7f1a922bf45228fcd155632946ab8a731c3635a464f8e1b14e62c9c1cb8c9314fe2f645f08afd148a2a6c54a823f10ee323c7dc88f70de62e047c4882319022bec75d8a291cae0a645198aea9f9b07742b68d2b19de1bcc3038c811d763f3472b49e59a9227946798a7315fa386c6b48c9f14761bcc43b8f4893cb077469586f310ee3d227ddca73164e0e5c54d8a951ad228a47dd8eb29f9b2aac6528d5717b22f8454d8a95047e21dc7dc900b13ce2e044118afb165e0a6417e8aeaa02b27cc80a8a73200e384c5368eb7135e291475d8c8119de15b40ee8e1b1ad2327c6798b27072e324c64d8a7d14fe25845e68d4b17b23f344f289df190e2b047fc82571cf2335470d8a73164e0e5c53f8be1152a2a6c53e8d4b17b23fe40598ccd15f628a45228e131d7623dc72c873918b133567dc8dc710da14845d48c8f19aa33c27e6caab14e6401c7098a6d1d6e26bc5228ebb190233bc2b681dd1c3635a464f8cf3194a32a47f389151a963f347dc8179015e3b5476b8503087a2d3c7228cd699ab248c66a4fcd955629cc8038e1314da3adc4d78a451d763204677856d03ba386c6b48c9f19e632944b088f71cb22d947e65015984a3ebc79c8cd31a92266480a8e1b1ad229cc5938397192630944f18faf1e72266479b8c251a9633cc80b8aab194a2bcc70d8a73164e0e5c6498a7f14da30944f190071a962f645f08afd15362a5447b900f1556329457989151952278c5b28bf711962ff2807ce571d6e08fc6478b8110462bec8078a28a02f21dc7dc4f37993e3c2c7848c81122a33bc2b68f371c3635a48058d4b11ee21dc7a44f379e6e2d945f88ed6a02b0774641856d202a352c5558cf3194a33bc5798c81201a23dc43b8fb8a02b40545558ca519de2bcc6409013161d40566778c81148a3aec5878a73193e29fc6128d4b17b22f8457e8a9b152a08fc43b901313ce3d2425a88f71cae2e044118afb165e0a645198d28a027245435289e3134637d44e4899f1d9a37e4808cb4d1c612f5e54b8a9920163ee42d8886717ae20ac6c3500f8d4a268c6fa899f1bf23d72806c9150d4a278c57e8a451d762c3c72b8d331392268c6fa500b9aae2b4c64f500993c63f82803ca451936347a802ce1b193e35a24cfc99f148628e44d581df1ae9400e2d88e0e9b2f365c4ea8d98a0033ebc79c8aab15e63c246528cef19e615b40ee8acd9c3635a464f8acd15a2341a691cca914262ff45b9873b15d53efe1fd8b791c893ec65308ff89f6f2cdc0ff4fd19dae277c6778ca09fd332ac1b18ff29fff2b445668ca91fe33f046004ffd99da34a47e0ca1317f93f5e5fe8bf89a973ebc79c8a7314da29fc53e8d4b1fae0fdc1658ffb19023e247e08c81193629cc59383971556355c6528cef0ada077470d8d69193e3ee44f98ffd13be321c7f880b318293f0667989f31e92334c7e08b27072e324c5f08999148a2a5c54d8a951c3635a464f8f2501e223240418fb5191e3c8c57d840d06c63ffc4114fc183ba15b46774fd79a9629cc593839714fa29fc6a48afd15563f5c47b8fc1148a326c68f8a6d14e62aac75d8c811f123adc4d78cef1fb215b448a88a703ba386c6b48c9f19e63ee46528fdf1fc2275c7ee8ed9169e2d9c7c689f31fc53f067098c251f823ebc79c89e31fd2268c7f24fe993e63d2466989a31fd22c3c5a58af10d4a368a7e0cd2b1f1228ec0ee8c811c362c3c6b48c9f19e6329457986a51fd63fb27ebcd4b14da3f5c6a58a7d14fe29cc6a48a451f823f4467989f3193e35a470d81dd0ada34ac7e98c251f7a384a7e0cd4b14e62c9c1cb8a7f14da2f846a48a9b152a371c081852318222bec7e08cf31f723edc07888c9191607747d84fb7948a29cc593839719262f8457e8e571d763204677856d03ba386c7db8fbe9fff32ac6e74ff19c36324c5f08a9b152a32d46668afb1452142c4058c8f1fe22baa7feca731aae33bc2b681dd1c3635a464f8fb91fbe3f9c48a8a451936347c5368afd1dae2d9472b8fe11d6d3fee5f08d4915fa2c445228aab1e163aec5878e571ff63c2c593839719262f846a48aab01e223240418ffd1fea279c6478cf303ba32946958af316ca3f7c48a88a71fba3b627fecfaf1e7235245888a9b152a3ff46a48aab194a2bcc48a8fff15563294579813b164e0e5c6498b11152e2a6c54a8e1b191e35a45148c9f15f6208c6558d2308ba18a46e78be9165a32847f08f889a4711e46914fff83ba34ac5b28bf11dad3ff667989f3193e3ed44f38cd31ad22bec70d882303ba32ac2b68d2b19de2d947f78ff317d22cb42888ca09ff73d247dc8ca5193e2bcc6b4813b1c3607742b68d2b19de3fdc4f384791ff202cc65a8ff317d2144465089df16593fde5f08a9b152a1ce47da8afb10463a6460a4ff595562a6454a8ff519e632944f98aeb06c63fcc1698c1f08f2)))) (q (q (ReplayFast.packedGroup 6 0x3a1c75280991ac6271c0c587d91b7a370c0ff8b090c12119459b8e5b17f234047da84db10fe3eb44f38d290b063eca7e6ca971532365c5dd84531f9a340a7e4cccd1f593fce7e1900d184a3f4c57d8fe91f5e3ce46b48fbb13e632046699001114e267c5398c9e933f27ac4f48dbc95f72bec80586f31e912bee6b48e1b03ba15b457d86f31e9134b635282091a592bee7f48afd148a2aac6528af30d4a08246778c811d762c3c3038afa9fa73f0c8068c2513463fa47d78f391a92266452189e31fa6267c7d78f3913e6334c7dd8c812002229c7968a73193d267e6b48e1b190627cc669899f190240043528da29fa73f0c8068c2513463f0c8068c2513c63ebc79c8fd3190227cc66990010d4a368a7e9cfc3201a30947858a73193e35a470d81dd0ada3f4c7f28c249fa727cc7a488f71fa5267e7d78f3919a62c3c4cf8af11695267e4d689e316de268c35288a71b36272c4cf8b4b1b7a2d04188850d1182390c77e8e3a9f773c2c5398c9e9487352457e8d2b1476077470d8d6914e6327a6a5d00b1a9633ba806d007148a384c75d8a7314da320475b8feb935e40527e1ca6d1f863ee47f5887714fe40347f4900712c229146128e131d763adc6408f890c0e39646798a45184a384c75d8c8119de15b40ee8ad3164e0e5c64983d9191e33cc4f98a45184a384c75d8c8119de15b40ee8e1b1ad226b44d58aab194a2bcc1048ad3164e401c4b08a431472358c0c587d9160e3acc59b89a51b8238c45b6800b15d618d47dd4feb94fa29fc7e18fb9201a33cc7f4900712c229147f58e131d763adc6408cef1f1215b430381dd1cb2386c5eb8cf3190233bc2b681dd1c362b4c593839719262aac6528af31fe6323c5c089ad13562aac6798ca515e6229c10489f3200e25845218a391ac6271c0c587d91b7a2c1c2328b371f763f227f5cc25201a33cc7f58c811f1202140ab8d869fd72aac6528af304121a947f48afd148a3aec5878afb14fa29fc6a486071a5607745558ca515e61a945698b27072e3fac7f64cd596aa36fa7e4cfc91b812e066b48aab19e6329457988a713e632a45698b2717013fce4d689ab0412401c4b08a4314723f145838fdb966e27964d28fa89f8b062c6b14fc996da2baa5c0cb810baa109c5fe8eb31a3a18d43048aeb12aa369a5c0caab19e6329457988a715a62c9c1cb89f3195236f46e1860908ca34745148bfd0a8e21fc5754afb9cae34b66cb89c31ac52f5e5558ca515e61a945698b27072e2a5c54c8d971776114c6788fcd861216c47e68ff89f8740347e18fe91a922bf45228a7f11ee1bcc6958f8903ba320475d8e131cae309470d8bd919e62b4c593839719262aac6528af313e62a6c54a823f17ae323c5758b6d1a5a28a41c58afb1702208a7e1d00d19e62b4c593839719262aac6528af3041227cc7f48afd148a29fc47b86f31f863e240ee8c811c363aec5878d691c26395c6128fc91f8a27946474d2d84122ce46964ce19f1232024f2c38b093a119c5148eb315d62ce43ec8b6d1b7d4036536900d1f723f7c5558cf3194a2bcc4538ad3164e0e5c4f98ca91fd2401c5228a7f14fa3ec45ec8877184a384c75d8eb7190233bc2b685210f2207747ba8db91c363fe45fe8be519e2181413489e49f633ee47ef8aab19e6329457988a713e632a48038da71b86317c6128e131d6e17547d0cbfd0c12347262fcfdf155633cc6528af3122a27cc65489e31daa28c45fe8f611a3940366798ad3164e0e5c6498aab194a2bcc7f4900712c229fc53e88f7201a3204677856d03ba386c62f8bd91f4233cc5558ca515e624544f98ca913c63fd45eb8aea9f4330947098e591d6e3e8421f8fb1191e073c6788ff90b6227943024fa19c3633cc5ec8aab194a2bcc1048ad3164e0e5c54d8a951f4228a46708ff898bf33cc6408cef0ada077470d8c5f1ad22aac6528af304121a945698b27072e401c4b08fdb1c26396475b8fa1145208ac75987d91ac5317e6408cef0ada077470d8aab19e6329457982090d4a2b4c5938397200e258454d8a951fb6384c72c8eb71f4228a457d88231d323f3a4f2cc1b1ac92f5e5ec8e1b1ad22f9c5698b27072e324c54b8a95047e04046478cf106c6119c6e7876d18362f5a7d8cd69155633cc6528af3122a08245698b27072e27cc654900712c2119c24e838b15d63acc5148b671fea278c6128e131cb23adc3ec8b391b7d3fd65b38bf71dae2ff400f8d1c9fb730944f189a31b4540365228ebb201a3f6a80acc9f19de352e6b4856d1c3607727edce1318493fa64f98a731a922bf47f48cf31fb63fa46798faf1e72334c53e8a7f14da29cc6a58bd9202a0fdc1658f4910da3fd4593839719262f844cc8a4515362a5479280f11f623ed27facc9f13ce35a470d81dd0ada3fd46778c809fb73f6c4f280b71a5628ec62f4ff582f22f8457e8a4515362a5475d8ff51cae24540788083096a3ed46948afb104632ac1b18ff29f633ec4670cce115f53fa65398b27072e324c53f8d4b17c2352457e8a4515562a6c54a8d57194a3fa45558ca51aae29f453f8a731a962f645f08afd148a2a6c54a901507ee0b2c66a81dd0ada33bc6408ebb1cae3fdc0dc850315563294579817901063f8c6918e449fef3ee48058ff713ce3fe40598cb5199a3fcc57d836318b22cba7f4cfdb13ca0fdc16580b71a56) (q (ReplayFast.packedGroup 6 0x3aec7098c2510ee40240ee8e1b13e633cc5368afd180e32bc5f88aab194a2bcc4538ca91f42298c5698b27072e2bec54d8ddb1acb36945f184651aca3fe26edcd6917c22b4c5938397155632946548af317ca0ac414585d51d6633c45fe8ddb1a3a3edc5754fdf9f922aac6798ca515e6229c48a8ad3164e0e5c4f98ca915f63f7c5758fb7170234745fe8fad190233bc7c4856d16ce077476c8e1b1462271c6d24fdf94da29847e48aab19e6329457988a715a62c9c1cb8afb200e3eb46408cef1f1215b47ef81dd1c36186c80189c719e236946d3828b1d6e3f327d6ca6d148a2bf46038caf1d7629847e48aab19e6329457988a7122a2c4463a8d490c363eb40ee856d1a5633bc7ef8fdd1fc23b644ef8b5d16ca32846248e57048234e254dcfc917ce33cc5698b27072e324c4f98aab194a04dc2bc815114da402454d81dd15d6386c64785e117ae3ec46704a9b99e62b4c5938397192640240ee8e1b191e29b47e48be719e62b4c593839715f62f5c6408f891f622f842858a9aa01329b47e48aab19e632945798afd180e3524522856d1a5633bc6408ebb195e384c8048c2495372a6c5144bd795fa301c5228ebb195e384c5eb8c249f9b386c52f8c9317c22a6c514850b1f9a11e46474a8196523ca25c0c95510fe335a632cfc910fe297c5368aab19e6329457988a715f62bf46038a451472386c65e81dd0ada33bc6408ebb195e3dd45f0808318c93eb657d8cf315a62c9c1cb8fc91c36271c5558ca515e6229c4f98ca91f5a186c70d8d6914be3f246798ad3164e0e5c6498aab194a2bcc45389f319522bec5c08a9b14523f346de8be5084e0a2c7598cf11bb62a027d6caeb1f6e34745fe887f0baa36924e3ca5f17c6119460a8d659452095c5c38de8950328ac5fe4ddb9036376c38180871502359254dcb8711762a6c4eacde908992e0670d8d691f9233cc5698b27072e324c5558ca515e6229c57e8be1170236f4647842713aa3acc0238e569f9b297c57e8a451472142c0788c8f18cb319472b4f9b98323baa4cdceb71c253ede3048a0b12aa3eda54dca9b152a2e1c5da8de69f6f2dcc7224a339952219c4658ff0983b2cac58a4c6585da31924d8c7090ed236e61768d2ea007400c04e8169182e38127e4cce51f713eae65483c309363fc266ac9a3047e368a7d3ccab1ba93f5668e83fb1c893f3e53187291f9e3eee74c8ee6961f0f0c24d8d8699cb219c4658d869f172bf45228ebb1cae2e0c53187291f16095c7fc4fe9810a055c17e8ffc93ab26b44d582091f8a3f6c0ff4fff9ffe40527e1cebb1cad2bee57d8fc314fa29fc53989d51fd214845ec8ce51e8718441cb8d491332340c6788f4299cb305467290029fd3275457d8a731fd22c3c6408fe7114e267c64f8d691c3607742b68cee961f3ebc79c89f319a6275457d8fc3016e290c1658fe91e162c3c7dd8d691c3607742b68fd51f4e2bc27eacafd148a3aec72b8b65161e3c2c7e98fd51dae3b646e189d7087a271407d85eb0e823404752860919aa2dc27e9c12f1d0217ac6e18da70baa18246804fa79f860b2c05b8a4314fa29fc7f48c1504ae31745f88fa693ab2bec7e180b714860b2c1fb8a7d14fe3fa45558f491aae32948058af31ad2386c0ee856d19de32045878c1504ae31745f88fa7962233bc57e8a4519023aec72b891516ca18741048c751fa23b5c76c8fa713aa07347e98afd148a3aec5878e57135626b46b1818b1f5607fa7e9cc4913ce2e7c28889a6a0072a5c54c809d20052bee7e183f71f7202dc53e8a6d15f62f647e98cf315a62c9c1cb8c931556329457988a7122a27cc64d8fe9200e2bf4290879107b23f246778f890ada3f7c0ee8db91c36323c6788fd513623adc72b8b651dae277c643862918393f266798aab15f63f0c1fb8fb90f22148405b8bd91fa62b4c5938397194a2bcc45389151fd2352457e8a4519023aec5878e571f9229f453f8fc3152e2a645194fc999e2386c0ee8d2b1fbe2d947e449b18f222aac6528af3114e36e448a8ca91eea27345fe8ed90a0634745a78f8c9fab2bf45228ebb161e395c4e68b651db13f266dc89cd1db1307654b8a99013a16c468c8c1d1c1d2bee7e180b7155633cc6528af3114e2b4c593839713e63f0c7f48a7f14f629f41fb8fb915f633bc7c4856d1fbe07746d38e1b0c12119460a8c0114523f240594afb9f860fdc7dc8aab19e6329457988a713e632a47f48c81161e2fc47d04fd385963f0a7d0cdc31b4e17547d04fc394da3f0a7f9c46519ed3f0e7e1900d184a3fcc7e98fc3201a30947f9887713462bec6a58f491f5e3ce44f98cd32002082435289e31fd2401c57e8a7311ee3fac75b8fd51cae15b40ee8e1b1ad2327c4d889b31bea3dcc6b1899b1f6d2bee4f189a3201a3fa457e8a451556320475d8b0f15f632048098b0e95f72bcc6528f4911ee395c57d8b651392270c7668f9b1ac52bee6fa8d1b00a227147528d629fa7290c43b89a31fd22bf45228aab0de6181c7a48ca520162bcc6b482091c3607742b68cef19023aec5878e57135626b46b1818b03fe2cdc4b68e309fd729cc7f54ff39fe6386c0ee856d19de3ebc79c8fc3201a30947e98ff31c3627cc6698a73133235246418c9f15f6268c7f48afd148a320475d8b0f14fe29ec53e8607135626b472b8d2d096a3f3431f894100a2) (ReplayFast.packedGroup 6 0x3df282ac21d174632c25c6cb691b193ece5c68fb2a0a737943f58deaa0a32d8426c8e08a09f298c5c388bb1de9413640084d91f3b2d947ce8ecca097374c3a98b08a09304ec769504784b638046a08ba500122ffa822cbf9003e34a2821c9ab2049410623c8b14a07f2b142e58d8aa07b144c52a8dd2a077396457f8cd120733d3478a8f4f1cad3d367a68b0ca06f311c52a8dd4a06b29246f149a9935207742b68cef19023414668901aa0672a1c5568a8b174a2a4c5c18a630c0e40b469290311c5a37a40208e7ca063298c1dc8ac7205f2a44775502d94c62a1c5458a93001219d475080411de92656086823b1329316659e8c58a0572e9411b862517fe40a66898c3aa04f181c5318b83174a2a4c5c48591203e1a046108cc9202e3bd44b983b91a4a38aa7d6c1dd0ada38647098f4f19a22c6c6828d1f1f593bde5a28ef69ce3043411d8e70a04b30c463a8eb8a047301c7a6cf4d1649408642e85911615407e42e8b0aa03b332447b8b8314c61ca4773501b98722fd280ccc311809403e1998e30a02f2af455b8e4e9aeb250c6ba4f37970a07bc6e84c598666396a691cd7100a13f8e0b88cda9fef3d1c5568af3194a27cc7a58af119a53ece1858c9699c304ec7188ed3179e2fa46eb4bd795e609dc5078cf716ee2baa69cc2b51ce13f865068a1116ad3f3e5568f4b194a2bcc09d85311da534f65d48d3c9f173b343438ece984b1acc5d48cb0a00f393c33a4b2b9ec630f26bdc1e90d6635ec5958e00986f3d8c61b500d98723c4a799cf1d135e3cca7e6c3b91de93f767f28fdd1f9a32048068fdd1f9a32046798fe5200e30946408cf31fca20040748f891f163ee2612ceb71c26309443085771f723e2c7c4500da01a352c61288610aee3d245878a429f172aac4f98fab19493f767f28afd180e29147ee900d184a3e2c7ee8fce9f173e2c6578c811a963d242498d8714853d760058f5c9f173f942168d8714853f3e8038afd1f9e1de47c58feb19013f3e75b8e571fca2f0c7e74fdd9fca2bf46038a45155633cc4f98ca51fba3f847dc84930e5e32bc6408a9b1f113f864f98aab19e628cc6524fcf97063f3a7eecfe5200e25845228c251c26396475d8eb719023f745c18fe517863f3a7eecfb9051e3e2467989f315562a6c6524fcd9fca2bf46038a451d7632bc70984ff1849271e2d88cf09f5b3adc7f58c809703226c2858dae933728247794999810a26627eacba51ace344c6864ff58bd6369a644cc891a19335e2fd8d5095332a6454a83b9158e1d827e4cb9d1f9139165b48ed09ff32dac36d8ed29b73020c6e04ffb9a4a26660ab8d069fcb361c7f24fff9dea1a027ecc5e110fe370a7d0c49b1ca92d2e77a82d29a7b1e2469e50039df63a1257dcb651d99405653c90149e87232c4338d0696a72d4c74250159e164052804c8cb10ce3f5a7d7cc0d1d913f967f28faf2012403443b8c2514be29cc2908f4317b22bec8014faf93e63f945f88a6d14e640245218afb1f5e3ce457e8c07148a334c5a58fa11fb23e848048a431fca2d2c52f8be717e229b45398afb1556229c7ff8ca51332186c7dd8ffb1b4e3ed45f0850b1b713f6625a8f091fb234a46408b6713323eec6578fb510162ddc6d38fd30bd63b5c76c89d7087a2dc450f4db99b7235227ffc91520122bf46038a45162e32a45758fff1f6e2d9c6408c011db232bc5648ff89f1b282c7c65013955632947d08aea96972d2c7f2d00914862fc45368a7320122bec57e8c07148a2aac4f98fe5202633940dc85031e9232946a58af3195232047d08fbb122a32bc5758fb516ce2ddc76c8e45087a335a809c9f31556404c6528ce51e913f964f98bf1201240345368a7315f62bf46038a4515563f946128ce51e9232946a58af3195232047d08fbb122a32bc5758fb51fea2d9c5bb89d71db210f47ea8bfc9fcb268c6728fe51e913c5e3c48f169bb71ce444d8d8498bf3fac6574ffb94e6402457d8fbb1f6a3d244cc8a6d1486401c57e82091ff632047f58eb71cae2d9459c80f11b813eee5c388bb1f753fee453861b14c629b4539900915f62bf46038a45195e3fec62f8dbc933329cc8048afb17c611947dd8b871f693fee57e8a451d76395c5318a7320123fec07888bb1f693eee5318fbb18292d2e804900d1486309443b89a31f5e3ce46698a6d15fa301c5228b4b13c61a946d14b4b9e123f645788c81169632ba6a4c611072e324c6a48999191e320c4f34c5f8516400c7a14f4194163d02809ca6d148a2bf46038b1720123ffc6408caf15e640348098c249e3f32a4188850d1e3d3ec64ef8b6317ed359658887891942277c5b189fe953732a40ab80851fe13f2611b8bfea0132aac6798ca513e640247e48faf1e72334c57981571fbe3fa2632cca90bc615fc7f84fdf9f6e30026c3c157010a361a804d00914be3f246798ad3164e0e5c4f98aab194a32a45798afb1fbe2f643c883d90a423e845758fb71a3a2ff4632900319e13f7e7ef900994da2fc47e48aab19e63294579891513e632a4803900919023e2454d8877184a384c75b8fa115d63edc5b38d1d1ff23b6254dd009190233cc7c48a6319de15b40ee8e1b17e23f245558ca515e6229c5698b27072e2bec54d8d6519e629b47e48be71f6227cc8038c5f1bb6266c6124ff9887a2ff27d0c6bf0e76361a804cfc9148a))) (q (q (ReplayFast.packedGroup 6 0x33446188c75164a301c5958b131ac228345318d1d20323a8c6ab8ad3193e35a470d81dd0ada3e8c6778c811a0a334468e9019186231d45928bf517f624543528a3f1606301c5958d83134a2c4c5068591204e30cc634833b085a278c63f8f771a0608ec3e988c7179619047668b5d18cd3a8e61b82cb18493dde08084531b3534766ab8ad3193e35a470d81dd0ada3e8c6778c811a0a33446188c75164a298c5068b8317f609dc51f8b03180e2cac6c189a516822c4c6b08d1d186231d45fa8bfb02761a946ab8ad3193e35a470d8a3f16062c946038b2b1b06269458989e1211a3d746208e31165e2f6411f8101169a279c5988d031eee3b4c0a582830fa637545f480c115823a8a68ecc370d660b2c5088c6916de277c3a18fa517c622ec597800b167a283c68e8a0b16f23d4471d8efb033128461658b831422422a66ecba119b9422e5d28d249423298c00486751a823bd42bc8b149d4732345f64fa394da355c5698c9f1ad2386c0ee856d19de32046828cd1186231d45928a63141a2e0c5d78bf5147e2c0c6038b2b1b0626945a08b131ac22fec3528fa314c62e0c6ab8ad3193e35a470d8a3f16062cac5898d8317f63a8c4d28bfb02761a948468e31169a3632751cc370d661d0c1658fa511763d745974fa3a0322e242c89027186631a43408c2116de405c72a8ac7077238947d189d1186e278c71d8503188128566fa89c91d993d6650a8f589ec70b2c3598b831dce3bd46a0815f1c0e293c61d4a8191762a0266ec62518752fee5fd8a1519b928366ab8ad3193e35a470d81dd0ada2c0c51f8a0d159e33bc6408d0519a230c463a8b25180e2c345958d83194a2bcc7ed89e714da3d8a848ca53118d423e4ef808518d13d8e1048d691c3628fc5818b25180e2cac6c18b37162633446b08f6317ea298c84790190b22123c8488c370e8611e468c8faf12ee003c5ac8ba3173e32d46348c6718fa200426c8be11b7d28366ab8ad3193e35a470d81dd0ada33bc6408d0519a230c463a8b25161a28345368d5715a6327c6b48e1b147e2c0c0ee856d19de32046828cd1186231d45928c0716562c4c6c18d6117ea298c7518fdb13ce423c80c8591091e424461b874308f234640078c210a223142506cd5715a6327c6b48e1b147e2c0c0ee856d19de32046828cd1186231d45928c071656360c1c49089157a2ae455b8cd3141a284450a8bfb1fb6279c536908aa12725dc608867b1cda31ee6f58c7b1bc942462478fdb04121a9459b89a509fe38c48288bcf12da319c6968d99173e2f842298ec91a063ddc62e84b108023752847c2090d4a298c6b48e1b147e2c0c5958d83166e26945898cd11ac22da47ae8e311a6e2cbc5f088bb170e423461b87430ae611e468c8fa5001e02dc65a8c6913be3382846c9e11bf13a8e6838a2117f52d5e63f833aa11735a470d8a3f16062c946038b2b162633445fa8baf14c6422c531813b0d4a35a470d8a3f16062cac6c18b37134a2d045898cd11ac22da45ab8f5d1c62274c5b78b2f1bf23b4463488bb170e30dc5e280b71dd61d0c75183bea11740645c48591091e393c34084990ee2338c76486bd173e3b2a844c66719492e5e5cb8ef4a013286c50b9008a10f2ebc5c18a63205d42167458098a1072b042018beca103326c68f507f96a2396a64bce691a1e325a83eca8715162ec483dcac71c9d3e4e39c8f9298c71ce46314f03948229b47814fa1977a2c7c5568bc30aee21846958f5717463db474d80091a4a3e8274dca891992269c74d4cd9943a33646a94cb9967a32e283cc79b1bc141de6509075975216447648cc90f363ca2839cbe11ad20e5c187850b1d6628a448e8b851bc1316662c813513fd41c65318729150141be2c88ec89e63181c7944d138912359c6898c4695032e0c5408ee8987b18441cb8c931e3a29cc64f4b2b9656263461e4f1d935e3c747838c8119de15b464c8aff1e62384a75ac9f118f1336625a8a1b142e33645648eb4a0db29cc64f89af20d733bc834cc81146933f65388a6f16562c4a671c591134d31f62478c7d19c63c9a7cdcb3717fe3e6c33a8cb91bbb413c5144ddf8f4e368c6de8e87013132e61998c6320cf3a340324df79c3635a41cb8c93191e37dc1cb8c93191e386c6b48be120ce3acc0e083c3093632e26fbcdef12e23acc24e906783b614e48334a35946a301a833ca750eca419c6fb839f11561b0c6ef8ddd09f62f6a675ca630e521bcc1c08ef50d3e33aa645c3d317fe002474e832f0cea3c4c63a8e1b1ad235ac70f8b1920ce3acc6458def12e2312424d8cfca0cf076c29c8e7299172f846088e4b1c3635a41cb8eb3196e1eb451484fb191533f61e98379061639cc67e845b1ca93e6e5318d691ad6232439c8b1914521ca43798c95170e3e6a832d00d14e6327a7d7ca6108f218a47d78d1896ff2d841968e089d372a2451b8cc91d362dfc78749a79746269a786c3c11e1934e64a78d389c43303c6ea4bfb95e612d41c48ca517f638845658acf143232ea831c9571886418662e8ebc99bb12d466e505f9582393a4d3c9a71e1d417676489a78586269a82dcac11c9d299e23c8a66a0b3298c5d78a87155a2a2c5c388bb205a37a48188d251c59415e05b8e8e94cf2e8c3148d309d1f2a345448a37046e2e747e489731d1e2ba464bcb21192e02a45334f7d8716) (ReplayFast.packedGroup 6 0x26144d28c990ada41b461b90ab137627ac4d789e91e26387c6778baf19fa320465790a9161a2e0c5318a8114c615b46778f13135e32046578b0d17062ebc63a89e913d626ec4d28d691ad6052c8518ca118162e245d485911a5641c458589e316321a0484c887709260ee477a8dab20c12a066478a81047e298c5c18a6f175e35a46b58e1f143a286c50b89a51c3a278466b900318f241846d18aa517163ac46a98cbb07722edc77a8eeb1bd23ba433a844d19ce34ac5b1849318b22c648158a28950332845c48ba910ba409c2c88d2b1616278c3408cc921321e6c1dc8ef5178623dc58c90731bbd42ae7a68e1b1ad229cc64f5081a1022582815c1ef1e5d339e5d28fc91b96339a6d5ce8701322fc46d250a38296298c5c1856d134a35a46b589e1200641848518dab0296298c5c18ba5205631245af90ab150136ae6958dab17b221dc0808503163233c43b48729021a3bd41698dd51ba6172c5f48d5118f136ae5b189e11ad235ac4d290611b4642ac2498a29163227545ca9070a157426c09a8d8ca00727844d289810c7e1a644a08ef91cfe400c72d8b4d1b19400e73f89a516820a448018e849e6332e45144c0b9e2632842c8901f19921e6c3408ba91712052c5c18a6f175e26ec3038c0b1e6242ac77b860b1b56389a830cbc311ee368c43b8b18a14726944b690a31786368a540ca2910722a02851cd691ad6002c1a58a2918f22be44ea50ab829620e483a50a99c3635a46b58611072e324c4c28c990ada33bc70f8f13143a286c50b89ef13d226bc4dd89a520ca2cdc53190a914c62cdc4c08e1b1ad218441cb8c93130a32642b6906d19fa2ebc83290ab166e269470d8d691ad62504851909b1cb627844f18a29179e0d2c6508d2b18f2338c57c8ac520c142ae8558b37134a35a46b589e11cc6218458c8b8d0aee42946954b8d966e396c09a8b8ca15732848538b8919c61a0419d901702ae39d2854cc8f047e136c72d8ea9166a250449585c3092e318c4eb8a091452398c63c8b8711762f0c2bb8861154a3bb46958b19093639d2853cd2b0aee278c731c9a512fe37d46d1810112da3b747318e32a0c3008c83050a59ad235ac5e7800b069628a463c8b870716038c5528af91bca042424d8ad4a1472cdc4d28e1b1ad235ac70e8c930d32250473f909b1cb628a45e784db06962e1c6478c79154a2be48508eb11942354c0118cbb00ee2b0c6c585c702124252685ce1b1452324c6858c8e9a6713fc5b789e3188237d428189c9213a34ca850cb6913fd3d3651f8b031cca2cac6c18981186e3d347328a3f16062cac6c1898519a240345898a731662279c85090272032278485184db134a1a644a08e7f1cb62d346c650a3941a2fd46188c74a1432b9c6345003969227fa71ac0231c5131f643b8d9a9a4f2ffc00489731992349c62180231d2d39c62c8901f18ba100419d8681096239c40128c7c95cf2b9c4f18b6f09b608fc80689a5168226046d1863f0d3225047408e5b169a3bec5fb8e85141627cc6804cd789b626945048cd6966328fc5818e651656360c4c28cd114e6403464f89a516622e545d28c691c6a2f0c8014e3593aa2cbc0058b3d1c6640344c18981200610b44da4b31947e2c0c7328b2b1626360c4c28cd114e62cc46348ae7200527565318b8311762754617500393c62dbc80689a5168226048018b6f134a2d044c0863f0d3225047408ef91ae6282c1488e5b169a2fdc4f98a1ea007368c6fa896d0a06427484f8ecd169a400c71a509f9392406a84ec12f05b63be44ee4b3182962f4c8068c9f0c0e2cc484d81350c0e052c5c19027205640646338b5f1b192cc65318b30a13726940058b3d1cb536ae56b8daa95cf10b45fa8c3118e941c647b9070a0f71a0483d9098a0e31da48384d9d885a3b32598cb2f16622a0276dc607174a298c26d800b13ce2cbc598814b150139968118cd11f5a2bfa7a6c981130a33447a68fa3186e26146688e65186231d2659c9a5168226041488df90d323bec7424f5189b62cd2732c98519a22de451f8b031f462cac589900d187e29cc64f8b37134a2b4c2bd8bf5203213fc5d78a63171216447328b8914c62ebc64f8b37134a25040288e5b1d4a2f3c26d800b20a2279c5978c67091e22ec5c38b9f1d921a047258c11202e39545dc90949ccb3e744eb89e318d22e8c7328b8914c62ebc64f8983179e25b426d800b1b2e279c597845319c622ec5c38d030d02317461084b11c96304480b84011c5e31f45dc8f509ccb38cc7548b351d1a399449580110b2e4144633823719662e245318baf19c61a0480b81571ca932ce4f3823f1b2e2eec22989c31a0632cc7048d63092e2d3c46487391db6288484c8c4317d236745738e9d0b62231a573c009192a38ac5528ae6a1331a0461090171c5d3e762c884ff166e261466889a5168228347f68df51bf2279c2818bbb1392270c71a8b351f3a165c63490511c12338c6338b49067608dc7428c7f212f274411250959bca3d466f58583196d2de680d8c3393c22da459b89a509fe30cc5b486991cfe3632619cdf5211a270c59a85971c113e8e4c28cd120453a8e1488e5a9a3b07a4244805307a62ea4612859118522a3c19d8c7f1ce62b942be4dab9caa2a946d54a0d934608fc6204ad394da355c5698c9f1ad2386c51f8b0303ba15b46778c811a0a)) (q (ReplayFast.packedGroup 6 0x41047ae8ddd12ed303e5398c9e971b11e45c6499f930215b48368cfd20ca18441cb8c93133e2f0c530856d134a26147898f25016e33bc7ed8d2b1942323c3a1857308f234646078ce0933f29cc64f50a7930215b48368cfd20ca18441cb8c37214e15b48368981186e29cc5e18e1b130215b48368cfd20ca26143528611072e324c64f89af1e263c946778baf14f6298c53f8b371fb63f2c6478a291cc60a0c4f089e3194234ac5c4899ea14f429c5398c9ea14f386c2b689850d4a324c4d78f131e4a33bc59b8fdb1f96323c514904f0d02354c650848f0b223c3c8534d53827627848504f7f92ae22147294c8997a6386c5148c891a153ad64f489ed17c220e46c28a289c3335a470d8985147e2c0c7d18b2b162618441cb8c93193215b470c8d1f12c229cc75a903b17063dfc52f86b305961d0c7008fa50cf6003c6a083b918fe39ac5948cdd1aa62e0c7554d539d962e5c7154f7f9ad2386c4c28cd10c220e5c6498c990ada386468f89611d6a40ec5c18baf147e2c0c7d18b2b162629cc4c08f4d186e298c7bf8d53201a29cc4d2813b1db6409c80c89e11c622d344ff4d5398d2354c80c8b890b22407c7e6c6811f9a42626a9c13b18b53dfe4c28cd114c62ebc51f8b031f462cac5898a73134a2d047a689150d4a2f0c3038c6916de278c7bf90191712164480f907b13a238ec1488d52997708fc6d14d53922a1a946fa8e31213e2d347664f7f96c637d484f8ecc9d6b35a470d898519a2403451f8b031f462cac5898a73134a26047a68fdb13ce3ad461b8a5f0ae611e43a18d1912ee003c6108f7f016e413c7ae8b2e9eff31a47bf8d691c36261463484791f46334451f8b0316562c4c2b98a5f0e8634640078cb5184225dc5d78bc319c240642c88ce718a205cc0118e529eff3dfc80c85910a223142670cb65166e08244ef8f7317c2338275acb371ad2386c51f8b031f462cac589898519a226943528fcb165e38c475a8b7912da413c80c868119c631a42bb89e31b453ad659b89a51c622f3c4c28cd1170e2ebc51f8b031f462cac5898a730d4a2f0c53f8a7d16f225b480c8da31712278c634899f99c61a0484c8e4b18222ee463d4f4d9e9a30f46b48e1b147e2c0c73290b39656360a719cbc716c63f427a6c611072e324c4c28c990ada26047a68e331c3635a46b5906d1c3a419467e90b313e629844cf89af142e286c75a8cef1d6232046a98caf0e8632ec1dc90b51436285c70d8d691ad63ad470e8eb11aa632ec4338b371436285c70d8d691ad63ad470e8eb11aa632ec70f8c931632055c6958b65029e3de48588c8f1ea2232461650b5961a1acc5c18fa4933f38cc70d8d6914e6327a854ce5b215142ce7a682cb130238cc70d8d690c220e5c6498985193215b48368cfd20ca3d348598bc31c3635a46b5856d130a387c05b8f2519de0fdc6958b191ef242c464788c907b23d44150899ea16729cc64f50b19d6a387c58c87431e2629842b98d190cf625dc0078c21215e32842c8851118a142be5b28b371c3a3ac44c189df1aa237047048be101062efc66c8d3919f23c9a856cb2b162542966659072971b346471ac00f182e308462881731c693d4659b89a51ea135465b488811cfe27fa75ace1f154a3ad27bccb37134a2f6423c8c8f09b623247468099133d30b62cb8dc09c673d3451f8b031cca2cac5898e3305961acc5308a7317061d0c7d28e01077219ec0078c7f1cd62ca466e8eab1d9639d45cbcabd15720202755cc7f174a30ec5298e7519632af455c83be9c6718441cb8c93130a32642b68e191a3e258481d8f4d147e2c0c7328b2b162633445398ad31c6632c44f98a610e862ebc8068c9f187e3aac5cb80e917ea30c463a4b97972e298482a901916d21d0c59b8d59165e2e1c82788bb1f4a19d42b98fc913ce319c6169050972f2fd46188c749d573aac83082e10e5238144bb8b97202d3aae7558f7902ae341a658cc691c663d3451f8b031cca2cac589898519a21d0c5d78a6114e63dfc80c821d19ce32c47008b930cf63e941dc8e74a0571d0c5308b89043a1644112849918fe393c33d88631a3131665b289df1da1390636c8f729eff277c7bf4d59966e356484d86d89d5729841708e0512ee126c72a4f7f96d22cdc80689a5186231d45fa904b13ce136c72d813513fd38ce7a68a3f160639945958b13130a33443a18baf14c2403461f8ad3178602dc1fb8c6916ca38cc8308ce72032277c7bf89f316de2cdc7558e409c6726147a68cd1016e31a41fb8bc31cca403451f8b0316562c4c4f98f4d1c66277480c4ce795722af45c48591202e12641df4f7f96de26945a089811efd27762c8821d0e86298430d8c23184e31e433d8c5104923482719cb6516de2cdc61f89a5168226044ef8eab19b63de47208f7f941614347bf4e41934a2d044c08d011c8639047198efd052227727bfd09d1dad3de67bc8b189d57277c5b28eab1f6142ae5c190ab0e523dfa693cba31a4d31e6610800f19af1d0c68c5061954a32426d5c16b173e4172825c57316d2297c59b8c9f08f241044bb800f209e32d4597909b026a1b647698d3717d22f843d6904a9d570b6c75589fe9e9b26dc7a64c8999121132605c4db19aa2a067548050a15304d44ff50ab82961da46234f4d9e9a386c6b48c3d1e9a386c6b490651ad618441cb8c931302) (ReplayFast.packedGroup 6 0x327c78e8985193215b483689b3186e26bc83289a91e9a2b4461e8c9f0c220e5c6498f1d130a32642b68cef1e262cdc83689b3186e33f48328cd11c3626944f789e915a612a47cd8b37135e35ac4f0900316d2398c43083c31a193e6e6508ba31f362e8c7ce4f9b991e08fc26d8fc71d52387c4958f9b092e2f0c4eb8c0a935334ac4f18d12987b29b461e4b199786118c7b988c91631424608f805307a619ec63f8ae115be42447394f9d958204dc2888c4318ba0b2456f8bec99ab30c46024e1994be386280dc1cd203533a63058ce8a1032ca466e50198b222e325bcca5f0d660b2c7d24c3d987a3d346b48e1b130a33447d1898116f230dc56790191e9a35a470d8c3d1f4626045bc8c37130a28fc5818b2b16261d0c52f908119aa30f46b48f9d197a136c7a68e1b1f4626045bc8c37130a28fc5818b2b162626a44d28b371ea22da472d8597023604d41808dfd13be27fa6fecb691ad2386c634904b165e1ce469b8dc11bfa0f642988b8099ab40ec3598b83059628447d28c691176277c5b18b2f213604d44ff5019a03235a470d8a3f16063e8c59589dd162538661658c24a0ab297c05b9054a09712a405b874314be2e1c45d904f1f4a12645258adf118d3e767a68d691c3630f47d1898116f230dc4c28a3f16062cac589874314be4204567857308f234644bb800f035a305c5948cb51f3a3d346b48e1b187a3e8c4c08b79186e26146688a3f16062cac58985730e86297c23c8d19201a26945688b3716d2412c2b9874314be11e468c81ad1832003c65a867b18fe25dc05b84a91a4a413c5c98b2f15be3bd484d88c705e204d45e28a571c323b8a825cc6913be30c463a8bf5209629ec53f8cd510022dbc33d8d0f001e35a470d8fa3130a334451f8b0316562c4c4d28b4113022b3c5e7800b05222cbc84e909315f62e545c78af91796073474b8c67129e237c5904cd59cb604d44ff4f9da0762e0c1658a111dea275463482f1165e277c5b1909b026a3b4c5f48d3514aa0ad461d8e29172a40fa5bccc3d1e9a35a470d898519a242045bc903b1f3a32f451f8b031f462cac5898cd515ce31a266ac23f134a2b4430390272032422c4f08675209e2cbc59e909b1282283481b8d9496f330f46b48f9d197a136c70d8a3f16063d347d18b2b1626261466889a5130626044d48b371ea2396c4a08b79203233542c88597047e40342548ba31c72403456884ff20a236646338bbb08a6270c6818d630fa60d744638b090f2a027c4138ae91be1335663489e30aee33527cecd691c3626a48408f9d166240ea7cecd691c3630f44c28cd11f3a30c463a4f9d97ea30f459b8d691c3628fc5818f4d1f462cac589898519a240344d28c3320323e742c884ff0952338c5d1902906762eec527823b1a1e340c56e81011be2366463380511d4a41427cecc6916de278c6598a811f3940a62c884a919c60cec63f8adf118d3d365368f4ca15f4184784813b13fd33864d28ce1215d33ee0b28cfb174a40a25d3c6991cfe27fa746c23f09b63a34344849699172edc7604ea3934a2d044c08ea29a272dbc4d28b4113022cdc6898ea38c7e1a644a08ef91d463a126a9c3bd1bc9316e8308f090276316a833c8770926368a689cb370aee398a81bc4db134a396c29890369fab359c4b98b29174a150424489a502963f546898c3b14522f8459f800b20cd42a659b8a791c3635a464f8d6b134a26e430883971926400c5b48d511cc62f0c4308d0d21522da459b8a791c3635a464f8611072e324c4c28c990ada354c64550a9991e136c8544c8b90922f4c0b283d31e2631d450e8a1b142e29e46458ba7173a37dc6244d0da0c23c2409d89fea0cf419c6c25061a0c2329c58c503792fe0c043db8c571db93aae59b8e30981726946054e6593fa36b27a6cf4d187b30f46b48e1b147e2c0c6c18e65165532ee4d28cbaa14f282471d4e1997d234d27a6c611072e324c4c28c990ada26047a68e1920ca41b466890a71d5630dc5398a61130241b467e86b31c36269413b8611072e324c64f89ed13d20b2c5c187431c023e94007857905e222ec5948cb51452002c59e8d851f522f8481b8c8e9d57429c4c28e1920ca334470d89810c220e5c6498c990ada41b467e89a51e9a03347558d0d10ba2ea47e68a9f15461644585833b1992306c3cd8dd11e9a18441cb8c93130a32642b68e1920ca33448538eab1a1a26048368cfd1f9a21745508a9d17523d746444dd1991e08fc26d8fa9167e3dec6e8891d149e29545f08eb31b5a085467883091c193f3642e8b89175e2e0c53185911f9a2c2a686c98120da33f43088d0d1c3626942098397192627a44f78f1319de32847ae8a2913aa323c11f84db15ee125a686ca73193d2756827815f029627545ca8d0c9d5715b48368eab14e62ea44c08cfd10ba2e245e19065134a2d043528baf14c6181c695859116de278c764907b13a238ec2818da29d574194755856d02763c4c67786071942316c6954eab94e6327a853ce190c220e5c6498985193215b48328cd11e9a429c6078f4d0c220e5c6498985193238648328cd1214e26042b6906d19fa267c755821d14c226144c18f25175e3f6c64787430b2211e46738d1912ee003c6108c5102e6008c7934eab94e6327a607c98120da33f43088397181e298470d898519263c947ed8c8f0ae6))))) (q (q (q (ReplayFast.packedGroup 6 0x2d8c8018c411bea140c4e4909d1d99302e6058e1b1ad229cc64f4c0b94da2b4c51e8a37162629046898ad31636302c6998c6915a62c6c6688a7317823c546038a6316023d7c619902496032ab45d18f6d20fa3a6c71580091a49302e59b89a515a630fc7a38a3d146e2c4c5208bc318162c0470d8d6914e6327a580ca6d15a62c6c51e8a37162629045808a9315a62c6c6688a7317862f0451e8a37162629045438a891f5a3c045318e631ebe2e8c82e8f6d20fa0cec84c8e6718fe2e9a580cc691a66344a605c9e71f8e27cc6698c0b15a62c6c5808cd11c3635a45398c9e98173c0460589e113c62b045668bc115a62c6c5438a8b19a231a47af8a9317463db453e8e4e9a273eb47804d3396de2cdc4d28b411302278c7518d331a252e9e2548d3e9cc72cdc4f08b6918662e9c7314ad38c220e5c6498ad31e9a2b4461e8d6b20ca327c4d98f131e3a261464c8cd10ada386c8368cef190233f44d48d4f186e110453080531ea23474308839719263d345688c3d193e3c7459b8f51130a32642b6906d1366353c61b8cef1e2626a40298a6119fa11048328cd1134a3164308839719263d345688c3d193e3c747a88985193215b483689b31a9e30dc5308cef1e2633f44d4844120ca334470d8d6b159e2b4c2b9847920c23c9433d8977001e42446508e6d182232d469589df16c641d45148f7d1a1a053c6704c59991e136c72d813504d2186c702867b212231fc69588c7178a164462c8ca09a3b3cd424486b31a3a35ec8238e0119422f84695867b18fe39cc22d88ef15ca33c44638bc516c6277c7b890af1cfe14842f58f2c9ea318441cb8c931e9a2b4461e8c9f1e3a261464c9065135215b483689b31a9e30dc08f8d2b19de32040f48f3508c62f0c7898a6119fa11046688d6b159e2b4c7a88c8f0ae611e468c867b12ee003c65a8ce120323282670cb6513be33846864f51966e26947e38f511c3e165c58c506194c211e47034d4f9e9a26a45688c3d193e18441cb8c931e3a261464c856d19de3c4c02989b320da320467e83d320ca26bc6b58ad31a9e41846a78f4d13522b4461e8c9f0c220e5c6498f1d130a32642b68cef1e26014c4d9906d190233f41e9906519a2386c4d289e9135e27b470e8ca113c2400c8548f350912422c68a8fd500122b946478e9d047e231c6ca8a4b206e2cfc67d50619a56278c6898f35091241844f189a52006419c4658c5aa0c332842c8901f067631fc7398ae5118d353e7a689a915a230f464f8611072e324c78e8985193215b46778f1300a626cc8368c8119fa0f4c4d28b411ad626bc8328d4f15a62f0c8308f4d15a230f464f89b30c220e5c6498f1d130a32642b6906d19de320467e89a91e260f4c8328cd1134a27bc4f486071e6a2cdc8548ca12052303c64789d71d19418669589e31a263cd441a826920c2400c650859116ae407a830c9e316de26cc4d790671b4637d483081010a063b747844b5796ae231a854cf4d15a230f464f8611072e324c78e8985193215b44d489b320da33f48328cd115a627848544e1d93523d345688c3d193e26cc308839719263c744c28c990ada41b46778c8119fa41946688e1b134a2b3c6b58e1d1d621e7c6938ba3191e349411f80090cea25cc6648b2918862fa47bf8cd91e6a122442e8c3b188e2e145f08f3099b3136c4d28b371f8e396c66c8301078236ba607cbc30c220e5c6498f4d15a230f464f8f1d130a32642b68cef190226cc8368cfd20ca33443038ba31e6a2cdc6058f9d191d2e36567826917da1ecc36f8e529e4b1d0c2c88e351c0126a661e8611072e324c7a68ad1193e3c744c28c990ada26cc8368cef19fa41946688e1b1e2626a43a18f2513523d345688c3d193e18441cb8c931e3a261464c856d19de3c4c4d9906d19fa1d0c52f906519a2386c5678b8d0c220e5c6498f4d15a230f464f8f1d1352261464c856d19de3c4c4d9906d19fa41946688acf1ad638747588ad3181e41943088397192602dc6958b650ada0fdc53f8a7b17862cdc5e089b320da33f43a18a5f1c3635ac5e389df1aa234344cf8f731ef2390404188c9145233646478283176a15cc8498d18981f27746504b8d971a2f045688c9f0ada26cc8368cfd0e86297c70d90650c220e5c6078c63166e26945678d6b1c3a3ac44f489ed072e412c514800b166a170c6c282990bc63362631cd2b13be41d4514904f12ee186c7024b8d994208742c88e01171a25dc647904f1ea228a42e18c629e4b3c943598b83142238645bc8d2b194222ec4ef8b631452426c09a89fea0eb426c09a90a09c832cdc84d80f11c8126a661e8611072e324c7a68ad1193e3c744c28c990ada26cc8368cef19fa41946688e1b134a3c4c6b58d4f15a630dc4d48f2520ea15b46778f13134a31d40a590770ada33bc7898bc30c0e34ac5b789e31d6a3c4c4d28b4118ea26cc4d790032146368c6fa8e1f0202140c76e4eb599422ea47ce507793aa28a40058b3d1eba2cd470f85c321463ad483b5075991e41d478989a513d227ac5e1860711ee34ac4f18cbb0d4a400c7848ca120c221745d48591214a377a83ad075047e26944d789e12006365481b8b3d1452413c33a908b1a56419c4658c5aa0eb328442e859120ea407c5f0868119723772852d0a5203d3b7676e8e3b1df625624d4cc3d1e9a18441cb8c9315a2) (q (ReplayFast.packedGroup 6 0x297c64f8d691c3633447fd8f15180e410c6b08a73193e297c1048a89016e2e8c53389e71fb61a6c7c98b6120ae319a7c9d05920ae2cbc633832d1f253fee6348b651e2a301c48a8c3118ea3ae44008ffb151a2a1c5448a8b146e2f2c0e68c67173e325c5608c709ff72fc476c4fef9816264c5698c3f1e8e3c546038b1b150e2a2c25a89f314e62ebc52f8cd3193e35a470d8cd1186231d475c8fef187e3d1c4f98cd314be2ebc05b8ba31ff53fbe6348b6510023fbc4f38ac118e2393c63f86811b0234a41e08f4b15122a2c5e5843d0d7a09a466d4f4b9e8630fc5fd89f31fee3d2c76c83d91fa53fbe52f8baf150e2a2454586291ed314445608f6918a129e62f78a611526059453c822510c631fc638499394da264a56cc5ef1c0529e62f78165023e2a4c53c8e050cf625dc63f8e4f0afa2b7c56c8e5493273d7c4c98f0519021d144b08c0b15a62c6c5398c9f1ad2386c668903b16d23fbc05b8a5f175e2a1c5458a370c362b0454881ad0dd22df27f7cc6913be3fbc09d89fe9fdf3c546038c3f16d230c463a8eb91002401c7f74f5f95a62c6c7af8a73200a33425becb7d1629264e4c98e1b1ad229cc64f49939e0a32043a28961187e2b4c58d8a7319a240ec64f8f5f13262da46058ad31636334452f8f15180e410c6b08a73016e3d541048b951d1e2cbc59c8f5d0d36356409d8b69139e2ab46528c671d0a274c7f08a9a9ab3319c1968b7f1bde02944988f4a9eab302c5698b1b19a202dc5b48a5f175e3c5460390431ac229cc7a38a8715162fec4f98c3119a631d475c8b951d1e2cbc63389311e963d546ac8e7f147a3a147fd8b932062423c683499398d23d7c4ef8b69132604ec4ff4993987e2da478a8c07186231d475c88011fde401e7a389f31e86334a7f7cc3f1e8e2fec4f98cd313be3d2c7f789fe9ff72a1c5458ffb1582401a73fcb39026a39fc84d89931102062c7044b95970e22ec82c82831dd22e547488ccd18f5283e5078e1098172b4c58f856d1e2a2c6c5448a8b146e18441cb8c0b137627ac4f78a1d1aae31dc6418f451c363d1c79d8cd30d4a1c346778c811e06268c7b68d131ace28ec4f1906720123d2a689cf6d163e15b46778c811e0626ec7a28f3b122a3c5479a8d13163e15b46778c811e6a3c0c4dd8f451e76229c51b8c771636320c70d8d691e2627a44f581651a3627846508ba31d363e840048c951eae2fc443b8da49a372c7c2b68cef19023cd478189a313763d1479d813b0d4a28dc63b8b1b1906386c6b48f131e9e32845d18e9b1f4200246d18c951a35302e5368c0a9acf359c0b280091d3a089435e8bbb0b162fac67881011b1d3db658f856d19de320478189a313763d1479d86a51aae3c545438aad15160e5c5d78a631eda2e0c7338b83175e28744dd8f451e8e334c50d8a17150e2a2c5d28607205a40c46928fd69ccf28ec4f190671e9623dc3948de91dda399c63f90311a7e2b8c7164f6d963e15b46778c811e0626ec7a28f3b122a3c5479a8d13163e15b46778c811e6a298c7898baf1e06268c4dd8f451e7604ec3528a3718ee2c6c6418c75150e2a2c7b68a63175e268c09d8a8715122a2c6498fc7191e3d3c65089a7067641ec7338c7f174d3db65f98f6d163e15b44f08e451d0a26746248df517863a3a7b6cca11746417c7b64d1394762d944f1857717e23b5a7a7c9e12141346e43b8f569f5b1cec6834e8596be3a1251ec9ab135a1a6a605cc0b15a63c546038a3d146e2c4c58d8a4114e6327c6b48e1b19a23eb46b090431e021a6c4d18d1b0d4a3d3c6898a732065344e6348d13186231d27a7cd1b122a1a945698a3d146e2c4c5208f0519021d144b08a73193e35a470d8fad1e02268c58d8cd11e2a301c81d8f4f18d22d9450a90249a27278c6038eb91e22344a68dcad3147a28dc5898a4114e6327c6b48e1b1f5a3c044d18c0b163633446b08f15180e410c34d8c3f1e8e27cc6188cd318ea3ae40ef8d1b1d0e29cc8194e8798d2278c7888df50c7e1a644a08e871d0202646af88f714c62e0c3948ef5093201645d78a87151640c46838ae31a7d357e4f18b6f17f63d2c7fb8d5e9a372b4c51e8a37162629047828c810e8a25845398c9f1ad2386c7d68f0118162c6c6688d611e2a301c821869b186231d475c81df13e6268c81d8f4f09fe062c6348b6f16ca278c68d901d087a18fc34c80511a023be47528a0b16a63822782cad3163e15b46774f4f9526302c5698c3f1e2a301c58d8a87151629cc64f8d691c3633446b090431e9e1a6c7828a631b322c044f08f5f17463db45608e4e96031a944d18f15180e407475c8c3118e936665318a7313463c546038bfb186231d475c84ff03be366434c8e7f16022e8c7b68a93150e2a2c5318ac11c9d2c067af89e1214136666fa8d9913c221dc7af8f4b0de62c02742c7c11da1407627f8d1383be37d2605cc0b1c3635a45398c9e981729b45698c0b147a28dc5898a411a262b4c58d8cd11c2e32043a28961207629cc5698b1b19a23c54603903318d240745668eb9186231d280ec9e31e2a301c4d28c3f15122fec4f98c3118ea3ae47888e631ebe2ea480e8b6f134a2d044c0863f0d323a8c77c8e81169a3a145fb8f66a03b419c5068f4b13ce407482e4acd922a1a944f18b6f134a32cc8088a1593c610b450a4e6393c62dbc4d28b411302) (ReplayFast.packedGroup 6 0x2c1a78dcf1b1d6d326e64d8c8695ab29cc56a4e2b94e638aa717ca731c5d39d65398e749cab29cc72a4cc794e6331a669ccd31e71327e5398c9e9f5326947d44caf96c6277c7694feb9fd60bb45558caf143a2fec652813b1622402c5398aab15fa29148118bfb027632945938397192627cc5198fb91e1634ac0ee8e1b191e29cc5fd80cd164e0e5c7f28bc320261b6c1ec8b811f7628a2805ca43201635a470d81dd0ada33bc6b24f0b96c6277c4ff4b1199362bf45228fe516223284643901513e63e245198fb921130a3c51a4a1d9e7232bc5f88feb05da3f9457e8a4513e633cc6699015148635245b189df0a623b4c09d8d7120021dcc6408ecf137e28d2657cf3917e23fac1768caf143a2aac8448a9b194928764f98cf319a640546a485311eb228745118f69067a0b1c6a385e112623d2250ecf3913e63d646698bf1143a2dac29889f31e162f345e08bbd1fca04ec19e8ee3200a2dcc68081e5140a351c4db85e11bf528760428cda9ed3055c6835005867a28146e64f599e723fa46694a9b9536055c0428f58995f2aac4f98caf15363292657cc9b1e7235ac64089f319a6400419e813b190e2fc45538cf31a9214c44988fe919222dac2f08ee3140a351a7e1ccaf1f85317e57e8e57148a3ef2657cfe515fa29140748a349fd7326c5888afd148a2aac7f589f319e632946578ca1190e3aec72b8b0f15363e22587cfe515fa29144008a34995f3fac6578aab1fd633cc65289f3153532be65790691f7233cc4f98aab14663292657ccf315fa29145fd813b1cae3aec6408f8916c6277c4ff506995fa29147f2814f01d23e248344feb95fa29147f5900b1ad2386c0ee856d19de320475d8e5714da33bc6408afd180e29146578fe51002361c5214feb9fca2bf46038a451fd63aec72b8a6d195e03a44008f49161e290a80acc9b15fa301c5888a451942321c80a8c5e9fd732045368f1b15fa3fac75b8e571ad63f945538d8719ca290c0a78c909817278c4d086a51d5625b46d14dd38b963b027cbcaf91f2d418e5d58bb320c536e65b688611b7134165ba82b706963bca808c13b2022363261fc9a51f522d5461f4f19940e3b8a556cb371c6126361638d469d8b2ea47634ff3967a002c5bb880b1fe540367028a47162930fe0c7899a99ff08742c88c50986f321461b4ca7980e33d463a8b249813331c652857a965728fc5818b1313ea2cac6689022a113422479c8c0919a53ce61c4857b13e235ac79c8ad3194e2a946394ca79ad63ce45698ca719fd347e4b08f1b8e8a320478d8c9b1a3d35ae6b58d691c3630fc641c9f5190640324c4c9891306250c4c68ec499bf337c5568ca499bf291466f8ad2a16728fc58190b2931f263c4d68f19146933d667a8c3119de34ac6408d05193137666ec88531ba5385e70b89f519a12b4e308839715a6302c8028f151ed23ccc1658a1d163e15b467789bb1e8a3cec09d8f131512298453c8a3b0bde34f47f18ca094f32a1c5568a89151629e27b4cf15143a3da451d89bb1e8a3cec4538a3718ee2c6c6418e1b1ad22ab45448a8b192629847968b1f0ada33bc78989bb150e2ab45448a8b0bde428465086291f0e2a0a796cc8f1e5a3d5c2f78fef0cf625dc63f907d1e0a3952796c3d911923cb27c3cf870cf631fc7828e749ed32a1c5568a89151629e250ecf15143a28ec7b48b1f0ada33bc4dd8f451e7604ec7898a891e2e3f8c6504f69963e15b46778c811e6a3c4c58f856d19de324c5d78a5f1e2a287451d90a1194226ec7a28f3b04ee28dc63b8b1b1906386c4f489ed150e2a2c7b48c8f1bb628a45c388bb1dd626ec7a28f3b114e28dc63b8b1b1906386c6b489e913d62f0c1fb8f5717e20f646d24eeb9dd62b045484f6994be2ebc3148f68a14326ec7a28f3b0276277c8504a1d816e2ebc50e89bb1e8a3d1c6698a1b142e2a1c5458a67170640b4818908b1fad299e6498b1b016e2c7c2b68cef190226ec7a28f3b04ee28dc63b8c831c363c4c4f489ed15123cd45338b1f0ada33bc6408f3519262c6c05b89bb1e8a3cec09d8f1318ea28dc63b8c831d1e31247ca8b69163602dc52f89bb1e8a3cec1048a1d1e8e334c51b8c771906386c5ca8a2916723d745f9832d1bde0a647f44f95991e3f6c5f987c10a623e52533cca114ce2e8c64790591bb628a2782c05304493e1e5638bb114c23e1c541500594da40124f3cac7176229847c38d16a00b2b4c8028b1b19a2386c6b48a73193d3efe5058fbe9fc72d8c4ef89fea08b12d48228d2915923f8a802d00513ce2b4c7828c0b05962e0c8328d691c3629cc61f8b1b151240cc6348f171ebe2d8c4ef9025175a2e846338fcf027627fa7e7c9df16c62ebc7a38f15180e2a1c54584b513e630c46698c751a523ae47fc81cd1ae240c43b990451d9d40964ef8b63204a04ec4ff50259e2a301c8128f4713e6334c25a82cb14be2e0c5d78a8d150e2a2c5b189df158240c48438e2517f22f8c39488bb1736282c7e78ff7165e2d6c5b883d9051e142c7fa4f1785963c5a802cc0b1e0a0bb41658b8315a62a1c5458a5f175e41044bb8ef50082393a533ca5f016e299a782ca6d1e09350e6a182249fdf298423182e11c092a0e23c8a6120822a0c68c4f059e0a32043a289611fde40ec53990049ed32a1c5448a8b1ed13fbe7f78c0b13262b4c58d8a73175e))) (q (q (ReplayFast.packedGroup 6 0x337c5928c071a6129d618a8f9e9cf729c45378e7a94ef35ac53b8a751cf53eb635f8fac9ed327cc66980851ed13b0e5798cdf0e5e3182558cd6b096a2bcc4f98cd3148634a455883150f662fa45e78fdf072e324c66f89f51d86266426d8997191e33446368fa319aa30dc5318b871176186c849900d016e3fe24cccd6b15a626644d5896d15e6337c4f989f51fbe0e5c6498c990ada33bc6408ebb1c262aac6528cd3161e250c5a18d75202a323c3c2866316d63b8c74483911b6617847a18eae933335ac5798cdf13ea3f7c1cb8c93193215b46778c811de235ac7ef8397192627cc66989f509b6323c6688cd513323fe66348caf948a32ba761cd6b1fbe0e5c6498af319be27d47618d6b12da17745798cdf13ea3f7c1cb8c93193215b46778ff91ad63f7c1cb8c9313ea136c6478cd119aa400c8464ff992862d0c80a8c8f13c23fe46918c409d873b0c26d8c8f19a230c463a8c609d8735ac5798cdf13ea3f7c1cb8c93193215b46778c811de12a5e6b58e1b12862a5c27f8b371fbe1a941048eab179e25b41a58d9715de270c4f98aa5158a38246048b6d15d62ecc25d8ec2952f0e5c6498c3319563a747ed8c0b191e2a5c2478c0519ea35ac4a18985192632642b684ff166e1a941048eab20a225b46258c491b2e0c2c4e34a9789fe250c3528eab179e25b46968d9717c2114c678810d096237527efcaab1fbd271e5dd8453138e231a7efcaf31e12302281dc847026a3be46b9501599422c946038d30982b395c6984c039356352a6aec9f319a53d4e7a98ad2962f2c5c4f88aee931735ac61b8b1f1932263c4c2898b13223572520ca3714823c046014b439ad627d4668902321653e7e7cf8ad2943328645118fc39a0e334a7dcc9831302286c14782211c6d324652287891921352e51a8d30a02729dc53a90ac99cb1cc44b68da4942728645098acb18013bc64a18a351a6138fe7788e3e948b2fc409d89f319a612d45228ce5027627cc6698a230d7e341a522cd29148a33946b8877316ce3b6421e89b71c8d2916569813b15e627cc6698aab19ca288c6838ca5148a219c7574a45851e088472350359ad62e0c5bd90351e5133ce6038c3694872b4c5558af3194a12ec4f88c72a0d3395c61b4e479ad604ec5798f09155630241cb8c9313ea32642b68cef19022c3c4238afd1369339609d89f31e12211c6808cd3096a33946948b731c8e2b4c09d8af315563294757813b13e63d0c6694aa7928634c2672c13b13e6334c39d8cda95fb2bcc66f89ab15f9391e505813b13e6334c7448af10c12391a587cd6b15e63c245558c09072e324c66f898f19092aae4f98cd315962b3c6834afd946a26227cfcca51f3d3b965648cdb19a530765b580831a6d30ae6158c50a04f285c7db8af318112f564f489ef092d297650b8a1b1fad307e5f0880b1a9a0a0c6564cd78ae6335a724ce49183e3bbe55d8760a12b208c13f9094936727ac4f48dba9e472bac7918c08960f1ecc2e58ec29ce321744c48e70a0cf278c4d190669ec3278c2868f609abb35744a18b069aeb35746ba4cfd936633f25a2cb451ddd2f6e5358d6b17b53bde5348ef69b9729a46e54abb957629745ea4ca5994a15ea688cbc11a21330e5e38cc299d71e8c6755031976240c281ec36520793e9652f8fa49afb15746be4b7997062de2855c8f714c642aa7bbc9a31eed3d8e52f8f629af711046bd4a7394e6409a826c1cd2099410653090409a5b13fc6964c3597a630d2605c577181539a65b489fe987f17ec61f4a9b9536199a755c9a11d5534c66428cfc9fbb3f747094f6b97060ee47b54b0593e6331c7c1857b154a2c126c3c39714512b4e6b58ad2947314447624fe5851e053c7f5ce571fbb29b478d4f99973e3e626b5ca6d1ad63f745308feb1fca2f0c51c8d8717521e2468b8d310cf6003c7348b2904822e0c60e8ee51875361e6c38fe515fa2aac5878c8119ca2a9c834828f1e36395a555cd8715563e245218c8113e633cc5229013194935ae30d8fdc954f2a9c6b58fb91a953f765368fdc948b2bf45228fc29d8b248c76250a79686429a809ca331f71307652f8feb1fca2f0c5d48789183a3ca27f5cfeb14da3f727f5c61b15fa3fac8098c15202a40ec5309013182a40544ef8b631fd63f7c7f28bc3162a003c65a8977183e2a5c54a89b11a5e34d4305883917d23ed44ef8b63211232044f98cd3200204ec76f5089955642247a489f315322fec6528c0115d6007c7df4fdf9fbe35244ef8b63211232047f3813b0a623b4a7efcce51fbd40ee5878c8120763ccc4f98cd3200204ec5b189df20923f945e18a97152a200478d8b2d17d234d42008c1715b13cce7998c9f1ad2386c0ee856d18bd40ee5878c811a963f9457e8aa71cae053c6728d6a961f2bf45228ebb161e395a824cd4913e6334c298904920013f7e7a48bfb027627fa60acaab19e632945fd89f31fd63f945e18a331fe23ee45758a611a2e25dc60f8c1515b63f7a809cfeb1b0e290c7f28bc314be2c544bb8c1f14be2aac6798ca517f627cc60a8a990e5230047dc8fb720253fc6654873b0d7e3fc2682ca091a0932466578ca0a1133f9457e8a45211130265398c08a13329cc84c4d6b992235aa68fcd1f20753ed65398fb495db29cc3088aed1f1e3aba577ca7315dd3c267848f389cb3347c72c4b079a3e) (ReplayFast.packedGroup 6 0x2a2c5318e4f0932016475082d918ea3c546038eb914da3ee470a8bf1114e2a345e18a7b1eea389c0418e5705962e847658d3ea10f421c72b80e901063dd62ea8f750f22370a6a4c9f31466337a7dcca9b19bd3036314851118a2303468b4bfb94c6393a75cca6d1d71361e5c48e24a08315cc8204a0f95da283c6c34e8399a626945a08981122a12d45fc8a0b2139334e4f98cd29f8727cc7e14e8b948a277c7344c7d934631f2856c9a310ee368a581c8bb1dcd28fe51f8b031f4642b24ccc8771b2d3a9e0338dea9997332c7944a9998ba10046eb49bf937e3b5a77dcefb1c6d26fe4df8ece9d5b35e45894fb59bc2045c6f14d538e8622ec52f904f1bd225dc2268d531c09347e4f088771fd92a4e5928c071a613dee3128f7a9ab7268c3978c7c94cb19ec46588671ce9379e7a98aa502ae39d2791cab7157e3e7a7ebc08502ae3f5a52dca5b14b2393a6aec9f1162e2a944f98f231ab941ae2b6906b186d29ae5358a651bcd28de5b3801f13f5285e4f88b1695df27c458b497f92fe2c946038aa699e72c941fb8cf29f832c5c6ae8aa513e629746048b051f8232a258bc9f3162e2bbc6698f9f142e286c5658acf1fad36765ae81cd1b393ffe53187291ffd42968528eaf1e26331c1cb8c93146e29b44a18bf5164a26844c282090d4a2b347ae8c1d0e52356c5868b371d5613fc7ed90510696265c4b68d97191e31cc69689c318d233445f08e0919aa319c5ac82371525356e3948a63128626146498c99146e23dc77a8ee702be311470d8a2903de40d45d48ba51a563352622c943130a3112852cf13198e0e5c51b8943164a29b45fa89a1130a2b347ae8c1d214a22ec4cb8a291d56386c6228b0ca14b28dc536894317ea1cbc35288771b2e272c5318acd1e26331c59288a717e233946e18eab17c22c348528d5b174a3bd4773815f206942964a18985072e324c64c90a4988b31a46688a7319a9307659f8b87132e38c2852cc691a56386c6478cd50b222ea442e90a498db28dc5928b0d104611346648de91ab634ac8108cd4961704246f24ab58772298c1cb8c93146e250c5928b3f166e2c3455a83971926250c4c28591175221745398b0b18d2332470d8c8f0f3641cc5f88dc2956b301467a8607174a3bd4773815f206a2f845f88dc29dbf2bcc66f8c6114c62c946038d3107722a9c4d289f31dca27d47ef8397192632646698bbd0c361d0c76f89b1166e03a455a8b371dbe26944f98ee51fbe0e5c6498cd313ea12d40078c6d0d7e30846948f49191e33446188ab3180a307472d86d8956b346466b900d043a02dc59a859705b62ad40748fdf072e324c4fa8b691f6234dc63488c9191d2ad666a8d2b15e22d9421e8ed8956729a467f4c6d9a5e31b276fca610c362b045558af3194a2f3c1a58c73176e2ac46c58ec10dda0c9c29f87611f022aea6bbce1b12863f7c1cb8c9315562bcc6528bcf09b6002c1a58c8f145231cc697838b157e2be46bb4ba393ea3f7c1cb8c9319322ea45d18ede94d32aac5798a749ca32cdc4d284db1cb532560338ff895272be45c58a93192a002433a8cc9182239446f28a6915662ad46218c449f4b15cc5c380b70e863e927a0c9f319a63c247728f411cbd2bf64fa8fdf072e324c64c856d19de320457e4d779d8235da771cfdf072e324c7718c8f1a3d3686359874314be0b2c7004b4393be2d0a72ec4b513e6334c7a48ee517f22dcc505837512aa17841ec86091cba0c043518fb51b413d261ba8af3155632947a4884b1d5a2a6475785e107b23a9c7b489991286136c6d74ea795562bcc6528a991d5e0f647a48ea70e8211ec7458e8313ea3f7c1cb8c93193215b46778c8119be2fec1478fb91de12fee5b3887f1fb228c476c4a9993e63d0c6694f199e3236c27a4caf3155632944f98cd31e920dd42f0887f058e351a7a4cf431d5d3b7e695903893333f7c1cb8c9319ea2662771cbd315e627d47ef83971926326466f8b0d20722c947718d2a95a72f046ad4e359ad638d24c7cd6b131d2cae6b58b2a9c2f35ac70b4ca79ad6329a67acd6b19e927766b589dc9f4735ac7d14d1f9ad6347a5bdcd6b16f535166a28ad29d2b35ac74a49879ad6261a757ceaf15a52aa65548ad2993335ac64c4e299ad638a2690cd6b1a41394e6b58e52955f35ac5574e239ad6388a639cc7315a531ae6b58c6a9c9b35ac7264cd19ad63342634cd6b18d140065c28f9700ce208c6f2499998ea2662844cc3118ea31827daca031a8d3bde77b8e509a5f2aac57987b31f3d36d64058db49a0314fc7c049b1980e30dc3a189b09bdb1dcc753812f13e63c245b38d471bda2dcc1638d009dc735ac4fa8fdf072e324c64c856d19de32847718b429363301c5868b79186d3ffe5c1901f11ee3ffa54ac21d0492309c4e3cc0d19fd312e2478c509a4722bc7604c8b958e172c6454e89826e2b041348bec9f5b27cc7d68cd29dc735ac4fa8fdf072e324c64c856d19de31d46508c310a62323c66850159ad62bcc4fa8fdf072e324c64c856d19de337c6038fa3164a323c2988ca0968729145b18ed29a0f27cc669873b0d7e341a4c6c0831319374e5628bb31ba5420e09b90829e7b29b43038ba517063f2479e4ff9958a2be475e4c6d9ad606b4646897708f22bcc4f98cd319be2aac5608b8d1f3e341c5db903e9cf735ac73d499995e6)) (q (ReplayFast.packedGroup 6 0x3b8c5558af3194a02dc3798eff1d5d3b8e67a89df1dc52a3652289b5182e3da46a48943151a26944fa8fdf072e324c64c8c691a56329c647903909b614c472d813506023aa461b823f13c2367c5038ee09d53186c3598ea8948b29145558af313ee3e7a522cc5d136a250c59b89f51fbe0e5c6498c99096a3da45228d49128627d47ef8397192632642b68cef096a301c7d18ca7164a323c5468c751ca232843518a691eca3e64694904518920dd47864a45948a34cc6348cf51a56323c63a8e51169604d436c8b351e9e33546218f6516b234a41e08dc0948b3da45558af3194a26d44a18c1713ea3f7c1cb8c93186e298430d900d148a31745348cfe948b29145468cd507ee33447578e65191d29167ef839719262aac5798ca513ea31a464783f71d5e39961ec84db1ca223241808e651b5d2cd65558af3194a31cc59b89a51fbe0e5c64989f5096a0c545218ab11a522cd472d8b6d0b2e04d47a78cd51b8233441e08c8e936b352462e89f51fbe0e5c6498c990ada33bc69789b5180e2c9463a8c4b19422a347b48cf4951b29145464cd794c2335a4dacc17136a04dc61b8a6119ad3aa653087431a3126d67b48d2f128626945a08c5d13ea3f7c1cb8c93193215b46778aab15e6329458784b5136a04dc4f08ea91a0e2aac5798ca51286400c58e8eaf13c226944fa81351ae229146d2903b106231a46208dff1aee2cec72d4d0793fe12d45b58fad1a513aa64a189e1200626945a08b0f1b4625b4281903b13fe2d245a68ea8936b26d467a8b6f13c641fc6258ca11a0e34a482290311e863a0c84e8eaf13e635245928c07128628645558af3194a28246398bb70a06276c4ec89f51fbe0e5c6498c9918c2298c1dc85d51c7231a470d8edf213230dc62089411aaa3a8c84d82a1167e2cdc5148ab518da2c3414188391bc941fe6a489431a6627d47ef8397192632642b68cef190210b47958c611c7f40846504b1d9fbe0e5c6498ec320ce2c72754cea91c7d40ee281896d134a2d04587813520fe40ea6d2cc33136e391a4dacc05189716446254eff9286347c8018c369c730a3c578cafd161e3c245788e391182140c4db8eff136a175421e8da5210a3b5271ccaf116de26945a08b0f213a3b5421e89b71c713bfe09780fb1b4a28c476a4e39934a2d0457e8b0f1e1226d471c8eff1c7942666a48a6d1fbe0e5c6498cf518ea2c945fa8ec301d226c2545cd4916f602dc0048fc8952735245494b2b9a92324c5958e1b191e28a46a4828315153a8625a8e5d1a5131c66388c7f159e2b2c2c88baf17123a8453e90991e1e291c6584ea1971240ba638cab7157a2ebc5c48a6318e140be55b8abd170e2ebc53188bb205d31965c48c651a92164463f8ea1175e2e2434085e30afe395453190169d433c3c7b28a4712ae22146588d2098cb0cec7b2895718ca2ebc55e8ab714c631c2632cc651f3d3ae64f88b1695172dec45d8b8721292a1e48a820910023b644e28dbe938f271c66b4a8d96c6277c4ff4f1597223b1a712cb890a2218a47128c510daa34625a5cd4909fe31826cec9e31b39403e59e89a1201d347e68f8c36a07b052c5318b8320e242ac3948b4b20792c7e5d286071e513dee6a48b25180e2e0c7bd8d30963723dc5318ee8947f352451f4d83928629bc7808a711b052a266a48b6713c626fc6a54feb9a9239ea58eccf518e92fe65658acf17fa2fe2554ceaf1a8a2a946524cdf95923002772cc8f19a13f5e7eb8cd294bb297466949f393e63b927f8c9f31fe141168228cd29eb327cc7ac5009a012334a78fc9f31e3d3ff67fe8cd29e873d0c6694c6593e631927d5c9f31f552bc65788cd2946727cc5194c0193e63002676cced19a52fe65fc8cd2943f27cc50f4ca993e632a266dccdb19a5390e4f98e429cbf27cc72f4f219e42334a694cd2919a52bae4f98aea9f1b3e346344d4993e635247f88cde9a9327cc66f8d4914662aa26a4c9f319be2bcc5758d49163a0e5c6498feb19ea2d9c5448bc3122a2fc47db8c01163630c46688e1b067a3b646548ac917fa28bc6da8a2917722c7c2b6851d189210f45d88ac11e2a301c5468a87151629ec53e8eb91d423f445cf8e269fd72a6c66f4a8993e6337c5448a3315512a2666f8d49163a0e5c6498a89153633d26dacb771b692a264f98a8919be2bcc5758fb718023c546038493051e053c75c8feb148227cc66f8aeb163635246188cd1163e15b46778b1d072e324c5438a8b13ce32441768375191d29067ee8a40951327cc66f8af315d63edc6008b1b1a9230c46688e1b17e22c7c2b68cef122a2c741cb8c931e2a2a248438be1010617844058c8f1452313472b8e591c2a30344f98d4917e2337c5758af3122a2c741cb8c9320622a6c67a4c0d948230346508e33153633d2818cb6713c63b5a626c9f3050617645dc8cdf19522b245fe8bb11a922fc45798915163a0e5c6498b1f0ada2a345438b851536313467a8b5917423b6428e8c48a10f27cc66f8af3114e2fc46548aeb1f6e30045648bfd1eea3c545438a8b14da3c6c84389f319be2bac5b68af304122a1c5459031167e3702843ce57170640c26a4c9f317e2337c5758af3114e32a478a8c07150e2a2c63a8e1515823ae46a48aa91f6e300456483b917fa421c4f98cdf15e62bac6a48aa91f6e300456b8ca915922ff45d78a871582) (ReplayFast.packedGroup 6 0x42542888cab183d3fe6555897f13ca17845aa8b4d13f536e67a18b371b71345e6a48bf11a2e055c35f8d5d168a3e246408ff919b635244a18bf11a2e055c63086bf1aba2d1463a8cf51fe632b46188d2b19ba2aac68b8943136e21dc4d08983130238c45a88be71412429c5218efa9ff33cac43089b5215933764a189f509b60d2c6358b17029604dc41c8c3497cf336c4a1815717e21afc6ae8b451fe62f9c66e8b169a2f26d443b89431342310266ecac9177a29b466e8c751a2e33d418a8cad00ce3e5c7fc8103160631748108dc699bb35244da8aab12862c946308cdd1a9226d45878aa7177a2fc47898b2518c237ac7748e91180e2f0c47b8a2115ae2bb46608d1f17fa3dd45f08e27180a36246498cf5087a278c76a4cdd961a37e47554d179f5a2fc44338aed0d7e35745a28f89194227845b589fe968b2a9c24990309c4f40d45d4885d17122e0c5378baf0f36389c6f08625168940d666490209b1326d45878d49154e3ba447b8aed1e263a445108cc117fa2fc45e18c611eea17545928c07059630dc6c480d117c22a4c68f8ad71bd62e0c1dc89f519aa301435f8d5d206219442f08cf51a5632746568c6b0ea6052c1419095026e3e9a774cd491e263a441dc8a6317063b9c7748eed1dea057c81a8bad1aba2ea46a08bf11bd628846608bfd164a301c549886715da345c6a48cdb136a2c3c5538a9312863fcc63085d5164a301c4fa8bbd0e5e21dc68f8fd9206233546028d2b19ea33746354d17986e1acc68b4cdd93aa32b281acd49161e2fc46308a931e263a445108cc117fa2c94603903517c233743598fc9186d33766a48e9115ae2e0c5d88acb152633746e58b9b171627e46904fc990ce3f226f5cf131d22331c5658a9b19493f26576872f1ee93a464f88fc09423352454986b31422181c5d28bbd164a2e0c5e08da10e8626c433d800f1a822b6c63f8b291c5630ec5298cb0a11b26d455589a5186e42348084ccd9a9226d43038b0316f62e1c45d8a631dd233347488ba5209e057c81a8159196e3a9c7e48b25180e31840f78d45179a37ac53483bd1ec6347c6224ea795f23a9a5dccaeb17722be47fe8c731a172b3c6524fc9962e2f766a48aab12fe181c5818b7b128626141cb8c93193215b463a8a63170e22ec7748e91174a413c0af903502b232dc5f08ccd0cea2f746188cd11f92386c6858bf11892333c7d48b331eb129a66a48b0f1c3634c45d288bb170e298c3038ee9199a3a44581904f02be40d40ac8cb71bd60ef47b18c3700ce07bc5f08c6113e22c5c6a28ccf0e5e21dc2138bf11b852ed6555894300162f3c7ed8e1b192628a46478bb51f492c0e5318b8716053e966a48aab164a301c7898c61170e22ec7d29095152e30da72ecf43166e2da47044f699a92298c5d78ce713b9390e3ec8c9c97f72b045fd4bd7967a2f5a5d9cbb30ca640fa7c6cca91447337c5fe4efd9556274477e8e4f158e38ac51185e31f1a390a5eacd4914e229bc7264a4394862f52772cd491556408c81c8eab186d34be5558d4912862c945868b371c6125fe19e8aaa961f229c5554afd8b7e2aaa66dc27715553d263868aaa9487104c5554fdf819a2aaa553c915155534a630e8aaa9f5b04ec5554f4384122aaa4dac6a515552bce23c8cd699e735245928a9319e6301c8068c3695572aac5798ca5096a2b044da82c91e863abc7d68d29154e3f7c5218f4917da2b7c66d4fdf9a9227d47ef8397192632642b68cef19023aec7098afd161e25fc4fa8fdf072e324c63a8c311a5e3b924bfc97f1aea27d47ef839719263da46688d2f191d3da66a48b25180e2a4c5538f6915562bcc6528f431d5e27d47ef8397192639744da82c9158233545348d2f17da323c7cf8adf18d2308c66d8c371d86278c5784aa79a9212d47d68d291ed22fc45558af3194a3d0c7578fdf072e324c4fa81370c362a9c6a4861b026e12d47d68d291ed22fc45558af3194a3d0c75789f51fbe0e5c6498c990ada33bc6408ebb1c2633446958c8f1d420dd42f084db1bda250c5448d82954f408c6188c3718ea3b0c5538b411ede3eb45558af3194a3d0c75784db1d413dbe6478c6916de2d9c4f18f6f1dad39765558af3194a39747a18eae9487290c5558af3194a3a840c78ab118e539766a484b51f5a34a47b48fdf072e324c4fa8d2f1cba12d47d68d2903b232ba72ecc69194e323c55384db1cb934be4da82c915822aac5798d2f1d123f0c7cf8ad70b963af27b7c4751ede2bc47a04f6f88ea04bc5878f6e936b352473d8d4918ba27d47ef8397192632642b68cef19023aec4da8a45151a2acc6a489f51fbe0e5c6498c99151a26d460b8c5d1d523c244fa8fdf072e324c64c856d19de38fa784cb25180e30dc7848a691752310a784ccd519a2323c7848f691a552ace58690391cae2c946688ca1191e2acc5348c43186e2e8c784c943134a2d045878f0916de41fc4f18cbb0c7e1a644a08ea31df23a045a68d7317ee282c72f4a8d948a26d44a18c17151a2d3459d8de91d523da46a48bc71fbe0e5c64990151fbe0e5c64989e12006419c6478531141a391c7695067a0062aac5798ca513ea31a48338f431d5d405661b8ca7202a2d0a6f4cd4912862cf459f8bc713ea3f7c1cb8c93193215b46778c811d762c3481c8e571e562c946688a6318ea386c51488bb1bd2)))) (q (q (q (ReplayFast.packedGroup 6 0x42cc5308c21154e3a2c5e590b318d2385c51f898519a231143a18bc31d9a277c7b48cd4984330845e48e17130a334451f8c69216640ac10e8cd513be30e4826502ba166298470b8e8b18d228fc4c28cd10e862f34700867b1cd640ac4dc8f85186231d2815cae31d953a2e5558d491d1642cc6348e17147e26146688c452056274455e8a8f16822dbc4d28c83184a33544ef8e3b141623041488503155a40e480d8bc30e861acc70081ad0cf635ec2448be11ce62f9476788cb10ce2b52767cb0f1d9e14743228f8d1b763aba80dd01b1d9f2a9c4ef8bf11d9d30965e18a8f184a350c81c4c839a9231a470b90b3147e26146688c45205627447458abd190626044ef89dd19a926065538aab134a2d044c1898116de38ec5fb8ed71d9a28940e68a1f136e38da745d0b318d2385c51f898519a231148158a8f18ce3a2c6108bc5207239a466a8c290c3631e2734cfad1cd12f1616590b298433eb470b90b318d228fc4c28cd11d16319c3a18e01001e30845e28e17147e42048594bc5a07230a466a8e6993be39a2614cb9f1851350e6a4880118c230c463a502ba05642cc70b8a3f0e8626146688d431d5e2f141708e04978b3eb46348e17147e26146688bc50b2233544ef8ed09c0b2ef41128a6118fe19ec61c8cf29a873eb45538d432166385c51f8743130a33446348a610c3638147d68743178a16445258cd5184e277c33d8cc518fe33b45cb8ff1194938161128c7f0cf6309c702821d0d662f0c66a90391cba277c72288b915f53e365fc8f8d1949413635990391f0a2cdc8264d43a166385c51f8743130a33446348c670616089463f867b184e3a2e7d6821d0d66335481c89df1cd142063598da117064204007502b9c2e26146688a3f18d242cc8158b6516c640e470c8cd4a05742cc6348e17130a334451f8baf1a921d0c8158cd513be3e2c6188c7518c23a2c0e6903918ce36841858d42988b2d945b190391c3233527c5caa71f153a2e8158e8b19a931a670b898518d22aac6a48f432166298470b89a5147e1d0c4c28cd120aa02dc66a8c4520722cdc5568b69179e30c463a8c611a6e2f847d18aa5072e186c702867b12ee003c63f904f196a32c44cb8a57149637527d1ce17216628fc05b8a611f46350430d900c9f47055c0428e2a988b28446188c74a16742cc70b8985188a352470b8fa3186e2ffc4c28cd121122a9c6a489b515562ffc70b8fa3186e278c5b789a1130a334451f8b4121662e24810868114da2ebc531905b1a9226d470b8a3f216640844c28cd11f4630dc5ff89e30d0229b45d78b8914c6405c2c88fff16ce2d7484f8c7d1d5e32947f88cec96bb26d45538d491556336c5b38b4d169e385c51f90b3204233245a0898519a23e8c61b89a117fe278c65d868116ba2f845d78b8914c6405c2c88fff16de26045e08c831daa3a743058125197a30c463a8c6119663bf44da8cdb161e140c4608d9b141e272c6de4efd9c76274477e8e4f1d5e283c5638ca5144e300282dcecd213e366c2818e3b13a2416a844ccd51cc64222622cc690c0e31125aecd491c2e28fc859902119921e6c42e8ba91f4630dc4f18bff14da35245538e17130a334451f8b831bc218946338b5d20363b3274ecaa71d9a3b545b38ced1d5e0c442868f2097ff35245e18e171f4630dc4c28cd1188a31a42168c61186231d2622ce17147e42cc5e68c451a92385c7d1898519a228fc8598c3117fe31d40b2908d17e92ffe4da8aab174a2ffc0048e9d186e27844d08b4120462d245a68b5f1c62319c4b682910616365471d8bbb212d408e7d68d8d186d42ce6a489b51e862aac70b89851f46334461b90391dca2cdc6188c75169642cc6a48e17130a33446188c7513723182859cbf5159a25b46348d97138638245b68f589c2f385c64090b31a923aec8118e1315fe3342676caeb19da2bac5108d0b1ff933b66768acb19492dce6a489af14693b063d98ac10b963b0429f8c93072e27dc09b8b73161e3d2457a87b3207e0c9c56085cb1d8214fc06086ed160e208c75f8c93072e04dc5f88ac914421afc4338adb1aba2bb42908bed17d633046a48137058e3e045f68abb15ea2fac3b0872714b227ac5f0880b183e32b4535898693d725fc5878f490a42351c6dd89fd112e3642660cbfd198227ac4f789b31b222f845e88dce96e73f0456f8bec946f25fc5b98a369437314452b8d34942f15b46778d1698df0c541648c5d0b2231426e6c97f1a8e37345f08b5b18dd345e6a48c611902328451a8c371a2e27dc50b4d1798462c5a552caa51d71332e42e8ba9199641ba7fcccdb15562c3c5f88877128626844fa8b451fe63edc6dc8ff91a2e286c78989b318ea2f846188fd71a563e2467a8c6b190232b409b8f3519ba052c5218c3514122c5a68bccdb155635244a18bf11ff23edc7f98b4513ea331c5828f9115b62b5c68b8cc113c22ff40ab8b511f1232fc66d8b0f12863fcc43b89f50e5e3dd42ea8fd917c219447138c9918d6324c656814b026e0a0c6178c9d10461d4c7d34e279a56389c66a4cbf98c231d46508c3119ea40846958cad0d0232fc6354b5199b635245878d1713c2278c56b8adb15922b2c5f8894310ee27d40ab86bf1f1235746408ff31b723cac79a9039161a1cbc6048d2b164a32a464c8ca117fa32b47ba85d51fb22e1c63581370506) (ReplayFast.packedGroup 6 0x250c59b8d371f0930865368c20946f3abc5768be1107204940ac8c8f19da333c51b8375016a3e340b88d469843308470a8e1315262fd45928c07191a30dc5c68a0d191e052c4d88aff193215b44da8e151c262c946038c8d186e2e34549894317ea2bfc64c903115262fd45928c07191a30dc4a18b8d1bf226848088c211c2a384c5fa8b25180e323461b8a93171a2834647860b175a052c4d88b8315fe32642b68c0519ea10b46ce8f77189218941858caaa06333b47a490311a56423466a49b5936a301467a842d1b3a3ddc6248ba10c4a0c2c8388a90936b2a4c4a18b25180e30dc4d089b518823abc5ec88f7207932ae6f0879b02be0c1465589951ba6376467882b5072e2a945574a9198422a4c5fa8b25180e323461b8b8d141a323c0a58b831e26331c7578397152233c4305899520f126c65928c07191a30dc5c68bf51362308470a8e13164a301c5fa8c8d186e2e345f48a9317ee301457f8c990ada33d46ce8c491742052c1b1907115223abc7698cec936328346474bf79526250c5928c0721192e364f189e117193b4e7a48b25180e30dc7699031885a40c45fb801f1f192a465928c07191a30dc5fa89b50e5e301467a89e31d3a27246ad4ed39a563b4c66a4b8b97162b145484e078c960a947034bc1954a3022646ca93184232343a18bc1177a2c944d887291176368433d8c7f1946003c7498e6d17b625dc1dc82cb210239ac5cb8e55165209a439d8ae315ba2b846e288c711d2295c6f94b2998422a4c6d0897717822ef459289b107720b2c840867b18fe1d0c7358b971caa003c5948c1b0af20bc421786b314be311c52a8a5304d2231c7078ae31caa2b1c56d8e48971b33d46024c8d95260b2c23c8bbd17822c943a18da11362420433d8977035a0ee40208c7f1cd632345cb8b8d1ca933de0058cf698432fd45928a9312862c3459b8c21180a33d45b28a871c2a384c57f8c9918662c946038b0d17ea2a4c4a18f27191e2bcc0078cb50cf639ac63f89770e863b2c5498af3035a32340078cb50cf631fc4bb8743164a301c1858cb118d2172c84189889d973b2c54985730e8634e45498a55177e250c70b8def17c226947938aad191e2f3c7104e179c2a384c5498943166e2bfc64c856d180a33d4624880120a13b2e5cb89890b9631a2543cbf1150d2e5e5678ecb172d31a65f08479152615cc7108dd7056a1ecc7294c219c2a384c57f8c9918662a4c4a18b25161a2cdc5fa8b691a6e2a4c4a18f27191e2a4c23c8943134a2ab45e78be10e86388466b8a57056a19ec0078c7f196a32c46a687b31a4130ce5928b0d17ea301c5498943186e30cc5668c209d172c946038c371526250c5868b4b17be25b46cb4e218ae611e47108af29bdf2cdc5b48dee9e932dac5b38c209d5b29c45378eac9a5321fc6a34d09967a3422834d00f1e4e41a24bfc56d19de3202684c3fb1a112c3e35f873b1f8131560868f8118aa34d278ccb3d16ee36da691caf91a453f7e3d98cb694bb2a9454d8157010a29746044d1f862a32da79ac157010a3952831cb1720c63572553c943091e2614635856d19de320442e821d1dca2a9c2478c8f19260e5c5528943043a2614635856d19de320442e8f3515363022553cd2b134a39864a18ebb10ba260c7188b4d166e398450a8f2aa1071b7c8414f359e6a2dcc5ef8c36950f2a1c5554d9d954e3672807d00f155526d64da8d1e9f5b3eb47ef8f189eeb2c3c7ba5031954e40c24dfcaa7137d36d64bf8db4933326d44cc50ad936a42b25bfcd4918c1333e6678e1a94ef352453b4e7b9a9239ea601cd49180526364bf898c9a9735246a54d6b9a923182778cd491de133965878ce49fe742cc54b8aaaa14f429c5554fbf9f7e2aaa556caad1555336e66d8ff2987f30fc555499b93362aaa682cd05155538d66a48e34971b35246b58b8c9f7b35247de5011a0222aaa50acaa7136a28527a7cfad1e9d302e6058aaa959b2b345554fa99f522aaa7a1cf4316fd3dde4da8f76941b26d45064bdf9d562aaa51acd49146932ee4da8cbaa0a33d0c82849e593ca2aaa793cfdb155537e64da8df89f632a9c7d84fed936a3fb27e8caa71fa13ede7db8aaa96f735245bd4fc59e863f12696cd2d15553f2e7e58aaa9d2b352474a49879a92261a718ce3115553d767ae8aaa9de73bcc5554f619ec22aaa514ca291c352fde5538bf69e0f35247834bf59a922fd24c4c9891e4d38a66a48e289a4335246904e539a92394a557cd49155d388e6a48e2299e333c470d4c8f991e42ca726cd491c992c966a48b249d77352475d4f2b9a923caa69bcf431a6d38ee71d8aaa988326d462049ff9f5a27fa6c6cfad1b1927ee4bf89fa9aff25fc6bf49c1954e2702662cfad1989342666d8d0894572c3c5154afd95fa2f7a704cf431c113b665538ed89dab2a9c76a4ed39f5a3b4a6f7cf431bdd35be6948d6e9a8f25fc6a34dc99a52372267bccdb19ed370e5878dc29ac73d0c6b14dbf9e8636fa6decb0f1b7936ee5878dba9b6f336c6db4db39fbe36ca6d8cfdf1b6136be7ef8dae9b5b3f7c6d64da99e9236a26d3cb0f1b4d368e4da8da29b2f26d46cb4d939e92364a6c8cf491b21315e7ef8c5695872b0c65b4cfd96e633f265bc9f1162d2a563a18a949d4f32dc7534b4f99b62d3c5a68cf6984334ac66a4d5b936a356a70dce1b2167)) (q (ReplayFast.packedGroup 6 0x2ee47d290b2a0833e0c8208a5d072d410654989431e4e26945928c07186e3e0c05b8c93191e41044bb904f1452002c5564c3381d230ca7c1cb251526250c7c18b0d166e26947188b251f062c345498943166e30846498397180e2f3c1a5896d162e2b1470a906316da308c61b8b7f1696365c4e18e089c2b308464983971c2a384c5498943164a318457f8f83161a3c9c6358b371e262a946048cd51a56302c7c28b651c1235ac4e28a651db23c7c5764cd59842324c1cb8b251f062c347898cc7154a302466a8f4f16d229945768a7f01063fc46764a65964a301c61b861b14c230846498397154a29946794a7f9526250c59b8d371ad538063a18e009f073c4c6108c93072e331c7c18ced154a3fc46044f839842324c1cb8f131f0629fc5768aa51526250c8138cdb160a32b45c28be9176d2e166108a931286324c1cb8a7f15da336c6568b851e26331c55290271f1a0b1c43f89a5164a301c6bf8d4717c2194464e891d1f6a3084649839714fe2bb47898aa5204e331c7c88ba91b113ed67da8c211526250c649839714fe2bb466d8cad170a3c4c5529027160a3e0c0af8c111bc93ed66f18fb5178630dc71889991ad6272c6724bb7970a2edc2ec8f97200209fc41181591d4d37965db85d900ce379253fcc2119260e5c5528f1314663022630cc2119260e5c6308cb696371ca458d4c33954a409c0418f8d10fe3dd2630cc2118c230cc649839707ee2bb4549857317863c4c6638943164a11e46b58a7f14f60b2c5868b371a6632b40058cdb08ca03c46768b4f19f236fc31a8e429a672b1457c8b071a6530ce6b58c2119260e5c63085cb158a2c946038c37026e3c4c6638a9314fe29ec6198ce91526250c7898fcb1fe634cc6564ce9961a33a447b8ced1ff22bb2630c1371e2630846498397198e2a946048a9312862c9456285cb186631846a6896d0372375453185cb158a3c4c6498397198e2a946048b25180e2a4c4a18bdf186e2ecc7ed8cad170e22ec57c8b0321263a6474f8e071ddd375658689d519d232b46768bd719b62f845768dd514aa42aa6a6c5cb1ad63c4c6498397198e2a946048a9312862c946a68be10f6634d45e8810d0ea62bd464e80731b52280457e87d913862c346c989d50c16225c3808bd7195936a60398be11b5236444e189bd112e2bf46de80b515da119c6764d4d8b9635345494bb38b96194c5d98d35035a29447014fdb99da0a645eb4c619526250c169904f1f9632b2619ca6d18422c946038a931286123c2b9814b1eba30dc5868c33195a2be48598d49155622ec5c38e151c263184549894315fe3c4c7ed8eab152e31ac5e790949a9b1ecc6a64d3395f222bc84a4c21984234cc59289a11d5e2c345fa8b25184234cc4d08eaf161a3c4c6638397180e2a4c4a18faf186e2f7c6b58bcf0696002c7f98c7314522e1c45d8af921292fd65fa8c8e9d5f3abc7898cc7072e2f1c5928c071526386461b8bd3191e2a4c5928c071c3230dc5318b8920421a045d790171ad61cbc7bd89991ce2114c6784d11850604dc6884bd395262f4c8528aaa9343308454985911342323c5498943164a3ffc7938b0c9343308454985911e2634cc6638397164a301c4a18faf186e26847ff8d6b1d162c3469784ff1fe6270c1a5800b1046358c6398a2917c22e1c7974d3398422c946998f611526250c7728c211c2a384c549848f1a6621244a18b3715fe32645928c071a5a30847d78a929a5b30dc6058b4b17be2dfc6958bcf12da34b48288be118ce16442888b9f19853b967938c8e9ec32c3454985911ffd2fd65498f2712853ebe3a18fae9a6734cc6108a9312862c945fa8e190e863ebc5868f27191d2fd66108e151c262a4c2c88a6d17ea250c57f8c99164a301c61b88771ec234ac7728bf1152629b45c1887717ea1cbc4a189a513322a4c8108cc90f3621745d4872f1286270c4e489cb19ca370c7188be1168e2d346f0862518ce37245028d6e9dcb2c347728f271b7234b45e78c8f19da2f842478bab102204dc6614f618e5e278c7b08d5b1f1a27241888ed49f5f16445308faf172208742c88e3515e534ce6108e151c262bfc64c8d331a562c9460389b914fa27946478c3717ea2a4c4a18591203e30844dc8a7d13ca323c57683971526250c3408cc90206332c5c48baf14c61a0480b8a93175214447ce8e5519163d4a665cdc71f96413c514501fa03e36ac5868c67166e13fc8284f7b97062ea45318baf17122a4c4a18f7b13aa332c77a8ef714522f845f18b5b167a33da4f2ca7d15da0e5c5498943164a301c61b900f14522fd45608f2713ca136c11f8b0d16aa2ea442e903520de2c0c62e8bc30592365c2298cf106123e045f483151336351253eca9312862c9470c8b0d14fa164452f821d175e38d45794a7d9e4e323a71acb8912ee405c71a49b993722dfa699cc2114da2c946038a931a662f8453e8be1191a2e346844a7d986e38646464d3395da0e5c5928c07152634cc70c8c3713c62e345c48a93175221748378681175e2c946038bf5199629f480b8a0d1eee323c7388cf09a672c946038a9312862c346998f27186e323c53084790a22271a5c6c42d1ad534265f08a9312862bb41cb8a371452002c6848b25180e35ac70c8c3713c6403c6478f8d0c1610f474e4f85964a2c344008f84991b2c945868b651526) (ReplayFast.packedGroup 6 0x323e6498c8e990b32144d58d749893312463a4a1399263c4c57f8c990ada33bc6504db199262bfc64c856d1b6233bc6404acf99522b3c5098bfc9357324c4d54c85990a324e649899194ba0e5a618cc3118e926ae4d5856d132232624d5c9ab19de32024d5c9ab13063bc2642cc851a92263a52ecbf114ba40245768f4913da27a46ae8b0f13ee3ae26aecd5d1ff227f458b89f7196d2c5e58b8abf195a2ddc4058db7169a27ea55fcc75157e3f7c4d789f5193233d42b68b4519de04dc2e58c8119fa2dcc61b85731a2e2d9c4ef81d9198a28146e649fd93d227b44fe89f5191e31ac656856d10163c646778c811e0d3fe64fe89f51ff233bc2b68c6b1fbe326465b813715822be46918d011d813fe67a489af20122bb46408f0719fa2dcc7fc8c371a2e341458b81d915f2019c6578c750c362b0452e89fd186227d467a8d2b18d63f7c2b98c551d813d267a48d1f17122f045528ff11aba40245769027160a331c7c68bd915b62b5c5618bb114ba2fc44fe89f51fa232046778f890ada2d9c5a28c9918d604dc6da8cad050628c44fe89f5190233bc2b68c6b1a3e0a3c5db848f196e35244fa8c6f026e186c635906a98df31bc18a8ac5178e27d45f68adf1d22285c63585cb19161a041698a1a94633b6428e8a311646370c6728b9f1f322f8462786811532296c5538e4c9fa33d2468f8bc717822a947f88d5d20122bb48138b05198e3e3456d8a5d17e227f44fa8fd1193231ac6018ff9215a2a9457690271f1a352c6198f751b62202c6884db588ca202c6da8a2d1b75344665689231d8a2ea46884fd198ea3574618856d1a5633bc5b38b451fa23b6421e8a171a953f461478d171a953d267898c75154a2f047f88d5d20122bb48138b0515b629745f88c311e922a945e08ff11aba40245769027160a2b6c56b8ac3198e3e3452e8bf113fa27d464c8c6b1fbe3f446408c9b1f122dac4ef8fb1168a3e2c4df814f179614745178b231b6a32b41418bb7207e2c1c78d824f212a0de45c98fb29fa33c4c5e08ff11aba40245768a5d17e2300c7fc8b451f12328485689e09e9315b46958f4919de2d147e88c81051e053c51a8f2b1a9630dc3a18b78976f053c5db8f1b14ee404c2268c2f1fc92ede60a8bb7196d42b63978d4a93c327848564c0393fa27d46358fdf154a2f047f88d5d20122bb48138b05198e04dc6018c33146a352c61b8cd712ee322c65b4c0393fa27d463581371d76384c7ef8c9917822a947f88d5d20122bb48138b05198e3e345ec8adb15ae2b0c5f8903f180636c475682ed1bae32b4232880b145636ec5e187271afa2bd26ebc283185e20e46098dd6a07f27f44fa8c6b026e3f7c64c8aa517823fc46ae900915da409c5828adb15ae2b0c4a18cdb195a0a0c5838823185e395c61b857318aa3b0465b4b07960e32da5eccadb15ae2b0c7f88d5d20122bb452e8bf117b2148481f8aed0a4227f429f8f811aba2a94576902719be25b4401850303ce39bc60d853f18220b2462e8c5315da21dc5ec89fd13ea3fac6408cef1f1215b45b38c9918d6305c7ef8c8b186e2c5c5ba8ef3056e326c51c8f991fca2c8c28e8ed89fd73c4c4b68503182231744fe89f51fd63aec709896d100639e462e8aed10ee2f6460b8e7715da250c66d8cad14da31d478989fd186227d45818bc31b8e30bc8108c6b0ada34ac7a48fd09fd73264647856d1fbe322c6778b1716ea3bcc15b8ca118963faa7c0caf5191e3f7c6458cb6a07f40fc7c08c751e2627f461889f517d2347c7ef8c6b0ada34ac7a48cef1fa2328426189df1a8e28bc7c5503f93fa2bd46478fdf196e172c81f86ed064e2aec53187609cef300c7564c178b62305c73b8a61013a3d6c68c8e7b1286292c5268cdb1c62231c7078e0b195a2cfc542850120a635b2804d00914662f024feccb714ba27f46ae89f71a523e247e083750bc210e46d98a031a8d3f06576886711963f024fec9f7161d36be6d789fd1b5926b675d8e131286300c4d68d751de203a47e24d299a5232dc4fb8b0e9b633aec60a4d299a5236c4576900914662f026d8c4db1aba0dd42f083d91b5d34a66ae837519022a947838cc71a5232047838a33178134a657685e1204e3e341638d28935b26b47784db39b6610746d84c1996ee10dc4fd4ec793ea32642b68cef19023aea54cca991d8d31d663a8f139e2630645868f83174a2a4c6f38b25180e284461b8b831ad61cbc5698a491bc62f8443b899913962ef2789ca931422379c5928c071f062c345d28c371ad630645c18ad31e262c7c61d8be1123a21dc5de85d5084e333c5528cc71f1a409c7f48cd2977b379c5928c07142230dc6b5872f17e2370a60ccf83161a2a4c4a18de715a6057c1828c1921163d647b5904f1d220e5c66d8a2894232c345088f829bcf379c5de8f83161a2b4c54986b314c238025decf831e262ef41cb8aa518123eac5764bbd99262c345928c07186e3e0c5498943177a323c8078a29216627c457c90411a8942ce53490b2977b2c345498f8315a6250c4ea8f5d1451379e33d8f83126202146f3504192623e0a586cb25161a41046b58a9312862c945868b37177a2d2c5ef8e8b13863d747938e0916da2f3c7c18aa51aba42cc5558a9312863aac7898bb5072e3fc46044bcf872e324c6478a9312860d2c5e78f8317722ed48594bb99452))) (q (q (ReplayFast.packedGroup 5 0x317471482c919163a2473a4e5799ea250c4c28c990ada3ef46778c811942395c67a8bcd14da250c4c28c990ada33bc6408f5d1452302c7938b37186e323c51a848f100241446248dab0d02332462e8e4b1822413c08184011efa371a72bce571e562b3461b4b6f96de33d25e6cbcd19eb33d46988f4f1706181c5bd80090f36166c6188f3d21163d645f88a6316063efc7738a2905da0ee46478ffd16d630627dfca6f14e233d45bd80091a623d3c3038bf11eb2422c5c18e951862298c5818ee714520ee43948fbf1c5e3ff46008bf916d62aa46da8ec710ee384c4d54f4f9e9e3b1c7094f4f99ea2dec6988f4f016e2c0c5148a8b155a2bfc6428db1193215b459c8cf51a6233bc6248c811e86352c0748a9a9eb333d47ac8d309e9f29c45378cf5162630c44fa8c990ada3ef47098c151e9e3c02556ca7114de33d46988b1316f630c44c28c990ada3ef47098c15155a3c9c7ae8a2916562c0c57c8bc3016e1bcc6a289e11e0133d667a894318622bcc6478c3f1eba28a45558ccd1e252aae4a18985193215b47de8af3191e3c9c72b894315e6323c7ae8a291176298c4d28aab09b627e48088fa9186e2e6457c80b7205e34847764f5997de3d627d4c94315e6323c7ae8a291f522d344d28aab09b614c48088fad186e2f8405b8d5295e72bcc4a189d5130a32642b68fbd17e23d6454d8b6b03b23edc6c68fd7186e263472b49d58c0e27545148f5919b62a6a579c943016e2bcc4bb8f591536413c6f84d31994e34c264dcc9b14263aec7094c3193ea32642b68fbd1c2630c467a8ce318ca323a618cc31142634ac5388a6f1cf627e47118e9517162af45bd8e2a97172ebc5318b8b1b0e2adc7144ccd95f23332632c94313ea32642b68fbd19de328463290551e4e136c5398e5720d230dc514823f170e36bc5f08c711f3e2bac1ba85e10036315c52e8cf119d63d4c5628b0a9f3f3e7c7918b0b970e22ec57c8067062a362c5854be395d62f8c45d8a29086e0ccc5eb4ce3975e298c4fa8c990ada33bc67a8ca11712338c34090171e692ae65c48abd15722fb41648c5d1e2a39f2615c51110f230ac8414a95843a2a546118e53184d2a6e4988a9b1551288e5118ca89ca7394c4bb4df199b628a2715c157010a38aa56ecadd15c637c272ac6bf0e763952554caa913ee3d4a756c9e3047e31046a54aad934a0d2c55649ad9e4e23244d64ec799263b1a4d5c9ab1d592cae4c88b2a9e273c4c5778bdc9557264460e8aaa9317324c4c54a5d94ba333a653cc931a92329a67acc9319ea31d2839ca5d20e6386a514c991145135e64d58d789933324c64c4ca199423c4a678c99119e1) (ReplayFast.packedGroup 4 0x278c6204fdd9fba2bfc6bc8eac970729c45378cf513ea32642b68ba917062f543408e9516263b1c6778e1319023c046a589e31b3a3124120905d191e3fb43d38b1b155125fe7ee8aff193225fc6a54d79993225fa4c5ca6f131635e42b68fbd1c25395e72b8943130a32642b68cef1942164442e8c2b19ea395c4a18985193215b46778ca1204216446408cc91ffe278c61b8a3519ea32a419d8d0f14c61a045d489431706261464c856d17e23fc45f18aeb1dea2d9c5e18ed9039a10f46248bfd0c4a2b727ffc943130a32642b68cef1992395c65090210d0216447ff8b89190226945a08e61186e28d45d78b6f19ea2fec4e88e3b141630045118f6b0d7e10f45e18e9c985730ac6474cc9975e33d472b8ca1204233243cd8b8914c61a0480b85911ffe21745d48c8115520f648398c5d13c630dc51a828f17e239547ba8dc31b4e27343048ed916ce3c8262ece5719422ea442e902119921e6c2c88fff155241cc1ec894309b631743408c81134a2d047308c37146a2ebc5b78cf5051e2e245319017194a2fec53a89d1214e38ec63988c1192a36f45148b4f1381398667a8ca1204233243cd8ba91286136c4d28c811cc2403c65d8a291b462f0c79b8f29192628da6d1ccf50f4e124c6d14c2b94c62b046158511026e314455c86810676)) (q (ReplayFast.packedGroup 3 0x2d945ea853f1cf625fc4008a7119ea2b3c6548ac10c362fc476c843d17fa09a45f68315049238a2538ca7114de2ebc5bd898717aa25dc5d48db112fe2c0c3408e9514be27d464c856d19de320455489ad191e11e45608e24960733d45b28a5f05c20fdc3948b03162a3bb45148629167e34dc39c8c8e97532f543408b7b0f36166c5d48d3b05961e241208f3e952b2ebc3a18a5f19ce2a5272bce57193629c467a89f5193215b47118b131d8e262c6778c1513c632045b28d4b1fda200c50a4db19cb236c2711ca6f14e22f543408e2317062b3c4d18ec502e6008c55749a3991e29c467a8b131316268c11f8fdd19ea) (ReplayFast.packedGroup 1 0xb631cae27fc72b89df19e92d8e72b8b6319e9395e72b8c9b1cae250c4c28c990ada2a546778ca09937326c67a8ba91b62))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x20006000000002000040180002000000000000480000020000400400400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x20006000000002000040180002000000000000480000020000400400400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have b128 : plus l z d 128 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 128 = true ↔ _s 63 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 63 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j14.mpr trivial)
  exact peel_all [8,34,46,58,77,103,106,157,175,176,186,205,241,242,257] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b23,b29,b38,b51,b53,b78,b87,b88,b93,b102,b120,b121,b128]) rfl
