import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 679)) (leaf 4309265)) (.fork (.fork (leaf 66527500754985) (leaf 4473285)) (leaf 812149115899509319876720771140))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 4211019)) (leaf 138004616012003)) (.fork (leaf 31339638497305) (leaf 134702322573365)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 762606125262424593148619816980)) (leaf 58384717)) (.fork (leaf 4334095) (leaf 4211015))) (.fork (.fork (.fork (leaf 4456857) (leaf 1247920940039705221737177874552)) (leaf 1143928535577245169356555534414)) (.fork (leaf 101716972740661) (leaf 5014111))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 4309289)) (leaf 96217938911367)) (.fork (.fork (leaf 4292909) (leaf 458677773053)) (leaf 55024167))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 673482905652448238364382052364)) (leaf 42336097181701)) (.fork (leaf 68727597867061) (leaf 4456929)))) (.fork (.fork (.fork (.fork (leaf 66528440279127) (leaf 1163730740281207899548793618518)) (leaf 4530727)) (.fork (leaf 117111747322053) (leaf 1228113899115955196763739390064))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 4268551)) (leaf 54680061)) (.fork (leaf 105015105871919) (leaf 54893079))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 1084492905179650891422031331382)) (leaf 767577834835439090877182820374)) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 4309321)) (leaf 43488321625))) (.fork (.fork (.fork (leaf 846815668756404478836625522710) (leaf 4555237)) (leaf 136905372803301)) (.fork (leaf 4325697) (leaf 58384765)))) (.fork (.fork (.fork (.fork (leaf 123709890961569) (leaf 4358523)) (leaf 105015105675311)) (.fork (leaf 140203907735727) (leaf 47245819920))) (.fork (.fork (.fork (leaf 43756789853) (leaf 121510330736797)) (leaf 106114751766697)) (.fork (leaf 130) (leaf 440556167885))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 673482904471784551806394269704)) (leaf 138005018599603)) (.fork (.fork (leaf 141304224751841) (leaf 4489665)) (leaf 18143888220177))) (.fork (.fork (.fork (leaf 4325757) (leaf 139104664461493)) (leaf 4358453)) (.fork (leaf 58399683) (leaf 1178595087880760525202285363292)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 4522453)) (leaf 4522491)) (.fork (leaf 45636067449) (leaf 54483429))) (.fork (.fork (.fork (leaf 4407791) (leaf 18144022454287)) (leaf 41877512257)) (.fork (leaf 455456154355) (leaf 30239992635415))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 80] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 11] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 4465183)) (leaf 940910596906454227163330347068)) (.fork (.fork (leaf 921101138278652443468940214356) (leaf 4292941)) (leaf 96218610196615))) (.fork (.fork (.fork (leaf 673) (leaf 141303956299993)) (leaf 4407799)) (.fork (leaf 4522497) (leaf 4456897)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 51133264076869)) (leaf 98416693764227)) (.fork (leaf 136905641205941) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 48934106112023)) (leaf 1084509830362490931463398277174)) (.fork (leaf 46734143692805) (leaf 476665144109))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 42280214599)) (leaf 62129453998121)) (.fork (.fork (leaf 623) (leaf 585)) (leaf 125907840344261))) (.fork (.fork (.fork (leaf 4563499) (leaf 135804116164807)) (leaf 139105067163771)) (.fork (leaf 138004481728715) (leaf 886434585716887172541300916262)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 443375084243)) (leaf 4260161)) (.fork (leaf 57105189) (leaf 4276553))) (.fork (.fork (.fork (leaf 4571585) (leaf 53762445)) (leaf 4268551)) (.fork (leaf 665) (leaf 70926889607277))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 42, 122] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 108] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 99, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56628540203047) (leaf 4342045)) (leaf 66526426767385)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 123709085573321)) (leaf 68725718491165))) (.fork (.fork (.fork (leaf 42817151055) (leaf 851768033450251791294591041560)) (leaf 103915996995637)) (.fork (leaf 70927023825015) (leaf 51129237069837)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 109411541508227)) (leaf 4440573)) (.fork (leaf 1049843277800734667185862017064) (leaf 70927023825007))) (.fork (.fork (.fork (leaf 4440523) (leaf 86322064891931)) (leaf 44535523156043)) (.fork (leaf 4325725) (leaf 4440499))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 132506789388489)) (leaf 1015176725534081272640691126410)) (.fork (leaf 106115691372719) (leaf 460288582399))) (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 4407755)) (leaf 70926889394241)) (.fork (leaf 112711552868493) (leaf 26941055115281)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 4489713)) (leaf 4210999)) (.fork (leaf 97318524477487) (leaf 136904835899593))) (.fork (.fork (.fork (leaf 44964896879) (leaf 54843921)) (leaf 57269049)) (.fork (leaf 106114751783085) (leaf 48933972287513))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 60, 12, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 6, 46] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(monoC true 25 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 62127843434569)) (leaf 114912858284177)) (.fork (.fork (leaf 31339772813353) (leaf 633)) (leaf 106115691372703))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 4538849)) (leaf 2431034422976244434814670925645829369170640906)) (.fork (leaf 88521223381137) (leaf 91818415939715)))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 140203773255855)) (leaf 70926889607285)) (.fork (leaf 4522423) (leaf 53746059))) (.fork (.fork (.fork (leaf 54352341) (leaf 138005018534011)) (leaf 4473301)) (.fork (leaf 88521223397517) (leaf 4456911))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 1158785629216065251710269030484)) (leaf 58186665)) (.fork (.fork (leaf 4473317) (leaf 980510172086854270676569718796)) (leaf 742796666782183246296282071052))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 4538831)) (leaf 1049843277800734667185996464168)) (.fork (leaf 76425118900227) (leaf 58384657)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 56154801)) (leaf 136904835801289)) (.fork (leaf 1079557465668652625655670014100) (leaf 757673105447744466510940487698))) (.fork (.fork (.fork (leaf 139105067229307) (leaf 118211393151111)) (leaf 831958574674898568059919368264)) (.fork (leaf 85214231748619) (leaf 226))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (leavePort h 12 (sub (by decide)) [14, 15, 9, 5, 29, 45, 78, 79, 73, 69, 93, 109] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 48, 56, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 4555249)) (leaf 114912724033613)) (.fork (.fork (leaf 130307497500845) (leaf 4260113)) (leaf 827006209390692394298373619726))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 625)) (leaf 111610833232003)) (.fork (leaf 4309329) (leaf 470624609051)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 50064736314)) (leaf 45501833335)) (.fork (leaf 48051224604) (leaf 132505178579089))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 53332287234073)) (leaf 136903762026697)) (.fork (leaf 4243835) (leaf 827006209981051255601953849358))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 4456951)) (leaf 68725718556749)) (.fork (.fork (leaf 4227437) (leaf 841863304062557166928214392852)) (leaf 141304358969537))) (.fork (.fork (.fork (leaf 55450203) (leaf 99509359386645)) (leaf 911196409186092209084383756336)) (.fork (leaf 132506789388457) (leaf 4334095)))) (.fork (.fork (.fork (.fork (leaf 53332555800661) (leaf 66524279136309)) (leaf 51944013910)) (.fork (leaf 44535523123217) (leaf 478410187567))) (.fork (.fork (.fork (leaf 70926889525313) (leaf 29139004465157)) (leaf 35736342700049)) (.fork (leaf 68727329169461) (leaf 911196409186092210184164016176))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 3 (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 118210990497927)) (leaf 24740152582149)) (.fork (.fork (leaf 132503030849709) (leaf 99517815234611)) (leaf 4325657))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 121510330671253)) (leaf 140204578889919)) (.fork (leaf 4456905) (leaf 139105066262651)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 26)) (leaf 35736342749201)) (.fork (leaf 575) (leaf 18144022454295))) (.fork (.fork (.fork (leaf 96214717030447) (leaf 117110136348821)) (leaf 1138976170883411369896696709196)) (.fork (leaf 64327403610181) (leaf 54628696190))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 136904298930391)) (leaf 53778831)) (.fork (.fork (leaf 53330676293661) (leaf 62129722695761)) (leaf 5021748))) (.fork (.fork (.fork (leaf 4358521) (leaf 44535522664463)) (leaf 4596271)) (.fork (leaf 931005867408065628105368862776) (leaf 24740957921293)))) (.fork (.fork (.fork (.fork (leaf 106115691389089) (leaf 4489633)) (leaf 4391289)) (.fork (leaf 35737416622125) (leaf 4227345))) (.fork (.fork (.fork (leaf 4342109) (leaf 123705863938201)) (leaf 56630151028807)) (.fork (leaf 473846227747) (leaf 128108474425541))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 74] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 34, 58] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 40] (by decide)) (by decide +kernel))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 80] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 29139004497941)) (leaf 812149115899509316028228730888)) (.fork (.fork (leaf 4276601) (leaf 1262776220732490710621275799678)) (leaf 132507191861423))) (.fork (.fork (.fork (leaf 4506097) (leaf 4292891)) (leaf 4571547)) (.fork (leaf 95117218521101) (leaf 139104127590573)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 57072417)) (leaf 35737953542169)) (.fork (leaf 140204578660475) (leaf 42414448713))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 46173003905)) (leaf 125909315919971)) (.fork (leaf 70926084153425) (leaf 1134023806189564056888371396682))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 95118293082253)) (leaf 54876693)) (.fork (leaf 4489679) (leaf 66528440164439))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 46734412161093)) (leaf 136901614280857)) (.fork (leaf 473577759523) (leaf 119311039013061)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 4374835)) (leaf 141304224555201)) (.fork (leaf 693292364427837485998026178580) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 4424109) (leaf 58384705)) (leaf 119311441764553)) (.fork (leaf 69826572574767) (leaf 70926084087873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [52, 64, 40] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 96216999387271)) (leaf 54532587)) (.fork (.fork (leaf 53332690051161) (leaf 135805726941411)) (leaf 56351433))) (.fork (.fork (.fork (leaf 4276485) (leaf 14844950634499)) (leaf 673482905652376172523805573128)) (.fork (leaf 69827109511271) (leaf 39192829977)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 4506059)) (leaf 140204578857083)) (.fork (leaf 4276505) (leaf 43085619283))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 72018481422339)) (leaf 74225826193411)) (.fork (leaf 4210975) (leaf 113810124955783))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 137997233135739)) (leaf 4407759)) (.fork (.fork (leaf 4276503) (leaf 657)) (leaf 58384727))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 123709622460577)) (leaf 4391251)) (.fork (leaf 141303956250817) (leaf 132506252353743)))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 57730333745221)) (leaf 136904298930377)) (.fork (leaf 50601672770) (leaf 4260185))) (.fork (.fork (.fork (leaf 4571561) (leaf 135804250415303)) (leaf 132505178595473)) (.fork (leaf 4432411) (leaf 1247918824308831417896466317432))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩,(monoC true 10 6 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 103] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(endC h 42 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [108, 104, 80] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 52] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 66524816023605)) (leaf 4571527)) (.fork (.fork (leaf 69826438291535) (leaf 87421711769627)) (leaf 440690401997))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 454113813233)) (leaf 101717107974313)) (.fork (leaf 4358441) (leaf 1138976170883411369896294056012)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 124807791796355)) (leaf 123710025179351)) (.fork (leaf 464852542219) (leaf 133606032564323))) (.fork (.fork (.fork (leaf 53926305) (leaf 4260209)) (leaf 1267728283084220674327277207680)) (.fork (leaf 841863304062539150880236142612) (leaf 4538829))))) (.fork (.fork (.fork (.fork (.fork (leaf 4588023) (leaf 931005867666333557035696324664)) (leaf 57645927)) (.fork (.fork (leaf 123709622509781) (leaf 95115071037483)) (leaf 4227441))) (.fork (.fork (.fork (leaf 56630687899719) (leaf 4571571)) (leaf 91819355463811)) (.fork (leaf 70927023611969) (leaf 53188935)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 807196750615330164414538596358)) (leaf 4358525)) (.fork (leaf 443643552467) (leaf 931005867666333557036501631032))) (.fork (.fork (.fork (leaf 643768717489364360317315907589) (leaf 51132458688581)) (leaf 110510650499207)) (.fork (leaf 35737953558581) (leaf 4407687))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 43, 3, 99] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 945862961526514563876414799934)) (leaf 4309317)) (.fork (.fork (leaf 88521357598865) (leaf 4276569)) (leaf 141304358985919))) (.fork (.fork (.fork (leaf 4571533) (leaf 4440571)) (leaf 105015105904687)) (.fork (leaf 136904298930329) (leaf 4424081)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 1049828770395719859609753681960)) (leaf 139103322218701)) (.fork (leaf 4473267) (leaf 99513654485043))) (.fork (.fork (.fork (leaf 48934106603593) (leaf 65427854876743)) (leaf 123710025162911)) (.fork (leaf 55073325) (leaf 96210421866511))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 92919001391241)) (leaf 457066963705)) (.fork (.fork (leaf 92918464454791) (leaf 138003542139035)) (leaf 117110136316053))) (.fork (.fork (.fork (leaf 4260137) (leaf 48933166964805)) (leaf 1153833264669796396540917596242)) (.fork (leaf 105015642808479) (leaf 4440549)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 62127843434573)) (leaf 4276521)) (.fork (leaf 66526426865689) (leaf 4571545))) (.fork (.fork (.fork (leaf 4538769) (leaf 69827109511223)) (leaf 1119161876109595754168954421316)) (.fork (leaf 4440461) (leaf 65428391780451))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 4309323)) (leaf 35737416605737)) (.fork (.fork (leaf 54663675) (leaf 127005338427527)) (leaf 52228882915351))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 62126769446957)) (leaf 99513654485013)) (.fork (leaf 52212482138) (leaf 62129856700463)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 35736342749209)) (leaf 693292364427837485998026178568)) (.fork (leaf 44) (leaf 66528037642343))) (.fork (.fork (.fork (leaf 59930162520133) (leaf 106115557138605)) (leaf 87421577486363)) (.fork (leaf 4276533) (leaf 38521659407))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 101717107974297)) (leaf 46732801122309)) (.fork (leaf 113811198697607) (leaf 123709890961617))) (.fork (.fork (.fork (leaf 4407727) (leaf 56875785)) (leaf 132506789159081)) (.fork (leaf 131405532717255) (leaf 950815326183454880137596502112)))) (.fork (.fork (.fork (.fork (leaf 802244386511814693861076803650) (leaf 97318390276241)) (leaf 822024830477183337389646970892)) (.fork (leaf 96214716899371) (leaf 106115288703145))) (.fork (.fork (.fork (leaf 4489613) (leaf 137997098901595)) (leaf 141304224751809)) (.fork (leaf 123709622493385) (leaf 26941189365801))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 119] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 50, 98] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 4571565)) (leaf 138004481663099)) (.fork (.fork (leaf 53565813) (leaf 437468783299)) (leaf 54335955))) (.fork (.fork (.fork (leaf 460020114175) (leaf 123709085556937)) (leaf 114912858317001)) (.fork (leaf 132503030833297) (leaf 70926084186217)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 47830836387863)) (leaf 57731273482279)) (.fork (leaf 4587981) (leaf 138005152948451))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 4587987)) (leaf 57731273269289)) (.fork (leaf 4424129) (leaf 1242968575345848894931856703606))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 4358503)) (leaf 141304358985975)) (.fork (.fork (leaf 42334217707533) (leaf 473711993635)) (leaf 68727732084845))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 140204578889967)) (leaf 250)) (.fork (leaf 69826572574823) (leaf 4243757)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 45099130993)) (leaf 45631544647683)) (.fork (leaf 4456839) (leaf 18143888236557))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 643)) (leaf 4407803)) (.fork (leaf 458812007165) (leaf 140204578791547))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(incC true 4 8 3 (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424077) (leaf 132504104607917)) (leaf 822053845287203943693542785036)) (.fork (.fork (leaf 56548065) (leaf 54499815)) (leaf 123705863905425))) (.fork (.fork (.fork (leaf 455724622579) (leaf 92919001325703)) (leaf 56628003282983)) (.fork (leaf 4588027) (leaf 4276531)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 40266702889)) (leaf 1143928535060736335292688089166)) (.fork (leaf 4243795) (leaf 141304224768245))) (.fork (.fork (.fork (leaf 99513654485029) (leaf 62125695688749)) (leaf 1129071441495734758279361364040)) (.fork (leaf 4506001) (leaf 123708011454621))))) (.fork (.fork (.fork (.fork (.fork (leaf 121510599237829) (leaf 70927023743041)) (leaf 52229017165851)) (.fork (.fork (leaf 461496689413) (leaf 4473257)) (leaf 698225385127853240133640929290))) (.fork (.fork (.fork (leaf 42145980485) (leaf 4563499)) (leaf 4489727)) (.fork (leaf 136901614297269) (leaf 57252663)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 438945358537)) (leaf 454248047345)) (.fork (leaf 58022805) (leaf 70926889590897))) (.fork (.fork (.fork (leaf 136905372803241) (leaf 4374849)) (leaf 4391281)) (.fork (leaf 1228113899115955198964373258352) (leaf 4342021))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(monoC true 10 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 58, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 455858856691)) (leaf 69825364418591)) (.fork (.fork (leaf 4325683) (leaf 1129071441495734758279226654792)) (leaf 55827081))) (.fork (.fork (.fork (leaf 4522401) (leaf 114912724066501)) (leaf 70927023743073)) (.fork (leaf 464449839883) (leaf 4522489)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 139105067032699)) (leaf 57088803)) (.fork (leaf 34636696870935) (leaf 56711925))) (.fork (.fork (.fork (leaf 1124119076801887445821395845190) (leaf 69825364418639)) (leaf 106113677910169)) (.fork (leaf 4424105) (leaf 4473271))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 138004750229731)) (leaf 4506061)) (.fork (.fork (leaf 4358513) (leaf 56924943)) (leaf 4473223))) (.fork (.fork (.fork (leaf 4489723) (leaf 30239724216359)) (leaf 452368769771)) (.fork (leaf 4473335) (leaf 41743278143)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 4489645)) (leaf 58384685)) (.fork (leaf 68727060930605) (leaf 133))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 53332555702301)) (leaf 55433817)) (.fork (leaf 66527500755017) (leaf 452637237995))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 63, 15] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129454243881) (leaf 127008962797667)) (leaf 124801482793059)) (.fork (.fork (leaf 130303739125805) (leaf 85218258296859)) (leaf 57731139264581))) (.fork (.fork (.fork (leaf 470893077275) (leaf 4292973)) (leaf 30238650343447)) (.fork (leaf 437334549187) (leaf 4342033)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 131403384938543)) (leaf 439079592649)) (.fork (leaf 4522451) (leaf 66528306044981))) (.fork (.fork (.fork (leaf 4342099) (leaf 443777786579)) (leaf 792339655980340863884071403552)) (.fork (leaf 121506572230797) (leaf 4407707))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 57809787)) (leaf 48934106603603)) (.fork (leaf 100617059377319) (leaf 4235779))) (.fork (.fork (.fork (leaf 4325659) (leaf 55040553)) (leaf 123710025212065)) (.fork (leaf 861672762837928402911926845516) (leaf 812149115899473287231209766920)))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 4243741)) (leaf 4342043)) (.fork (leaf 53823291506) (leaf 442032743119))) (.fork (.fork (.fork (leaf 4440533) (leaf 1158785629363652716749034913876)) (leaf 4243739)) (.fork (leaf 86322065793051) (leaf 62129722662957))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 80] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 62, 110] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 34638307647519)) (leaf 792339658304644129070137081888)) (.fork (.fork (leaf 135805190037703) (leaf 62129454243913)) (leaf 123709622067353))) (.fork (.fork (.fork (leaf 59929625468997) (leaf 87421577420827)) (leaf 461765157637)) (.fork (leaf 128106594902153) (leaf 4227421)))) (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 708149458509379421723259224078)) (leaf 98)) (.fork (leaf 4391295) (leaf 55777923))) (.fork (.fork (.fork (leaf 56367819) (leaf 1049843277800703140339202981928)) (leaf 473980461859)) (.fork (leaf 83022322917507) (leaf 123709890896033))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 132506252353741)) (leaf 54303183)) (.fork (.fork (leaf 4243837) (leaf 106115288703129)) (leaf 1247920940039705221737177612408))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 140200686117047)) (leaf 55056939)) (.fork (leaf 1228113899115946189564484649072) (leaf 732911281978507899821858521096)))) (.fork (.fork (.fork (.fork (leaf 827006209981051255051862458382) (leaf 114912455614661)) (leaf 123705863954577)) (.fork (leaf 61029808365639) (leaf 4555183))) (.fork (.fork (.fork (leaf 122) (leaf 4555261)) (leaf 732911280207620468745741565960)) (.fork (leaf 48934106505241) (leaf 132506252353681))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 54] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 104, 80] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 42951385169)) (leaf 139103053652125)) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 132507057823917)) (leaf 85221614641283))) (.fork (.fork (.fork (leaf 4424189) (leaf 4538773)) (leaf 55958169)) (.fork (leaf 129207986053219) (leaf 70925010083873)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 688339999733990172990103502854)) (leaf 66526426865737)) (.fork (leaf 4440475) (leaf 4358465))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 35736342732825)) (leaf 67626341195803)) (.fork (leaf 4555177) (leaf 29140078338053))))) (.fork (.fork (.fork (.fork (.fork (leaf 831958574674898568059919335440) (leaf 123709085573325)) (leaf 123705863938193)) (.fork (.fork (leaf 62125695672361) (leaf 4456849)) (leaf 121510062301381))) (.fork (.fork (.fork (leaf 51809779796) (leaf 123708011454617)) (leaf 123709890928845)) (.fork (leaf 140204578824383) (leaf 84122371432583)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 53286355050)) (leaf 1158785629363639204299945443412)) (.fork (leaf 69823216672815) (leaf 114912858316945))) (.fork (.fork (.fork (leaf 57056031) (leaf 4506057)) (leaf 767577834835439091427274276886)) (.fork (leaf 635) (leaf 123709890863261))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48, 56, 8, 104] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 24 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 96210421899279)) (leaf 4210967)) (.fork (.fork (leaf 4424177) (leaf 1228113899115955198962762645616)) (leaf 476799378221))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 103915728511021)) (leaf 58383297)) (.fork (leaf 99509359501333) (leaf 55530236715013)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 4473337)) (leaf 40669405231)) (.fork (leaf 57662313) (leaf 4555265))) (.fork (.fork (.fork (leaf 476933612333) (leaf 125908377215173)) (leaf 31339772813337)) (.fork (leaf 123709085196433) (leaf 141304358985967))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 4440541)) (leaf 54494462076)) (.fork (.fork (leaf 767577834835412069279418597398) (leaf 4227381)) (leaf 130307497681093))) (.fork (.fork (.fork (leaf 54696447) (leaf 4342041)) (leaf 95115071070253)) (.fork (leaf 4538777) (leaf 51272843340)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 1143928535577249675704961974350)) (leaf 4588001)) (.fork (leaf 4374789) (leaf 138004481728683))) (.fork (.fork (.fork (leaf 49796268086) (leaf 4440525)) (leaf 4325655)) (.fork (leaf 35738356211759) (leaf 124808731320451))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 98] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1030024147065341137164166103072) (leaf 4424137)) (leaf 141304358772929)) (.fork (.fork (leaf 4489697) (leaf 931005867666333557036501762104)) (leaf 38655893521))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 141304224686305)) (leaf 861672762837928402911926845468)) (.fork (leaf 4391271) (leaf 1129071441200555326253214793800)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 52642485)) (leaf 4587989)) (.fork (leaf 58384725) (leaf 4440517))) (.fork (.fork (.fork (leaf 4538779) (leaf 812149115899509319876720754696)) (leaf 139104127393965)) (.fork (leaf 593) (leaf 51132995575837))))) (.fork (.fork (.fork (.fork (.fork (leaf 65427854876711) (leaf 55974555)) (leaf 464718308107)) (.fork (leaf 70927023349823) (leaf 681))) (.fork (.fork (.fork (leaf 57285435) (leaf 4522395)) (leaf 85218258313243)) (.fork (leaf 53959077) (leaf 4587991)))) (.fork (.fork (.fork (.fork (leaf 57731273482311) (leaf 123705863954585)) (leaf 110512261111943)) (.fork (leaf 4489725) (leaf 55990941))) (.fork (.fork (.fork (leaf 35738356211743) (leaf 132506252353737)) (leaf 1064700371882249584611865968782)) (.fork (leaf 4243763) (leaf 141304358969585))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 96, 16] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 475188568873)) (leaf 72019286728707)) (.fork (.fork (leaf 140202833862871) (leaf 110512261243017)) (leaf 5218911))) (.fork (.fork (.fork (leaf 119310502125765) (leaf 4227369)) (leaf 445254361817)) (.fork (leaf 57613155) (leaf 4587979)))) (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 88521223397525)) (leaf 124808194449539)) (.fork (leaf 647) (leaf 4424141))) (.fork (.fork (.fork (leaf 4587983) (leaf 97318389293101)) (leaf 118211393167559)) (.fork (leaf 56908557) (leaf 62127843418185))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 4391293)) (leaf 4301323)) (.fork (.fork (leaf 453979579121) (leaf 53975463)) (leaf 4538835))) (.fork (.fork (.fork (leaf 4243787) (leaf 58219437)) (leaf 58384743)) (.fork (leaf 18143888236565) (leaf 95119232573485)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 1089462195056333739222426124344)) (leaf 120407194820635)) (.fork (leaf 139103322218653) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 66528037642313)) (leaf 58384669)) (.fork (leaf 48933703852101) (leaf 4243797))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(endC h 50 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 84, 76, 124, 28] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 123708011454623)) (leaf 4309361)) (.fork (.fork (leaf 120407060602907) (leaf 1105924)) (leaf 136905641074869))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 767577834835439091427274276902)) (leaf 53942691)) (.fork (leaf 58384693) (leaf 97318524526737)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 85222151577731)) (leaf 443509318355)) (.fork (leaf 137997233119323) (leaf 58384695))) (.fork (.fork (.fork (leaf 123708011454609) (leaf 141304358904033)) (leaf 4227357)) (.fork (leaf 4555201) (leaf 139104933028021))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 478275953455)) (leaf 99509627953173)) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 4555257)) (leaf 26941189365777))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 141303956119769)) (leaf 4227333)) (.fork (leaf 458543538941) (leaf 822053845287203942044074016780)))) (.fork (.fork (.fork (.fork (leaf 95115071037477) (leaf 140202833862863)) (leaf 87421443301511)) (.fork (leaf 136905775308983) (leaf 131403384971311))) (.fork (.fork (.fork (leaf 57729796874309) (leaf 47380054034)) (leaf 121510062301261)) (.fork (leaf 4342093) (leaf 112706183602245))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(endC h 25 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 52] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 53689057392)) (leaf 4522421)) (.fork (.fork (leaf 67626206978075) (leaf 51129505521691)) (leaf 44535120453701))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 4342039)) (leaf 96214716899343)) (.fork (leaf 120406926319643) (leaf 64327672045637)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 841863304062557166928214507588)) (leaf 911196408632676376074215096368)) (.fork (leaf 4530727) (leaf 4473289))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 4440501)) (leaf 4456945)) (.fork (leaf 4497955) (leaf 55810695))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 4374811)) (leaf 29140078370853)) (.fork (.fork (leaf 121510062301325) (leaf 112705378295877)) (leaf 65424633258007))) (.fork (.fork (.fork (leaf 58384681) (leaf 649)) (leaf 4571537)) (.fork (leaf 62127843385361) (leaf 69825364353055)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 57990033)) (leaf 4260177)) (.fork (leaf 4407767) (leaf 140200551833775))) (.fork (.fork (.fork (leaf 40132468775) (leaf 57629541)) (leaf 4506085)) (.fork (leaf 1059748007188411278803332268172) (leaf 116008879808643))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [46, 34, 58] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 70] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 4292929)) (leaf 139100905971885)) (.fork (.fork (leaf 58384665) (leaf 70926889590881)) (leaf 4489627))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 128107668906181)) (leaf 56892171)) (.fork (leaf 631) (leaf 463107498759)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 4243717)) (leaf 140202833862815)) (.fork (leaf 95115071037453) (leaf 110512261177481))) (.fork (.fork (.fork (leaf 450892194535) (leaf 69823216607263)) (leaf 46440415236)) (.fork (leaf 1223161534459014884902752075886) (leaf 140203907735759))))) (.fork (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 441898509007)) (leaf 132505178546321)) (.fork (leaf 44535388905489) (leaf 4522493))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 133606435217507)) (leaf 671)) (.fork (leaf 99517816021045) (leaf 901291679798411096616602468428)))) (.fork (.fork (.fork (.fork (leaf 123709890928797) (leaf 119311307448473)) (leaf 123709622509769)) (.fork (leaf 127007083520135) (leaf 112711552966797))) (.fork (.fork (.fork (leaf 96210421899303) (leaf 34637770743847)) (leaf 4260225)) (.fork (leaf 132507057627309) (leaf 85218258280459))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 11 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 1143923699357457876775989264462)) (leaf 732911281978543928618877485064)) (.fork (.fork (leaf 42682916941) (leaf 118207768879239)) (leaf 673482905652448238364382052360))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 127008827564131)) (leaf 140200686117039)) (.fork (leaf 4588017) (leaf 134702322065461)))) (.fork (.fork (.fork (.fork (leaf 114912724033677) (leaf 51132727140421)) (leaf 4440531)) (.fork (leaf 457201197817) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 4342101)) (leaf 4440493)) (.fork (leaf 59928820162629) (leaf 54319569))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325721) (leaf 4555259)) (leaf 99517413531813)) (.fork (.fork (leaf 51407077454) (leaf 33538661785629)) (leaf 172))) (.fork (.fork (.fork (leaf 4292893) (leaf 445120127705)) (leaf 4456953)) (.fork (leaf 123709622509721) (leaf 4260217)))) (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 136904835670185)) (leaf 4325661)) (.fork (leaf 99516339658901) (leaf 141303956119745))) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 693292363247137775041065943048)) (leaf 4301323)) (.fork (leaf 70926889525345) (leaf 58384719))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 70] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 54] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 1138976170883411369896697168012)) (leaf 35736342732817)) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 56515293)) (leaf 69826975162423))) (.fork (.fork (.fork (leaf 4538837) (leaf 42334217674757)) (leaf 653)) (.fork (leaf 123709085556881) (leaf 1228113899115955198964373520496)))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 65427989127267)) (leaf 56171187)) (.fork (leaf 99515801968661) (leaf 4374825))) (.fork (.fork (.fork (leaf 65427854778423) (leaf 88521357615247)) (leaf 4358451)) (.fork (leaf 140204713140347) (leaf 66528440148023))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 53331750363153)) (leaf 4407731)) (.fork (.fork (leaf 4210971) (leaf 140204577906811)) (leaf 88521357615255))) (.fork (.fork (.fork (leaf 4588005) (leaf 577)) (leaf 18144022437905)) (.fork (leaf 85214097530891) (leaf 53328528777233)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 118209782145159)) (leaf 4309351)) (.fork (leaf 1143928535577249675705230868558) (leaf 62128917192721))) (.fork (.fork (.fork (leaf 747749031476021552104815771662) (leaf 464584073995)) (leaf 435857973953)) (.fork (leaf 123710025162959) (leaf 53328528793617))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [51, 43, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926084186193) (leaf 693292364427837482149534138376)) (leaf 55401045)) (.fork (.fork (leaf 57465681) (leaf 141303419248833)) (leaf 70927023808625))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 4358445)) (leaf 66526426882133)) (.fork (leaf 4432411) (leaf 451160662759)))) (.fork (.fork (.fork (.fork (leaf 141303956250857) (leaf 58384753)) (leaf 965653078595662189055595044870)) (.fork (leaf 68725718556701) (leaf 136903761928345))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 4243781)) (leaf 53582199)) (.fork (leaf 935920755438411884356153589818) (leaf 4260121))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 141303956250849)) (leaf 645)) (.fork (.fork (leaf 53205321) (leaf 109410601984131)) (leaf 452771472107))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 457335431929)) (leaf 4325755)) (.fork (leaf 132505178595533) (leaf 55417431)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 140204444672215)) (leaf 114912724066449)) (.fork (leaf 141304358969569) (leaf 56498907))) (.fork (.fork (.fork (leaf 134702591025205) (leaf 138005287166179)) (leaf 4211047)) (.fork (leaf 141302345244833) (leaf 50467438656))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 64, 40] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,(monoC true 15 4 (by decide))⟩,⟨⟨(monoC true 26 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 56695539)) (leaf 68726792233005)) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 7129)) (leaf 114912858317003))) (.fork (.fork (.fork (leaf 4276597) (leaf 136903762043093)) (leaf 4596271)) (.fork (leaf 56630687948871) (leaf 817101480593356630685620125706)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 911196409186092210183895384112)) (leaf 639)) (.fork (leaf 4276565) (leaf 100615582834823))) (.fork (.fork (.fork (leaf 48453926946) (leaf 4366867)) (leaf 463241732871)) (.fork (leaf 138003407855771) (leaf 99513654517813))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276549) (leaf 43891023967)) (leaf 114909770817677)) (.fork (leaf 444985893593) (leaf 475322802985))) (.fork (.fork (.fork (leaf 851768032564776548909739212824) (leaf 64328745918563)) (leaf 56138415)) (.fork (leaf 4211023) (leaf 120406925860891)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 67626072694811)) (leaf 851768033450251791294591041608)) (.fork (leaf 4211071) (leaf 44025258081))) (.fork (.fork (.fork (leaf 44535523156041) (leaf 836910939368709853920291733522)) (leaf 35737416605713)) (.fork (leaf 51129237069845) (leaf 136905775325399))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 51] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 2 (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [70, 80, 104] (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 60, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 846815668756404478836625522758)) (leaf 4227373)) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 66528305913909)) (leaf 4506063))) (.fork (.fork (.fork (leaf 4456889) (leaf 4325753)) (leaf 931005867666333555936184696888)) (.fork (leaf 53332555767837) (leaf 121506840682651)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 451026428647)) (leaf 44535388905541)) (.fork (leaf 827006209980988204657079271438) (leaf 106113677893785))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 68727732084829)) (leaf 455590388467)) (.fork (leaf 48856629288) (leaf 125906229502117))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342089) (leaf 135805324288227)) (leaf 4325759)) (.fork (.fork (leaf 4571573) (leaf 4243805)) (leaf 18144022437911))) (.fork (.fork (.fork (leaf 4227393) (leaf 96211495673871)) (leaf 841863303177095435342177665044)) (.fork (leaf 4260169) (leaf 4260119)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 35738356146207)) (leaf 46843117578)) (.fork (leaf 911196409186092210184164016208) (leaf 62129856897103))) (.fork (.fork (.fork (leaf 4292987) (leaf 66524279119897)) (leaf 4309293)) (.fork (leaf 101716973658265) (leaf 4473299))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 27 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 123709622395033)) (leaf 122606352326811)) (.fork (.fork (leaf 4374801) (leaf 732911281978543932467369508872)) (leaf 472369652513))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 822053844696854088489839919116)) (leaf 134705544077493)) (.fork (leaf 1158785629363652716749034520660) (leaf 136904298930389)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 139103322218709)) (leaf 58006419)) (.fork (leaf 1247920940039705221736103870584) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 52228882915343) (leaf 4473303)) (leaf 69826438291503)) (.fork (leaf 101716973494325) (leaf 472235418401))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 85214097530899)) (leaf 4587977)) (.fork (leaf 673482905652448238364382035976) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 34636696870927)) (leaf 4210991)) (.fork (leaf 655) (leaf 141304224751857)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 1138976170440675999679115264076)) (leaf 629)) (.fork (leaf 4235779) (leaf 4407751))) (.fork (.fork (.fork (leaf 136901614280873) (leaf 125909316690019)) (leaf 822053845287149898848545570828)) (.fork (leaf 57449295) (leaf 131404458745903))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 43433863553039)) (leaf 615)) (.fork (.fork (leaf 123709622493337) (leaf 62129856897071)) (leaf 4555191))) (.fork (.fork (.fork (leaf 4506029) (leaf 4260199)) (leaf 85214231765019)) (.fork (leaf 29138736029701) (leaf 4456873)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 95110776004621)) (leaf 4309253)) (.fork (leaf 1134023806189555049689116655690) (leaf 46732801155093))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 5021876)) (leaf 470758843163)) (.fork (leaf 58384761) (leaf 43354087511))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 4522393)) (leaf 66528440279095)) (.fork (.fork (leaf 822053845287203943693542834188) (leaf 47832447000599)) (leaf 53002939))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 827006209981051255601953849414)) (leaf 599)) (.fork (leaf 100617059360903) (leaf 767577834835439091427274178582)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 1257824460501553204927940493436)) (leaf 130304007577645)) (.fork (leaf 56187573) (leaf 70922862583841))) (.fork (.fork (.fork (leaf 112706183635021) (leaf 99509896421429)) (leaf 24740957888517)) (.fork (leaf 100615985488007) (leaf 134702322327605))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(incC true 2 4 1 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 54712833)) (leaf 5014110)) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 136904835899561)) (leaf 48185458718))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 461630923525)) (leaf 1109271653573455062324326301760)) (.fork (leaf 121509793800269) (leaf 792339658304644129070137147424)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 4522495)) (leaf 1138976170883411369896697167948)) (.fork (leaf 70926889607261) (leaf 4243789))) (.fork (.fork (.fork (leaf 4424185) (leaf 58039191)) (leaf 4522465)) (.fork (leaf 37934560485379) (leaf 47782756376))))) (.fork (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 39058595863)) (leaf 1247920940039705215139034103928)) (.fork (leaf 58203051) (leaf 693292364427729395758477246472))) (.fork (.fork (.fork (leaf 4309357) (leaf 4325715)) (leaf 4505997)) (.fork (leaf 583) (leaf 56335047)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 61029808201775)) (leaf 4358509)) (.fork (leaf 641) (leaf 57826173))) (.fork (.fork (.fork (leaf 4587973) (leaf 70927023824991)) (leaf 4243821)) (.fork (leaf 56531679) (leaf 460154348287))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b7403d4c7d93322d7263dc65516b931e61638b5c98ef1b745244c7587d2304a639ca0f182531c635e8c1298df0d046094c6d982600ac15a4aed95da304a635cc130df20ad2634c9cf1825319e3438c1298cb0c046094c63904a304a630c4b91825317e0998c1298bb23a46094c5b8b26304a62cc2091825315e1f28c1298ab2d743838c1298a72d741c08c1298a322046094c4f982614d45ae4c4d982606b45ae4c4b982625a45ae4c4998261edc5ae4c4796ba11ac6094c459826033c5ae4c439826277c5ae4c4198261a545ae4c3f98260c4c5ae4c3d982628645ae4c3b98261e8c15a4ac39586304a61ccc13054e2d7261bc475182530d606b8c12986727a46094c318d3e304a617c31f182530b641c8c1298571b740f24c298d06148c2bb877f04da23240b1887311f6115403a4c27903a0b12604cc090b060bf260ac7f918262bb45748c1496c7308460f852b10f6274405e8597141a2d8a612cc05146e2c7458d827f03261ba46064c17980a28dc13f81930dd2304254ccc21183e2a6429589d10b2e21ec05e8b63141a095c0428c17099e2a3c5af82a8982f1a2429589d10b2e02f443d8c169533307c610887b0a5602f45498a9918470aa45ad863e98431a2460fc20d183b307460f8a711455307e59b8b39099e27ac32f833d0ec930765398a2a98370bb41ec8464983318fc54782a8982f18fc5b18b65141a133c12b8084982b096402d4b5d933e2d72609c65916bb1e0421f4b6396c62a3c54b82a916ba27aa5b1c63f16b62d8c1548a9113d530465ef8be5181f114c58c8798981b114c5ee879898170bf45da88e2981326fc603c94b180b28dc1b04c038dba16ea600c3630a992ffe28c854c97fb065c2a64bfb929a15325fcc6150a992fde3c9854c97eb11342a64bf3807215325f8c6ad0a992fbe11f854c97db153420681c297d715344c481c297d3153415c81c297cf15343e681c297cb153424281c297c7153444e81c297c315342a881c297bf15340e481c297bb15341d381c297b7153423087c897b3153406287c897af15344eb87c897ab153434687c897a716cc3234bd18452191a5e7c7390c8d2f361fd8646979701443234bc99446191a5e3c7c90da615325e2c7c906a215325e1c7c910ba15325e0c7c90a0215325dfc2030f912ef650287c89777213c3e44bb98ca61f225dbc7d90f912ed63e4897b09052ece3e489ef09052ec63e486a509052ebe3e4832309052eb63e4883d09052eae2a681dd01cd2ea62a683b701cd2e9e2a6801501cd2e962a68a5501cd2e8e3e487d307412e863e4848b07412e7e3e480f107412e763e488a507412e6e4da864697330c343234b97905a191a5cac13f0c8d2e4e47a8646972316843234b8f8432191a5c6c72b0c8d2e2e1f88646971301143234b8787b6191a5c2c647006e0ad25c1c64709be0ad25c0c64712260ad25bfc647047a0ad25bec6470e960ad25bdc42f01cd2de604580e696ef269c0734b758cce039a5b9c3bd01cd2dc638780e696df0e240734b6d9116039a5b5c47101cd2da6073831b11312d9e07384cb11312d96073890311312d8e07385b511312d86073822b11312d7e07383fd11312d76073805311312d6e0738a2511312d6607387db07412d5e073849107412d5607388ab07412d4e37d864696a30dc43234b4f90f2191a5a6c3a10a52039a5a5c3a10346039a5a4c3a10c46039a5a3c0fd07412d1645883a0968715941d04b4194ae0e8259fc70907412cf61c183a096770e84025800096730e843658000966f0e841a48000966b27fc0e14b338d62070a598c33103852cbe03781c2965b263c0e14b2b8c9a070a594c2bf03852c9e3e881c2964b12240e14b238386299c2a64b2183861c642a64b1f872e070a58ec1c30556153258dc1c313ea153258cc1c3108a153258bc43705692c5633782b496270b7415a4b118ffa0ad2587c07309052c364ca848296170b0c2414b098faa120a583c48d09052c1607984829607229c2414b01836a120a57fc97709052bf631e848295f7120c48387c895f3120c2dc87c895ef120c21e87c895eb070c0a0889895e7070c47b889895e3070c2d1889895df070c10d889895db291c15a4aeb82f60ad2574c93505692b9e2fb82b495cb098c15a4ae38ee20ad2570c43505692b7e4d682b495bb19ac15a4adb85b20ad256cc7f505692b5e15a806b0c8d2b5615a898b0c8d2b4e32482b495a30ad415d8646959f0ad40758646959b0ad444f864695970ad42a9864695930ad40e58646958f0ad45328646958b0ad406f86469587116c15a4ac1835e226255fc96f11312af631a889895770a7444c4ab988da226255bc0d111312ad64f0889895671a6444c4ab18e622262557c3f711312ab650d889895571b3444c4aa986962262553c8990eee039a552c8990126039a551c8991362039a550c66d11312a7e44c87fb01cd2a7644c810901cd2a6e44c857301cd2a6644c83c901cd2a5e44c802101cd2a5644c8a3d01cd2a4e44c836701cd2a4644c886f01cd2a3e44c851f01cd2a3644c84cd00012a2e44c814d00012a2644c890500012a1e15a83390c8d2a160b582b49507249c15a4a818bbe0ad253fc24d056929f63ac82b494f7106415a4a79877e000253bc019000129d60008585074129ce000840b074129c60008069074129be00089850741) (ReplayFast.packedGroup 6 0x2a703c4ab19e618fa702c0230ca22872701cd57163233ea700c5c7056d37fe68d823297b32fb44718beb0b3e2f642324d7f88f235fc1c74dfd8f3604b26fdc3c5016d2f665f48bd916321e6417e8cf51bf30f6413f82ec9bef2c5450f8d5c9beb31d45344df3895e1124309886b181d37c666982269bdf1dfc0864ded8496163c59d82c49bd70a842f94de985de002458f4de7917214ea6e4cbc3178e17ca6abcc1108ca0fbc2cf89db1aae238c6e482fc9bcb336c1d24de38ca2373a6f0ccdb14d1377e52680c89bbb14dc0e84ddb89da1f5a6e6cceb0d6a37326becd7d058935ee6d6853b0d3a0ffc5d986051af60b126eccced0f19375e30287ff048d361e6c388e29bab22a43ee85429ba702c42298c050ced37461eb805c9b9f32bc3788d4a9b9b185c69d4dcb8b120e6c05f4dc9949a2f9c6e3c4af0f32371643584489823144c13f82ed0dfe0f6425782fd0892184c4358c109b6b12742f88baf176236d26d7ccfb0be212741c5869d08e614ec19a88b91b5e1db26e1c4bf170a04d26adc55d1ab535660dd8d58981330243174c2184ee3082605cc0b054930362898c0c9b4f369c46d4dc19b5a2ec46dfc9db149a0bf26d6c8b90eda2ebc6d64dbd9a561d5c2c78b3b058936ce6d98a1c9b770b142c787569b730e6c2c44db78982000a6bac6f3098a35d26dac2fd11c60f646c34db388de354c4c14db199e216926d7cbe317d62fb422982fd11c6184c39484af149a276a6bec3ff1af936b639488e29b5721cc22a4d839b061d526d4c5030ffd369e3cc886b0f21362e4ce8cd51b1536960a883a29b4731ec65b8099065e281c5d1ccd9174534ae6958c209b43124c30582069b3f0e6c34d4d9d895e3036224861310d630326a5cc831a95366e66987369b23264c6c84d99873626ba63bcb4918ed362e112833712bd33ee67d82fd17be355c2cf8d8b08a5365e3d7881a9b2b0b9437e4bd997d62f6417e4d938a06129a6c8cc83196e21c46a54d8f8de635d2696cc211a72307469687be9b1b0a6c4f14d8b8c26119425786fe9b131ca43b64d8788ca167a694cd2912f9361665488de9b0720442cd4d2d9a4234b41c74d21990234826c0c3c505b535fe0a9805f128d304e6638c12982f33740904b5d93ce289a609c4210ebe304c0a18b5c98172974168817318160a4c604c0351812305c1764d7d8c0a35ee09684a71af31bcc3cd4d6b9ad618326bbc605094d35d61438074980f0f6460380b09ae725b44144d718a6e1b526b7c9fd191e1aba6b6c7c1107d35ae02f88a902a61f742a184789ad311e40a9805e9acf0f140ba4bd997c62fb42298c1b91c6301460d859e9a5734ac13b4ba396b22e8c5d48bd9039935964be8d638f0e03742e08a2c9817085c09e8c0b08c935860fc8b869a9701e450e8d4b0ea9357e5e183ba9abb33ac24d4d5b8c8235664f882350dc2110c6104d57976a238a6aac16300ea24fc22a88c910e5354e29b81c49aa330ec6628c5f1a9f28bc58385c29a9b33142968c5f0b85352e40883189a232e345a88bab174a34426a4c39b11e1351e26081389a8b01045c281b89a231aa42cc8d110371350e64081c09a8309c469fc8a903a61f744474d3d9642104269dc8b715960b3a59fc549167e0ac254cca7b19760d6c55ac185156a09ba601cc03116603fc54c84ab0f0e28b42e080dd12fa03dc4544d3993a214ac2558d378f0e22a451680f70b8225f406e4d3594e222a407b897d01ba1704516878709562d8c2f38d338cbe34c659b84ce9a5f165c3d082a89a5b09dc695ca2d0b8203744be8d2981ee22a268ec80504aa18445a88c8306d21aa40e083a31a3a06e2693cd1b11e134961d581511211348e67589330c72284a690cca11129347e30888949a3b25b40ea4d1b873629b268cc81113a5345e09c84c10b7d34561e284449a2725b41d54d1193a620445314d0f8a6e156a686c3191a1720440fe4d0994da341e1cd8a609a0b27442cb4d03983e14ac25581b6984306dc46881a51841302e4718bb517c22f9c6058cf50f322c646804c0b84fe0bb41ec8c0a9a03114c17e8c0519ff0bb41ec4cfd99ea1e6267dc27f05da0f6423283ef0b3e276c4718a4d17c233e6257861308a533de2f88bb3093a0e2c23983ff0c0a129c379879b025a0b1267aca370dd130166028192980f301c0544cf390f6308260fc0bd183d30764768c1c99e3027c4dc4cef8ce60b82676c801095133ae08888cc99d315ec0f84ce787a200a2672ca450ded338e1b7887699c3149c0d04cdf92b6188266ec28b0f3d336e22b80ba99b327343424cd785fe208a66ac4b70261334e1f1803e99a3282435c4ccf86762142666c4ef02d9332e49485e0999309443ae4cc7883e0202662c0f91159330e2af81da99830ecc0084cbf94a21c1265ec37f10fd32ee4b3863299730a643da4cb78a5e2d7265ac1a916b932ce4b08b5c996318ac5ae4caf85222d72656c7ab16b932ae36e85d499532d7421d8646994f2d7404e864697372e6c5ae4ca58af22d72651c1ef16b932861e78b5c993f009c5ae4c9d94862d7264dc6f516b932661b68b5c992f21d45ae4c958a4a2d72649c19f16b932461648b5c991f2d743ef8c12991b2d740eb8c1299172d741d78c1299132d743808c12990f2d741bd8c12990b2d742988c1299072d743c7864699032d74223864698ff)) (q (ReplayFast.packedGroup 6 0x3b4666d832e9d9f32fc04c4ecd99ba2302765ccd104453b26668804c9d8f33442d64ec594ea125a761ccef14653b0657d87509d7f331c1294ebd99de190a75dccef01c53ae665f81289d6f32fc17c4eb599b6071a759ccef06b13ac667786e49d5f334404a4ead99a210e2755ccd113653aa6668826a9d4f33ac0804ea599d615a2751ccbb04dd3a8666886009d3f33443be4e9d99d61fa274dccbb12813a6655288829d2f32ec2824e959976181a749ccbb03093a4659188149d1f33540614e8d99aa18a2745ccd512bd3a2666a828e9d0f33543d44e85990601e2741ccd10e653a0667580409cff32ec0dc4e7d964628e2736cc6b1cd9360e6658d829cf72b8c6a74c0d95da3032612ccdb1849390e6628e429b9b0d346e64d5195c63542690ccc51a4130566658c149adf336c6b74e2799de389a63fcb5518fd30ae61d8c2a9a7b31b469e4c0f99de303a71fccbf1c7d39e666d889b189e153a69dcceb1a752a665758a989c672b642968e329cef336c5778af3072230dc2a74e7599d60d0a739c163127e2322738c4c10c1d39be66d8979094629a2736cccb00b609cc2de4e6b998e2082729cd650eae163c7294d1f9902331412a8d1e9a0f341c4494e6987361e72733c3cd050d39964678adb1c3d398e27488c90e761dfa730ccd5022d38c65cb887119d62f4457c8cb302f238c2698c65f1a6229c45154e198f8220fc2028e189cbf009472bc2df180b060c6dac22d1817302c06a838b1b6a0bb4602849d1cae17c26adcd5b115139761c584729acb22a46b28d029cb71b5c72cc09b19f715dc613c5231c5b1a0c72ace55082e38b271ec16917b32f6471e8cfb184d395e67d833497b32f6471e4e5587c22cec1624e5396760b12728ca711455393e66382e31255308e56c8cc51586257462c85c29a6b33bc1574c0398e60b542874d3999aa1602724c657072939065688acb02b6019c61d8d4f188e30aa67dcb1d163633ea60cca7314e21b641778267154133ce663892a9a5b33c43ba4c1f983e0aa26c1cc6b02262b6c1184e3182ae38c46c18342960733bc2878b030dc936f659d82c50b1e1d5c65f81b71b7a34b4496838e9c5338a40db84ab0a5633cc4e8863f183a2a3c3df868f0551340e0db8b6716c212ac6818cf3183138d61fc849a96c72b6c635886d07f21fa41188e0d9c1a10aa6acc0f71ab134ae6778c4f188e28ca606caa3044138965018e249b83317c6bf4dad95ea2bbc58a854109e937b650685e699ef243471887551022194454ec3191c6d355e0c68b1504bd393672688a91646355c5f48a9d066a33dc2ee87dd0a8611e40a9805f171e30446f680b310e623243bf8a2713ce14ec6d687af103637042578c0d162631b4289827f036e19dc5c58b89171a2b5469581b7171e206c5898c6d17122e3456a81e916c638d453d8a2a9c6b28ac61d8b8b17122e3456a8e3517162e245c68ad5024a204c720838f128e12ac724840306420a0420088609c6b2b4c3a689c1145205542688d51071e251c2558e490806253c4304b638d422d8c2558947071e317c01e8e35143e1fa2695c7d7124a34ac69c8c0301ee0e3c60e8c3b1a6a35643508a7b1846353c0aa84d51382112c3a6805715a6204c66088609c9b29c45154c2398a6319c62c8c650162074c3df82d7195e0c5408d86db06be1adc15785911bf606fa699c9c10e9a2b4a5b1cb630bce34ca555c90b09aa0bbc2258267107608c402d8ab715562a826bdc5c709a938d656180890896135429682369c83317c6a88231153f13542e3883a953b2f9417e88a917162e245c68ad5152a2a6c54e8a9f1c8238d42578a4d13b606dc6bd84ab0bba1e1c3ee8a2d0a862cdc59c8a2b0b8211e426789eb01ba054c32f897d00be03dc3068947124a0b941c787d71846317c2cb8a0d0bce1a8453d8d5109aa112c02b883b198231ac5c58b8d15aa21844a785bc9bdb06dc5c588a91ab637b43eb8b891b7a0e3c62f8c6b171a2b5459d8a2b058a163c3ab8d3501ee1a844be8a7b01ba170451687870956392472685bd1c9e13542258057129e2182727cad51a9d393653d8ac317122e3456a883b0642112c14084d50802170c3ca88609c97331c2f14e498932109c71a4e47906e289a722c77f1191390e5618236980f301c17e4e4196362c746064e3f896a311c33f4e3d8be212741c580d5045a060c16f80250c3a20745d982c499f733ec7088cfc9c771da42004e398b1e092a612c4af15de2bcc58d8b1d184a303433b82b3016231cc0e34d699ad2183271bccd1143a2d042d64c2386e627443d086fd1845353e6628ac31a9d38d62958cf3183e308a719ccc51586080463382369c63320c328807899eb2c4c1e3810099ff309467f82fc981f01846248864980b2fa45f1827f180a33d46074e2f997604bc3f388609acb03dc6b24e2d9ab622a2715c4c1075938a660f852b095606da713c47f191a260270fcccb18d6387a712c78b0935388e40b864f025138866758bcd054226ac5094e1f916a31842de4e1d924a1f5a70dc27f0ced38660c489bc9c2f2e2c6658b9b14c223c429f87ef142538566658b9b07ae14fa709c39b1125309e19a8c0b045a060c16f80250c3a2ecc6134e1197ba2f945f38c1b88a6306c17e4e0f880238363b483209a9335244494e0b99962e6c283808f054214fc5098e099a8e) (ReplayFast.packedGroup 6 0x2c840a889c31b09412e61e80db11f21b22824cc3d136e169c364504797b615644b280caa08b2f6c1e284670195410e61e867d00921b22820cc3d0ba20fcc364503f964220442588d84a07b2f6c40887b1019540ee61e821d0d9140e659081231b0940de59082f31b0940d659080ab1b093766590867b1b09300e6348c029c43210c5c78e209b5b1e2c5418dac9a9b2b0c5708d4c97af2f5c6ec503397ae33b40c74b9f999e2e7c0ce503195863314203502f958633143a1502d999e2392815cccd01e9366e57a8d9a9be32bd46f8502995de3384299502795de33841be4a89997a2a24451502598d6332c39f502398d6332c02d502198d6332c201501f95863314517501d958633142e1501b98d6332c118501998d6332c2de4cd999b22ea42aa501799962e6c29f4d5f99d2357a80acc81198a22526a1ccc51a85404e6408cc513052cfe6628c81167d40466628c810561403e6628c810a91334e5d28ce10ec12e865d08cd317561ee2806cba119a62eac14f500b99b22a344fb5009950e13042bf8c76a00f2a1c2ac811518ed4016543881107aa31da63fcc39124631fa5ceca8703ea31da655cccd173a32aa801cad70ed205fc3bd500195ae26dc27f877a9fff2b5c2e885ff0ef53ff656b893d0ef53fee56b82690ef53fe662a85c7026e0842742caf902a224847424ff795f213042ed8e849feb2be41cd82491d093fce57c88110eaa3a127f8caf902ce3a1271ec8a903a638f432b87169ab322a46ac81d29c9322a471e8e489adb0e3c6b684050a1530861c78c2101ba17026cac1b71b2a18fa703ce07036d386670c81b69ab706dc17283729bfb06dc255852a984f0aa43df86250979307615487bf0f4230726efc2fd1bbe206a6fccdf905f936a617e83790615396619a84e91cb2279c02a4e5d866a127472e4b5d96ba0cd272dce5b063a0cd26dac163048e36d46d44cfb99f609b40b14d9382c636d46c94c05980a19c41234def848e37bc6134e57858a1d4c72b83cd1bf9397e16280751cbe255c0964e39858a1f5c71c8d5a9af30b146bc812c9fdf00bc31f4da79b4e114a6e2c0b10f3237144054e1b9c3602c2605cc0b0b6e13a27f6c73b09d1399e3a980751cae399a7f5c75300ea395452084549fd31d4c52080b29c5b38b41b587529b5701d46d58e549813238c40d8c090b3d36266c488e29bb7238c021808c97b32f646ed4ad38ed2173c5694c2b8ed2127c6154fe78ed20ca27f2c76910693f8e3b484149fc31da42154fdf8ed228827eec769108131462e383b518a13f6e2e3810518553f662e382389faf171c50a4fd58b8e1b427e9c5c700ed3f462e382849f9f171c1224bef82a2211c5f74fcd82a21a4a7e5c15114d53f260a8861e9f8f05443614b878982047c5c34fc5898222127e1c4c100753f06260845c99230e6c03e8c909d8b0e6c32e8ec49f7f0e6c1ae4fbd87361f3a7ddc39b14012a8606d885b15413ee606d82d318553ede06d89ec9f6b036c3534fb381b608ba58fc9b711422c7a7d8c9b7109a3b027d7c9b70ac231427d6c9b7122e2b4a69ec9b709ca34f27d5c9b704b93ea64db81589f4f26dc3514fa5936e0c927d1c559049e32427d0c559101a2e1a5b5c5590a722daa7cfc559084a3b1273ec3c5003a39f27cec3c50b9a2fba7cdc3c50f7a2daa7ccc3c50fca3b127cbc3c50a213e561e281e09f270f140764f91878a25c27c7c3c50ddd3a4633e82f71d213e3633e85d71d813a6633e83851d313e2e33e826715413e2633e83769f0f19f44804f858cfa1a027c1c67d08253e0633e84f09eff19f42b74f7d8ba20ea458f4f7b8ba2004c6284f798ba217f45504f778ba2090c69e4c0d8ba223f46064f758ba222ec6154f738ba2293a7b8c5d10f953dbe2e882ac9edb174435f4f6b8ba2052a7b4c5d1132d3d9e3df8459097937b63df89d1183934c64f586a11bda34c27b2c811122a2fba7b1c811133632427b0c8110b0e2e1a7afc81105462daa7aec81110a53d6e40884869eb320440d84f5790221aca7aac2831d213d4e2278e909ea3212c69e4f4f82c234f27a6c7211a793d2e0778b1e9e93073c58f4f478aae2c7a7a2c3331d813d0e48f8ec09e83152c7604f3f94a6314279ec32b18a13cee1208ad29e73103c5694f3789ba2b4a79ac14718193cce2638c0c9e6320c46064f2f8b563032796c5cb18193cae49c8aa09e5305f45504f2789fa2a82792c7ed18553c8e2b58c2a9e43019c6154f1f8ada39f278ec8bf1cf93c6e0ae8bee9e330cb45f74f1789c22fba78ac41b19213c4e46e8b869e2306cc5b54f0f8c762daa786c97316d53c2e1668ec49e1321f44ed4f0783c625d2782c873016530865168c209e0720cc18b87bd0986118c5b54d458b8a2e6465d8ceb0c72028c6a24e17942e33ac5e688431c2d38166688e049cdf31cc7374de399a22be45e88de29c4732fc7114c0399de300a55accbb156933d66758cf49ba333946e84df599b637d2780ccdd101d3bfe66d80049dfb33ac5094efb99d61c9a77ccceb0d813bde67583ec9deb339402e4cd599aa0b9a779ccd509593bc666a88069ddf33544694eed997e271a775ccd70b913ba666b80629dcf337c27b4ee599be24c2771ccdf02ed3b8665d88609dbf33040194edd998e164276dccef0a1d3b6666d84e29daf33bc3e24ed599b62122769ccdb02bd))) (q (q (ReplayFast.packedGroup 6 0x3a4a8cac51b1d25464e4f98d8ea323321c7354cf58a2633d469d8cf90a3a2f746e3518f8f2a3d028c6c8552021462e7d58ea6a3131a446378a3b1eed461e56c858d1c8546166328ae508a2407a8c1ca831e6d4606634839f0476272c2188edb189e3ae28bfcc65203945f657280af203d45ee4d48eb8a2f330ac799517782ae45d62ba8e74a2e710cc27c8df2a2e33eac39e516f9c1239d2621cc4518863cda8b6cc751eed45ae6228113024a34cc5978de8a2d3207c39a8e86a2cf349c73a5119971e358c6298c6318ae317c70d8d3f223235fa8b2cb171ea1457e39e8a291f4e457c606516399be35ba8b0cfa71e61457e62390229a7b18c45428c49188e34f4798515d98c240628adcd171ce945663d98c351819455e4d589331be545564d5893321e9367628981e910da36728a9c51315d2408c73681e91b3945460f4886d1bd1453e41d8fd11d6d453616a909ca2972b8462f8e6ca20737e40bc808f220545266fc86690bea440a8a3d035196a39ca8a2cbcb228732b481f4e9b903e3a6a8a0d1411bf144de6379136a2830b5c1309102a27f44fc6fc5121950a4482625ca8515b62bb44fc8631162e3cb46258c471e6e049480c513f926626ac881513d85aa30c475c513ba12a02b480c513998e62c5423491378dda3d3289ad1351bf1444625d82a122213a567828cd710c6375c40f8e94a26b10cc27c9102a2674064898c94f1dc144be53f827b1d4544b656e912b825e3b82894ccd71b85449e0478179068a43fa892cadb18c2408a891c711202d42f65e690bca24330d43d98f2ca23f0a8477b4d09a02e3424871511d985e446e54190e8a23307b48715117a19635a26e5cdcb1add4456436911383d243d2888cd4702363c7258fcfa7152a30b46308c0d204639b45948b1e991f3b3c6478eba9f8f3f1c4a44e978e6a3a9a74ace9515923a5a887cbe317d237ca886cb151ab9442e0899020a20f18c4883510988d231d47a65107985a2a14796510597d22f8c6fc9103a1fa3402880cd95151e424a87fcdd31c3643f658c8cfca1f7292c6138f67151e3fba87cca8513ba3cb287bcadb119e408287accfd19f134366868ecaa1e736943d250f18a2615c41b28d9ca1df003484050ed9ab637546b44d079716327c46b86691a6a341c86950eb95ba04bc74d50e98a823c82822cc3d2089439e77690e59fa220ea871c27d201d43865e880711fed437e6329030a1bb158c4318ef49c2338442f850db95ca2ba48658d7ea1b3328c80750d7a0b635fa86acdbb1a51434e2839016a1a317c45e08d871822225c5e48c0920eb2b7c83a50cf952a2a6c6ca8c1ea19b0f4c80d50cb97b23752864cb671f39431e61e8bdb07360a5406550c597c63c326a4cebb1a9239d2861cdfd1c0e37b45ad89a3183d43065c786391d0142fe5c790bd8c723bf285dc255125a3d9c69850b99b56391434e8b5d07fe394c6bb8d8ea16f276447990b59b2a307a84dc563121a0b047658d6f10322e8a6aacdfd1c0e2d6c60f4e559caa00342a08d54985330a472a50a3938a40ca854cdbb1c72421c51590a91a52358a854ca7b1b7637f48548dfd14f636ec8518dfd20d629ec61d8c6b151e109c6198e0721361cf45148fa7181a408408981251f5a2cbc58f509b888230cc21386111712331453d8c3b18d63b84751894f0a361e544099021029e0c84268883b1f6e30ac5698f73181a3f445808b2f20061b9c52c902711221c6c84e8ded194224b46de84eb21360e746678dfb216a41346f486271e8942d67bd8c571ab20d5476e8ced1e89428e60f8b5b1c0e1264467812f20420c8471d8ee0a15342a453d8499119e04bc81090a3064142a67038b5b183e109c6948c2118be408c1908fdd215141b66ad906ca1673f4475c8c51073242aa858cc5f203942be84c8d20a15b39146f7812b1b5542ae1e5902aa15338ec853d01d214b1e5477050a39c763b8283fcc7520fd4286417821f213f39cc6d5509d98c23ae284dcdbd09d642667cc839ca12f3b843ca909598be4072849cd5b1a5d42466bb8f051fd242448408e72a12335dc7828fe9001a39ca842cd5b2109423e5c4908d99462cfa845ce071bfa2a3c60f5085983a42146f65089971a328c68f508794e628aa842ca8f1b29396e7238e5b1c8a3c147295083943e1ad474e4d3d8c6234f2840ca83186e3c826f9c5131be541fe77f8df508fa402a83ecd291ac541ee4fc85131f6e33e470d801f18de3d4283cc8191d9941de7d583ea9e13414458e8b1b1e1236fc5ef8be51b4d41d650f8e24a0e7356c54d8a9520d941c665b80710ac63b4a837caf515de41547f4506d9bda30745ad8d94a0d72a6c7038a9516b637f460f5069967636ea833ca95183e2a6c59d8d791b2a41962ee8d6aa0c72a6c6f68d95167635a46bc905aa0c32c7458d905f9c36374c5ee8cfca0bb2f646ea8d6915362a546829053a0a63652698cb391a61416e2ee8dd4a0b339e46c950579936405282ac17115a224ba829cd5b16b634ba828cb1d1636144c6ce4da399b632fc6d14db399a232046d94d4b95f233446a54e1f8bd232ec5738e1f1c1e218267bcbd115f233da6e7ccd115f2373a6c8caf91792364268eccbb198a3472827cc6b19960f4c2de4e2599d62c547124e0b99d62e3c7054d1199762f346884d2397962e3c691504d987a171c39686c89b0b) (ReplayFast.packedGroup 6 0xf2c7ba51f998ca2b640ad8d4ea3db2e2c6178f051c8a0ffc6bb8b6116ce2e9c5d48d03183e358c6ea8d691afe36548498ad918ca46948fd8a7b0ace1cf4514805723da3e947ba8fd11a7e35048fc8e231dda324c6c78cdf132232f48f98fed1b3241e289dd1a316ba34dc681520b9fa242728f0c255100a2d445c68d1f1a36003c1938e7ea3e7298470a51fb95ba29ec09785671dc144ae56e8a7b225546d68da91fb23e52e7e4d4920c990b342c76951eb94de268c6308c2d151e427477689910fe226a45448a910e9d3e3e3a4823b1e423ec675183cb1d71480e64d9202a3f746846dd8d291ac637f468291fb234a47742208a2b150230ec6168aed152a394c7d8813b1c7231844d18adb1f1e2b6c12a861116a22e3426b8e7f001e346c68f8c951ab20f4c8738cbd14be47aa7c7d0b91f1e26a484e89530c321e5c7d38c2b181a305480c8713019a3ffc7604f8f95b6268c630920d1ab20f7c12a861119022d445c68441150229bc6168a8f1ab20d5464a8d1f0e3e0e7468d8dfb1f1e3e640078e6b1dba2efc73f8c850dc62e7c5e88cdd1ec22b148f087970e9e2a247764fb19b7634a46b18dfd1a0a47ec8d291dd166e11045158a81185a2a548d08c2115b231947d88dbb1a52358c6fe8d0523f6469409d91dc9f6338e44d191e91ab20d541ef835f1f6242e490591bf152226a484e89531f4a3e9c89d4ec1824a34ca906cc2d15b6268c6308a8118762bb41e991b921ce0c84268883b18563dcc60691bf23c23f4481382f503f63ae45968955118a48343b484e71d81483632d8f7aa4172b640aa84d122752a465408c3b15222bb47b98c0d204e2cb48208f7a9f632d445c684d70bca39fc38a8a631ace3e448e98d191b922e845e88a8111de16646668ce122f146c651a91b0a3f747748fd8c61105638e28fdcdbb1a5228ac9048c2115ba19845408c3b14de47747298a9516ba30b457691fb08822dd47d851fb9c7242a45498ee11d46253c409915d064213445698c2b181a2c0459791faa40f2cbc57ed0030762409a773ca3f167e45ee6a98ff095271cf49028fa723713ec63088b8915ba19845408c3b185a2bb454a8fb1103e204c84c8a93150230b4514805722f64782549cea323c6219c3cb8eb907961fc47928c2b1f5a0ec48ef8f329f633ec43088b8915ba19845408c2d15262bb454a8ee10db21cf451480571f0e3e246068f751fa237c47768eb913223ea406680b9135208146f48ee721313ec63088b8915ba19845408a6f185a2a3c54a92051dc2207c84c91e30f2e1d3c8ff517b9fa245ea773c1491d0d3ea661d88911fae3dcc7b48fa9204e2cb45948b2f18a234cc32d87e105ea3b9c46289551f613b9e8158ee715fa3b0a701c5131c053f1e5e18bc51b923f1c730520995ba19845408c3b185a2bb46329209184605547d28f69181a3dd439e89531dc2478c75c88131122481c699520998ca2b743308a8114de30b454792051dc21e5480e890b1f4a3e0c4a991fea40f2c048155205985a2a3c36c80571f063f448ff51f39b7647ca901d20320ad3b1680a92038606403a900cd27201d47ce8f98b5b183e37f48cf8d62a3e746d483e91d7145647cc9008a2b185e468483e8b53194e480c7628adb18c239941908fdd1a9d3b167038d291ac5480e8e28cc116e2480c12a861119022b6c4028b8d1ca6468c5ae8b372342233c87291c921ce26446ac8cbd1cb232547628d1f21721c7c1ce87f11eb234645e38f9919f627245d08bd100e2083a901ce071a52358a900ce39018e41f28f9d1a523e61eb471c509b87ea426a8ffceb91dda264454451fd820e406a84cd0b9215a13cc84c9056a3f7005c7ff51f78e4a47dc10751f998ca407c4628e22a3ef14345d051f598b614f477651f394f647c47038d291ac547c609788cf1c3d47be1c88eaca3db3194611853d1f4a254c77651eb9d8a39628e4c8b50a7a439a762c4d7103239fc762800ea1cb318473290e51c45439e63090e7203146d68da91dd1ffa47246dd907d23ae0c248d251e998be2b646118a9f209d479e67c801f1c3547965e886511d093ff66dd91d5a3aa37b28e4d1b523ba46d46dd91c90d1e41f27e9cb01165e0c3c373902b1fa63ff28f1ca7d15ba3b84751881310ce47866198c3b15da3dcc60691bf1a66477e5979026a3bb2a3c6dd91c6a3b714b401e902e97b71adc735503d986e46fa61ecc3d20793c565ea8bdb1e2945de5e69176a3a704ac13a8f98a0fb41f48d751c99c7236ec8e491d3145629ec8de84991c0e34a46b151d99a6e46ba8ebcd0523ab41f46fe51d3a38a47465c491cf925a47363088d20a39724b469051c99ca62ce459b871f13b23d7a8e3cd371c0d47166948c20a38730dc8e0c3911e412f1e5e38bc11ec146d66dd8d291ac623cc8da51bf87223dd28cec81f233946f656e9097129e02b477090b11af6015a8ddc19b1b8d46e662b904e9cd70d7c735509794f6317c56e901906423f7471d9096a36f2f447f951b59bfa37b28d9cc1105661bfc6f08df518e6374c5ef8c06a3630bec7cc51af9bfa307a8d6d01923571c8c80d51a99bbe376a8d3cdbb234a34146948d631bf946968438d30a34734dc83551a18d3a0ffc6bb8e2d1fd239147298b5d20d6358c6dd8d28a33f36ec694519d85d23a4a840c00d2101466e56e8cd70e8a46666eb9197903e)) (q (ReplayFast.packedGroup 6 0x2a0c0068c371ee9491691d8e071a52358a8cbcadd0232465a921c68f20f949065398a711846242c7d28f8b0e7a44aa91fc499225548f656e88cf0932406291dcc5f15ba233c24c90191c1e44aa91ccdbb23ad47566dd91d5246a469491c8d631b7634a291cd1b51506381c8d791f10f5a38e291bc54118553c5638f8d1b1b6e2f1c78a8f1a9db33b4c76c85f917453cee56e8ea31dc20e1c3ca8f3b1af6407291acdbb23ad48be3a48a85245d48ce8198edca4631d246198a850cc22b74790922f9e5a221c7514c59975e3d9254fca7f04f62ad284bcee1157e40628dec01f21e942de24c90eaa34330bc54186611e421fac7964f8399362cfa8dad1b51e0a39147c1913b23421a741ff8d77216e2d845b38d031ac628ac6bc85dd241a37546b491bd18a6328464e8c971afe387469f83d3212e469454f815b18452a7e3b188051a222a9c5f68beb17d22f8c7828e451c8e3c1c6f98ddb1bbe308c54f91511215465656e8ea51a762b448ca515b90ae456c77a4d259a823492911cc59244534964178e151a4a3742908c59b1ce9455658e8b1b22a943ce0ad8d50a12f48ac84b522392ba390a8decf830c5a42dc8da8f051c8a2d845b3869d07fe35dc6bc85dd241a37546b48a2b1a062eac5d28f83227646848d28a7b237a258c7c151bd9c3a48ac8de92231afe48a45c4892d0c2243cc690522397da39147238f071bb62f8c5f48df3234a29ec56e8dd51a06358c5538beb0d3a0ffc8de8d7f171224b43088d211aa636dc237830710be488c85c92110e7a28a47d3903d237239cc69f8c7b0d6e180c76752119dc23a8c8ce9211129e335c1ad8dd709a240846ef8cf1217948b67d58a031a7548ae24c8427216948a63a48a7b15ba44ac7518d9519ae307c6e18c33244f333479052258c723982911c90d105e485a8cecadd2339466656e8cd70a1a4662910c73d1f4a487e296858d205d42ce5d58ba71972207c6eb812b1f3e062c77851bf8ece42d285bd0b714553e0e515869d07fe35dc7c190b71af22d845b391be9fff3fbc4d18d2ea2df45bc80b520f9d72264477651bf8bba35ac842521194f629cc538912d23c63de2853cadd02aa28a485350b7a36a3c14722869d1f062d741ff8d771af217746ea8d6920e60ffc6bb8d790bba37546b490b6a3570f4c8d5904e953f2b641e98c23153e406a8c5cdb710be3b3a83cc3cb1e4142de54d8a95216d2c7e63d8ecea433184480a51299af217727c1ccc10d3a46848da8f051c8a44ec7c19129152a2d7490c83ff150235dc6bc8c2f0356387456d909d12a62c7c3cb4e959b3e370c6a1893b242d48366828d99152a2a3c6ea8b5d1ad22d9c6ca521987fe35dc6bc8bab174a48643f889a9198230bc0d58e1d18c248348f58a910f2d44a68d08f830d3a0ffc6bb8d790bba46d47828e45227644a470e8e9515b631846178b6116ce340c60f8d631baa35a46ca8e65119e0c848e48fdd1a7e353c83c4e9596ba37546b484630986433a6e2cbd100e21c926cccd9916ba2a6c6ea8d6920a536665b08d6b212541e66bf8c9523c144a60d58f829b0318449014bbb97522e9468580711add48664028b51171a0ffc6bb8d8f0bca135c73f8a631a322f442cc4f838d3a0ffc6bb8d790bba30bc53791b51e0a391489d91a11f062a545478a811baa2d746b48b67174a2e9c5d48bab1b2a34148d2866115ba486434e83ff1aee35e42ee8f831baa46d47828e45152a2d746818a8f1ad22d9c6ca8d05234a48246bf8b890c2219846b18bed17d62fa45f18bab17522e9c5d28a81185e29bc8d08c9b1776326c5c48611185e480c38f839d1a3634646c091f31a82316c89486191d723bb466f8cbd132241e47f64bbba1722eec64d8b890c222b743308a81185e3c1472283ff19be0f0c21887f113523fb47398d99017e47cc8948d4107623ccc62d902716322ca45978f8f1e0a39147238f071bb636a41198add1be637143638e171ba243746ef8cd71d2a375c39a918b0e792eee8f68eb91c7e316c65e8d3f1a8247cc68d8e691b723efc59f8e6b1dba32246438bbb176e28fc76c90331ce633748df9210a43338746308a9324323b8475c8eed129e207c66f8cbd132245746eb8fed0642272476691291f820242908c74f151147b630c87971c76478a6cccd1b1b32415c5a08b3d1d9944a656e8e3b18563a8c66691289f071a741ff8d771af217746178c3b14de46d47828e4522763e0c34e83ff1aee35e42ee91b51e0a47b490983ff1aee35e42ee8dd51ad21eb441590cea3db1a741ff8d771af217748da8f051c8a47b49088b5c9f0738746358c6115b63e0c5b08b67183e37546b490931b2a469453d91f09f072d7454d8b1b1baa35a482991a50bd229ec90c8eb91dda264490e8ea31dc2253c28d87951026457440f814f0642134441d8f831f0a3f8c6158ad3241e2a248168b011ffe42cc52c865b1f19487656d86d90e7a3e0c7d3904f1511486e56d91338e9227e4899521995b6254c30c8fa71c7644ca90bc4f31c09485616a8b02a427326c5c58c2f1c8a1a741ff8b5d16c22d9c5d28ba91a06307c6b18dd51ad2424c6ca91a523f629ec2b38a2900ae3dd43088fd1199a47d469f8d4123e6346c7348db920ae480c59e90b91cd646fc6448c871db239ca829d0531a0945a60529168a42320ac1ff8d770f5a419a907ca7b1d46) (q (ReplayFast.packedGroup 6 0x35e42ee8dd524ce2fac5f68f071bb636a45f18df31e0a2ea45d2913b18662a3c5768a83187629cc66081ab1c3a49bc9388d7f029e0c8426886111fc248dc8ac8d8f1ce645441fa8d430e3e342c4c98d6ea4af42cc7228f0523b93f3e6bd8fd11f9e29bc6329256a4e32b6c6308aed1cda44948dc8da70c622c9479a904d18a149be56d8c61150630ec537926922c647a49078eed1cda45745448da7024a174c58b8ad2a44b2eac5d392249d3332ac7f95213a426308a933c2550bca35fc6c78c198a8230bc5418ad918ca3dd460c5265962e3eb2859d2390c5a48e434e83ff1aee42cc2319066a16748e44028b8d198242cc7828e4522761a741ff8d771af217748da8b5d16c22f8c6818c1f1be637546b48d95210a30bc0d58e1d18c22b6c732832122c635fc12a8611246e363c1c98e6510763f441908fe1029e233c6308e4516ba2fb45f58e471e0e46d434e926522a2350c1ce8d5324ce3a64927526d9cfe49ae0078d1b0046350a91bcc2f150648da8a8cadb1bb6339c2ba8ddf162a454450f8e9c9d3339141ff812b1032375c7f680b51d31499e65e888d24cd49a663289531f4a353a933cfed10323e62932ccdf09f63adc4468feca4c73184570901ca4c32e3468e50b3a47242cc6dd830920f93a6603f8e98a4bf346c007925d900a39fa859cffd198242ca8ffc191192a3b12859cc2f1b76468c8da8a83247241f478a90b90a823dd42688a93018e38e278acdbb20fa2d3c6178e5323462d748da8a8314e629c40638e3918d6318456d8a93029e0c84268883b1fba30ac9238fd1199a33ec75c8cdf23aa47145c98f1523ea3e2a78acc8118fa30ec6538a731ab2410464a81911ef63b1462a871f1e2a342c0418ed29527399469b8e06a2c70c847ee8d4ea47328ac91c91631e0a391434e83ff1aee35e42ee920d234a2fbc56e8c33236a2a14549827b0a823dd45148cc11d452a4e5478e0719821a741ff8d771b1e05bc56e8a951e0a39145ae8bab17522e9c5d28d790bba37546b18c33236a2a145498add0d3a0ffc6bb8d8f02de3c14722913b152a2d742ee8a8512c6387462f91e91a7e1adc1af924b1d463b8466b90b2952735fc3088b8919423484926839d11c234545498a29232e3a8c7708dd719ae32e48ff5163a3ba48e28ffc12b1de12a4e9238f751ce6333447d8d6ea49730cc5428a951452492c3188c0c97df391434e83ff1aee35e42ee920d234a2b746ea8d69186646d45428aa3152a42143308bef236a2a3c722869d07fe35dc6bc85dd241a46946ea8d691546421456e8661152a2d747038aa71afe18445d58ba9174e2e9489d8d63186629bc54284f315262e24308869d07fe35dc6bc85dd1baa35a484291b51936496c6c0924d1a8212843f7839d11c2316c68a91ff1452015c9238f751fa239cc66691631d7147fe8cb8d391bad2a4e70e8c6115263a8c7708cd7129e42cc65e90e697df42e4897c541225e494e7ed80569a7304ac69c4c1982aa353a92dcc9b2406346c8f9517998662a148bc8ea314523dd43f58c0c954f2b746198c3b150a2bb43308c65154e3194537873d240a3e946114aa79dc21e54409901d1e773cec909cf7502a945e66198a8503be296c8bc5239945648e47828e450d3a0ffc6bb8d790bba48348d2921315361a741ff8d771af217746ea8d691b2a419c55389d91bd9484e91c8f051c8a1a741ff8d771af217748da8b5d16c2307c6ea8d691b2a484c7828e4516ba2f8c6f98f051c8a1a741ff8d771af2177490691a52276496c7828e450d3a0ffc6bb8d790bba48348d28add16ba2fb47238beb1e0e376c6ea8d691a06358c5d48ba516c246d4541913b0db21cf45148fa7248e39cc60c8a29248e1cf47d2805715ba1774541923b1846387469f8fc90a82494c6a74c199afe258c70e922b119e408491e91b922a2311c69f8ddf1eea06445ca8ccd0a82472c6c78d530aea32dc60c525ba47e258c70e52139e0a39145ae8b61183e17746ea8d691b2a42147828e450bba48348d28b5d1baa340c541913b15ba47c48fd8e1d0e7a3e948ea92131afd46a6783876b125e2c5466b8d91175e46a2742d24702aa3532553cc2f1e0a2ec434e83ff1aee35e42ee8dd520a241ac58e8b1b15362a9c8da8a8315ba3a1492d8cc10d3a0ffc8da8a83232e375c56e8c2f1c8a35dc6bc8a6f22763a8c0c68bef1eea13443cb874f0f5a387463091fea4b7363c13d85411fb628446d0906ea4b3008c8bd51ffa37247fa92bcc2323fd2fbe66b8e451c8e3c1c666800d1ce631f41fa80fb175e32dc7698ddb11c2049c6ef8d471a462fba742cc2f15063c147228e471e0e35dc39e8a291f4a491c7ba8e73199a150463e8d8f175e32dc8ea8ddb1afe36a40118da701062f3c742864b024e3b6292ac3650ae237a260ccbc91fe1494e6238fda9f931adc64e8f051ce631ec6bb8d8f02de23ec767818106a6342c7e48ed1191235045ed51d598ca353a91cd239145647546dd8e53234a46d49218e3923462d7492291c5194224b43088b89202a36dc42f92492172494c2a08a830e7a28a47d38f75188e48f460c5253a47e381c6948d62a4a3354c927c46f00463b22926cdb700462cfa925c6d90e7a3e9c7368de8957f2afc8e3524995ba41f463c9249247e381c6948d62a493334439e8a291f4e491c6148ecf19821adc8dc8d58a48f) (ReplayFast.packedGroup 6 0x47746dd907d16f63ff4922868f1c7149268e28b8919421a3c9268e3910be49225bdcdbb16f628ac8ee8dbb20fa46d454191f10f5a38e25bdce071a52358a55fcabf14553a36667812b1d1a375a5bac1791b2d2d962208b6516ea2dec5bc8f9e957f2afc34e83ff1aee35e42ee904f1e0a391490690ad098646928c5c73d1f4a353a856cadd157e42b48274e8599663fca837c8431ce942b634e83ff1aee35e42ee8b671e0a39145ae8dd51ad22a54835913b154a46d44158e1d215a368454a8aa51aee317c7e7906d20de3c147428e731b423914723816f11f6462c53c90f319a22bd45778a8320a22ec48d48d511af62842856cd7f215a2e243088b1d16363c147228e471e0e2a0c5378d77185e31842f4912f1b1e13cc8999051175e2ec46ed8da91b4e48748cb8ea31dc2375c66b818d129e377c8738575179624cc73a8cbd23a6084a856c8f320d93a3608c881f232e3a347c486d8a43b318402b8fd1241e4874776506f9b1e09ec2a0906f07d63e946a7518b98d6462c6608f3aa3171cf47d28d509f9f31ac61785e91e763f3c02b5161a2c24062827d04f09862afa8a5cc5f18662a0c4d191631f9e452c80c8f35015a18c48bf8de9121530a669b8dfc99f730bc790504f957e469c56e8dbb2276468c8da8a83209e33ec5768c331a522a9c275859d1c72109c925919724de37bc85c8f3b2162308267dcabf1b762d6c8d78d291ac542c63088f149e772a0c56e8ee110261e5461d8c5f1e7642c2925cc33150628a492592471eea314c62f8cfb0a82308463d90b9185224b43088b8923163b12553cdbb1a52358c6fe8b5b214a37b46dd8d29236a2a9c61091a315ba30cc89790b909e62e24308844122762a0c5b28b7516f62de48568b75234642e42798b890c2230cc220913b15062d9c84c8d810232465c1ce86d9145238ec7cc8f89181a3dd440c863113ca39646c58f46a15b38e4630924b232e3a8c6f790ad19ae3e7e7cf8fc70e16062c8068ef0a25f2a0c897504f9b4246d2852cdfd235e19846f64abf957e28aa5a7cb17165210b2937ca8324dd3f2656d91b8a48704ac13a850d1de149b626b926ca37b43fc63190231cda46f255fcabf0c5a490a690cc1f1ad636528bccadd225645e485a50b3896635c476752438d3a0ffc6bb8d790bba490c90691a515ba44ec6dd91b5150642cc24087491b4234848da869d07fe35dc6bc85dd248648348d28abf227636ec7e490b29a43363c13d8541153e41bc7908b5d18662d8460f8dd51ad236527e4c16f19a22b7459c8b371e0a2a0c4fc87490d3a0ffc6608e9b1bae04ac13a8fc91712184478a8d210d6e1c7c1ce8d15169e3d7c5d38bab1de2335c7514fc999822b7489d85dd1506056c3a4869d07fe35dc7e48cc115ba44ec2ee815b0e922d843478b5d1c3a41ac6ea8d7f214a42c27e4d06716ba2e945d48d031ac637546bf8c2321023b8469f8fc90f2a42c470e4b4f998244ec2ee8b610d1e2d7470e906b2372499e69f8d62957f490c89d869d07fe35dc8598bef157e2d745788af520d6419c831869d07fe35dc6dd91b5223a363c6bc85dd1baa499c7828b8d169e358c2ee8dd50f8e27e40ad8cc1018e38746308adb22ba413c056894f033234fc9318d7f23fe497c66b84091d0e375a74bcb1515be3a5a55fd2430d3a0ffc6bb8d790bba375468190b3236a2a0c89d8dbb17de2d845d28ba91ac635a4842911d1b1e368455f8d7f0c2220145c685e519822fb456d8e1d1b02326c38f839d1a1642425f6ccc10d3a0ffc6bb8d790bba375468190b3236a2a0c921913b1b762fbc5b08ba51752358c6b49085223a363c6d08abf1afe2e345f68beb17c6391c7838c3b13f2312c34e90b3236a2a0c1ff8d771af21774921913b1b762e945d48d031ac62d846ea8d69210a44746c78bef0bca36844028abf1afe18446608c9b171a36041ce871f1a164242625ce1d18d63184732915d224a413c7368d95024a33c469f8cfd1bb6307c79b91ff18962b5c58a8d5319f20c1c6ef839322e949c62d48cb11da142467cb8dfb185e08ec1ff8f21212233346b7927119be17e42d48c5b1c7e34fc6a08cbd236248ca55fc8050bca30bc0ad823b07fe2b64632917f1e4242446618ccd198249c67768eb9241e32f466f8fed1ade20646858f0a97df44ec6dd8f050d3a0ffc6bb8d790bba48343a491a517de49c489d8dbb1e0a1a741ff8d771af246d4541874916c22d748359063223a363c8cb8dd715ba17744fc8749157e04ac6ea8add171648e46bf84f30c2236041ce8d5323a632f4279823b0e9233047518e3f19ae337c9274abf9c3a17a4898915ca4e3307c6ea8d69210a47ec6ca523995ba056c8ea5243a486391478292391ffa47746dd830920f9471e46791c6a487391478291dd246a46946dd92391ffa468c8da90b3248638e456e8a830e92330493887491506330474d8def13f22b748dc8d59157e47140c886b71e2949c685c926f84f63a8a72dcc4720313c560b78b8923a60e748e54e9b95ba046474d4abf98be3b8455f9018a47339147829235216648e48d291dd1b76468c8da90b3223a42e46608f14a47339147828dbb0e9247ec7038d291ac542ce51590b30c5a48e292bcadf23b542ce859869d07fe35dc6bc85dd15462a3c703923924ae47746ea8d69210a2e3434e83ff1aee46d454a8e5b16ba))))) (q (q (q (ReplayFast.packedGroup 6 0x2afc3d6907d235e36ec6b18d7f1b1e35049208b5f210d471670e8e39238a363c8438c690862388a5afcc691c45421e6f38baf17622f446c48dbf1c3632bc51f917b211d490664d8b8b157e379c2188baf176238546c48dbf0016386c6db8a3f211d4926515924917de35dc7038d6320c635dc6bc85dd1c0e469453d8c2f1876334456e8abf248239447038c2f210e2d4c5518b5f17162e6c6bb8d790bba29ec7958dd51fb635fc6668c811b021c7c5b88f591a322f1c5e891f6a483490462d912915da47743308dd51e0a35fc7228eeb19362e2c2378d9f1aa63a32775ceeb0cc22bb462d8a7b185e30ec6688add1c061d2411d8f2d1dc23a8c75c80b91026224479b8b2f1602376a701cccd1c8a19845768c5b14f630bc61d8add1bce144c70185f1221e2bb462d8c2f19a21cf451480571ed230347e88eed241e3ae47d480e915ee40aa887d1991dc2207c4098dd7175e2ec45e880231b1236fc8878e5d1fda254c3cb8fad181a2cbc6708cf9196613e47634eeb9e423dd47928c2b0a2628a43cb84db1e6646647708ea31d7202e440f88131dd6375c7d68b131b5e19440118feca25344a460f4ddba04e41468158fe307613b1e7fa90369fdb483c75c8fed19be162c7634e8da3e60f0490152419c0e358c6ea921d1afd496e7f98546a49328ac8d28567151e2fbc6bb8c2f14f647ec6bc8a2900ae3dd47e88ccd23ea49248d28c2f0ace47ec02b8fd123ea35dc6bc85dd1baa2a3c5c587ad235e358c92d8d7ea49338748e2907d1ab22e248ff8ca7171232045a9871f178e34647ac8b5f16e247dc5bf9248a43b2e2c92dcd3f1a8209f492d52699fea02fa5f7cd7717de35dc55f9269243a35dc6bc92411aee35e42ee8d051d1a35dc6bc85dd151e37546b487ad21253a366ca8dd51ad1490670e91d6a4d335e461485dd1c3a43b47b38cc11bda4694920926897df2fbc6bb8e8d1a0a41446828d771af217748768ddb24d141468318d631bf92fbe6f68ffd1b1e35e42ee90ed1ece46948948a2b17de3e9439e8cc122552fbe56c921e9bb72a3c3d68d2e9d1b39448d29087225e28ac6328ad91d1a353a783cc8317a22e1a920cded1bfa358c56c8de7151e04bc5158a7b1dc249043a4873d1a7e30447d28c9323b62ebc5d88bd11b1236fc6cb8e3102ae382c6f950639a5235e470e5129a25249a25b2ce1d1a5149a66ca8dd51ad148765158e51234a44bc84391d51d1b242c7d2873d23f63e2a897d20914552a268eb8e070ace46928fecadb20d6358c64a8ca31a7e41841e991fc9bd701646f551e9992e35628ddca85186643a2884cb172211479e28991e71c362f748dd51659c3631cc67c91e708d2459253acc7522c946d63348cb111ae34d25bbc4d716a22ddc73f511395d239b48899022a19b315c8664d2197e237ca6abca7f1aad475657191d4a2771fcc6f94d9998c639b4811801f1bd12d765738a831866109c5ae509795ce126484b4b5da45e3c825bdcadd1d452afe34e83ff1aee2afc5f48b7b16ba2a546bc85dd1b3244ec8d284c31a4144ee6908abf17d22dec5ae869d07fe35dc5158d790bba375489d8dbb236a29d48f48d691512330456e8f05150641ac57a8a9b15e235dc617912f1b1e3a344158e1d243a49a48cb8ea31afe375c66b8611171213cc5b24a8991e641ca8f4cda12369391e15088711d0146ae62b91aa9a432dec34e83ff1aee2afc5f48b5d1af2177454d8a951a42118c723526998c22b6c617926923d23bb49078a8912363e946a74e47957e2dec34e83ff1aee2fa45ae8d790bba2a6c54a8d211c8e27648314e478d3a0ffc6bb8abf17d22dec5ae8a2b185e32fc54a8d790bba36648d28a9b1a42375489d8dbb1e0a46d45418be71c8e3c1c6ed906b15ea2bc453a8be517de2b748288fcf1afe1eb470e92450bd2363c90e8b890c2213cc74691971d463b846eb8cd7031a32e447588891bbe3bbc2ba818b1aa6350a7e7ca9b0f5a3f3c70e4b7b94563914782923516f62a4c26191a4a2972b6c8a54a9395ba39147828dbb234646d45418b7b152613ac5538e3918d634dc61984271a52492c74d8f3b24de37bc7cf90b1217134de7228f0516f62d6c8d7919f1ac52a9e5bd859d15272a4c7228f0516f62d6c55391af233e358a8e3cbcd02ae15d45ca8b3f1aa60c1c8bb8bf71d012a4e6d091b49f3f34a46104c29985237b25bdce451e0a28ac8ee8dbb20fa48d45bd91a51f3e47140638e3906123ff463091a3236a2a4c5158dbb23ba41f40638e39238e2b6c3088255171a20148d18a7314e20c247fe8c2f1a6e053c41d8fd121ce22d47c550e7957e2fa4873920f197a396440c8f99073a008c6a14a93a172391478291dd1b7641f40638e39246e0c845494d379b76477483e80c71c72399469b8e069f3f3914782923516f646948ee8dbb20fa3e7c7228f05246a2dec8d28ad923ba36ec83e8c65018e38e48b18e651c0e34a46b14f9f86123ff272dc6971b9d4926640871f17a23d8283fc46920fd2dee7228f05145636ec8da8b7b1b562b749248e39238e396c24c8e071a52358a72dc541150649bc39e8a291f4e396c7ba5245985e17a489752499c8a2dec6d58f05145647746dd907d234646d4924868f1ff9492656e8a7314e230bc91b912f0ace3ca25bdce451e0a28ac8ee8dbb20fa46d45bd8ffd02de49245158e451e0a) (ReplayFast.packedGroup 6 0x2fac8828d971a4a492c1938bd116a22eac5d28599171a0a346a98d0f21123efc4028cc11cfe1d8c0d58eea9f9f2ecc5f591051b2e3494925832717a22d447298bab174a35e42ee8dd51f7e363c5018fcf176637fc5d98beb220a365c6df8d031ac644540d590629bff394c692924b17d644146cb83271f7e363c3c58bb317d644146cb8d2524962c546578b5f112e340c6b18e531bfe3a9457481ab20c53f3e2cc8b8d100a0a346a98d0f211239fc3b18fce9f7f17946f14dff99ce280c67b8d8ea4972ecc5f591051b2e492c501803d19ce34946578b8d1aca340c6ff8fbf17662e349258ce717d644146cb803d140637fc50f8adf1a4a49046df8b5f112e27e45f48be31af2395c72f8d93162a03848848ea719f2235467e8c0515f633040d5910b21953efe2ee8dd51ad235fc6518b3f1b6e1c7475d86c71c3a2d7c4fc8b6716c218b4660912521092bee6818d7f19461aec8088d530256493a6ffcbb31a4a2fac8828d971b7e35946818ba7174a33c40d591151c3a432c72f8d7f01c21aec6518ef51bfe404288acbe917c64452925cbb317d644146cb8a1f15be36fc5af88971aca2fa45f1924b176634946578beb220a365c50f8afb15be2d7c44b8be9174e2e9466b8fbf1766335c6928caf171a2fac8828d9724822d7c7298d0315a22b5c58a8e571fd217746c98dd514563d349208d93145630dc6928b5f0bca373c6668f209e9b399c1c88e411afe328c8448f4d1dcd3efe74e8cf11dea16fc1198db71b1a3efc709862d21123cec2f286f11c4e3b2475d88191c893cee5af815b1f9a14b4817524b9a7606ac6ae8b151626395c67c8e1d10da33f2722cc9917ad3d3638f8f57195534965d98beb220a365c9208dbf16be0e7c44b815b1a06358c6b28e5317d22f8c5d38ba516ce2d8487f8d2517662d445f48be317d636fc87f91051b2e49045af88971a06358c5d58ba50d6a2f441938f4d17662fa45f18beb1b7e43fc8828d97176634643a0828d1a1e2fac6df8b5f02b62e9c5d28b8d100a38cc73f8cc10ec609546e88e449e9b209c2cc8651162a3d3458a86b516be225c6b28dcd0c2e0d343c58e9d1cbe2ba40d58e1c9e9b33f467c86ed18de44e47a68d9303be3a9457481ab20c534965c686b51c662a9c58a8b131cae3fa467c85dd1b2633f46ea8c731b9a0c1430b8d691afe335c6078ec31806421465084a318c631747338d251c3934de30b83f91d392a9e35a8b5f112e2fa45f18a1f15be47cc74e8a9399f2185c67e4ddf9afe49165c98b3e9f9f2d7c0ad8d0316ce2d846b48d7f210a31947014feda23a4212701cae5203d3f367248b6716c235b47e690849773405c1e0900e9f9b2d7c6818d7f1baa17747e68a2a9ed3405c3f78ef69bb714846528eba9f9b397c88e8e56a4830e4c65b924117522e9c5d28fcd1bb633347b48fcd1bb62e345dc92411b6e351c3168cc1221e06ac5d98beb1b7e44145af89f902b6340c5f48be31dd6365c7018e749ed323842df8ed11ba23bd46458c3918f633047b48bb317d636fc8828b5f13f2056c6818be917c63bac7018d969ed32e345af8a2b100a095459f8d1b001e39fc5438f209d1b2d7c4fc8be917c63a32887cb8d04aa18446a14e0390ae380c87f4ddb976632dc9208beb220a2ea45d38ba51ade23846858e2b1fee1d045c18b85179237444028e7f1b2e330431682551dd53f365d9924117d636fc8828b5f13f2056c6818be917c62ea45d38ba5176e35bc0938d0b1f9a1d046e88ef5198218b46ed8be917c628fc1b48db09bb73bac6cb809721fe380e7198d7f21963a3656d91bca30b2eac5d28b51104d3bae5d98beb1b7e2d7c0ad8d6516ce2d847228eeb1c3a432c72f8d69230a4212775cb5f13f22fa45f18c5f222539167248b5f13f2340c5f48be316ce2d846bf8d6d219642146309112a4832fa45f18ba9174e2e9466880e10bca264c6c88d6f11c2049c6858d8d1f9a1d0471b8dd124823bd2894cff711c147de6828b6716c244025afcbb317d62fa45f18df31b7d49063788db09d2f235474b4d0d97522e946868d6ea10f2f2c77e51f395be1bb48414d41995e1cbc8708ba38e3a3aea869cb8b21a53ef67de8db9174635ba6c4cd0520c6358c6fe4d319cba361c2f84a97951e2a5c6fe91af1a0a031c69851f5a3ea30bc5154de7a3ba36ec83e4bb3975e2ecc55f8d891bcd468e5258e199c923862834d069234549265398a2aa38b28ac8e2924917de35dc7038d6320c635dc8d287ad1f522e2c6bb8d790bba381c6b18a7b185e30ec56e8abf1a52375469f8d411b7635a46bf8c9304fa47cc6c78d951a3639a460f905721c62bb43308b3d19ce3b7467690870cc229ec5378add199a48148f18ee11d461e5428d861b1e85421e7ba8f25185628a47998ee11d462bdc409835b20023eb27d4cc5b1af217747038d6314f630bc61d8add1a5237546dd8d691b1e365460f8aed0cc247b475c89a90fe23ec47ba8f25185628a41d88f331dc2409c4098b2f1f593ec66178c5b0cc247b475c89a9241e3bb45768a7b15ba3ec439e8a2900ae3ea46065001965e4002902c749240a144c63490869f6329ec6178fb0a38b28ac92491a517de35dc55f8c2f14f647ec6bc87491452015c2898f751fa233348e291a5185e159c8fd80571fa247d453d8a291eea33346bb8d790bba37543a48513151e)) (q (ReplayFast.packedGroup 6 0x343c87d86971a4a397a687cfcf16be056c8d28ae30a5a40ba8e1cfcf16be056c8fb91a515c614b48174eeb9766392473d8c4717d22f8c5f58dbf15f643fc6818d7f1ada37542ee91f714563f3c8d28a7b1af22d7c7908eeb14560e442628e5e9dd71cbc6c94d2596be056c56c921e9cf739ec6928b5f02b62b6480f4d259c92340c6bf8d6d1baa17746928a2a9cf739247e78e7b17662fa45f18beb1b7e2bec87f84c51f9e163472f85dd1baa35a48fb8eeb234939ee6b691f7234a3bae5158d031dd62d7c0ad8e7a9dd735fc6ea8d250bb93fb67f68e5e95f728ac7248fcf16ce2d8457d8dd50bba3bac6338c691ada42148fb91c323493bae7248afb1baa17747758b5f02b638ca775cd6d1a4935166338b5f02b6353a692cfcf23ee469466f8b5f04762d9c5b091c3210a30bc8c28eb8a38729ec6bc8b5f105e087c72f91c31b2546165af874916ce2d8433091fb216946fe56e8a7b16be1d247514e2f95ba29ec5af874916ce2d844338e2f237e3a8a8bfcd7916be45fc5af8b6716c244748409085043e364a8bfce5f07ea43bc6c94afb9f9e2d7c0ad8d031ad235fc8fb8c671cf646927e7cbb317d636fc5af815b1a062fa45f18fcf15f643fc8bf8bb317d22f8c5f58dbf15f643fc88291851b2e3f3c6b48d2506d235147758a2b16ce2d843169085185e31a45e4847b04aa2e6466f8b5f073e08ec38f839d1aa60c1c73a8cf119822c0c75b88050c22315465e8ff302163e62775cbb317d644148c28d9706d2443a8bfce331afd35165d98beb220a46146cb83690c5a2ecc5f59105230a365c5e48bb317d644148c28d97173234745d98be917c62fac6df8afb21fe2d847e78d6916ce42146349105230a365c5cc8d2519be2d7c1cf910f1aa60c1c6a28c55160633c486f4d4597663f3c6b4910f1a36003c12a8beb220a46146cb8d53060e351438f8a2b16c22d9c8428c2f17d22f8c6df8afb21fe349466f8b5f1ca63fcc666917f16be039472983dd1dd545fe7338a831e41437e3e18e7495f72bec86f8b071f9e35a46928b5f02b6340c5b38b611afe0c548428ad922fd437e69283151f9e35a46818afb1afe2d7c0ad8b6716c2421429690de95f734942628bb317d644148c28d970a422e646518b3f15f61c7c6578bc91a4a1cbc74c4eeba23a3fa475685d918092bee5cc8d1ca30b340c7e791851afe2b945af815b23b546165d991851a4a337c5f58dbf16be0e7c5f48be315f62b5c5898cf919fa344487f84c50e5e32bc51f8eeb1f9a422257dcbb315f62b7c8c28beb1b7e2d7c44b8d6517d22f8c50f8aa71d3a43fc88a8eeb1cae06ac70e4fcd9d321c7a57dcbb3230a34945f58dbf16be225c6b28be917c62c5456f8a1f1d3a357488a878b154e43fc2628e5f035638728f0cb5f112e287c69d518597662fa45f18beb1b7e1ad487f91851dd734942628315198206ac7758ca323c146165d98a0319d628ac6928beb1b7e2d7c7298be917c6461487f84c50e5e399c6c790811b253f3e5d98d2517d636fc8828be917c637542ee8fcf1b2e2bec5018e5f230a131487f4afb97662fac8828fcf1b2e37542ee8afb1b7e3f3488a81ab219546165d98beb220a1ad46cb4fcd97662fac8828d971cae2c5456f8b5f112e287c74e4afb97662fac8828fcf1b2e2d7c44b8afb1f9a2ecc6ea85dd230a397c5e8832716a22fac8828fcf1b2e35e45d58ba7174a1e2c4048599180a2e34146868b0146343c68a8e7f16823bc27e6cfcd17662fac6df91150356432a7e6ca1f1a75344630b8305181d3a3644b8b1323e546165d98afb17a20c9c5f591051f9e365c6ea85dd1af235dc6928cdf1b7e2d7c1cf8be917c619448c280bf1d1a43fc27d8d1118153a362648caf1fe92bee5d98bd1064e2fac8828fcf1b2e37542ee8dbf17d22f8c67386b5140643fc72f8caf0ca22bea688c0c1181e2a4e3768a92a3f31fbc80b4fcf9baa17746bc8d2519be2d7c0728a2b1f9e335c23d85c50d52397c6028e570a8217647544afba4d246127e7cbb3145637542ee8d791a4a2fac6df8b5f1f9e2f345158b991baa17746bc8d2515f6215c3978d9323f22f345a88b5f17562e9468c90810b3147e62cd85211ce92bee5d98beb15f636fa7e7ce5715f61cbc8408d92a21701c48854afb998206ac57d4d2597662fac6df8bab174e2e946928fcf0f8647e46ea85dd1cae2d445e685991a321d0477a8dd11982215c57d51f9976634943e18fcf17322fac6df8d65100a47e412a8d11198206ac72b8e1d22b63a328fccd691a0635fc5af8b6716c218b48fc908495f73a348654fcf9a4a1f0c7e74e999eae3a627e7cfcf17662fa45f18beb1b7e34945cc915b21fe2bec5af815b1c663f3450b8d251732456c9208cc10c5a4852885cb5f073e375486585dd18c635e472f8d93094631cc5814fcd9a4a2f245cc8ba7174a3bd42df8fc11a8e18b473a8bb706d246147e6515b97922e9c5d2852122b52bee6928bc9173249045d38ba510e2330431681ab22b648565d98beb1b7e2d7c1cf8d031ac62fa45f18b6716c243fc74690632196364c6b48c73210a31a490a4dff994240427e7ccf11a4a49047e78d931af217746ea8d6914562f245cc8b5f1ca62e9c5d28b6716c23bd42df8d470c5a39d48428871249744746c74fcf945642045af4d259a4a49047e78d9316be42045154d259766) (ReplayFast.packedGroup 6 0x27e45f48be3172a0da48778d4506d22e549148cc11936349453088f11c2a385c9218e5f13e61fbc77c4e179c2e395a877d0cb237a328c692823311e243bc5d38ba513e6131477a50ef9cbe490c72b906f979a41ba921c27b16be1d2453f8ea29a4b35141b48b951a362cfa914cbb3198249446b48beb1b7e2d7c4fc8be917c648a450b88571a4a432a914cbb319e22fac8828d9724522ecc5f591051b2e2bac6788cc124a235a46df8b5f13f22fa45f192430d6a43fc36390cb18d6444c8108c45022633f467c8b1321dd490e5d98beb220a365c6788d791a8a3f3c6df8be917c62d9c5b091e1031a029472b8c05248604741888de317d22f8c67783d71b61378e87f84c50d8e3b7c5058de2a453397c501835b23c143be5af81251e6e29ec5154e058b7e36347028d44a4872eac5d38e712485372e53d8d7916be1d2448688631cbe4674602525199822ecc9288beb220a372c6cb8d7921de28ac8df8cd715ba29ec5af874917562e945b38b6124523b843458cb912b234549128c04a1df43bc8bf8a2aa1df2ecc6a28beb220a372c6cb8369172a28ac5af8b6716c243bc38f9251145635e45af90811776364a877cb3f21de32842798feca1df2ecc9288d4517d644146e58d9706d22e545158a7b1af22d7c5b38b611bfe350c8428b47223a33ec8778e5f199a364c0ab8d0ca4a32ecc6a28beb220a372c6cb8369172a28ac53d8d7916be1d2472b861115ba33048df926f1d36335c72f8c0509e604ac8bf92511a85372e5158dcb1af235145d58ba7174a33047498cd706b606340528e5f180a13cc5c486112486062c3c482791aa6346474a4e9395d628ac53d8b5f0e923a8a6e5ce57031a33048df513796ce2d842b38661216935167248bb31f9e2fac8828d031a8a35fc6b68dd523ee17748d28d79226e365c5758dcb1d262ecc7248dcb1f9e35146b691f7234a2fac88291371b2e28ac53d8d031afe37542ee8d7916be1d245b38b611532365460f91bb1cae46744318c049d27397c66b8a2b14f62d7c3a48e931462207c6024dcb9c922ecc5f59105226e365c6a28d6d23ee28ac7e791a514f6340c6bf8dd50bba2d7c3a48b6716c2372c7248d031a8a35fc6ea85dd1af235b48fb8a2b1f9e469453d8b5f15c633344c98f21186e364a571cbb317d22f8c5f58dbf15c643fc6818d451afe37542ee8d7915f61bc45158caf16be2ea45d28e370632034c68591e51ade343c72b4dcb9cbe372c54c8f211b2a30cc60f4d0fa102364a89bce4917662fa45f18beb1b7e2b8c87f8d031a8a35fc6b691f71f9e469457d8521226e343c56a8ae72196327c89391c29a1f392489b8d451ada47dc6818d7f1baa17747e791a51a1e39245d9913717d22f8c5f58dbf15c643fc6818d451afe37542ee8d790a4235b48fb8a2b1f9e469453d8afb16be1d245b38b61195e49047758b5f0f1209e46858d9f1cf6489c71b4eeb9dd62eac5d3812b04ea3bc2775cc050232256472b8ee1171e461442b8eeb2109343e72f8dcb1a1d44de7248d451ada47dc7e791a519ae49047248d451ada47dc7e78add234949065158a7b16be1d246608ea295c739246a28d6d23ee3f3c8d28add1c922ecc5f591051b7e35146b68fcf23ee46945718cd71a0635fc6ea85dd2482397c89b8d97145629ec5af874916ce2d8455a8d95183e46ec4218e56a26f28ac53d8b5f112e1d245f48be316ce2d8454c8aeb1b9a36547518cfd183e33e45568b13226d49065718d031a8a35fc6ea92410bb939fe4388e7ea4832ecc5f58dbf220a24344f98e571b2e2c545534ae3976639246818d451afe33bc7e78d6d23ee469457d8beb1b7e2b8c9208c47145629ec5af89f90e922d9c5b08c2f1866421460f8d95212e46da920ce491a8a35b48fb8a2b1f9e469453d8b5f1e4233346a28a2b1a0635fc6ea85dd1af22bec5af8bab17522e942df87411f82342c6b78d932102370c72b4ae396be27e45f48be3174e2e946e88ae29b9735145158d031afe37542ee8d7915f62eac5d48ba5199a15041c88e571b26372c6e14d0f945629ec5af89f90e922d9c5b08cfb1e4242146238c33183e365484b896321952b8e8658cc11a4b2b9c8de4d4597662fac6df8be917c635145d98afb17d644145af815b14563494571852d205e00f442b8d969a8b43fc56c8d44a22f09c480b4ae397663f3c5f5910515ca2b8c5708d97234a0d1488b91f69bc714346f150b3994a2ea45d28c7b216649c2911cad9244539fe5e48ff69cf72ea45d28c39186e3b446c94d259a4a3f3c8d28ae316be056c73d8bb314f62fac8828b5f19ce00f46cb8e7f18a6311c7908ccd1a1d39fe5718b5f02b6353a73dc52d205d343e6578bc924b7496c75d4d25a3ee35a46ea85dd1a4a38645d991f71ad237542ee8beb220a2d9c5b08d0f15b239ea687d0fb194a2b646878d97007a37dc73f816f1bc539fe5d98dd50bba2b645f591051a1e365c01e8dbf16be225c72b8b15143e3a7488a91b69a4b349472f51b792c6432a6fbccd7195e1bc475d85471bee24748db4df796be225c6fb8e569a1f27cc5c78521194a470e6578bc91a913bae0ab8bcd194a32bc6a44e7b98ca2d7c0ad8d4e95f72ecc5f58dbf17d22f8c57d90ff1cf63bac63291c30b1a2d9c5b08d0f098a397a687c5dd1baa35a418a9084a38738645b38b6118ca470c6b48dd50bba))) (q (q (ReplayFast.packedGroup 6 0x3f3c8fb91a51aca43a470e922b17d22d7c4fc8ae7237a35143088b8923960e7468a8a2b237e335c7299225243a1a5c8ad4f159b2e385c0c680a51cce3fa478a8c049b6742146309132a1d33f3c87785dd1baa35a48fb91a5145643a466b8cc1237d43a65d990e916c243bc2ee8dd51ad22d9c6d99085245e3f3c8fb91a5145629ec5af8cfb199a44dc6a28c9b17222fac88287491ca62eac5d38ba515ba45e48df8ee11b86349465c89590c220a343458d971aa6345470b90151b1e2d047788c04a45f3f3c87785dd1baa35a48fb91a5226e28ac53d8b5f19f630bc61d87491ca62d9c5b08add23f63b846ca8813183e2bb49178f2d1e6e399c5808b2f1c5e385c1c88afc9b6743a46a28b9121de17746ea8d6923ee28ac7e791a51ca636cc8c28bb321d2351464d8b9121de17746ea8d6923ee3f3c8d28beb220a394c5d58ba71a4a365c1ad80a51b1e3014308827523960e746db8d15001639843f78e14a30b330487785dd1baa35a48fb8a2b1f9e46fc8d24db38c22472c1ce8d151b66489490e8cc1237d487690e811905d2399a90ecc051b1e09ec7f44db397663f3c87785dd1baa35a48fb91a515ba43a45158beb220a2d7c3a48e531b2e33048df8e17031a399a692cd4519362e441b48d25179a23c450b8e74a1d343bc2ee8dd51ad247dc7e791a5145643a466b8cc1237d43a66a290ef0bba37546b491f70c2243a42798c9b14563f3c8d28cc516be08ec6818d6316ce2d840118db319be258c842921d185e461462d8eb8a1d343bc2ee8dd51ad247dc7e791a5145629ec5af8b6716c2333467d89632109489613a922496d32f4488ac6511fe543be70c8fcf21de28ac88a8a8316d246946bc8d4519022d7c5b38b612102364c8748d7916be445451590811b260fd45d98e191a8a3f3c8778a2b09e62fa45f18beb1b7e2e0487f8d7916be445454191a523ee35a46bb86ab16ce2d847258bb317d22f8c5f58dbf170243fc6bc8b5f222a28ac8408d931a8a44145d48ba5199a35bc4708023196e3fdc73f8ad7154e365a725cf21187230fc6238c2f186643ec6978ca11fde392c6a28b892499392e42f8ecf197a1adc5038e3d18161e9c72550e99cbe447487490fb187230fc650892d043e32dc6b88e7a9c97200c72550e1996e43825c0ce191af22d7c88a8fcf21de28ac8408d93150646946a28ba9174a2d9c5b08ca3195e2e0470c8ca3150632045af8ba9174a2da45b38b61223a43a487d8c39187e24b40a28d711da12e0672f85a9118e2e0446385a909e6328c5d48ba518f642cc9388b43208e23825c0d0fb185e3c846668d6f11c249345c18ff6a08f36dc8094d7191c212cc6db8d711d9e2d0c35b91cb208e2e047d15115976628ac6bc8d771a8a2fac6df910516be03945f48be31cae2e2488a8e5f1ffe365c5018a9321fe47846e58e0519e2444c42c8c0b02ca3ab2702cbb31c3235147e790ef1456395c5c491151cbe2fa45f18beb1b7e44147ff8d97152643fc6e591a516ce2d847028bb31f9e28ac56f8be917c62fac6df8a9321fe46948fb8d690d8e432c92892429c0b444c18a90fb185e490e56f8a0316be225c7908ad1143e3a726e5cccd17a23b9a8f0cbb317d22f8c5f58dbf1f9e43bc51591151cbe44147ff8d97152643fc56f91a523ee35a466f911319e21b1c865925117662fac51591151cbe44147ff8d9714062b7c5af889723c20f2c7908ad1143e3a72928ce1916be27e45b38b61188e30cc80d8d2f119e3fba889cbb31a8a2fa45f18beb1b7e28ac88a8e5f220a3ffc6cb8a9321fe328c51f8caf211e442e6db8ba295272ecc5018beb1b7e2d7c1cf8be917c62a4c8f08aa715a22c4c67c8cfd1a220c141e58d2b1e413ffe5d98e19222a397c7e790ef145635143088b89234a47dc6b48beb1b7e2d7c4fc823b17d22f8c5b38b6106d23ffc5d98e57179a35141b4911517123f3c87791a523ee35a45f58dbf17d22f8c5d58ba50e3e354c68c83071086370c73a8cf1142e215c88590fe9fff2cfc8e5908f18a6326c87d90ff219630bc2188e651ffe3ae2914c5d907ba3aba773cca3195e3b9a88acbb31a8a18445c48e5717d6441427991151f9e43bc6a286111712395c8d291f71ad233049148bb31a8a2fac6df8b5f13f22fa45f18c531936444c86552299d8a1c7c68c8bab174a24343288dc2a22b365c1b48d430e3e34645d58ba502ae19446e150ef95ba2ecc6608beb220a2d7c3a490ef1b2e28ac53d9115031a3a8a88acbb31a8a44545af874919822fac88290ef1b2e28ac70b8e5f09e6346c91492511ad22e9c5d28e571b96490c7028ef49c2f29ec1ad8ea2a4872ecc6a28b8917d636fc5af89f917d22f8c6c084c5237a432a88acbab174a02fc88a8e5f24862ecc88a8e5f046623645f5910521de365c9148cc11af235147e78dbf16be1d245f48be3174e2e945b38b61031a385c77a882f098a3b7c87f8c9b0d6a2ecc5f58dbf17d22f8c5d38ba523c22a4c87f84c51bee3bd2921ce57121a19446e14e1794fe28c474d8c04a22b2ecc13c8a6117d644148778d97198249446b48d451b7e2d7c3a48a0306b6478488a90cb1722326c70a8e17248629fc751524399d235e45d58ba71cae128439a8c0510c6398270bca0306b62d7c44b87491aba2b447514a9397d22f8c54950ef976648a466092511ad235145f58dbf16be) (ReplayFast.packedGroup 6 0x36746cb8bcb16563c2467885131af620ec6b28e1b195a34c41ff8d771af2177438e85471b6e40fc1659119235d2ac675d83151ece30749308acd88c64692930cbcb1ad2356c6f68c1d24c237f416590eb1afe450c66b8b952421442e0ad85131822486c8828d7b1076359470d8d991b3a365c2908b231be62f2c6788cad02262b6c5d28fa5198239b48ae8c53188e442c53e8f3119c237647fb8a2b199a3c92885cb3b02b614846088f09165634c41ff8d771af217746ea8d69221623cc78acd691ab63d9c6f691a51bfa2e643e18d7f22cf459c59f4d99a20a35ec41d811315b63304810510b954643a48809085234a0c54885918c9bbf35a46ad8f671bda46946ef8dfca20b056c6088f09174a486c6bd883b1216371c6f491051b323c5459490cd159a056c784890b1bd23c545978b2915b6486c6bd883b02aa31ac5588d7b1076056c784890b1bd23c545948cc121ed2ac66168aad156240848a98c451d812b366cb852115992f8e6fe90259a0a4692930cb3b1ad2356c7b38ded14563ff46fe8a7b15063fa46bf926123493c566cc910502b63044784890b1bd2486c6e38ba51af620ec6608fc91e2a056c90d8d7b10763ed46ce8b13204a454a78acd970a422b3659d82d702b630447848b2b1a620ffc6bb8d790bba37545f58bc9159a1c746a382a1159d394e7b391a4959b2cec65782d718223c245958d3107fe35dc6bc85dd15563af46f6811b24cf499c6fe4f519bfa37b2567cb8f1ded366656d815b1e12242c6f4921b1af620ec2898fb502aa31ac8f38e1b219a318c6378d992086406c55b8c2d15522ab47bd8acf1ea130b60ad8f091ca2242c9248f8aa04b31247a84beb994a328c6f68d7f1bf944160ad8f09121637a47288fdd0c3235ec41d8fa518c244145f58c4f164a2cb4811902515923cc49248f8b15763bb25f5c15b1e12242c6f48beb185a31846bd883b02aa242c6358fc9224a410c5948f7b159a3cd25f5c15b1ca23c246bd883b1fba39945f5510582b639447848fdd116a268c5f5d2491e51370e61d8c2f1ef52e965d28a2a95570c546ed4b2ba4362f845f38df2974b2e9462f8ae102b635ec41d851317be486c67c8b2b164a2aac5398a7118be2b0c0ad8f091fba055463588cf07a63ca48208dc29557330480c4b2b82b6486c5d28bdf0a2633e47848a7314e2317c5708ac31af620ec7ee815518d6406c86688cf20823ca46198f7b16562aaa681cd771b561d1442187c31bae340c7f551bf93e636ca6e1cc331ef5486e5d88dbe97bf2f745ef8dc71b7d2e965708c5f1af620ec6608e6c97572cec5c78bcb1aee35ec02b8e751a4627cc3e18feb1b1e36ac91a8dd71a07465c8d24d459a4e350a5b0caef15ea13d287acb1b163a43d292ec5e524b931665e58179172e39d276cc8e1057a3b62806cc0720c234c261ac7b3186a37825d9ca9515362eca826cc231a7d2aae56d8ccb15553e3e53d8f8e952330cc5484b63999633ac5b1507f963641fa8b1cad918ca458a7e9c867110e3f4a71acadf19d638d28dacc9f126e46d285ecb8f06ae42f28d5cadb235546366508b9323192a2e545904ca0872a2c8214c3d96ae30f2863cb57218d2f165e28b4d20192e865e28b4d1741402e579900a981330242f84d879b0e17c288ccdd5223144ce56d91329c331dbc70c51c38a42470a6edccaf1bb53efe26b8fbe97ab2f545b08c5897b7325c5ed51c983e64722841cadf210536466688d909a3b2e5468e4d118d6a3442701c4511c05385e5758e16a37317a48dc521f95b2487a6c0cb891b01465e53f91969d3729fc74d51db95be476a8bbcb9522ed34f658b8d3ca30f14b48c34ae798ca353a68fcb931a3d348e3a28d22a19b2b6c8664a7588d229d2901cb91240533ee53d8cfaa28b1dbc8a2509595c2425282bcb9120ad36ce65286970fe62e3c8e15191a3223b3a880d1011a09306e8d185f117622ebc60d522ba1d246bc6ea8d7ea1d32a3c6ea8d7f1c0d47ce58991f2957f2cec55f4d6598c6066c6c151f7a00a3d82871cb89192a438a7e7cc6320353a2647f85d91d1135b680d80ad1c852ece7f78d2e9c3332b45e58d48a1a32b64296902e955735ec41d815518d62aac760901a9a632d846984e5d96c2434472e50fb9c3243ea6cbcd9717653c267848bb296d72d845b54f0d96c23c327cdcb611f353fbe70c8fee9c9339246b64f0f96c23c3a78bcb611e2d3c6e5b08f1a9e332d8478c4f9d96c23e727b2cb611ec93c465b08f109ebf2d847af51a396c23972613d1a3184d36fe6df8bb29e072d847814b5f96c214225b3cc5f15c2407a877c54108592dd65d98c1116ea37ca893cbb31b7e449c6cb9149180d45f6633917c96c32cec5b090ef0bba37546b48b6716be3f3c8fb91a5145635948748e1d245636cc8dc908515ce29ec6a287491a06358c5d58ba51d46335c90d8c4718ae3c8469f8ccd14b606446e18b89051a354c8e5521b9f9e43bc2ee8dd51ad247dc8d28d6521d238745b38b61245628ac53d921b16bd46e653d8c61243536ce7e790ef0bba37546b491f7234a35948748e1d15ce2d9c5b0922b145629ec5af8db31766340c6b190ef0bba2d7c4fc8d6521d238747e78dd51ad247dc8d28ae716ce2d8491591b91a7e28ac8df8d450c222fac88287491ca61adc78a8bb317d636fc5f18b6721de17746ea8d6916c2)) (q (ReplayFast.packedGroup 6 0x354c1838db70e3a1c7c7ab921b1dee39d41508df3228632b47738ebb0cc648be0368caa9a4f2cec6b6920b17122cac1ff8d771822486c2898ce71a4e358c6948dbb1fd2363c5018d97179a0f7470d908f0e3e354c183913b1dee39d41508df32286198c7734d2799ce35b49058b890c222a9459583ff1aee304490d8dfd1aaa34146938fe91b1e280c6cb8bcd22ae210c73a83071aa6472c887908f1bda430c8d291e7245e4492693cb3b1ada339c9058d2722e235b45528d551bfa29f463088f31bd945c626191a69a4f2cec6fe8d0515b62cac1ff8d7724363fac26191a52152479c8ad8d27211d44ee89d921aa4172cec90591711a9a28ac55291311aaa30cc5408dfd22222cac1ff8d771fd2363c2c68c2122a629f463088f31bd9454e8d282151bda430c6309153064220ec6158fd1118a42726a6cdbb1a9a3e7a8b8cb3b15b62cac1ff8d771af217746ea91711a0a37f45b38d7ea2e32cec905917115b62cac1ff8d771af217746ea914d1b76363c5b38d7f184237f45cf8c6111e637b25cfca2b154a35546198dfd173e29f410a91a4973f37b4861915310763f4484e8b9f23d5453656d8ba51f3e317c80f513196762cac1ff8d771af217746ea8d631afe34a42c68d8f1b75444659d8b2b07fe35dc6bc85dd1baa341491a8dfd1b1e16346bf515396762b6c59583ff1aee35e42ee8c112436408c736901922a63f2467891e722b6371c6648d97222234fa53eca2b15022b6c213922f14fa4064514913096cf2e945b3517196762b6c5d28b2b07fe35dc7f48dbb1f3e2d9e62f901ea417482c5b34d2184c2450a8f2caa523c92d9e59d8ba5154a2cac1ff8d771af217746ea8b671afe30846fe8d551a5234146dd8f051fd24794608921b1a42479c6ce915b1b2e166c29091149a4328ac6198a811a0a2e945b38cd11822486c2898d2116560ffc6088cd702ae135c6cb91a5237a45c48cc4d219a4234148a6916b14562a046688adb18d630ec90d85131dc2204c4a79021064248745698cf9162240ac6598e1b0de23ea28a6d1a50bca2d445bb8a631a3245345158c331502486c289832109a248746158c0d19f233346708bd30e49453689282151bd934866cb8d21171e14848a68db29a43386c57c902aa3cb109c861862d234936ce59d852116560ffc6bb8d790bba375490d8ded17d61a5c6d98e191be53ea62628cf6a2d728ac540916aa4172cec5528a2b18222cac1ff8d771af217746ea921b1a9a35fc6108dfd1aaa34a46828a811b763c147f4920b02ae135c6cb91a51b3a109c8b59198a4173344515921b0a26482c5158c331502339c4d1914ca41737b40b78af917a2194472d8e1b23ce3304815516b8e7a3e9c8b5502b98c630cc5408adb20460c84268883b1fc630ac6068fd920561c6c4488b02a29b334457c8651229a445418c859b22b6449471b883b19be482a8a6ca2b2436144c70d91e7224a0c8441d8fe318563f448a6902a9c5f304401e8d9702ae2f3490d85130402386c3288e5a9a9b2e946a64d6d96762ce459b8c1116560ffc6bb8d790bba486c6f3908b1e1a3c447f48d631a8e418c56d8d6d1c5e2cec6b68b3716723c346db908b1ac628ac59583ff1aee35e42ee8dd51ad218445c4910f21c6350c8e58c2d1a7e13cc8428a7b23e23ea2717d22b1c5e00f46cb8b8f179a16346c781571d0239d41508d2123c935b659d8adb166e2ce47868db716560ffc6bb8de71af217746ea8d69145629cc90d8e511e12144c6738d6d10763f44717922b0c222e2451f80232396386c6c7908518c610c4617909d1c46268c5af4d6d96762b6c5d28b2b07fe35dc6f38fe9166e2ce47868d4722b635e42ee8d6d16762cac1ff8d771af217748458d631bce3fa459b8b391e1a351c8ad90cd1a7e0d7c6db8dd51ad22e2464a91cb1a3e421461685e9224935b69158c5f1ad938be5d28c5f203d37165e88071196e49a46e24ef18dda365a80acc6515b2407a65ccd7b01123a72900c7ef0782480477b511597a232bc88a4e0997160a848698e091ded34965aa8b571ec545e67c08c5d1e1200c422f8ec3188231bc7278de8974f3f147e0820f0e4a18dc5d0513797a232dc7f84b77971a2dda8afcd63211529f6619842714fa486c7b9903d23c630348b58b2921e2409a8b5ca290db22b6c6358f09204640848b5915ea45f0c8471d84d123c628aa8adcc11243633c48f38d9d1b2e2e3c5e688430a4239d290ec3211fc2486c6ce8adb1626287c74e5225a0863dea8deca1f1a752fa65c78bcd11e23a043758c831e25311690d85130a420da470d8e331f3d44ee3b7913a9d8333ac90d808f16e936165a984231b0a1e943924ab18a4232bc7fb4b2b96562ac288cc8131fa63cda87ccc3304b243e2558cc111e1234c28eac7ad12c630b491591d5210935f659d8e4917c2433c9158d311afa17726ccc4c308c6422a616d10123492b9659d8b1520c630845728d5d031a36248d24cff9b2e302467f91a29ad735ac8804ef38e16062c5e28ef2a2172c8c6f9921aa20b365c5da8c08a16b130c23190b4976b2c645f08bb51a012e966608b3b02b630445d28513243644146bd883b1aca386c7848b2b1a620ffc6bb8d790bba37548858c2d1cca2fac6b48d991b3a365c2908cf1164637cc6568adb1ab6015c7368ab11676442c0ad8c11243644145918df31b32) (q (ReplayFast.packedGroup 6 0x207c36c8f871f1237c474451e3a2ae39d2910cc2115b21634910922302aa478c10a91a4a4a73c2c6148aa51ac635549298c5b154a30446aa91ed1b2e3ec426191a4a4a7308489784c32349478e5158cc123c53ec656f8a2b18662a041ad90a51f62494c75151ed97a228ac619921b0a2645c468e8e1b234a10c485291ed1d713c2e5528c111ac6355490d8f0b18523e440118c211846242c6bd8fdd0112243c90e4f919f222e84785865117a228ac5528d631aaa30cc5408b2b07fe486c2898f91184218445c484f324d63b9c6a18b771c361c7c6a991a51d0a44dc8528cf91ce647cc14b8c0d13492e866108d970c222e242798d430e3e354c74283071d0237ca7c8c65117a2486c89791a50bca135c5a88b770e2a298c0078f911a2a34647428d9f11de37cc7418ba106ea09d409588eb1ddd38be2798d4296ef17945bb4f0b9e16339c0118c212446242c6bd8fdd0112243c90e4f0b82de3c2c1788b470c223084717922312163f74487890d0ca22f440b78c112436144c7418e5b0632034c70d8e851ae645e46f98cf91d023bc2785c4eb02de110459583ff1e1619445e884eb02de28ac5528d631aaa30cc540844116560ffc90d85131d0a44547f98df319f2386c62a8c8d196e317422f8e73052e429c14b816f165630447cc88191cc6145c8e38a2b18662a043a38cc11819471e5818eb30dda38bc6cb91c71841429e38a839d16ee404c8d28c21198230348534f0b8e3e3c2c667812b1032375c73188ff034e4734018816f184638bc91251cd98422e248e6521d99ce304490d8f090a261bc44388e1b1b2e45e48f986171bd148967da8f44a2b7264c7f951e59ada482c6938023171218442798d431aa60c1c38f91e51d0a456c5528c112436144c6f98cf91d02365c5898bf7222a2b6c90d85131c3648947e751e5967635b49058d2700462e2430884f31a86354c1838adb154a304459583ff1aee486c2898fe91b7648d46948d631aaa479490e920b00462e2430884f31a8636dc42f839d1bf6486c2898c5318c2318c62b8c291c363564275869706aa464290ed21d167630445ef811314562a9459583ff1aee3fa46dd8d291ac635546198a81246a47940118b890c2213cc6a1871f15b6486c8b08ce116fe479c6ce91451b2d2dfe59d8c1114562cac1ff8d771fd248d45528dbb1a52358c6aa91e517be2b6c736883b1fb230cc0898a8122c23384268814f1c5a008c5c4861109e6350c1ce8d670e3e31ac61d921b0a2637ac70d91451b2e2dfc1309142a43b37cc67c8a7d2152408c8d3921d1b2e0a8423d8ef9227648925cecb3b16560ffc6bb8d790bba318462b9267a4ce37b2742cbd30ca23a12740c157179a0a847404a7d9822486c6788d9d1b2e27cc1508ef89bd72f7c59583ff1fc631546398e7313262f3c7f94d279ada2a946938deb0a26486c70d8c6323ce2b6c53e8d6d154a349c289921b1bd6386c8f38b9d150e318c6358a2b187629cc7288f09022635940a784d110763e2c7ec8c331fc631cc8bc83050b5e3a446078cc1181a08145484a7d97be48946609022973b35b4552920b1a4e37ac5ce921b23ce29f42898c11243637ac70d8c6323ce349c6b6920b1712320456d8c6b154a28ac5398e511e1235346a98d1b060e3304811814f0642134441d8f8b1fb244445158a81186630347f08c3b19522c845ef8bd31e262b145698fe318e2400c8bc8d111b9a31cc05c8a90a22337cc67c921d1c42365a5cecb3b0a26486c70d91e7145629cc59583ff1aee35e42ee8e511e12325465090ab029e20ec7c58fd11fb245e469f8d591ac636ec6fe8d8f23d637b2855cb3b0a26486c70d8c6323ce2b6c59583ff1aee35e42ee90cd204634fc6b190c2a44b144c90d8e1b19f231bc63191e718d648927f1cf7b1d8627548214d4d97122cfc6318adb18d628ac608921b0a260da46cb8d4d15ee318c6358a2b022635945b1832109a220ec9128ad11fc23f8c7ec8c4f18e63dd48de90ab1a2135365ef8cf918de47cc58992251a9a049480d4bf795b631ac51581250332353474e5225945630ec5398e511e12053c268883b1f163f646199179244937ae6938d6d24162e243088adb18d6304490d8ca3147e2cfc1ce8d671bd6365c6ce8b7f17ee2e745ef81131dce333490d8d9d1ada2b6c5528a2b14e639447848cc12042053c2688f8b150230cc7ba4a7d96762b6c59583ff1aee3fa485484c3234d2e766b38441154a28ac90d85131be633e402c8b130be62b146a68a1f1d39353661d8a731ca23c2433289a51f162a046994bf79ada482c51f8b8919462cfc6db871d24362fdc3758ce91ada482c6938ca3147e2e2459f839d1ace30446f58d9716fe346c6408ca917be3c4c0898d4d09862e725fbcdf317f62fdc6578ebc9a9b2cec5438c11243635b49058deb1b2e367456d8b2b07fe35dc5a88d4d1b1e29f26a6d21b1b3a482c5c48aa5145629cc7288f091b9635341ad922d1e4e30cc7924d4d9676486c6ce8adb14562cac1ff8d771af217746ea8d69234a424c6198cc1204230ac1904b7fa43636745c4861115b631ac2208aa5145630ec5398e511e122b5c5bf8b790be633a474e8665134a17b47c58fb7150234cc0928cc1204129f685491a69bd728fc5c48ca3167e0e746b386110882486c8b88b7f179637ac6f95171a27628fc5c48ca3167e) (ReplayFast.packedGroup 6 0x35b65e9903ea3eb2cec8fa8d6d1e16332c59583ff1e1248245f7882b1ad92fbe4b18beea4132cec6b68b2b07fe35dc7f492090f5a379a904cb3b145647d459583ff1aee3fa491a91a51b7634a46b18f0b1ada2d6c8d792090b3a30a28fac1ab1ad92a266948d631aa945ce8b9921a9e1735b44158b3b1ada2cac1ff8d771af217746ea8f0b1b762a2459d8b2b07fe35dc7858dbb1fd235b45c58d790bba37546b48c9b0c2247d46db8d1f23963fac59d8d6d19962cac1ff8d771af217746ea8d691e1247146de91009fd736f484251f596722cdc6de8f0c951348ac6bf8dfd1a0a38a459d8b2b07fe35dc7f48d6d19963c2465f80c7238936f63d68d6c9e1735b45c58a2b1a523e7c6b18c9b2116381c0638a971e1636dc0058dbd151247ec02b8fd123ea35641388e149b7b38a46b64f0b967634a46b18d6d1f3e381c54b908b1e16184464d8b8b1456486c2898dbd201e3fac7fe8a3f185e47ec70d805718d210c461e4feb96763e7c6b68d291ac6422c0638f0b0c22475c5c58ccb16560ffc6bb8f091b7a36047fe91c51fd530f67e88e229ec730f47b14d6d967635b45ad90e51b7638e46948d631c0e48d46938a2b1cca0c8471d91fb1b324692693c9d91ff934662c68b66a1cb2cec6b68b2b07fe35dc6bc921b1e0a3fa47858e1d21ca34643788c111a3221c46cb802319ce1f8c59d85132436386c63191e715b62e945ad8b2b07fe35dc6bc85dd1baa3c245e88a1f1c6635fc70388cf2036349c0a7883b16263f6467c8de924160c147398c731d8543966c790e523ce2cec2898c112436439470d83dd16a61f8c5e892691b2e210c6c2921b15b6144c6308c631c3645c44ec8f509b0b2b6c6538b2b07fe35dc6bc85dd1b0a358c898836917d2371468d8e7321c6128c69f91f1219936161ee8adb16b637f470388cf203647c421889d91bd9439660892691b2e210c5e887e315b62d4c5ad8a2b16560ffc290917113b237148988e731bfa381c61b8ded0fe24392934cadb154628ac539921b1ca23c242898a031b3a287c9348a1f243636745018bd115b628ac59583ff1e12144c0a7832109a23f8474e91bd15a22c4c66b8cf91bd232cc6c2883b1fb20c8490d8d9d140647c418283cb1a5630aa6c2ce1b04c23614038903d1ce549a69348adb17be044c6609020a4d333e45898e9d0cca49a47c54f51a2623d42934ccc121ed346648687e316a6304490d8d19121a1f8c56d8b5316b62a8c515921b0a2649a47068dfd1c0e34144678a1f1a4e386c2628bf7064238ec4ec8ded23f63efc8d24d199b2e2e3c5e691571cea166c68c86510e492fde73289d91bd9383648692691c1a2cec6b1921b1b3a2b6c6358a2b187629cc59583ff1aee35e42ee8dd51ad23944784812507a6233c69f8f8b20a62fdc1af8f39007a29ec6bf926d2349383650f8b3b2436367456d8b2b07fe35dc6bc85dd1baa144c6938e1b1c1a423c88a871e9c1b35fc62f803d1c1949a690d851315ae2c4c9348cf89a4f486c6ce8c630d6a383680d8e0d1d3949a63288cb324d21c92905cb5318fa0b0465a8ba71db147c641d8fd9029e3c246318c0f1db631bc1828de8a2632cec59583ff1aee35e42ee8dd51afe44c45b34f0b96b62cac1ff8d771fd23c2c4ec8b3b1456475c8d28a7b1a52358c7038b2b07fe3c2461491f123893c2e6948d631b3149b62798b89100a49b26b6cb3b16560ffc6bb8d791ada3c2c6b6920b1a4e47945b48023171218442798d431a36003c6a98307073a3e5c7ca8d671bf61c7c2208c1106aa0f7c64a8e6b1dba3e648e991b1191220647238b3b06aa2b6c2208b2b07fe35dc90d851319d6367435a8e1b023644546f98d5f1fd22f3c2f990a91fe62df48d388c324b9391e6cb8bc91fe6230c73a8e47227640ca5b4c8f323ca35b49058d2700462e2430884f31a861c7c608921b0a262da459d8d6d2416349c0118b890c2213cc6a18d1b001e354c183839d1ace2b6c2208b2b07fe35dc90d8a7d16762e7459c920b00462e2430884f31a860e748228da50e3e32045528b2b07fe35dc90d8513221632a45e58cb31fe63a144c98fe91c5a31fc7398dbb1ec630a46518e1b23ce42ac63982d510763f645814a7d9b8e016453e8e8105423fa42f990a916fa469c23d925c96d3365c35a8e1b16560ffc6bb8b69222a3fa25b4cb3b2436367456d90a90986469a785ce3920c638746c488f31e16356426191a507be0d545528d631aaa2cac1ff8d771fd23c1461490a5225e30845b48d8f157e28ac5378c11244232545158c3315022cac1ff8c112436144c38f839d1aa637ec1838e6b1912481466680711eea3f6c7398a291e6a0a5c70b919d19f2365c6918dd6a40b2afc5e88a2b14de48147f98e1724a548868718bb706d2481470b8d96a15f2e2449690aea4a70da46cb4b69992a2e241af80231d8a1c7c1ce8dfb1cd632245b44f0b94562a946b18d5518662a0459583ff1aee3fa47828f0b1b1e494c91084eb16560ffc6bb8d8f1fd211045158c11243618445c4892d23960e746a98f99060e333c10a91a517a2478c0188a2b15ba2e2465f921b0a26280c1ad8a1f1e863dd46e58e1b08be3d146608fb31c2d3d0e501921b069e26943628f431d3e3abc67a845f034e0e4477251e39b2e0da48f18f0516560ffc6bb8e5119ae1aa40ab8357234a363c6eb8a7b233a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x37b261ecc3d1bad2d4e56c8c67203e05547ee8f75121e313c59850e5a2ae486a86fcc111e16365c90d90df21ca455c5ef8f5124d247d4659836914562e545e58b2b07fe35dc6bc8e391c3a3c149058f711b0a243c7ef923716a630a47398ca11bd645c459f4f5199de486c6b291e723e145c6670903f0e3d36168fa854115062f7c5988c4f1ee9482e5ef830516560ffc1a787471662303c6398e7317962cac1ff8cf1241549a664d8b9517960da459f8db71aa6002c18390170fde3bda5a9cb2b07fe2f2c905cf530b3639d466b87451a4f48a46eb4b319db62cc475950e5a1be2f7c7f590e517be47d41828eb3189e28ac54185411ee943960aa834f09a2359451591f516560ffc6bb8d790bba37542a0901f1afe30846fe90631a0a3aac13d81ab234930f66a390be9b7b28ac8fa8a830a823dd27f5cbdf23ea2cac1ff8d771af217746ea890f09b23f747db8d65230e35fc6108a2b1bfa418c91b8e291bd937ae61b8e6ea1bf30447858d9721be10c459583ff1aee35e42ee8dd51f6644c483b8d631afe418c5d29186a1bf486c8ab84a308622f2c5ef91f516560ffc6bb8d790bba37546b48d5b172a32d46f68a2b1ece30a46fe8dbb1ac63c147398f530b3633047dc90631aca0c8471d926f234a0da486f4cb5972a320490d91571796328465a8f05189b27644798de696af2de463c8de6996b32a459583ff1ce632d44578c7b1bb240d481b8c9116ae23cc4ec8b6b1fc32d2c5a48b86a0ef23cc4ec908aa263334459583ff1aee35e46f68c291bfa44c470e4fb388623ee27a9ccb5115e40fa7dccb2b07fe35dc6bc85dd1baa35a47dc4b6396560ffc6bb8d790bba327464992669e172f7c8fa8b2b07fe35dc90d8513162a0fe47858b631676386c30b8e9d01123f647a98fb317be47d458a8b6320ee2f7c289921b1676386c8fa8b1507f2185c74e80891fb235ec4d2866516c63c2c59583ff1aee35e42ee8dd51ad23f8457683051d8634ac62a8c73179e39cc4578993189a418c8b99037035620ac7fa802323a931364c988af179e2f7c6268c21004637ac7fb84f30e3e3b645c48c8b24313f865ef851324362cec70d8ce523ea2c541fc86171d3a19947288f0924923e2c4dd83051fc141de7828e390f5a20ac6f34fb39a2240b46108fab12c6418a816d1f5162a2f7c1fc86171d3a17b43328b2b07fe35dc6bc902d23ea2c545ef83f90c2e3a742f68fb316560ffc6bb90771b1e36ec91a8d59166e2ce40c88feb23ea28ac5418255234a06346608ea29fd7415c1ce87ad10563e6a816ce391c3a36246c78aa9086246943168c28a0ef2cac1ff8d771af217746ea8d6908623ee64b187ad10564212554d1f5249228ac2a08aa897df36dc82b4f53a3ea2c541fc86171d3a02247ec91790cc93f866688bdf0c2e47d458a8e9d01123f647eb8fd11fc2303c7618d2b1ea631cc20e8abd15723bb47714c4d989a0c147614b3b84c23c2c5ef91f5162a2d8c9048b3b17de3c2c5ef91f5162a2d8c9048b3b195a1bc47dc8ccd098a3aec38e8bcf1fed3ee63788cad1f72328c8c684c51d753ee63788cad17be0fe48fa8b1516560ffc6bb8d790bba37546bf8c21145637f46949063150637b46dd8c9f1e0a2f3c2628ebb1f72496c2a3812b0ca240fc6eb8ce111aa10b483b8e3497df3eac51590d5995a28fc86a8ebb19be2fbc5ef91f5162a2cac1ff8d771b1e1e2c2a08e3501123f547554bef9c722e4459f8db70016405c5bc87ad1bcd435638e8db7147e423a7d5d1f5162a2cac1ff8d771af217746ea8d7f184228ac6fe8d29150637b46dd8c2f1b1e1e2c2a08e351f563c92904cb2b07fe35dc64f8ca320c630828c6c71d1b6e1bc48474fb996560ffc6bb8d790bba37545158c2f193e35fc6fe8d0523ea2a0c3788b151d761c746c68fb90bda357466b818d1d9217948d24b3b97be47d458a8b631e162cac1ff8d77167628fc6108f8520c52cee7858261167632946568bdf23ea2c545b18b2b07fe35dc8c68ca5195a1a5c75d871d1b6e2f7c8fa8b1516c62cac1ff8d7712c6418c8478c20a31b463459583ff1aee418c18a9208a31b358c6108dfd1a0a49245158e291c72363c3c58e350cca02242f68fd5155246948c68db70e3a435475d4f8596560ffc6bb8d790bba37546bf8e28a1ab337c86a4aa99f6647d45418e511e122a7c70b8f8b15523ee2714ccbf0b3a38a286acb2b07fe35dc7558d8ea41332946568ebb000e377438e8db716560ffc6bb8d790bba2e2c2ce90170d1e0f04807922a96c7044c5b14b3b94562cec6668ca5195a47d459583ff1aee15045e7920924b628fc3788c211b1e43528e2cb3b2389379e59d8de69b132cec6c450639676418a91acb3b2469477659d91dca34f2cec8d34ffd96763ff28cfcb3b233d336659d8b5919b1395e59d8e569af32cec6bc4e5f9676397a537cb3b15ea2bbc82a8e569b772cec6dd4e39967638e2904d1f516560ffc34b81451ca944a666691291da53c2e90d8bdf198a0fe48fa8b151e1648240448d7b203d482674e8d9d12c64822785d1f5162a2f7c1fc8f0b1aba3a74598921b1b3a1e2c46a818d145629bc80f890b1fba3ed47c2861917de30bc2968f45205a33049074bef96762cac1ff8d771af217746ea8d691ab630a47b38e1d03564692904d1f516560ffc6bb862d15c93c2e0448d7b203d) (ReplayFast.packedGroup 6 0x4776608921b16ce365c8ab910b179633848fa87b321be2cdc59c91dd145630ec5578aad022620ec7ec83211c763edc0a78c63155631ac59583ff1aee31447f1904319ce27547588cdf196640fc3a0859b159e33a47aa8ce31dea130c4f987451b1e36ac6eb8e9b234d34f64c98ff6a28f320c5ca8b53170e210c3e19006a3bb2a8c59583ff23ba2dac8a38f04996b144c90d8e1b18c62aac56d91f51ca23c2465a8d652046233c7be8f79162e31bc5568f7696cf28ac5b385ed1f6e29cc66090f79556394478490f71a7a3de25b3d21b16ce47d458a8adb16560ffc6bb85132262339c01e86b51c36287c7538caf031a3c9c7d68d8f1b7648d469491a51ac6366279fcfad1b832cac1ff921b23ea144c62a8cb1195a39cc67c84691eed499659583ff1aee3eb46c78dbb246a34a48d28d631b313eb66518f29098a463475d4f2796560ffc6bb8d790bba37546bf8dfd1a0a36648d25131a3ea2c5456d8a1f1d392aae2688c1124362aac6cb8d9d2262330487b513189a2304490d8aab1b2e36748fa8b2b07fe35dc6bc85dd1baa35a4898924915b639447848a2b15423c9c61d8a831f5a26946088aab1b2e2d9c59583ff1aee44c46aa8d631a5236ec6c78d790bba37548fa921b1b3a3a5c7828dd709a2433469f8a2b150630ec72892491e123c9c5508adb0d6e49948588dc120353eb68368c6124ca406a794d21b05ae09846f94b25862a32bc75d4aab955644ec290913124922b6c5d28c6b243647d47288f090a262c945618c5f1e52044c4678bdf14563c9c67c8a83162e3eb44fd901c9e532c9462f84d115b6330480c4aaba26249242688adb23ea39447848cb5119e28ac5508f2718762a0c932526796560ffc6bb8d790bba329464c9266964b2c9459583ff1aee35e42ee8dd5226249242688adb18d647d47288f09155631847328a2b1aaa2a847958f271e523e2c61d8a83185e358c6bf8a8b246e34a469f8c95172a2cfc79f8dbb1b6e31546c7871d24ca46fc65a4aaba262492456d8c6b243647d47288f090a262aac53f8b9d0226233c5ef8a2b1e4e33e461d8b17024a3eb25cecb9d155633048988a2909a22b6c59583ff1aee35e42ee8dd5203232d46298acd1aaa35fc5ca8ddaa37f131475d526595b631ac8fa8f09022604949328f4a959b0c548fa8a7f243643ac66b827b159a2cac1ff8d77237e363c6264acd9be62e3c70c4b9d955633048988a2909a22b6c59583ff1aee35e42ee8dd51ad2486c8fa906d1bda30a4467923d153e37f46dd8cb5173a363c6bf9261098a46346f9811b1c4d2aae59583ff1aee35e42ee8dd51ad244c46ad8aab183a3d9c56650f188c64692555caab154a2cac1ff8d771af217746ea8d690c5a27646164aab96560ffc6bb8d790bba37546b4905320da18b48d24cb5a436144c70d91e71f9d2c962688cc11f9144c62688ba518222cac1ff8d771af217746ea921b226233c48f38d9d1b2e14845928fc91346109c5e48c2317d632d45558f14964b44c456d8b25243644c48f38d9d21e233bc2fd84d115b62e948fa8c5f198239b480c8d2d162e18c480e8ac323ea2a1456d8c6b13f628ac7d68c331e612c966608c112436479c6ce8d970a4233c45148b2b07fe35dc6bc85dd1baa47d45928c5318c228ac6578bc9196a2aac75d8c29098a36ec78a926f1b1d2c9690d91e71b3a43c467791f5150a17ec2688c6b1cda34b43188b251e5e28aa65acbc9195e148438e85471a8e2e3c73a89f3108632d26edc3150a4232bc6ed91c30e3a151c4f988431a8e32d2797cc3b18663cbc79a904318a141de652831517321f0c8e1513189a2330469e4fb39afe2f8a69ecadb243647d42899023204234f40898bdf19f12d9e90d91f50f16280c6ce91bc9fd7327c8694cb5a436455c5e48acf1d320a847a98df2a05b486c8ab8b2b07fe35dc6bc85dd1baa35a43e18efd1a8e16fc77a84bb0c5a118c842520b95c2353a5a9c369172a39d286fc3dd23ea304486f910b16560ffc6bb8d7924362d4c9058431094613647db91571aca40b49348cb521c940b68168feaa1bf365c58a8d3701123f6486f8d10a1cb38746144d3795be34da905cc112436482c8858bcf21be365c8ab84a308620f746778b2b07fe35dc6bc85dd21ca0da49348cb51bda30a46fe8dbb1c3a358c7828d6523ce39cc0a791791ea634fc38f90e2a1cb482c21883dd16560ffc6bb90e515b22d9c7d990632262358c83b50e596560ffc6bb8d790bba37546bf8dfd20ee37b2816cb2b07fe35dc6bc85dd1baa319c6bf8dfd20ee37b286fd10b07ba334459583ff1aee35e42ee8dd515be437c6338c6318ba40b46bf90771f55482e8858c111a22365c5a9cb532416314c5ca8bcb19a232cc1b490e5167e1c7c81f88af092a3a62905cb5307ba28ac5ef8f51179647d459583ff1aee35e45ca836921ca49a471c8e1d1e0a482c6c2890f1fbe48dc6148ca1167e354c1838e751dee335c31c8d2696a72f7c1ee8a2b23ea2a0c2a08b531ea22cac1ff8d771af217746ea8d7f1842418c6f58feb16560ffc6bb8d790bba37545ef83dd145647d4541854116a635fc6108f5120c637ac5ef83dd145647d4541854116a630846948dbb1e0a3d4459583ff1aee418c5ee8ceb24362dd45e58b31189e31546398e73115e36f46ec834f1d5a3aac2ec8cd7187937ae6fe8c691c52)) (q (ReplayFast.packedGroup 6 0x32bc6788b2b07fe35dc8fa9209150a36747268a2b001a427c75d871d000e36dc6ee90d320c62cfc6104d9d8a26486c3768e1b17462a146788f6f1ee22cac1ff91f52296367483f8c371455452e5948f6d1ed647d458a8e51169e1dac46a8d9a974747d45418a2a9b3b427c6ce4a8596560ffc6bb8a84a13f1314397909e9b3b32bc6ce8ba2a0ab3c247be8b2915be47d43c58a03143e38940448fd520a941de8fa85411455383e8fa8a83145541567b68f6b23ea39446d08aab20aa366c2ec8e9e955747d42a08a2a950b1bc451f8d199b1e30846dd8d2896cf14b47214d9d97a243847fb8e730ca236aa76bcebb17ea3b5a65acce52492304490d8cb5243636745b34cb59b2e32d479491f51a322a145478aab15b62cac1ff8d771af2177490d8f090a2614847078a2b186641dc630914b134630346708631247633e47be87410b3621a42a38bdd179632b47368e271d762b3c1908bbd1932328c91b8bd721d230842ca8d291dea464c6dd50779a3228ac61985211e5247d45428aab20ee28ac5558d191c1e2e9459583ff1aee35e42ee8dd517322fac611926697333c147db8c330a423ca48fa8a8515462cac1ff8d771af217746ea8d691ab63aec2a3923b181a109c5cc8c2d234a23cc7b350779b7648d46148ca5164a41dc2a391a52476109c6064cb5a3ce32d291dd21b23ea144c6708631228a33e2707ca2b0e5e13148fa8a8516560ffc6198e551ee934666088aab24922cac90d91f51ca23c247bc8aa51a3233c48f38d9d1b2e383c5158e5124922aac7848f79025e47d453f88cf154a2cac1ff8d771af217746ea923b1c3e2fac7fe89d924562e546ed4ffd9ca249245558f091ef248ec59583ff1aee35e42ee8dd5119e47d453f812f1c3e2fac2908ffd1bda3c146fe8d7f172a2cfc6db871d1f6e3aec397914f207a39ca707ce0f14563c548a790f71cca48dc1904f1594562a94608921b23ce36746cb8e0f0a4233c459583ff1aee35e42ee8dd51ad2144c78a91f514562a94608921b23ce36746cb8e0f16560ffc6bb8d790bba37546b48d5b16422c5c5948df3239229d48428f6708c646928e4caa51c1e2aac59583ff1aee35e42ee8dd52392328c8a38ca323ea2a0c2908f6d16560ffc6bb8f051f6e3eb47d38d8f19ae210c8775147a46a2e648d251c99afe37f46828ded234a39945cc8c9923913c5667c8bcb195a3c545528a7521ed3c5678a91471cca326465191c8a28f3aec38e85471a8e450c1658c2d24561f0c8a34d199ca249245558f091ef2233c6088adb16560ffc6bb8d790bba375490d91f50a262d9c65a8d97227614845158a831a32458c91d849920420c8471d90b723f6335c5f58acd229e3ff49308f051be633e47d38b171b81458e68c8c1116ce365c728924915563c247bc88cf154a2b6c5958e0f229e330481090f722c62f8c8788ca3172a148459583ff1aee486c8fa85131e0a363c4f98f3f1c322c5c67c50f1a46a43c46f34a75a2c639927dbcf6f1ee22cac1ff921b23ea144c6588cad1ce633e47bfc00d186e41fa5f1cb2b07fe35dc6bc85dd1baa48ac6bf846317c543de59583ff1aee35e42ee8dd51ad2356c8428f6721e1472656d8b2b07fe35dc6bc85dd22c630bc61091c91a7d453e1ff8d7719be131439788591b1e36ac7398e631ffa30c44468c611cca22d48a74b99a2762e643e191c29c1f44ec59583ff1aee35e42ee8dd51ad2276483b8c2c9a3328ac6088b671b2e44ec728924915563c247bc8adb23ea346470790f706423dfc290913b1ca249247848f79154a2cac1ff8d771af217746ea921b23ea144c1908fb7246e2fac59b8b391e2a33e458b8a751b8239cc3978ebb0e3a001c6db8b6b13b2377a7bfd2371e0a48d47fe9077234943de9248cc121ed3c5659c8b3716560ffc6bb8d790bba37545f5852122762f2c78a8b25000e151c5b582cb2285383e4678adb14fe09ec24c90b71c1e40827d3c52122763aec38e8d4705423be265ac5132436386c55591f51e1232d40a7883b1f6e3e9c7bf8fd11fae3f645c18b171efa044c2d783051eaa47d458b8aab1e122b1c7288f3115563c247be83050b5e044c86f8c6315b6107455e8ac11572079c5838f511d8634ac6398eed1dc53cc67bc8a2b23ea2b445558c331e62040c7ba4b83996a0c8471d8fb70a26304490d8e1b16ce365c56d8b2b07fe35dc6bc85dd1baa35a46ad91f517062a9483d8a8f15563dcc58c8aaf205228ac555924723e92abe86f88cf1f6e0c845b38aab1eda3dac8fa8e510b5e0c147aa875b1572366c5578a2b15063f9c71d825f225a3ba283dcbdf1b8e41ec8b28ce1145647741ee9237153e47c466f8bc9171e0a848168c2d13b2394a8eed1dd16560ffc6bb8f051b1e39cc1fa89f310e22f2465b8993153947766dd8d291ac648d41908e3b247e36648d24b83996a144c90d8e1b155639447848f79170647747d38f309707486c8fa8f0917be3df4318907a953b3fcc54e4ef99df22e0c77d4aaf9b4247d26a2cb9513e613cc6a28e749a7b3dbc7b88de10a2e402c77f51479796486c8ab8b529e6347d45428a2b1866330479851dd98222d9c6cb910b179632a486f91f5150a2a8c90d915715562b6c5d28c6b16560ffc6bb8ce10f6628ac61d8d33158a477462a9035207e37642cd8e33228e30846948dbb1e0a363c73988711a79) (ReplayFast.packedGroup 6 0x287c74e5055a3ea2c5490d851320aa3edc7bb8ce7007a280c35a8e1b22da45cc7d5516d9be633e48b68f850a26486c35a8e1b140600f48fa8b151e0a37047ec4f77a0aa2b7c8fa8b151e123ddc7be83f91d3a02246bd90d121aa144c90d8f7719f23c247be8e4d1c363edc8b9907e9f0b20ac3d68de6a2db11a48b6507f9b3a41fa86ad05523ea2c5456f8f091eee3df41fc8e9d011235ec289921b19f2393470d8fb722e6334486a90d11f093dde7db85132436393470d90551eda3dac56f91f5162a39445908df31eee312462a8c75165a287c74e80891af63f545b38fd90f16383c83b84f51b36176474f4f77a3ea2c5482a8f771e1611a490d8b211be63edc2898e4d1c3632bc8de8ce1193e45cc59583ff23ea335c3c5909f1fd629846898e13121234d45fe8dd0a37b46f455580891c1e3f547b68f6b23ea2c547288da10bde366c2ec8e9ea37b144c90d8e4d1c3632bc8fa8b1520aa3ddc78580891af611a45908df31f6e327c8b98b2b07fe427c8de90d29fb3327c8b98b2b07fe427c5428ed72476001a8decc9f22e629847098ebb150a40547dc4f0ba0aa2b7c8fa8b15143e3a72726d05523ea2c548418fb720aa2b7c8fa8b152436144c7268fb715be486c2898f0b237a3edc6348fb8a37b46f461d8a2aa37b41548de921b164237cc8fa863108d231bc6368ce101123f643328fb719ca3b0c76d867922f2337c72892491e123de4552808916560ffc6bb8d790bba41046288b0d18723f5c6948d3f1b76250c6498f051ce63b4c3d6922a9faf39449248f091ef23f5c7ea91f51ac628ac6e18a79152e3b8c0c68e9e9e1733e47858c691f7139367268cf91e1631a47dc4e4d98de3dda769ccb71722385400587111b6e342c7698bb7167d46f60448d7b1c653ede82a8ce515be47d458a8cb516560ffc6bb921b0a26418c5158c3b15063edc70d86b5237a3934289921b1f6e386c35a91f5196a28ac5418c3b16560ffc6bb8d791c3a415456f8b151552314c64a8f0b1ab233e46368d33221619940448fd922f12aa665a8e3916560ffc6bb91bd1b1e144c90d8fb71c361ad48318d631bfa47d45158a8318763c146bc8e1d20aa2b7c58a8aa9004613cc6348c5d1852356435b882f0322404c6db885f24592aa67858cf918da34cc885866501123f6459583ff23ea31bc7bb8ce108d218c47398c1f18fa008c2798993196e45e476c8d591b6e2aa2726cc2118ce3c2c67c8c6d18de34cc7bb8469221602246bd8fd71fb240547618edb0cf23b8a885cadf162a0bd474e522d9d9e23cc63c908a9553064480951bd8a26486c7db8e1b0d6a32d459583ff1aee418c6b18d8920aa2b7c8fa878b237a19942f68aa91b3246927dbccb51c723c145158b2b07fe35dc6bc8e1d20c6415490d91f51e523edc9168cb51c722cac1ff8d77221639348858bdf07f23ca48fa8cb516560ffc6bb90631ac638e46bc8e1d20aa2b7c58a8f0b1d3a02246bd914b1b1e30346328dc7185148b66f9922d196a2cac1ff8d7720c6358c71c8d791c3a415438e8d8d231a32e465a918d0e3a36dc59583ff1aee36248318adf23ea1e2c8de8665011217b45548d7b234a43449048c21147e491265ccd8f098a1bc46068cb923ea28ac541905515be2c5480a8c2f1af63dd40448ccd1d4a335c71b4cb99b8e30a2916d22d20aa2b7c8fa8b15196a13143788ed7194a4824614803d202a287c65c522d9b1e1e2c50191bd011235ec8689209184228fc75e8ebb11ae337c7318a0302ca287c916804f1d5d463671c8b2b07fe35dc726c03d140639326e3c8f313b2422a885cb3b17be0fe465a8a2b1c723c147db8f2920aa2b7c8fa8b1516560ffc6bb8d751d3a02246bd914b1b1e13143788eba9aeb3ca459583ff1aee339c5018d751d752cee56f8cb518a6482401e8b3aa0ab32d459583ff1aee486c2898cf120aa442c30b8e1b195a371c673803d140648247d590631c7230846c784c5231a3aea6e3c5132436415430b8e1b1666442c6788adf23ea2c546e38cd10f1635740448d7b2296435492b8f849b8f41548858adf1e16144c90d86171c3633c465a8b2b07fe35dc6e3907f1b3a393471c4fab996a48246568b2b07fe47d46ce8ebb213e491c5154f859f0a3eaa86accd115be3c2c6298cb521aa28aa8a5ccd115be3c2c6298cb516560ffc6bb90631456495c86a8c209c9b30346c7507f950a442c56f8f0b18a632b465a8b251d7613147d590d51455367659583ff1aee30443d6882b1bce35f48c68d8e9b8f31948afcb2b07fe35dc6bc8fb91c3a30a44ec8b2b07fe35dc7dc88f320c6457a82ad0551e123df490d8dc7196a367401e907f196a486c6e38f091efa41546ce852d0a261bb470d8caf143e33c456f91f5162a2cac1ff8d771c9a1bc46c78dab145638e45418c9f1fd6452c0058a61001a39547e28e711c26427c8ed8bc51a6a46d44858d7b19da2fec5fe8e6301123e346ae8ccf066e335c66a8dd69c9b28ac90d8dc71c9a32d47848f7d20aa36746628a1f0a261bb470d8cf115be47d458a8b2b07fe35dc541914b199a003484f91db1af602246ae8cd7170a327c71c8ae5166e2ce46c78f031c6d2e166578b2b07fe35dc8fa925b1d762e1438e80071c5637748698e3915ca49746c7523b9bba3faa606cb2b07fe35dc831918d184141fe6d091f49b3b144c90d86ed1c36))) (q (q (ReplayFast.packedGroup 6 0x1e5c51492491ca23c248fd8f231d7219847c54f4598222f7c86f90551b2e2f2c65a8b2b07fe35dc6bc921b23ea3d1456885af060a32cc7608e1d1c7228ac7828d8f10e22e8c80f8fb4974705547198747182241546cb8bdf21be2cac1ff8d77196a3b0471c8d8f10e23c145e5921b22ae27cc5d191669d8330445ef90df20aa365c59583ff1aee3b044388d8f189a304482a8d9717be437c59583ff1aee3b044388d8f1b7628ac6228155060a30a4843918a9d83304482a8d971d822e5c8fa8cb319062f2c6548da1156a39d477b86eb170e34f40ff90351fe227cc7b5c8af19552e1e6598c8319522dc46ec8b6f170d34f67d08477200d2ad660890551b2e3b046598bcb0b363fcc6668f53182232cc82a8d971d822f2c2cd903f19c22f7c59583ff156a3c147398c731f7231a416a8c31166234f43a34ab5982232cc82a8d971d822f2c2cd903f059620ac6f34f459e8a28aa7b4cb971fee3fcc005859b1ed13d167a28fb923ea304482a8d971e8a3b0455a8cb317be0c145418f6d1ed6437c5e58e512316421c80a8e3113e631642cd903f1fe63384666876b085a16c46cd5015985e32cc8fa8a83182241546cb8bcb16560ffc6bb8d8f246a40546bd80571eea340c6668c5923f33fd447850879926304482a8d971d8249a45ef8b2b07fe35dc4388d8f1b7640546948d591f3e242c6b1895d05c63e04609853d1056381a8c5cc69196647d460890551b2e3b045cb8bdf21be2f2c59583ff1aee44f45d588711b56363c91a91e915b2491c8c58e731a063d4c843871123f12eae60890551b2e3b045cb8bdf21be2f2c59583ff1aee39d44f988431b1e47a45d58e32a27b2ce459b8ec11796166c6a3903f059620ac8624f45956a30445ef90df20aa365c5e58cb516560ffc6bb8d79243647d470e8e3914563c146c78a8310e2407c2d7830519663ed68ab89f322ce38cc2968fb51e8a333c89e8c1120aa365c4f9921b22ae32cc4388b2b07fe05bc4178ec919ee034c6b98baaa27b30a461792471eea39cc66688af1d8d407e6088bdf21be2cac1ff8d77196a38e46c78f051af2387482a8d971916323480f8c53191a322c60890551b2e2f7c86f8b2b07fe35dc65a8e391b1e21c48fa8a2b15063c146bc8e1d20c62f2c64b8ca11ab230844ea895d2446242c7ee8f81121e393c6208c3f1662337c9238f751ce622bc894501f985228ac6178871179647d45418b2b07fe491c7ba8e73115e0fd48944e299a5230a46b18e28a3d3304482a8d97196a36ec71c8ec123d12ad660890551b2e32d490d9157156a36ec71c91e902aa2b64633901ea3d349a47cf50159b7634a465a8e3919363274610901518512ad63a3815517be437c65a8b2b07fe35dc6bc8f051b1e2ad45d1901524462d8c70e91e918512ad660890551b2e2f7c86f8b2b07fe35dc6c789f310e23c1490d91570f2e2f2c55a916718b2166c7a9913d1ce52e8e60890551b2e27cc438921b22ae2f2c65a8b2b07fe35dc5d18c532436455c5e58bdf16560ffc6bb8d790bba375462c8c9b193a166c6bf8f531bfa39cc6f682d518e62cc25d1d063184218446a2513d9f723304634913ca2cf304482a8d97196a2cac1ff8d7720c630845ca9166956b05547195055a43647d42898b1520aa269455a8bdf17462ad45ef83f920aa26940aa8adf23ea2c5465a8b2b07fe35dc6568b3b1d4e38d474e878b19e245b46c786f1098a3aec606901522bd303665a8d9d181945b68fa8ab517be2c5482a89a51d4e38d40c68cb522d92e8e70d86b51a6d3a9e55a8b3b195a41545148adf196a3a9c1dc8ba3231a35d471c9235035646946608ea29d4f280c01e8ce7156a2cec6568bdf07f241544d28adf23ea2c54753818d231a35d46dd92651f3d4636501803d156a32d46ce918c956b486c2898cf9156a1bb435a8fb6956b386c82a8a2915be32d455a8a851e52486c6f99055134a2b7c8fa8b15196a2cac1ff8d771e0a363c7bb8cd71462375c39a8d5d007a482484f8007247646327bbcb2b07fe3c14794921b1be641544d28adf23ea2c5465a8f7716560ffc6bb8a851b1e1bc42628f2922e6336c90d8df320aa055456f8cb524ce3ca401e9209195e35d4003918d1bba3faa933d267243637cc47586f1098a3ca42a38fcb1eba242477a8b71222a334a933ccaf1d76314c5b392089eef375c46a87351aba00f4904909f000e46346ee8fea956b38e46dd8d291ac647d45158a83246a20ac0d58e07234a063455a509f995e35d2542d1f520aa269456f8b150f16280c50f8d5ca2e7144c90d8cf91be641544d28adf23ea2c548b98cf10dda386c5428cf1196a2cac1ff8ce7007a280c904909f1eee32d401e9209000e46346ee90d2950b2a143c58a1f1ab92a1682a89a515be47d458a8cb5143e35740c68a8523ea2b7c82a89a5162a287c6ae88d5031a2cac1ff909f02aa32d46bb8cc5202a488c933916d1e0a363c7398dd70de232c44758ebb0e3a3f2c7e28e71121243747dc8bc515ca22240518d38950b2a147938fab16560ffc6bb8f051b1e39cc6588fac9f573e1471c51739f6e486c6f98cb5007a144c90d86b51c36482459583ff22e6144c90d86b51c363ca459583ff1f0a3c147398cb11aea001c6ee90d2a2e738e48c68f051aea32c4739516d9c7248d40d591a49eef32bc76b4fb7a0aa269456f91f5162a) (ReplayFast.packedGroup 6 0x3fac6f950a19856304482a8d972142166c6a3914501422ffa850cc2b182241546cb8bcb172e44ec29087ef1ded2fee60890551b2e30ac89d852117f62f2477b4bdf982241546cb8c2b227614845ef4f85996a3e1471c4bdf995e3aea5ffcc2b193e304482a8d97172e44ec290921b00161c7480b8ebb1c4e32b45ff8df2985732d46158c1120aa365c289921b1c362f7c67c8a2b21420d3c8728fb918d21d1c6378a9d1e463b041ee8b0c9d83428460890551b2e144c90d8e1b17be33e4515834f21ca3ee454e8c2f18d23c8c76091570f2e47d45418c3b18de31b49248b2b07fe35dc7288f091b1e3ecc5d584691bc2261c7008faf1d6e4122615cf851c713ece59583ff1aee35e42ee8dd509e617947d94f23982241546cb85132436386c5ef8cf9145642841a790e51f722a746179157145247d4541924916560ffc6bb8d790bba37547288f0905aa10c45d58d8f09e617947918c2b1afe37f468291a523f63e2c31886611e652a767828a2b16560ffc6bb91f5199a15040068d8f1ce621c41fa8bc9196e2a7275bccc11d6e3cd429e8f2a97572cac1ff8d771b1e3c1473983f517553ee659583ff1aee47d466b89f31b1e0f742a084311d5543968ab8cb516560ffc6bb90e518423ee48315157a1420554289921b1c66386a872cc11243641546cb85131c362f7c6f98cb521ca0a8460890551b2e0da45ca921b22ae3c148508a2923ea28ac5418cb516560ffc6bb8b3f1aa60c1c7dc8ef91b12466a872cb2b07fe35dc6bc8ca1193643928cdc7c323364692850c5131822486c70d8bdf1be641546cb8cb516560ffc6bb8d790bba37548ab90a11fba36ac7ee91f50a26304490d8e1b17be33e45158f6f20aa365c65a8b2b07fe35dc7ba8f7123ea144c608921b1c362f7c67c8a2b1ede41546cb8b2b07fe35dc7c08f051ce6363c27983f517553e0665a8f851c713dc66108d2920c636ec5cb8f051b1e39cc65b8f709b5737b46148dfd1c3a35fc64d8bc906d238227bacc2f150615047ba513780e244da7eed1f50a26304490d8e1b17be33e45158f6f214241546cb9157150632d459583ff17923f746468dab1fba32342898c112436386c719890b1f0214b485090551b2e2cac1ff8d77198a2e5c6498f711f4a363c6dd8d29185235646b1845f21be20ac7034cc59fba32342898c112436386c8fa8bdf19f228ac719890b20aa365c5e48c67198a42846378c6d196a2cac1ff8d771af2387471c8c291832370c6c7904310e2331c8ad810f18a6232a6d5ce731e0a36ec71c8c29172e3e946178dab1eea21c44f98ccd1fe6484286fc8030a7a304a7d2cfdd0a26486c70d91f5145638cc4858f811f4a14b46338a832492394478490df0a822d8c792845f187e30cc6798ebf15763de27b8cbc92436455c43889f322b648427eec5132436386c8fa8bdf19f228ac7198fdd15063dbc9248b2b07fe39447848f711ce634cc5528f790c6230cc6608f329a67304482a8d9723ea144c90d8e1b17be33e458b8a2b1792320c61d8c6d15062b646998ac521422ce459b8cb516560ffc6bb8d790bba37546b48cb72252379c7cd908b210a358c60c90631b1e2e6c5cb81ab10e20fd467b8d61150e00b463b4f71982241546cb91f50a26486c70d8bdf14562f2485091571be632d47828dbb1c7230a460c8dab10e238227b7cf6f1ee23dfa894cc110a26486c70d8a2b196e38cc7ee861920aa365c5e48c67214249247288f09154631f407d8f790f5a47d45418c1120aa365c65a8b2b07fe35dc6bc8e1d1c7230a460c8c2f1c46363c7ba8cdf10e244a2850d0a123ea28ac65f8a83196a2cac1ff8d771c5247d45159247182241546cb91e91ef605bc60890551b2e21c45e48f6d23ea28ac54185132436386c5ef8cf9162e37cc65a8b2b07fe35dc6bc8c39186629e483e8bc9193a382283ece1d1c7241f47828e73132632dc47d8ff71db2352c67089a11e893dee0b78c1120aa365c8fa8a2b248e144c90d8e1b17be33e41008e331fba243c6338c3b18de31b49248b2b07fe3dec81d845f1d66337c4f98d911ce63c146264e299c5247d45159247182241546cb85132436386c5ef8cf9040238cc7ee8d7b00ae2f246338ad923123db45418df3249239447848c3314f23de47a78ee3205a335c4218b4ea05b2f2464e8e0a9dc732d459583ff1aee35e470e89d920f93d3e4878047197e3044289921b1c362f7c67c8c6f23ea2c5c6f990551b2e32d459583ff1aee2c0c7a78ec319be19e46708ee3153e258c6c48b8f054240b48d24e299eea15046c78fb91c7142865158cb524922cac1ff8d771af217747288f09214230cc7bc8aa51c52304451590a1186e2cac1ff8e5124923c246198f79154a34647828e73043e2ce459b90551b2e2e544968ca106d237fc38f8db71eb6342c7af885f01f6368a714cc2124561a3c8314d19996a3e1471c50a1a3ea28ac5418b2b07fe35dc9238f750a8242840b7892d1a31428659583ff214232fc60890551b2e32d45d58dbb1c5238e25d5cd771e0a363c73989f31b212c367598b0d1d59462658b9188a3d3455c90d4f4599ae10b286fd1f5183228aa5efcc1117be437c59583ff1aee3d1410091e91b1e339c82a8d971796486c5d591570c2235125d5cc1116560ffc6bb8f45040232cc67390551b2e32d46109063227a2eaa760d1f51506)) (q (ReplayFast.packedGroup 6 0x342c5678f61176e2d2c76a882b1ebd2dee595874921a620ac64d922b198239242ee8c2d1cae29fc5bd510196561d247058c9b1c9220ac9159101198206ac2ee91a51cbe395c53f827b16f53b565ac8b551da944ee2b1913a96cb326c7044f6997622ebc5958e8d19fe2c8487e8c6d19de311c6349248a1af2ec45d78b2b1d1a33fc5e48b1b1a6244d459090fd18de0e7c6708b2908d22c0c6298c6918ce44ec7048ded1cae0da486b8dfc966b33746bb83ff176236fc595839f19be0d1c42c84a504ca13ec6c98c25175e34c46038c73166a31b45908e8d21fa33fc4d58bc9171e3da45b28b291606314c15085071c12434c673838d181e33b473e4b6590b2337c1a384fb19ba2d945e489ab1762216466f8dbf184a2ebc6988c0718e613ec2528cdd16560e7c1598c6918623ad4546900b037a15145fd8ac31be60f747598ced0542141c78e8d47128a3bf25b2d249186e28aa7b4cb2b073e2ec46df8c25175e34c46038c731ed23a3467f8b8f17923374159823b16ca2cac1cf815b0402319c7598b0f20612d965ec8b6506d22cc45948c35188e31a48d98c2914560e445ef4c35986a30c48d98eb5199a2a3480585451ca20da45e489ab18e60e7c1ee8eb319da0a84567859b04263fcc73e8c8d2401394672f8e1d1ca2475c6948d631c463ae45508e070cc22c9261acc291456387461b8e5f072246ca598c9ab18e62cac1cf8b0318a6317463492011bda0a846fe8acf1ac6084c69f80a71cf92d966108d291762301c595839f21962d9470e8d7f1cbe28ac6fe8391186e37b48d98b2918052cd66c98d7707fe2ec466f8dbf184a2ebc6988c071bf2468c60d8e1117fe33f489f8b35171e31cc66f8b2b073e0acc7dd8ce706d22cc46348c6718c637b47248dfd1ab628ac6bf800d219630d43d68c1c966b35dc1ff8bb11b7e30945d78d31234638445ff913f1bf233f460d8bcf1966301c59589f902b62e3c7198d65166a339c1ee8f6b1cbe37742ee92111cce38e46dd91d519363e7a8eacdd51ad22e3c595815b105606ac80b920123a92cd66bb83ff176236fc6128baf1a62301c6fc91a31c2233f459589f91aca16bc5ff8b8f060a44fc60d8bcf196631cc1cf8b31181e314c6238c5d18d22cd46f68c291bfa36ec6b18a2b224629c46bb83ff176244fc6038c7316560acc3e3839123663794670900b207e25fc2cd8fe51a4637c460285d9231e3a3a891ce5f1cce177470e90551a7e09c489152499bda37f49248bb11b7e30945d78d31180e31cc59582b323663ad45fd900b037a41241c88a2aa093397c2ee8dd51afe319c561c39f1586080479e8eb308be41226f9ce5f0bba37546188b2b047635fc5158dfd14e234147118eb91542381c3308b2497f72f244d5836919363822592c4c323492f7e72f8e1c9ed3318c00f8b0296cb08041ee8c211cbe2d927ddcbcf1966484474c859b1cea19d481b8fbb19563fd2908cbcf108641549084bff96560e7c87e8bb1164233fc6df8c251a6236bc6038d1119f930966128c37145531ee5958d3118363a346034c7d98fa31ec60e513b9356210c7108d171de930ae66680711b26128c73c50559966125481f4f6b979e07fc81a8ff1092a3daa812cdfd1b32409265ac26105ae43f28face570bb943f65d88dbf175e43d46988c1b21fa37e2911cdd51822056c6b18d7f244634fa7e4cc1113f23f22687cc111c3a418c6878e56a25b28ac5ad8e0714f61d24660912c98232cac1ff8d771af2304490d91f5196a41546cb8c2b0a4244ec5ff8f691a8e2f7c8318e1d164a358c61480070a8e2fec6f98ca91796451462c8c1120aa2e3c6cb4c599cea3bdc2f586eb19063d845b9908b042a401a5fdcc1120aa365c5c78c1120aa365c1508f691a8e304482a8d97185644ec2908bc91ded42862148e7497bf30ac64f8c1120aa365c5cb913b24362f7c0038ddd202e42847f58df297bf30ac64f8c1120aa365c5cb8f691a8e44ec290921b17be37cc5fd8caf1d792f7e6158c9f17be316460890551b2e3da45e58b870ef22ac262ccc1120aa365c7b48d47185644ec290921b1df231641508df29ed3304482a8d97185644ec90d800b0e3a2c945cb8c9f202e42847f58df2964b2ffc60890551b2e30ac89d8521196a2cac1ff8d771af238746148ca516492e1e60890551b2e2e5c6158cad179632a489d852123ea351c7e18ef71b421bac5c38c831ed234f46558007206a01b45ef4bff982241546cb8c2b2276148465a8b2b07fe35dc6bc91f517fe38747dc90e524262f2c73a9209182241546cb8fb921ca30ac89d852124262f2c73a8a2b16560ffc6bb8f8523ea30644f98d8ea41348247cf8b3f0e3e36dc7ab91450e3a17ac5ef8ee700da1de46554fb9982241545c78d96a427486c6f990e5182241546cb8c2b227614845e482a11ded439665a8bff145630bc8fa8a8316560ffc6bb8d791c3a304482a8d97185614842cd90e5191a32649048d59242633345e48ff2a1cb23c470983071aa632d45ff8a2b18222cac1ff8d771af238747c290551b2e30ac29091f5167e2f7c7cf8c19098a363a5ffcc1120aa365c615913b24362e5c64f8bff1856327c60890551b2e1484005871114c2351c7098bdf21ca451433a8c58a1cb30ac64f8a611c26002c6a38c1120aa365c5cb913b0a42486c6f98bfb195e3af25ffd0172142) (q (ReplayFast.packedGroup 6 0x1d248d78dfd15da2a0468291a5214a2b7479b88131dc130c659c8b371e1b20ac7864cf997c22f9c67e8cf8a1bf0ffc6bb90629b7332bc6518ee7147e2cfc38f8db7207e35b438e8ebb00da131474c4d6d867e35b2612cc1113f237e46038d6519f934866df8d2118352f966bc85dc9a032f745f28d00a437309490d50f5a1ea486a8fed21b18a647f28aad155243543fe87f921a9ba7374c90d4cf999f2486a82fd05f2435386e70d921aa0c3418490d4bd3995a2f4c24a8dd89e1b1eb47864b658bea2e2c80b52239926445a648cfeb193e29847098ed69b9b30443a48a2b1bfa381c6828dcd1bd947fe5c491fea18f01c47f951cfa39e0c246db9006956f2adc8114d07994a051475d4ab7956e406a6e6d1fb23493fd62118d6c9d8f16a475d51179716445a684c2711a113c1e783808704b63b1a783cf131e0e3fd43318dd89ccb30444fc8e649c23468c6d78e111b9a33f2804cc1102b62b64633901c969330444fc8adb18c2268c7968b2920453d8664c811b1d792b9e608815b15b22b9a712c305073e1aac0188c5d1c9e31047614b2b943e2b7c59588971c492d2e5a58b491ec1403638e8fc31a8e151c65a8caf17922e3c2908acf1cea3fdc15089f321fa3d4c6554ef59aee0ffc6418baf166a2ec477a8dbf195e32d464f87ad201a35dc1ff8b351dea36fc3d6882b2116327c65a8caf19062cac44b90091aee0ffc59a8ef51b7e32bc6838d7707fe2f4459a8ef51b7e1eb464f8cb5195e2e6c6419055092a151c6ec9039206e34d417590c719222d5466e4d079a0e43f2804cd0715be287c87e8bcf201234d475d82eb19ce1bc451f8b652445403667f8bc9172e14848e18ebb1086402638e9009000d36fe5d78bb1201a36fa77acd7707fe2cd48808ef521fa082c6dc8d7707fe3bd487e8433220233bc5d78bb11b7e437c5e887e3121a158c6c98cc112c620ac618800b1a8e3fbc63d8c8b19fd30c63f18433165608ec8698c53193630c4595815b1c663922618d08505aa30c475c50df9aee0ffc595815b1c663bd487e84330d5633045b889631056422c86f882b16e23bd48808b350e220e346858f5d19a632dc4c98ed5166e3e6a86fd0d31926326c6bf8e49245638f486790850bba00c422f90df1836395c6ca9107183d36e66bb83ff21fa10cc5d78bb103561eb44158db910561eb44b18d7707fe43f42198baf17622f44328890d1ba216fc26987411f82351c6858c8b19fe480c6c98cb71daa2dac5a68b49104d36e65c58db91656225c24091f318362bbc57a90cf176635a48d28dd51aae47d26dcccff13e62f246dc8d171ba1480e6778baf176236fc7f78c7a99172e5c6dc4fef99de2a5454d8c251fde0b5460e4ef5a20235dc1ff8c83166a2f3c27c8b8b1dea15f45e784f91966376481c8c830f5a2ce466e4ef59dea125416588af1b2620ac6458b2b02b6125471982cb09f22f3c3a492031d362e6c6418c9b004641940059017035614548fb4e9b9c9248ac2ee8e57198206ac74d8c2ca407125416584f9179e2ebc5d8871f0e22166c3c18db919fe480c6be4c8b980a162c5188cc112c6322c7d08711166e2ce47af4fa1a02e036425087ef1f423bca77ac4f91aee0ffc5e78cb319062ebc5d8903f1bb240d43a08ef5121a28c44f987ad105640246028cff193635f2645d08b1656056c71986ab1926326c6bf8e49245638f484285dd0062117c86f8e571b2a448460f52039936480c1e090169afb2cac0ad8e3317ba2ec444b8d7d245637e42ee8cfd1cae23546e650659b6e326c59f4db990e239d2880c7ad220235dc1ff8db91b2641946dc8d931aee0ffc59a8c8b09f22f3c6598c831f8631b46db8b8b09f22f3c6598bdd19062ec489d8b5919360da4804898d0ee640d466c8ce11456486461b8d691cde416a90cccef175e184490c91cb16822cf45ff8ecd05aa16548424b599656056c89d8e3316b233845158c371cde1774415922a96b313e45e78cb3190640e459c8cdc98db3fdc655849520722ce466e4c8b9056401a832cc1b12c62a6c54a8cef176236fc61284a305aa397c832906ca00f2cdc59c8f0c9f432e2c5cd81ab202e401c7d04e6f96560acc72f8e6f1cad44ee27c8bcf1966320c24a9039167233726dccd7707fe320c59a8cb71b72440459a8d7707fe2ec4595889717ba10cc60d8d012276365c6458d7707fe01c465b8c6d0e22342c76a882b166e3d7a645cadf143e322c6b48b651ba9322e41590ce9b7343f45e784f9115e40d46ec9039206e36e464580711daa3372645cb9b171620ac8048c8b1da22d647f04cdd97362e2c4158fe19fc23e6a804cb8b1bba2e6c0d5901720123e8628a8fa096cb1774712ce5f1c4a395a636c4331656056c41590cf1c66392464d90d2a20335dc1ff8baf166a2ec4595889716362c848d18d3121fa44d48808b2121fa2ec45d78b1b1a6244d4595815b1d1a33fc4b18c6d09460b5472f8ded0bba37f46ea8bc91c6635fc1b48b6498db2ec45d78b2b1d1a33fc59090fd04162c6c6988c6f18da33bc66e82b321ae3da49248c3123663ad45fd8a8d201606f42a28ac31be60e44515524999ba2c8487e820b21ae2ec45d78b2b1d1a33fc6368cef249230dc51551019b2644ec8f98c08a2772cac0ad8e330f5a082c89d82a1172e2f2465b8b9b1906440466b87c316f6002c3888d472012) (ReplayFast.packedGroup 6 0x480e90191de9fa73f4c6084c25a38230428bed20322f946568ca8c109ebb3d746084c7b98f630425d8cbb1184944366be910c985741946154ab7969a2ada7e7cb4d1f9d41e683c8c10a417480c9054e259c4a30427d0cfa123ea2c328f7d1f51aee337c42c872f1816364c0b291ee9a6f35f469b4e119afa3842866cb4d21994136901904c9cc7398c7824cff976233fa868d20321a135965a68d64a21344246084e8d9d1a30428ddd1bb182134467d08d109aaf345c6ab51279762449a8fecb4d23f948a68fa9228a3e735f48f94e03a406380a84bcb4d16a2425a70bcb511c2d440e5d89102a37346e46084e979afa3a5a90fd203243d47ae7e091eaa47b2d3491e523f96a248fa8fdcb5123f52a7e5a88a9ea32f2d448cb51999e0a2d448cc4cfb99f630428d0d1a1182148c69188c10a41f3f04907512b96a244aa7c7cf8f182144ce8998c10a4df2d4493751dba406476a8aecb4d22b9310e6218c10a30f480c8c3511ba23630428c0d1811821447688e8c10a2832ec48a051499762452289acbb1226944868908c10a27344e4608513f976244fa892cb4d22493c867908c10a10342046084f2d9e5a30426dacdb51e0939ce7398f04a0b341945778af319be051482c4d83969a360a736cb4d1cd93fa67f48ecc9ccf399c7664f1797623c5a78ccbb11e313e765d88f9c9ecb2ec47b24f419e823042719d2031c6539067208c109c9f2dac7274dd79bae3c128fbcd8f1d9937e65d88df8a10735f48414c039f42300a711cfc11c4529be68b8a6e9e6f3cdc6084c079762301a6a7d2031a9d2c0e7d08b029a573e846954e359afa38d2721d2031c8536b668b8dac98272dac6094f01a3ee3c0260bd1f7182d3bfe8328efea0472d348115021969a4082770cb511dc1406e5a6901a9beb345c3b54cf396d633ca607cfa1181d3b0e7d08ec29c7f3f0471f4eb99f823ae275ad0651d6939e68328e789d673e847594eada3ea3ab2755d1f51d553aa68fa8ea89d4b35f47524ea396a23a8a74dcd1708593a7e8fa8e9e9a7735f469d4e9d9afa3a726aecd7d1ab93a2e74d8e8a95332d4454c4e77a0ca35e472f8d931cee30dc1c88c1b165237d2864ca030bb220246be8e9b1aba2c4c60d8af115ea3a2a5b3d20315be00f45b34f1b969a318c56d8cc12045460e6088b17145630ec8c14bc397622f0c1508f1a984f30bc6198c2697832ec45e08bcb21912d1e0118b47167e0c646468ff2968f13cc5a34b339afa3a945998d5c9b771bc488a4e399f4231cc25183dd1d652d765ae8c10a42f20bc48692169e0b3c14766cecd1c7236ec6f391aaa0b7325468f51ab9c7246ac6608fc899f32ec467c905b1b0d46ae5158dbb235638e4766906920322d3456d8a891982408a604cc0917ce441280ccb4d1c722b6c6609018951330440928adb187631ac5448a811e6e30cc6ac81130dbe2c9c7968de91e922a2c79e8aff02063c8257fd20317622bfc62a870319c22c9c67c8cf115ae409c7fd8c730e1a417c5b38c991f3e347c38f839d1b6e40fc51f8f9d0e3a3d828d5cb4d182228ac6dd8c3b1c7231ac766906915b646ac6f391ad022604945448c33150243e412c8c151e6e3cb48118b2f24aa3d247fd8a8b15fe3cf26f3cb8d18c2317c6148f9f042a473a8d6cb4d235938e671c8ecd0276031c6f351059762365c8828cfd1bf13b366608dbb1d9a48d47cf8ca123a2184449690d7073a36dc6fd885f16ae3b342ce868f1bcd2d5e71c8fc91ab21adc8c88b571d9d48d65a8920318222ec45159235234a2b746608a7b1b763b346118ea31dc235643ca8813192e4074804902f212a310c6238ce71c722b5c52c8f2104e2449c6669117001629847348bdb19123fda86bc6031d992a264678a889fc32ec48818e749d9b36ec6948d631b9a2d445a68a2b1b7630a491a91a51a52358c76a8a7b15ba3b844a7915d105638e2828cfc118222b749188c2f14f630ec6348f8f1d720b548288fd2a2332d446088c3315023c8461d8aed0ece3cb456e8ea322323b825ffc4c5171e27cc8e151cb994a328c724906ca2d33a6c6bb8c0507fe468c5788af522d12f865d88c0717c22ec46038b21239643fa5f0cdd317c2361a750d1f50a823a8259eca951536414a5a3cd43168e3a0a5a0cb9506d20c1c6a986111a85352e7d08c0f1d86337c62a8d4aa3972f9c6c3524b9822492c7f44e6fa376304282dcb591bf141d66be9074a4331c748068d4720dd33666088a1f14063d025accd0119f9441e5d8800b220e061c5b28f16a3b32bb48ec513ba34637546b490ce96c3345c5b04c6d995a098475d4ef39822475c6148cfb23493e861cf8c109afb225c60851f78c8a3042832c2b318213a6e3e38c109a2f120460851f581ca30425a6c9f918212dae3558c10a407056c6084fc1847630425a8c7491821497626b925c96f32de480b525d96a24972717c6111c5d2dbe6088749225633ec8364dd1972237445d88b911936329c640871f1b6e002c8838f9b1eca2dbc5e34dd1947e42327cdcca716da3e6a883c66921a53e6e6db800b0e3e32b45b282711ec5477e62f8ae11a9d400e59790029fa72bb456e87491d463b8479688131e6e3f4c8ef4ed58ace19846aa51c1986e29ec8e05195912e1d241ad919499a72e3c8374f5da10228aa63dc3dd073e03944bc8c7309462c327f7cc3b1822))))) (q (q (q (ReplayFast.packedGroup 6 0x44028d0cded234240925aacdfd1a0a44045ad91af1fd228ac5aa8ded2462130c8d24bb39bfa37b45158b5b235e30cc5408aa518c2430c56d8b491cda33e25aac8f3220337f46828a2b1c0e44048d28cc1225542f600f8cf8a203422c1849100a2732c5489c8cf90c2e420a934cbaf1a6130868318c20a203381c6fe8ded220230847329062a20337f45738dec9fef2a647018c9b1801380e515924b1c0635fc7fb8c4722362a645e4910118a637542ee8d7924d2395c85e8e57153249a45aa8bb31e0d42f66df8c5d1c7a445c00587111a8e42f4602922919ae382a880cc531baa17746bc8a9924d22e5c66f8c83179244046df8521195e2d548e18ebb17663f0c7098ef71cae2f0c3758fca9fef492c7018d7f1baa17746bc8ff7193e36fc880924b1c0635fc7fb8c931c7a327c6df8c9d1c920f7422f80311d6631046278c6f1c9e33e48d1907319823ae27fbd24b1c0635fc6ea85dd1af22a649348b971fee38f45aa8dbf07ba440422f8eb3188246649258e031afe37542ee8d791fee2d546df91011f41466672b803119e633240cc90171e82002c2ec8d4723312d5654c8bc919062eb49348cd1173614846578b551c1243f481a8f571ec63fcc81f8d6d123232aa5aaccaf0a422f246419269172e2e6c5d78e571c123c1c87e859b1a8e3fd45a58f63220e2d54862503590d2151c75d8ebd0fee2f5a6b6cd6d1fe53fde54c924b1c0635fc6ea85dd24d23fdc54c8bc92496380c6bf8dd50bba35e49349101206a492c7018d7f1baa17746bc91011f4140d672b911700161c446a390bd180a48a466b8e0a9fef36fc5d98fc31e0e395a7e1ccaf153214845e49269172e334488b8e090016377487e8fc31fee4284648922f20692ece1838ddd222d382e705905521f93e862a083dd2236313c7d051019aee334488050a197920c1c8508ff09c0716348684a99a4962ebc67f8a9918a6326c7018baf19fe2ecc54c8c9f1b7e324c8d18a0319a2375471e85dd08be35e46bb91012285380e7018d7ea203006c8808c0aa287303c68886ed19f12a665d98baf1a6206ac67f8a2b226a2a645d99143179e306c5d78cff169e487c0d5924b1ac634a46658bd115d647cc72b91a51b7e20ac6e84a99a22e20ac66087ad12c62a6470b8d69234a375471e90fb184e177462d8d79241e35dc77a8c0aa287258c41587ad0e222ebc67f8a2b243e2e2c0d58b9b153239246408b4b16723d7a54ccc2d210a2a6470b86611b2a307a5a7ca2b175e2ecc8d18cff14061e2c54185411b4238d26d2c72f1b252bae1ad8aeb14062b5c50f8d5c976706ac5d78cff19821eb44158bb3234a385c51550f589f210cc87a4ad1947e3e0a708d1a3140647cc67c8e111a6e344430b830515a20f2c6958f211455347e59c8b37193604ec0638d1f1b4a3c4268bc6690bea43d271acb1515be38d47528cf91a2e2d3a90cd2190e5e131465788570a423d8487e8b8f1f75486642b8521171e4862636cdb70e3a354c5d78c6c96cb0c545d791d11b6e354c51f871d18db31b478c8caf1dad3c1e7ce8521179a2e3c77b8521195e320c5e68b8f0dd60a8487e8ca90ede3c1c73a4f9d8ede1fcc87e4fcb99523c4c12d903699232ce459b8baf1d7632440038547037e3f2c7ce8ddd179e2d948a1818716e23c42648c66919213ad661b8c731d6929be72b854114dd456e65b915aa33342f46025269975e440c0bc808f21ea34c2600cbaf18532e5c1b48bc91f061c7c6db8d531852002c18390171dee30049348f649bff24b41b48dfe985305e40478f64a47b2ebc8398d311b7e2b7463191df247a408c213906ca1632a8c5478d77145635e453d84f30c222e2456e8cbb20c638746b18e07088242c46148ef31fde42946668ad71dc2466440f8dd702562d1c1ce8d531f3211bc65e8ecb19be38fa858ca2b14f62b7427590b11bae207c6608ee0960328ac53d8c331e5a2bb461d8add1dc2204c79b8b2f16022b5c5c4851b0f2a3a8c66b8ccd19c22a545d78d3123463b9c60d8cf9196641441828d6517de07ac30d8f4097df2fbc5518b39166e3204279892d1852397c70e91351e1a337481c4bef97de29dc92c8b4694ef2a3c72f8e1d1a5230a46b188f31c0d2fbe3088b39166e2fbc786500398663c845768add187647dc8318713184a109c7e98f2d1dc2385c1d8881320063cda773cee71b7d29e6515909714f229dc2798e5f0bba47dc6bb83ff1baa35a46ad825514e642ec8d291d7167a38748d18adb18c239948298b49134639b467c5097945613cc72f85dd1baa35a46ad892d04aa29cc779909709e628ac12a8e5f0bba37546b48b6f1e4229ec54091a50f5a424a84bce1d212e29ec54090bb1afb46947329052a12f28ac6ad892d14e63c846238c2f186642ec84b906c96df28ac2798e5f0bba37546b48d5b125a29cc6178c33217633045b751d998d638748ec51df9b7e2ec400f8d00a1d743ac8d191df156f07a44368cf8a3bf2b6c89291a519f6477c6238c33156e41b2892cd5b1ece399489289a320a5477e53d8f20a1d741cc59e8cfb23492d1670e8bd920c6395c72f8d3f00e2117c71c8d929d9f432c8668e3c98f3082c73e524b92c606ac4158dcc9ba3177470e8dd51ad637446bf4ecda4963b325a8cb5109e62a945158db710be354c65091cf18f246947678cc114f62d148758cd7249d) (ReplayFast.packedGroup 6 0x47bc1b48cd11f3a328c54751efa49644047fb8d29175e33fc50191ef175e33fc56f8eb51d5a44045d78cff1d6a2edc59a8d790bba37546b48b89175a33bc65a8ca31dce33345ee8c1b152a2a6c5158b65216a43aa756cdbf18c6041c6609022a3df3fa472b8e1d23de2b7c63181071982408a8f7d1ef1b7d2f7651f8ca3195e2f445ee8bd320aa40d46db90e298f3328c5798aef1cf2423466f8c6c9dcf2f447734b35975e33fc5e88a0322022e246bb8b35175e33fc75a8adf18c6041c6609022966b36fc6578cb5194628fc59a8d41199a364c63c8165032a3ab2708cc7309462c0a75ad24b175e33fc8808ff720c63ad48d18e111b263a349258ff720c644045d78cff1aee3ad47088d9317a22e246578cb5194628fc59a8ccd18f2280c0b281951d593a366df8e8d0946344467c4c79981621646368ebb201e151c0df83c1117a415487e88d718f12cd651f8ca3195e35dc92d8ff3166a1c7c2a38c0b201e3af40b28cc319da3362708ce111b7e32d46518a3f1a813ad69258ff7219635a46ad9063175e33fc501910115e62a545778a2b23de36fc6158eb51b26158c65b8c7d24963fdc8318a2b22022ebc67f8a0323de36fc617843118d2330475c4c7da0e631f48e8821f190a1c7a75ac4a31d6947be5158b89194628fc84691ef18d944066fe8ff72202166c90f8d0b1afe39248658dd50bba35e472b91871a432cf45158a9b152a356c85a91a5237230948398d93043e31f483851879bfa440490f8d7f1baa177472b8bd11fee432c2cd9269230e2f745908bb119de125469051879bfa49a4880921f1afe37542ee8e5717a23fdc8658baf21fa306c5db8cff171e26ac4219187135623c470991df195e14847b08e3d19823f228c3cecf230e314c6318dbf195e148490c8d48a30f432c56d8cc1204544067fb8baf2202432c6ea85dd1cae461c72490c91fee440486591871c9237542ee8e571af22ebc5ee8efd16422f7462b8ff72202432c8c38e4917c233f46d78a95153628ac59e90b5234a330470b4efd99fe3c1c5d8926915e22a5454d8af5167a2e3c5e889331086348c77e90b5180a33a48d285d905d23a2a864d0fd219243f46ea85dd1cae2ebc5158e2119fe34d46608e169a6b2cf454d8a95216a4692864cc1b176e388467f4bb795b6280c50f8bb297c321b46c14c579fee440486591871c9237542ee8e5715b62ebc6298c4718c6315c6308dbf1c7a3c1c67f8a03143e2f8465a8a1f195e3fdc8658dd50bba395c5e88d7915b60c545158bb720aa43f4864811b0db6301469a888911d6384c78f4bb7862a32d46578bd10a8e34d475d811b05d62edc87e849517a640dc7de8ba71b262a1c1c88f2097c341cc8d18bb319f221b40898cc120412ece0f48b131d3944066fe921f1afd461e62f9186a28b2e3c38f8d531a36451492ec30724b941ae3978c6c9e232cdc59c8f1095f32f946ad510398c2268c7364d3197a22ebc69891031c62382487e4be597ca35a2925cd631bf92f965f28dd49bfb492c6fe4ded89f210cc7b24ce199ae33842f58e9aa1172c247614dfd9bfa422c6f68af920d644046bb83ff23462ecc5f08e5f1c3a3e7c77991011aee0ffc6fe908b1bda34145158d9923f53e7e5738f9ea3f746948fd8ed516023552779d06b220235dc1ff91a321162ecc57c8be11cbe38745158dfd1bda30bc7798f211502118c8d74be1a20235dc1ff906b2346422c5158dfd1bda30bc6828be11bfa422c6f68fd3197640925f0cbe1086231a47118cbb1c0e130c8d24cbb945630bc76a8add1f1d3f4e8808d7707fe2ebc8358d31228237f48458ded145644748d18bb31a0a314c7e98cbb20493f4e8d28fd3184a3b5470e8d931c2e395c60485211a812a961b48a8f97922e5459f8d531a360c1c5678bc319663daa845c9d911e6422a57ccd99220235dc1ff8af9151e2a948d789d91b992be66fe8d05234a28ac53d8cc115f241ac8d18d551c0e2a8c6198f2d11e633846f690a519f60c647f7905115ae2cbc69050a59bfa37b451591af15022be468291a5214a2b7467d8ccd20a23a8c5f08cd70de2131471b50b1962a395a880d10121623fa45aa91f71bfa2d446f6923120492d566fe8d05145644746f68b55225a0c248d24b55945639bc8d7512da25a3042858cdfd2162422c5aa8a2b200247dc858908b1af232fc88e90c31c3a130c7e94b5591e637b2858cb5b13b2118c6e65001a20249ac8008b5b13b23732800cdfd211640044798deca00346bc6fe8d05220249ac8d2906b2002468c1ff8a2b237242c2800cdfd200235e465f8b55197e39948808dfd1a0a28ac9358bb31b9a46945ad8ed519f646bc58083ff21612d568fb8bb31c3a36647e950019bda2764479908a9fa728ac88e8c2f197e30ec6fe8d05234a37347798a7b23f63b546128e1716b61c4c6aa8f2d1fa63fbc80081d89ccb44047329024a21b2b7c50f910c9ccb3fa45158dfd15ba48c46f68b5123ee39bc54f8d5496a320bc47991d1171237f46828e0716a2422a918ca2b23f648c46aa525d97863bda935c2550c222e24935925c968f19445a34bb39bfa37b45d98e651c0d440688088f31bfa34145aa8ded184246942619100a18737f46f68b5b235e2a9451591eb15b6430c1e9915c984344045ad91af145646e48978c2096ab2d54515910116b646bc6fe91a111e6)) (q (ReplayFast.packedGroup 6 0x17746bc8d931cf22ebc86d8cff217a14848808e5d16c207dc6028cd72181348e6078dd50bba35e46c98e7924d237e46918baf21b633fc85e85211c82440472e91a316c207dc6028cf919fa39dc3dd8ace9a47303c6ea85dd1af2364c73c8c0f1baa17746bc8d93220244245b08cd7175e436c67f8e5d1c8242f460d85211a462f4c6a38b8f1ce939e68808b61091e2bcc5778a2b1cf22a0c61b90789a4742f46078dd50bba35e46c991012212306c6568baf21b633fc2908e5d16c207dc6028cd11a463a642cd4b6196c232c48d18cf91eba303c5958e0321962b6c0898cc1204132c65b090bd181e37542ee8d791eba44048848d9319622c8487e8baf21b633fc2908e411656380c71388f11c263d847674f5d975e436c67f8b61217a14848808e5d1eba2c8458b8b2921fa32bc713859b1cee3fcc66680711d362a0c5154e27a17a2ebc86d8cff0a4239048808e5d05422b3a73bcc0f1baa17746bc8d93217a2c8487e8baf21b633fc2908e411aee23c47098e7719be065471388d7181539de6078dd50bba2c846688e7714553d765b090bd18362ebc86d8cff0a4239047ae8b8f24213d765d790db19fe2d8485e8521183639048d18cf92202303c5958e03219637542ee8d79201a2b6c7ae8cad0e5e3aec6298cc11cd93d767ae8d92a17b468c6078b2b1c06432c6df90bd220236fc6078b2b1c06432c6358d8315b63f3c09291829b07468c6df8c0f1656380c8658c631b0633e285ec19b217939069348baf21b644fc67f4b61975e436c67f9155220228ac88e8b2b150615045b08e411c9241cc5d790db19fe303c6ea85dd14de2f3454d8a951af2416488d910114562cac541854116c22b2c6078e032196318c6609022a0b336fc6579059239601c47ae8d92a23733c48808a2b223a2cac541854116c239047249073181e37542ee8a6f1af235dc88d90811d5630e46c98cdf1d3e32dc67383dd21c236fc38e8d069d3f3a7c0b285d91816301483883e71a161d0486e51cb8a42472c92d50db9bfa303c5958e03219644045018b150f16436c5998ea503d233e48d18dad14552cae6078dd50bba35e48808baf165636fc7fb8cd70f1607dc67f8c0521420da45ca8bc916a60c1c2cd82131aa63d6468a90d92196318c63d8d9323f23d4c5e290fd0c7223ac13a8e609fef3fdc5958dbf07ba2a645ca8369181e37542ee8d792202432c6318c7b1b26428487191f90336007c67c91a314de28aa86ccb951f052a666079101175e2a6467f8f9d2195428649989ab21f9438e5e48b9524ba438c76751f9979232dc03891f920dd497638f8d531a363d4c92e4f9d962a2ba40838ea49657303c6ea85dd1af244046688baf1fee328c51f90cb16562e5451f8ca319a244047ce90a121b22f246578c0f1baa17746bc88bd1dee23c47098ebb145642043978d92965733fc5018b150f162cac5748d5d1d4a2c2c6788d411b2625e474f4eab9d562c1475450a1995e354c8509144981f28ac5d68dfd249644045d78c0f19fe36b48d18a03150615043c58e351d6a447490f8beb1afe3fdc51f8d3b19e22f746a08c1b03d2418c8408d929a77492c65791011b5a49a46fc91a314062a0c2a0878b1c6a2c547fb8d3b1d4a0d345858ae919f233f475090632212337c76b501198da404276bcd931dae438438e4c0f9d6a3e746fe8eb5243e35fc880911d17d6303c5ca836919a242348a2c71f1b6e1c745e48caf1fe63a648a2806d1d75303e6fe8eb5243e35fc5ca8369220232bc7ce90a11aa6423275acdfd1b7e3ad47198d7e9d6b35a45159101223a356c6688eb524d2303c89f8aa519423d9c71c91a51cde41b456e8a9e981f44045d7907519fd38e62318e218986421275ad101223a33445d78dad20e633fc6509155154947be56f8c63020e406c0cc8e9ca203492c6688d291fee44045c491ef17920da475a8dbf07ba388464a827d21c61c7c1ce8d531a3637ec1838e39249644048f783691c42438c6a98307073a37ec13e8c951d6a36fc5e48b891fee44dc607910123de0da471090e31aa644dc183839d1bf609f464a8eb51b7e0f745e48adb18c6304c7088fcf1ce63324056819915663d042ec8843218236d2607d0631aee364c6078ab30db6480449990fc981f36fc25183dd181e33c46694e399fd2395c6bb8e1d15b6318c71c8cb71d5a2b6c5c48cc91bfe4802756cab31d5a0c1c5e48cf11dee3dac5e14ead9f9e02b40cc8f410bb230143a290c09c7335dc6688e991b2632cc5ea8e390db62aca6ffccf11f9d2ace67680c11dba239c6054e21a4963ad46df910123de0da47fb8e211aa60c1c55991371bfe3ab46098e109bff364c6bc90630bba34fc8668cf119a52ace9258e211aa60c1c68d871f1fee3ad46df8ead220247bc1b48bc9171234a47f48e570bba387469f845f219a38e46788d931dee3d4c5e14c1399e2334a710d24b1fee3ad46df8ead07ba47bc8808b891a52388472b85dd1c3a375469f8d6908be3f2486683d30062477c6798c1324d231045598a951d6637fc218906c9c4344048f783691712388449992109c4344048f783691792334487e89ab1c42166c5db8cc124963ad46df8ff71a5233447568b451856492c6df8d29168a2b6c8ef902298573f249348d3f15e62bbc2ee8c2b1af12ede7f98c8d15493ab69258c6318ba2f6469f4eb5a202) (ReplayFast.packedGroup 6 0x33fc6878b151cae17746ea8d7f1946436c73380231712493471750b19b7e1ad40838fcf18c642c45d890cd19921c7c1ce92691a7e456c6fd91fd04fa3b0a858cdfd175e2b6467f90b11c6638bc6bf4d0fa49637f45dc8d2921b6343c6fe8bb9175e2b6467f8adf21b632d460085dd17b235e472f90831b7e1bc45658caf1afe39242628ab7152a2a6c5778af5167a355c85a91a4956f49a48d18df9156e3a5c7678c0519323aec0df8ec71992044c67e8889023623ac73e4ec799824082687ce671cae177470e8dd5210635fc6df8b890046328c717924d898a31b2841cbaf15b233fc35a91ee980337f46008bb91baa35fc6b48baf15b233fc841924b171232d469490db194632bc51f8acb1c3a397c515924d1a1e1c7476350839b7e1ad40838f1b221a468c0c68a951536417485a91a4980337f46ea8bb91afe2e245d78ad919fe436c6008e5f210636fc2799010980337546fe8bb9180235fa78dcbaf15b233fc35a8d371e3633e2808c023194613148084bb9975e2b648ed8cfe9bbb32d46ee8d531712300464d8bb89803492c6948acb1c393c6e5d78ad923e633fa56ccdfd21b62e3c56c8dbf1c663c6c7338e5710e217746ea8d7f18020c1c6a98e2e98033c6c86d8e6710e22f245c7915513e639d278dcdfd15b236fc7198bc922aa436c78d8c011afe37542ee8e5f1916351c6184c8b93e6322a600cc9b18013c6e9258dfd15b236fc7198b8f22aa34a486d8f1b1c3a432c72f8d7f10e241ac7174f1b95b236fc7198b8f1e3637f48ef8bc922aa436c6bc8e5f10e227cc73a859b22b6364c6398eff1455477e2ee8dd5159635fa78dd26923be3c6a77fcaef15e630dc0068efe994f0c1c6ee859b195e320c6538c9f222e2db47b14ad995b214845c79155195e2f248068d4f098a1cbc7dd8e9921fa166c88f4d4f9bfa32bc29091551d76327c6518c991afe432c71e8cc11f912b667198dbf0a42455456c90db195e40346a78c5317fe28ac75d91f71cce42046d2506b9792354c18389f316a52b2e565906b159632dc65a90db175e32a45d7836919fe2c546794ca9995233fc5e48b951592184492e8d43212e29e466691971fe630142cd8745217d41ae6df8a3f194641ac8474ca9962a33ca565cacb21b62ebc6548ce7147e008c1b48dbf23ee33fc0838c631b262c5474e8c73211532a65158a8315962ebc6548cff162a2d1c7ce8b47175e32a467f8a2b175a32d486d8fa923ee364c006910917122f7463c8c1a9f3b36fc35a81071f3a3a7452d8b091a563c827d4ccaf1f512d1e5d78ca919fe2c5465a90db17122d1c5c48b1514562a0c65a800d1bea49a48d191392212301c6dc8c1a968f364c8fb8e2f1b6e1c746798dbf195e328c2628eba99e7041c8414db9979e36e2884c1e9221137d65778af51be932a65158c83196a436c5e48b9519522e545e490db19e6354c5a38b95145632d486d800d212e2d048374b479b2647dc0ab8b46995318445648d93001a425c6a1871f1aa6346c1838ef716a61bac5e18ca9196640dc7898e9916e611ec8024ac98c222f2465a90db1a8a47da565d24b175e2b7c67f8cb515962b2456a8dd906d234a486d8adb1c3a38bc72f4dd997920da46db8d531a360c1c77b8b53178632cc6ec8ff1199a3382679cbc9196a0c1c4218b52996b32d487a5149a1ea452468b926894e729cc51550f5a1ea35e4679924b1bfa43d46bc85dd1baa436c8fb8baf22aa33fc6df86b519e2468c8bd8d011b7d45ee7f48bf122f543d687a9269226a492c6df90f51a0249a45d7915519fe1ad486d8d29176238745ec8e5f1cae432c9258dfd23462ebc8aa8cff0d6a33c45f88baf22aa33fc6789082a2f72ebc8aa8cff19e2420a5f8cad71626306c67c8bf11c4a38cc3288d3f22f635fa680cbaf22aa33fc6788b1521052ec65d891ef1626340287ad24b1bfa35dc5d7915519fe36fc35a8cf121b634a487a8adf227e2ebc8aa8cff1b7e2b7c87a8cf123fe35a48658c631982408a8ffcdfd21b636fc6798e5f21ea2ebc8aa8cff167a47fc5d7915519fe36fc6318adf19e2330481151ffa1962c6c8d2926b163a35fa89fd0b1227e395c73385dd1c3a318c8668fcf23de2d9c69f8cc915ae35fc1af802323fa2e248ff924d0e3e0a248ad8ec39566364c6398ec2a1631ad46ea90cb0bba42c48f74b1d98ce2d9a58dcdfd121a2c6c58e8cf91b7e45f48b48d7f0256008c2798b890c22350c38f8d531eb6342c237924f2136337c90d8d92a27f2ebc8aa8cff19e22c548414cf3a4962ebc8aa8cff15be43d46df8cf11a5238746318cc12045310622f8ec3188233ca8bdcc9500462e2413e917b1d8945568aa913f24d1436e5d790db19fe33448aa8e4099a333446078dd50bba35e48808b6103ee301466b8baf21b633fc5958e0321963be42908dbf217a318c5e490bf0b36351c9058d0b1ea6392478b8d211a293be66078dd50bba35e48808b6103ee301466b8baf21b633fc77c8baf21b633fc6a38f59179a2f2c68a8f169eb3351c2cd8cd1175e3d4c78b90c71a293be631c8ef8a18f32dc8634d15981e37542ee8d7922022d840fb8c0511d62ebc86d8cff0f76084c68a859b1eb2335c5e282751cc133468808baf21b633fc6078dd50bba35e46688d931cf2397472090bd0a42348c59190fd195a43042cd8d4717a63a62860cc0f1baa))) (q (q (ReplayFast.packedGroup 6 0x492a539ca732175412e539904a95b32b647394fe99aee3fa26bfcd771af137f66bf8dfca0cf35dc8334dd795b2375a8fbcd7723ed34fe69f924a98bf317c788900697cf37e45f38bb519f93c464158f111a2635dc9258d790bba449c911904ca24f00f4893500798be339c5c590071bfa35dc5c58c5f19ce35e42ee81871baa35fc64d8b3f1b6e002c70a4e8389e604ac2868e82a00f35dc6bc85dd200e48ac6db8f8298bf43446bb8dfd1af2177462f91c51a3e37546bf51c59aee3fa48e28e9d202d2de6005900719362e445bc4e9d99e2449c58a8a1f15be3a7280bcd770c22326c5c58a2b1af2177480b90071ad636dc8d28ec515ba47dc660926ea38b37f46bb8d790bba37546bf4c5f98be36846bb8d790bba47142ce8e5ea38b35dc6658d790bba20ac8e28dd51ad1405e6bb861119362e2c5158d790bba061c2ce9017001636dc6ea8ec51ad247dc6ad911d2376307262fcd771bfa35e42ee8d1f1baa35fa614cc9b1851397e803922b1b6e47428e2cd7715b235e42ee8d6b238a42126bbcd7715b30ffc86dcdfd21b62b6472f85dd1baa317c6df90d31c6635fa56ccad9175e2e3c67f8c5f1b7e2b7c6339269018e432c63181071982408a934cbaf171e33fc5158c6724d22a6c56c8aa321a62c747249053234a276483991b90f5a432a56ccbaf171e33fc8698ad918ce49a454a8a9b163a39248678b3d16ee179438a8a63001e3e4c6858d9f0276432c601821520d92cf65d78b8f19fe49a48698b1d1c92433c4798baf171e33fc515926918ce2cf48679073234a46e441590ca98072ebc5c78cff18be36fc0838c671baa17746bc86b515b2300c84d8d92963b317c58e8dbea4d3319c62f92691762432c8d18dbf0d6a43d456c8bd123e6306c67c86171c4a38f491190550e21319e6fe8c5f1b7e434c6bf8c6716cd2e3e56c887102ae2f3462f90f5171e2b643288d2910e2055c4788d9f1c6d2e3e5c78e749a53492c6fe8ad90ca2337c4388bcd18be43d46df90d31a52334c6fe83f509f62b643288cdf10e2055c5e68c5f1b7e434c6bb8d93181631cc90d80c124d2314c5818eb3040235fc718801f21962e5c7f0859b1fe632346984cd39af217746ea8d7f18ce08045c78cd32422166c87e8ff318aa32347598e09161e38745708e429c63468c62f8dbf15b2306c67c8e310336432a629cdfd15b22f3462f90f51b7e434c6298c6318ba319c6bf90cb1c7a2e5c7f0916f1a8e18243d6900698bf37f492590db18be34a47f58e1d1cbe2b6437891150b36434c8658d7f175e3c1c8ed8cfe9fd72b645d78feb19fe2f348a48c9f0a4238245c58b9b175a320c6578f07194e43f481a8d471a4a2d2c88390c49fd737f486990db1fd6397c2ee8dd523b635fa7f5cfeb0de245245d68caf20693fae378911515b140d63888c9f24463fac81a516f979a2e5c421916e98bf480c6fe8baf18be33fc290915521a62b6486d8d7f1baa334c2ee859b222a397a62fcdfd21a62b6486d8c5f1afe37542ee8e5f0de23ea262fcc5f16cd434e92590d31a52436c89d8e5f1c3a2ebc5ca8cff15d23f3c51f8dbf18c6041c66090229f9f492c3088b8921a634a486d913b1cbe38745d78b9519fe2ba42ee91f71aee2b647e7924b175e436c89d8e5f0bba434c6948e1d15b2328c8478db71aa631b438e896b17a63c647b08d3f19823f227e7cdbf1762318c35a81071f9e47bc93490cd19922b5c8fe8d3f167e1c7c1ce90c71bf63b0a7b0ccaf1ec12e569258ad9172a0da48aa906f060e354c86d913b1cbe17746ea8d6921a634a470e8a2b0c2247448468d4314f246e491e513b9712008c7178023175e1c7c6a98307227633fc589924b24d6354c23790d315b23b3c9358baf1aa60c1c89d8cff1712434c6bb901121a6417459e8d6909e6406a808d1a509e6404458d901b21952c6e58d8ad89d9f35e48318a2b0bba37546b48b3d242e3b3a589d1a3162649346df86b51a6e47cc67c524d8046328c9264bb19b7e1ad45d84ecfa34a46e4839501b975e354c183913b19fe2b7c1ce8dfb17122b64486802321a640446df86b518c6041c8f7901b1d9e2b5c664827d192a19445598d4aa4d749ac56c4b1395b22c4c7428c1aa2772b648aa9176a1a7434c64d8b91190244ec8a48b9b175e1c7c6db800b220e3fac7b28bcf195a3e6c620513ba1a628fc5c8908c98832d2c6928f5ea1a71eb464d90d31722339c5d7836919fe436c0118e5f0bba3104689882b1e2131069258dbf23e6452491190171a7e33240c38c5d0062310430b8cf90f5a44ea869cad917a2326c5c89149173632048698c9b1722002c6db8b3ea1a7405c86983c1030e43f48078cb30e3e346c6928b4b1fea3c3a56ccdfd21b62ebc56c8cff1772343c72b8e5f1cce177458a8dd51ad235fc78d8dfd1a1e2ee486d8e571cbe17746ea8d7f1936399c8a48b8b175a32bc51f8d091bba01940038ebb1d7a1fdc5eb8feb001636dc5684f1b9b7e1ad478d91a3221a2cf40c68d1f2349395e6878e571b7e327c3789149195e13146484e579bfa343c5dc8baf15b233fc35a8e570046343c5c58e2f1a1e36dc6184e579afe39246ea85dd1cae2c5478d91a3221a2cf40c681ab2349343e6fe924b17722ebc56c8cff15be34a486d8d0f15ae2c547338fe91cae35dc2ee8e1d1baa35fc5c48023216237f45dc8baf15b2) (ReplayFast.packedGroup 6 0x365a82bcadb18be318c660902295ef2bdc82b4df996b237e282bd06320ae35fc2ee8dd515f237f45bc8b9119022e6c6d08d1f19361c7c8028bc71bd92de657c8b791b6e326a75ccc2f1d7135161b48bc90c22351258acb1515be1e2c4e58ea49937326c7625057a0c6415c6788d7f0bba375457c8cc11ad237f45bc8d1f1b6e36048fb8a811a5e46945158add183e347c62f912b1b2a16748368c692125415e82b8c5f1afe17746ea906315f235a46fe8d1f171647dc6198be707ba46545c591f719822a028cacd2f234a465450b8d9698672e2c8fb8d1f18be30cc5c591f719822a02619cd2f234a30cc61491351b2d30ce4e59194950328ac5408c3315da30ec62f8f2d1d7230b46128add1c2e446479b4c2d9a3e4694616859d1ecd3ae66348eb89717326c5c58b39166e360438f8db71ebe002c0c38e14a0af330482b5093a1263e3c83650579456317c6bf85dd1baa418c57c8d691bfa2de468f86111b6e415c6c091d123ee480c5158e17230229ca901d20315ba46945398c2718d23ae2901ca2b18be480c6238c6914e6307453d8c2522323b8479692071026310a901ca2b18be480c5158c3b15da30cc5408f211e5a0e4475c8a7322323cda901d093183a3e3e8d28c2f1f1d3cde770920710263cda75cc4311d71317e62f9203239d317e62f9062a39f473c8578dbb22062014308825518be328c8318c0716722cdc6788d7f0bba36848668d3f192a416c38f839d1a163d7c6fd8f9706aa0f7c74b8bf91dba39ac7cc8d9721fe2f045df90331912321c1b48bf3103227144a88ed11d3142be59c8b37239e33c462f8d7f0bba42bc8469063219a34fc82d871f09863d7a846cc5f211a301c8318adb1c36339c1b48d97143e2ecc82f8cc11949386e8468d7f0bba33c462f9063219a34fc64a8adb1c3618445c48b39166e2cfc38f839d1ebe37ec1aa83df1dba2fd467e811319824082857cd7f0bba37546fe51038c22317c651906314562ce459b8cf11afe177486691031a7e328449691d10d6e1c7c1ce8db71ebe37ec7cb885f08820d5485791911dba2fd45df90a297f32fd45fc8edc9947418c651825517262ce459b8611100a422438f839d1ebe359c6bf85dd19e2433469f835507be372474b8f652282365a651cca320c53a5e74b8dd70f0a3e64095907523ed328e59b8b3919462be4762871f1ebe36dc42f839d1bf618446788d7f0bba449449684eb16ba433469f5125945633c48924b5d86aa3b744889190a24b35fc2ee8dd51ad22be45ae91249ecb1dbc3f98f649d8b18445c48a2b23a23b1488e91f69b7735fc2ee8dd51bf9423651f8b891fd22ce459b908d0e3e3d7c5c4908d1aa61c7c5158dbb226d449689291a4994b044c4369020a39f2bdc8e78ce716722cdc6bf85dd194a37546fe910f0e3e130c7af4ca5a39e35fc2ee8ca5239e356c8308fe9166e2ce4673908f0e3e3d7c2208af3145635fc2ee8c8f150532966ea8dfd180e339c5158ca51712320c6038ce7145636845e8906717a22e2462f9063180e2ce459b8d7f0bba38bc328871f073a354c7f98f5f1d0a37ec1838c8d19122f548bb80591b2e36fc8668d3f07be39aa833d1f720ce2bc449691d11682346c5a98ef70dd62f0c6598fca994b3fa48818ca1194a2e2459c8b371c5e1c7c4798f5e994b47dc5479066a2072be462f906322062d748d24af195f2317c831910320064692830cb371672339c847871f1ebe354c5158dbb226d419e5018d969ab735fc2ee8dd51bf9473e6bf85dd239e356c83390611baa11045798dfc9ab735fc2ee8d5b15ee2bc46bf85dd1baa37f48e88db70e3a32946578a3f062a3aea578ca2b18be2bc46d08a2b1afe17746ea906315f237f488a91f7200646947b38be523d6268c7e44af195063fa26adcdd51ab637f2579c61119462bcc5788caf147e423c1ce8db70e3a3af475d8ced0fee337c86d8c171e0232f466781651f3213cc8fb51cf9afe17748e78e6f21122cdc59c871f09863d7a8e7cdd51bfa473c5158d7f0bba37546b48ecd18be418c56d8d7f0bba37546b48c071a3a365c50f8bb320be2f846308e209d9b3b345c68b39166e008c717871f09863d7a766cecd098642128e7cb8d042a473a737cd7f0bba37546fe4d5b966e2ce46ad91d10e3e23cc7af4d5b9afe17746ea8d691ab628ac62f9063220646947378adb0c222e246bf85dd1baa35a46ad8a2b18be36846a190029cdf2d747f4511da23a39bc60e510395b635fc2ee8dd51ad2356c6138f672126440c5408b4920bd350e60384f30ca2008c6a1871f1aa63a1423783071ba63a0c8bb8dd71b2e1b3c5d94c8f89d632946ea8dfd125a47446db885f0e3a323c56c8a2b182233048904ad995b2051458f4c8f994a1a5c4638c8e95072a0c61d8d7f18be47648318af915b62d748d28be5184e3d9c5a48c612206268c7a58f491f9244848258ff918a12d765418b5d183a31842f49132a00746e453d9003183944de6578bd1226e3fcc56c8ccd182230dc5408f20a22b18446518b89118e3b1488a871e98bf35fc2ee8c5f1baa418468b8ad11bfa3c448684ad197222de46db8ad095f335dc57c4be59aee2f9484950039aee400c9254c119aee30446bc85dd1baa35a45ad91af2126358c8d2919f2382363a766cd771d9936fe9258dd31b7e07a486f50dba1b6398a831cd7720c6)) (q (ReplayFast.packedGroup 3 0x2bde57b8e3318bd2bde57b8bcd1afe17746ea8dfc979b2f347f48b9318be35946d08adb19e2041c00f8d451bf2365c1b48a8f1792443c92e8c8d1f993fa662f8d651fd22b6c083801f1bf234746cb4adb95b6317c6318cc120452f3662f8adb18c62f3462f905723ee2d646508107162932865158d6519e2007c6fc8d9706d22a3c6508af922392f36660902296b328ac82b8c5f1aca3fa45ac8adb18be318c0838cc120452d665ac8cf1003e37e46cb8bcd23a22be48fb8ccb18be400c8d28d2f1ece268c75c4bcd90862f346a9830716a52d6656d8c5f18c63304811505798be359482b8d4599e2041c00f8df91a8a) (q (ReplayFast.packedGroup 1 0x35fc4ec8af69aff28ac6bf85dd154637546b44aa39546418c6bf85dd21da35f47b3906d247e46926bed063154646e46be5063a0c61eb457b4aa39546) (ReplayFast.packedGroup 0 0x35fc2318af69aff)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2200000000040080060000008000040480000000040400800400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2200000000040080060000008000040480000000040400800400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have b23 : plus l z d 23 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 23 = true ↔ _s 22 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j4.mpr trivial)
  have b29 : plus l z d 29 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 29 = true ↔ _s 28 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j5.mp) (eq.mp a))
  have b33 : plus l z d 33 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 33 = true ↔ _s 32 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 32 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j10.mp) (eq.mp a))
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
    exact Bool.eq_false_iff.mpr (fun a => (j8.mp) (eq.mp a))
  have b57 : plus l z d 57 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 57 = true ↔ _s 56 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 56 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j6.mp) (eq.mp a))
  have b67 : plus l z d 67 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 67 = true ↔ _s 2 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 2 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j13.mpr trivial)
  have b80 : plus l z d 80 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 80 = true ↔ _s 15 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 15 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j9.mpr trivial)
  have b81 : plus l z d 81 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 81 = true ↔ _s 16 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 16 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j11.mp) (eq.mp a))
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
    exact Bool.eq_false_iff.mpr (fun a => (j7.mp) (eq.mp a))
  have b112 : plus l z d 112 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 112 = true ↔ _s 47 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 47 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j12.mpr trivial)
  have b114 : plus l z d 114 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 114 = true ↔ _s 49 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 49 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j14.mpr trivial)
  exact peel_all [8,34,47,58,66,103,106,114,135,161,162,175,186,225,229] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b23,b29,b33,b51,b53,b57,b67,b80,b81,b87,b93,b112,b114]) rfl
