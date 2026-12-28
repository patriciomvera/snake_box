import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 43891023967)) (leaf 58186665)) (.fork (leaf 123709622493337) (leaf 4538835))) (.fork (.fork (.fork (leaf 4227425) (leaf 65427854876743)) (leaf 4596271)) (.fork (leaf 68727597867061) (leaf 141304224751857)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 46574649350)) (leaf 1084509830362490931464203714614)) (.fork (leaf 117111747322053) (leaf 4227345))) (.fork (.fork (.fork (leaf 43756789853) (leaf 99517815234611)) (leaf 46440415236)) (.fork (leaf 141302345244833) (leaf 4210947))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 109411541508227)) (leaf 140204578857083)) (.fork (leaf 673482905652448238364382035976) (leaf 99513654485043))) (.fork (.fork (.fork (leaf 58384681) (leaf 18144022454287)) (leaf 132506789159081)) (.fork (leaf 56908557) (leaf 132506252353681)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 53331750395921)) (leaf 110512261111943)) (.fork (leaf 128106594902153) (leaf 4522489))) (.fork (.fork (.fork (leaf 40132468775) (leaf 95115071037483)) (leaf 56351433)) (.fork (leaf 4227449) (leaf 56629748359175))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 51, 3] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 747768376060085868192602603558) (leaf 1049828770395719859609753681960)) (leaf 52229017165851)) (.fork (leaf 4292909) (leaf 460288582399))) (.fork (.fork (.fork (leaf 4506097) (leaf 443777786579)) (leaf 95115071070253)) (.fork (leaf 70927023611969) (leaf 43354087511)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 767577834835439091427274276902)) (leaf 4588001)) (.fork (leaf 4407767) (leaf 56627600613383))) (.fork (.fork (.fork (leaf 4424185) (leaf 106115288703129)) (leaf 55433817)) (.fork (leaf 4243763) (leaf 123709622395033))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 1257824460501553204927940493436)) (leaf 57088803)) (.fork (leaf 4440475) (leaf 70927023825007))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 58384705)) (leaf 1084509830362490931463398277174)) (.fork (leaf 593) (leaf 53328528793617)))) (.fork (.fork (.fork (.fork (leaf 57731273482311) (leaf 4563499)) (leaf 931005867666333555936184696888)) (.fork (leaf 4522431) (leaf 732911281978507899821858521096))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4522419)) (.fork (leaf 434515632827) (leaf 140200686117023))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 3, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 51132727140421)) (leaf 4506061)) (.fork (leaf 7194383321030331514884) (leaf 139103053717709))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 88521357615247)) (leaf 4391251)) (.fork (leaf 4260169) (leaf 4456911)))) (.fork (.fork (.fork (.fork (leaf 141303956250857) (leaf 4440571)) (leaf 136904298930377)) (.fork (leaf 53008689) (leaf 136904835899593))) (.fork (.fork (.fork (leaf 52228882915343) (leaf 1105924)) (leaf 58384669)) (.fork (leaf 635) (leaf 43433863553039))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 136904835670185)) (leaf 98416693764227)) (.fork (leaf 647) (leaf 4358465))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 4374849)) (leaf 473980461859)) (.fork (leaf 58384761) (leaf 124808731320451)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 649)) (leaf 138004616012003)) (.fork (leaf 99509359501333) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 70926889525313) (leaf 55827081)) (.fork (leaf 56631493189671) (leaf 648721082183211673325238550535))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(monoC true 17 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 50064736314)) (leaf 132505178546321)) (.fork (leaf 92918464454791) (leaf 57731139051561))) (.fork (.fork (.fork (leaf 4243787) (leaf 69827109511223)) (leaf 123709890928845)) (.fork (leaf 56628540153895) (leaf 38521659407)))) (.fork (.fork (.fork (.fork (leaf 66528440279127) (leaf 4292891)) (leaf 1158785629363639204299945443412)) (.fork (leaf 136905775308983) (leaf 466194883345))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 138003542139035)) (leaf 851768033450220264447797690392)) (.fork (leaf 56531679) (leaf 127008962797667))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 97318390276241)) (leaf 87420906365063)) (.fork (leaf 1049843277800734667185862017064) (leaf 4243789))) (.fork (.fork (.fork (leaf 54352341) (leaf 110512261243017)) (leaf 4227357)) (.fork (leaf 48933703852101) (leaf 460154348287)))) (.fork (.fork (.fork (.fork (leaf 59929625468997) (leaf 137996964618331)) (leaf 4210959)) (.fork (leaf 1158785629363652716749034520660) (leaf 24740957921293))) (.fork (.fork (leaf 140202833862871) (leaf 57731139264581)) (.fork (leaf 139100905971885) (leaf 140204578824415))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 54] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 39058595863)) (leaf 457066963705)) (.fork (leaf 130307497500845) (leaf 452771472107))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 5021876)) (leaf 1109271653573455062324326301760)) (.fork (leaf 141303956250817) (leaf 812149115899473287231209766920)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 123709085556937)) (leaf 4530727)) (.fork (leaf 1079557465668652625655670014100) (leaf 478410187567))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 132507057823917)) (leaf 54680061)) (.fork (leaf 66527500755017) (leaf 118210990497927))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 57072417)) (leaf 124808194449539)) (.fork (leaf 44535388905489) (leaf 4473289))) (.fork (.fork (.fork (leaf 51809779796) (leaf 464584073995)) (leaf 671)) (.fork (leaf 55073325) (leaf 4506027)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 15971647750865510403)) (leaf 822024830477183337389646970892)) (.fork (leaf 57613155) (leaf 64328208916533))) (.fork (.fork (.fork (leaf 4407791) (leaf 4473257)) (leaf 476799378221)) (.fork (leaf 138004481663099) (leaf 92919001391241))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 139105067032699)) (leaf 46732801122309)) (.fork (leaf 453979579121) (leaf 66528440164439))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 4555261)) (leaf 4571537)) (.fork (leaf 136901614297269) (leaf 827006209981051255601953849358)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 67627817787491)) (leaf 4391289)) (.fork (leaf 69823216672815) (leaf 134702322065461))) (.fork (.fork (.fork (leaf 4571561) (leaf 53975463)) (leaf 435857973953)) (.fork (leaf 1129071441495703231432567619656) (leaf 4309323))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 1084509830141125496230477217846)) (leaf 56171187)) (.fork (leaf 4292907) (leaf 110512261177481))) (.fork (.fork (.fork (leaf 4456857) (leaf 70927023824991)) (leaf 470758843163)) (.fork (leaf 37934560485379) (leaf 26941189365801)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 56875785)) (leaf 140204578889919)) (.fork (leaf 4358441) (leaf 4243757))) (.fork (.fork (leaf 66527500754985) (leaf 1168690358751333830316596461656)) (.fork (leaf 66526426767385) (leaf 53331750363153))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(incC true 15 31 5 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 133605898084451)) (leaf 123705863938193)) (.fork (leaf 732911281978543932467369525284) (leaf 66526963769417))) (.fork (.fork (.fork (leaf 42817151055) (leaf 812149115899509319876720754696)) (leaf 250)) (.fork (leaf 58399683) (leaf 141304358985967)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 4555237)) (leaf 45631544647683)) (.fork (leaf 57105189) (leaf 44025258081))) (.fork (.fork (.fork (leaf 129207851573347) (leaf 7129)) (leaf 4268551)) (.fork (leaf 121509793341517) (leaf 119310501748873))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 443375084243)) (leaf 139103322218701)) (.fork (leaf 106113677861009) (leaf 4506023))) (.fork (.fork (.fork (leaf 435992208065) (leaf 132506252353737)) (leaf 69827243728959)) (.fork (leaf 4243835) (leaf 116008879808643)))) (.fork (.fork (.fork (.fork (leaf 53332555800661) (leaf 123708011454617)) (leaf 124802288115811)) (.fork (leaf 4456905) (leaf 4342033))) (.fork (.fork (leaf 44964896879) (leaf 440690401997)) (.fork (leaf 69825364418591) (leaf 4227401))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 70, 38] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 100, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(incC true 6 13 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 63, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 134702859460661)) (leaf 58384717)) (.fork (leaf 141304224751841) (leaf 53746059))) (.fork (.fork (.fork (leaf 54696447) (leaf 53332555702301)) (leaf 53332287332425)) (.fork (leaf 583) (leaf 4407707)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 461630923525)) (leaf 87421443301511)) (.fork (leaf 127007083520135) (leaf 4424081))) (.fork (.fork (.fork (leaf 49796268086) (leaf 49259331630)) (leaf 4260225)) (.fork (leaf 792339658304644129070137081888) (leaf 137997233135739))))) (.fork (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 4243741)) (leaf 4440573)) (.fork (leaf 140204578660475) (leaf 4276553))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 1228113899115955198962762645616)) (leaf 87421577486363)) (.fork (leaf 665) (leaf 54155709)))) (.fork (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 72018481422339)) (leaf 56628003282983)) (.fork (leaf 631) (leaf 53188935))) (.fork (.fork (leaf 57465681) (leaf 1247920940039705221737177612408)) (.fork (leaf 4407759) (leaf 132506789388489))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (missingC h 22 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨(monoC true 26 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 1238016210762704572061983604852)) (leaf 54494462076)) (.fork (leaf 703197093815532109814848192524) (leaf 61029808365607))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 23641312026627)) (leaf 4571547)) (.fork (leaf 4210951) (leaf 950815326183454880137596502112)))) (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 447939044063)) (leaf 35737953542169)) (.fork (leaf 50601672770) (leaf 54483429))) (.fork (.fork (.fork (leaf 53926305) (leaf 1129071441495734758279226654792)) (leaf 4522465)) (.fork (leaf 1059748007188411278803332268172) (leaf 4465183))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 35736342749209)) (leaf 70926889607285)) (.fork (leaf 444985893593) (leaf 4440451))) (.fork (.fork (.fork (leaf 4325757) (leaf 140203907735783)) (leaf 136901614280857)) (.fork (leaf 48856629288) (leaf 1247918824308831417896466317432)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 140204578889967)) (leaf 53330676293649)) (.fork (leaf 4588017) (leaf 58384765))) (.fork (.fork (.fork (leaf 109411004637315) (leaf 841863304062557166928214392852)) (leaf 106115691372703)) (.fork (leaf 58384647) (leaf 100617327796375))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(incC true 11 22 4 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩,⟨(endC h 2 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 75] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 4407723)) (leaf 1015176725534081272640691126410)) (.fork (leaf 51407077454) (leaf 681))) (.fork (.fork (.fork (leaf 470893077275) (leaf 4268551)) (leaf 4596271)) (.fork (leaf 16079734143533146123) (leaf 29140078338053)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 53221707)) (leaf 4276521)) (.fork (leaf 4325729) (leaf 134702322573365))) (.fork (.fork (.fork (leaf 58384741) (leaf 657)) (leaf 41877512257)) (.fork (leaf 80823433846787) (leaf 4342045))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 53286355050)) (leaf 66526426865737)) (.fork (leaf 99515801968661) (leaf 100615582834823))) (.fork (.fork (.fork (leaf 4325659) (leaf 34637770743847)) (leaf 4456945)) (.fork (leaf 138003407855771) (leaf 467671458581)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 112706183602251)) (leaf 4399639)) (.fork (leaf 129207986053219) (leaf 4260217))) (.fork (.fork (leaf 846815668756404478286534066198) (leaf 38655893521)) (.fork (leaf 114912724033613) (leaf 123709085573325))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 466060649233)) (leaf 827006209981051255601953816590)) (.fork (leaf 4489697) (leaf 88521357615255))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 86322064891931)) (leaf 1049843277800734667185996464168)) (.fork (leaf 132505178595533) (leaf 125906229502117)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 4292989)) (leaf 4325661)) (.fork (leaf 112713566101581) (leaf 106115288703145))) (.fork (.fork (.fork (leaf 48453926946) (leaf 732911281978543932467369508872)) (leaf 4407803)) (.fork (leaf 123710025162959) (leaf 42951385169))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 45099130993)) (leaf 134702322458677)) (.fork (leaf 4587981) (leaf 4374825))) (.fork (.fork (.fork (leaf 42145980485) (leaf 54843921)) (leaf 4440493)) (.fork (leaf 4555177) (leaf 50467438656)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 30239724216359)) (leaf 461765157637)) (.fork (leaf 4432411) (leaf 139104127590573))) (.fork (.fork (leaf 136901614280873) (leaf 43488321625)) (.fork (leaf 24740152582149) (leaf 141303956250849))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56628540203047) (leaf 85222151577731)) (leaf 48934106603603)) (.fork (leaf 53330676293661) (leaf 43085619283))) (.fork (.fork (.fork (leaf 4227393) (leaf 123705863938201)) (leaf 112707257376845)) (.fork (leaf 473577759523) (leaf 4505987)))) (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 53332287299657)) (leaf 121510330736837)) (.fork (leaf 4235779) (leaf 4243813))) (.fork (.fork (.fork (leaf 4571585) (leaf 112705378295877)) (leaf 35737416605713)) (.fork (leaf 1104319288879598739917588643902) (leaf 4309289))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 119311307448473)) (leaf 58006419)) (.fork (leaf 44) (leaf 757673105447744466510940487698))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 112713163448397)) (leaf 69826438291503)) (.fork (leaf 101716973658265) (leaf 679)))) (.fork (.fork (.fork (.fork (leaf 467537224469) (leaf 1049843277800703140339202981928)) (leaf 653)) (.fork (leaf 52212482138) (leaf 41743278143))) (.fork (.fork (leaf 4424177) (leaf 55024167)) (.fork (leaf 5014110) (leaf 85214097530899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 78624276406403)) (leaf 53778831)) (.fork (leaf 56548065) (leaf 69825498701855))) (.fork (.fork (.fork (leaf 4506029) (leaf 53025075)) (leaf 55056939)) (.fork (leaf 76425118900227) (leaf 5014111)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 72019286745091)) (leaf 53332555767885)) (.fork (leaf 139103322218653) (leaf 140204578693311))) (.fork (.fork (.fork (leaf 99513654485029) (leaf 56515293)) (leaf 132505178595473)) (.fork (leaf 131407143526567) (leaf 48934106505287))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325721) (leaf 66526963769429)) (leaf 44535388905541)) (.fork (leaf 4391295) (leaf 4555199))) (.fork (.fork (.fork (leaf 4588005) (leaf 4571583)) (leaf 53331750412365)) (.fork (leaf 4497955) (leaf 140204578791547)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 44535522664463)) (leaf 4342043)) (.fork (leaf 53332555767837) (leaf 470624609051))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 15976151900248694787)) (.fork (leaf 940910596906454227163330347068) (leaf 67627683438643))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 58, 90] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 124807791796355)) (leaf 54876693)) (.fork (leaf 4571573) (leaf 34637770711055))) (.fork (.fork (.fork (leaf 4292893) (leaf 53762445)) (leaf 103915996749877)) (.fork (leaf 112711552868493) (leaf 123708011454621)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 141304224686305)) (leaf 130304007577645)) (.fork (leaf 443643552467) (leaf 91818415939715))) (.fork (.fork (.fork (leaf 139105067229307) (leaf 103916265447477)) (leaf 132507191877809)) (.fork (leaf 132507057627309) (leaf 29139004497941))))) (.fork (.fork (.fork (.fork (.fork (leaf 4391253) (leaf 4489713)) (leaf 45501833335)) (.fork (leaf 4243795) (leaf 130305886822477))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 118207768879239)) (leaf 67626341195803)) (.fork (leaf 747768374289135386171611070478) (leaf 85218258280459)))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 133606435217507)) (leaf 136905372803301)) (.fork (leaf 4473255) (leaf 4440549))) (.fork (.fork (leaf 17043571204103) (leaf 4489627)) (.fork (leaf 68726792233005) (leaf 127004935774343))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 104, 88] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 95110776053797)) (leaf 68725718556749)) (.fork (leaf 1044890912811712427400822308902) (leaf 26941189365777))) (.fork (.fork (.fork (leaf 88520954880137) (leaf 4366867)) (leaf 841863303177095435342177665044)) (.fork (leaf 140204578824383) (leaf 55810695)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 42334217674757)) (leaf 46843117578)) (.fork (leaf 141304358969569) (leaf 112711552966797))) (.fork (.fork (.fork (leaf 450892194535) (leaf 85218258296859)) (leaf 56630151028807)) (.fork (leaf 1228113899115955198964373258352) (leaf 123708011454623))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 76424849481731)) (leaf 52822711)) (.fork (leaf 575) (leaf 141304224768245))) (.fork (.fork (.fork (leaf 57285435) (leaf 836910939368709853920291733522)) (leaf 455590388467)) (.fork (leaf 4473315) (leaf 134702322327605)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 577)) (leaf 445254361817)) (.fork (leaf 464449839883) (leaf 792339658304644129070137147424))) (.fork (.fork (leaf 44535523156041) (leaf 136905641074869)) (.fork (leaf 139103053652125) (leaf 4522393))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 87, 67, 115, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 40266702889)) (leaf 4489643)) (.fork (leaf 812149115309177476872504115208) (leaf 106113677893785))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 99509896421429)) (leaf 70926889394241)) (.fork (leaf 4210975) (leaf 133606166782051)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 140200686117047)) (leaf 629)) (.fork (leaf 25840603750407) (leaf 95110776053773))) (.fork (.fork (.fork (leaf 4506083) (leaf 4407779)) (leaf 812149115899509319876720771140)) (.fork (leaf 54532587) (leaf 1158785629216065251710269030484))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 14844950634499)) (leaf 69827243532351)) (.fork (leaf 4522451) (leaf 4571545))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 4276569)) (leaf 14844816416771)) (.fork (leaf 56628003266567) (leaf 136905775440055)))) (.fork (.fork (.fork (.fork (leaf 460020114175) (leaf 97318389293101)) (leaf 103915996995637)) (.fork (leaf 437334549187) (leaf 4334095))) (.fork (.fork (leaf 1267728283084220674326203465856) (leaf 4571563)) (.fork (leaf 135805189939383) (leaf 55974555))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 3, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 26] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [115, 107, 91] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 441898509007)) (leaf 141304358985975)) (.fork (leaf 107211712913411) (leaf 125907840344261))) (.fork (.fork (.fork (leaf 673) (leaf 117110136348821)) (leaf 52231030431771)) (.fork (leaf 1228113899115946189564484649072) (leaf 26941055115281)))) (.fork (.fork (.fork (.fork (leaf 112706183602189) (leaf 4538849)) (leaf 639)) (.fork (leaf 61029808365639) (leaf 133))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 51129505521691)) (leaf 792339655980340863884071403552)) (.fork (leaf 473846227747) (leaf 4571565))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 52642485)) (leaf 4440531)) (.fork (leaf 70927023349823) (leaf 136903761928345))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 4506057)) (leaf 56138415)) (.fork (leaf 4424129) (leaf 4211027)))) (.fork (.fork (.fork (.fork (leaf 132507192058063) (leaf 58219437)) (leaf 436126442177)) (.fork (leaf 69827109511271) (leaf 4456873))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 140204577906811)) (leaf 673482905652448238364382052360)) (.fork (leaf 1044890913106887354177939357734) (leaf 135805324288227))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 26)) (leaf 4587977)) (.fork (leaf 4243837) (leaf 4342113))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 58039191)) (leaf 4325755)) (.fork (leaf 85214097530891) (leaf 440556167885)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 92919001325703)) (leaf 448073278175)) (.fork (leaf 56187573) (leaf 57826173))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 871577492225609516479219892256)) (leaf 24740957888517)) (.fork (leaf 123709622493385) (leaf 4407683))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 4522453)) (leaf 4309253)) (.fork (leaf 464852542219) (leaf 128108608643239))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 141304224768237)) (leaf 53582199)) (.fork (leaf 4276533) (leaf 112706183602245)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 34636696870927)) (leaf 58383297)) (.fork (leaf 4325697) (leaf 132506252353743))) (.fork (.fork (leaf 4424109) (leaf 68725718491165)) (.fork (leaf 35736342732817) (leaf 985452865374135659451705769998))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(incC true 11 22 5 (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(monoC true 28 9 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 88521223397525)) (leaf 66528440279095)) (.fork (leaf 792339658304644129070137147440) (leaf 53002939))) (.fork (.fork (.fork (leaf 455724622579) (leaf 141304358904033)) (leaf 4456953)) (.fork (leaf 4538777) (leaf 1242968575345848894931856703606)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 4358445)) (leaf 955748349207967563039883952259)) (.fork (leaf 53330676293663) (leaf 55990941))) (.fork (.fork (.fork (leaf 4538779) (leaf 54499815)) (leaf 72018749874179)) (.fork (leaf 35737953558581) (leaf 1084492905179650891422031331382))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 56154801)) (leaf 55253571)) (.fork (leaf 55528894341157) (leaf 133606032564323))) (.fork (.fork (.fork (leaf 105015642841239) (leaf 125909316690019)) (leaf 74225826193411)) (.fork (leaf 130) (leaf 65428391780451)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 85221748859011)) (leaf 4473241)) (.fork (leaf 136904298930329) (leaf 817101480593356630685620125706))) (.fork (.fork (leaf 136905372803241) (leaf 4555191)) (.fork (leaf 55401045) (leaf 70926620958809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(monoC true 14 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 4588003)) (leaf 137997233119347)) (.fork (leaf 53205321) (leaf 55777923))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 138005287166179)) (leaf 91819355463811)) (.fork (leaf 4211023) (leaf 99513654517813)))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 16084304263614980227)) (leaf 4358525)) (.fork (leaf 58022805) (leaf 4456897))) (.fork (.fork (.fork (leaf 47832447049751) (leaf 109410601984131)) (leaf 141304224751809)) (.fork (leaf 4309265) (leaf 54712833))))) (.fork (.fork (.fork (.fork (.fork (leaf 65427854876711) (leaf 67626072694811)) (leaf 443509318355)) (.fork (leaf 58384725) (leaf 1228113899115955196763739390064))) (.fork (.fork (.fork (leaf 57728185999399) (leaf 437468783299)) (leaf 1129071441495734758279361364040)) (.fork (leaf 136905372803273) (leaf 4292961)))) (.fork (.fork (.fork (.fork (leaf 4506095) (leaf 1247920940039705221737177874552)) (leaf 101717107974313)) (.fork (leaf 70927023825015) (leaf 69825364353055))) (.fork (.fork (leaf 53565813) (leaf 48185458718)) (.fork (leaf 124801482793059) (leaf 70927023743041))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 2 (by decide)),(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 20 [19, 28, 52] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 762606125262424593148619816980)) (leaf 645)) (.fork (leaf 120407060602907) (leaf 14844413698051))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 121510330736797)) (leaf 42336097181701)) (.fork (leaf 4292913) (leaf 56335047)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 4325753)) (leaf 123705863954577)) (.fork (leaf 53332689936415) (leaf 66526963769431))) (.fork (.fork (.fork (leaf 123708011454609) (leaf 87421711769627)) (leaf 732911280207620468745741565960)) (.fork (leaf 52883652708) (leaf 66527500738633))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 4243717)) (leaf 57731273482279)) (.fork (leaf 58203051) (leaf 56711925))) (.fork (.fork (.fork (leaf 56630687899719) (leaf 29139004465157)) (leaf 69823350956087)) (.fork (leaf 935920755438411884356153589818) (leaf 4243797)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 457335431929)) (leaf 752720740753933180650568089616)) (.fork (leaf 132503030833297) (leaf 1228113899115955198964373520496))) (.fork (.fork (leaf 57056031) (leaf 141304358985919)) (.fork (leaf 4227373) (leaf 53385567))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 23 0 2 (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 24 [23, 20, 32, 8, 56, 88] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 119311441764563)) (leaf 129208120270947)) (.fork (leaf 42334217707533) (leaf 4522493))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 643)) (leaf 452368769771)) (.fork (leaf 655) (leaf 139104933028021)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 851768033450251791294591041560)) (leaf 58384685)) (.fork (leaf 113809185431687) (leaf 4587993))) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 473711993635)) (leaf 121510062301261)) (.fork (leaf 4391241) (leaf 56695539))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 66524279136309)) (leaf 4260193)) (.fork (leaf 137997233119323) (leaf 53401953))) (.fork (.fork (.fork (leaf 56367819) (leaf 135805726941411)) (leaf 106114751766697)) (.fork (leaf 4432411) (leaf 136905775325399)))) (.fork (.fork (.fork (.fork (leaf 123709890928797) (leaf 46734412161093)) (leaf 85214231765019)) (.fork (leaf 137997098901619) (leaf 886434585716887172541300916262))) (.fork (.fork (leaf 55614063) (leaf 4538755)) (.fork (leaf 35737416605737) (leaf 4456951))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 60, 12, 108] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 451026428647)) (leaf 57645927)) (.fork (leaf 4276601) (leaf 141304358969537))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 106115557138605)) (leaf 1054795642494563965795006758954)) (.fork (leaf 53332287348809) (leaf 54628696190)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 454113813233)) (leaf 4407743)) (.fork (leaf 4374789) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 70926889590881)) (leaf 4211047)) (.fork (leaf 68727329169461) (leaf 1138976170883411369896697168012))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 57990033)) (leaf 965653078595662189055595044870)) (.fork (leaf 57662313) (leaf 58384695))) (.fork (.fork (.fork (leaf 114912723574861) (leaf 137997098901595)) (leaf 57731273269289)) (.fork (leaf 55530505150469) (leaf 452637237995)))) (.fork (.fork (.fork (.fork (leaf 95115071037477) (leaf 4571571)) (leaf 2431034422976244434814670925645829369170640906)) (.fork (leaf 120406926319643) (leaf 1104319288916514748262167855166))) (.fork (.fork (leaf 35738356211743) (leaf 827006209390692394298373619726)) (.fork (leaf 615) (leaf 138004750229731))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(endC h 26 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel))⟩,(carry (leavePort h 12 (sub (by decide)) [14, 15, 9, 5, 29, 45, 78, 79, 73, 69, 93, 109] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87, 79, 127, 31] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70927023824959) (leaf 53332690001999)) (leaf 98)) (.fork (leaf 4210971) (leaf 138005152948451))) (.fork (.fork (.fork (leaf 4260137) (leaf 4588033)) (leaf 4210991)) (.fork (leaf 101716972740661) (leaf 683387635040034771392100712452)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 673482905652448238364382052364)) (leaf 454248047345)) (.fork (leaf 53823291506) (leaf 451160662759))) (.fork (.fork (.fork (leaf 55531042021381) (leaf 55531042086981)) (leaf 4243739)) (.fork (leaf 4424161) (leaf 72019286777859))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 87421577420827)) (leaf 4587989)) (.fork (leaf 95115071037453) (leaf 138004481728683))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 57432909)) (leaf 463241732871)) (.fork (leaf 35738356211759) (leaf 1143923699357457876775989264462)))) (.fork (.fork (.fork (.fork (leaf 85218258280467) (leaf 138005018534011)) (leaf 134705544077493)) (.fork (leaf 110511187435657) (leaf 53328528777233))) (.fork (.fork (leaf 67626206978075) (leaf 172)) (.fork (leaf 53331750395977) (leaf 84122774184073))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 57809787)) (leaf 136905372803303)) (.fork (leaf 1129066605497276867736515969096) (leaf 117110136316053))) (.fork (.fork (.fork (leaf 54139323) (leaf 4440501)) (leaf 56892171)) (.fork (leaf 4227417) (leaf 120406925860891)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 4227369)) (leaf 140202833862815)) (.fork (leaf 99516339658901) (leaf 931005867666333557036501631032))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 4309321)) (leaf 4571535)) (.fork (leaf 4424149) (leaf 945862961526514563876414799934))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 112705378295821)) (leaf 688339999733990172990170652690)) (.fork (leaf 4489679) (leaf 18144022454295))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 120406926254107)) (leaf 871577492225609516479488393296)) (.fork (leaf 46734143692805) (leaf 226)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 70927023808609)) (leaf 67627683438675)) (.fork (leaf 88521223381137) (leaf 70925010083873))) (.fork (.fork (.fork (leaf 112706183635021) (leaf 4555257)) (leaf 54335955)) (.fork (leaf 72019286728707) (leaf 42280214599))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 27, 43, 75] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 841863304062557166928214507588)) (leaf 464718308107)) (.fork (leaf 4473317) (leaf 475322802985))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 4211031)) (leaf 4555235)) (.fork (leaf 132506789388457) (leaf 4538829)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 130306155323469)) (leaf 114912724066449)) (.fork (leaf 45636067449) (leaf 39192829977))) (.fork (.fork (.fork (leaf 122) (leaf 33538661785629)) (leaf 110510650499207)) (.fork (leaf 51129237069845) (leaf 4424137))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 55630449)) (leaf 70926620958785)) (.fork (leaf 48051224604) (leaf 42414448713))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 1158785629363652716749034913876)) (leaf 106113677910169)) (.fork (leaf 91818818592899) (leaf 141304358969585)))) (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 4522395)) (leaf 66526426882133)) (.fork (leaf 448207512287) (leaf 58384657))) (.fork (.fork (leaf 4440533) (leaf 99513654550581)) (.fork (leaf 122606352326811) (leaf 931005867666333557035696324664))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(incC true 11 22 6 (by decide +kernel)),(endC h 7 true (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 881482221023039860632889884708)) (leaf 138005018599603)) (.fork (leaf 54663675) (leaf 467805692693))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 68726792429613)) (leaf 58384743)) (.fork (leaf 931005867408065628105368862776) (leaf 476665144109)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 43435608825863)) (leaf 120407194820635)) (.fork (leaf 112707257344069) (leaf 871577492225609515379708264480))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 931005867666333557036501762104)) (leaf 4309293)) (.fork (leaf 437603017411) (leaf 66524816023605))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 35738356146207)) (leaf 53332690001951)) (.fork (leaf 136905641205941) (leaf 132505178579089))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 737863646672391243276268879882)) (leaf 4473301)) (.fork (leaf 140204713140347) (leaf 128108474425541)))) (.fork (.fork (.fork (.fork (leaf 4440491) (leaf 139104664461493)) (leaf 673482905652376172523805573128)) (.fork (leaf 4374813) (leaf 463107498759))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 85221614641283)) (.fork (leaf 4522421) (leaf 4374811))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩,⟨(monoC true 11 3 (by decide)),(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(endC h 50 true (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 54, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 55237185)) (leaf 1247920940039705215139034103928)) (.fork (leaf 851768033450251791294590943256) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 4563499) (leaf 57629541)) (leaf 4456943)) (.fork (leaf 99517816021045) (leaf 140203907735759)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 4424089)) (leaf 51944013910)) (.fork (leaf 4489725) (leaf 1193447346517305449837751713954))) (.fork (.fork (.fork (leaf 4391269) (leaf 56924943)) (leaf 119311441764553)) (.fork (leaf 80814775779332) (leaf 132506252353741))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 107212249784323)) (leaf 4555181)) (.fork (leaf 4555179) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 476933612333) (leaf 66528305913909)) (leaf 139104127393965)) (.fork (leaf 871577492225609516479488393248) (leaf 34638307647519)))) (.fork (.fork (.fork (.fork (leaf 4276485) (leaf 58384737)) (leaf 53942691)) (.fork (leaf 95117218521101) (leaf 84122371432583))) (.fork (.fork (leaf 88521357598865) (leaf 4309291)) (.fork (leaf 54303183) (leaf 16084238292916330507))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(monoC true 14 5 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309349) (leaf 708149458509379421723259224078)) (leaf 29140078370853)) (.fork (leaf 4374801) (leaf 5021748))) (.fork (.fork (.fork (leaf 4538837) (leaf 112707257475149)) (leaf 95111044505643)) (.fork (leaf 18143888236565) (leaf 54319569)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 103915728511021)) (leaf 4456961)) (.fork (leaf 4456839) (leaf 747768376060085868192602603534))) (.fork (.fork (.fork (leaf 4571523) (leaf 4260113)) (leaf 4301323)) (.fork (leaf 455456154355) (leaf 455858856691))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 1163730740281207899548793618518)) (leaf 134705812644067)) (.fork (leaf 457201197817) (leaf 47245819920))) (.fork (.fork (.fork (leaf 55450203) (leaf 47380054034)) (leaf 140204444672231)) (.fork (leaf 4424105) (leaf 4473299)))) (.fork (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 4571575)) (leaf 66527500640329)) (.fork (leaf 4522497) (leaf 136904298930389))) (.fork (.fork (leaf 747749031476021552104815771662) (leaf 136904835915977)) (.fork (leaf 4210967) (leaf 53332555735117))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 65427989127267)) (leaf 4210987)) (.fork (leaf 623) (leaf 4235779))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 4440525)) (leaf 599)) (.fork (leaf 53959077) (leaf 51132995575837)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 136903762043093)) (leaf 4522491)) (.fork (leaf 44535523123217) (leaf 121506840682651))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 585)) (leaf 57269049)) (.fork (leaf 86322065793051) (leaf 4292929))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 123705863954585)) (leaf 69823350956063)) (.fork (leaf 1247920940039705221736103870584) (leaf 66528306044981))) (.fork (.fork (.fork (leaf 141302345441441) (leaf 633)) (leaf 136903762026697)) (.fork (leaf 85214231748619) (leaf 119307817394313)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 55040553)) (leaf 55958169)) (.fork (leaf 58384693) (leaf 55417431))) (.fork (.fork (leaf 31339772813353) (leaf 4276501)) (.fork (leaf 812149115899509316028228730888) (leaf 478275953455))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [108, 128, 80] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [80, 68, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(monoC true 13 4 (by decide))⟩,(monoC true 18 5 (by decide))⟩,⟨(endC h 25 true (by decide)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 4473337)) (leaf 99509627953173)) (.fork (leaf 1252872095844639916863203786938) (leaf 698225385127853240133640929290))) (.fork (.fork (.fork (leaf 53598585) (leaf 46173003905)) (leaf 139105067163771)) (.fork (leaf 747768376060085868192602570766) (leaf 668530540958600925356526526474)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 625)) (leaf 4260161)) (.fork (leaf 35737416622125) (leaf 442032743119))) (.fork (.fork (.fork (leaf 4374827) (leaf 136904835899561)) (leaf 4506085)) (.fork (leaf 57449295) (leaf 132504104607917))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 4489645)) (leaf 35736342749201)) (.fork (leaf 4530727) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 851768032564776548909739212824) (leaf 4571559)) (leaf 25839664226311)) (.fork (leaf 101716973494325) (leaf 432904823479)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 141303956119769)) (leaf 114912858317001)) (.fork (leaf 29138736029701) (leaf 4456929))) (.fork (.fork (leaf 4588021) (leaf 123705863905425)) (.fork (leaf 4571527) (leaf 673482904471784551806394269704))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 15, 23, 39, 71] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 139103322218709)) (leaf 4227413)) (.fork (leaf 461496689413) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 4358521) (leaf 4465183)) (leaf 85218258313243)) (.fork (leaf 1223161534422098876556561989742) (leaf 54893079)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 445120127705)) (leaf 4210999)) (.fork (leaf 641) (leaf 139105066262651))) (.fork (.fork (.fork (leaf 134702591025205) (leaf 4456849)) (leaf 123709622067353)) (.fork (leaf 732911281978543928618877485064) (leaf 4391293))))) (.fork (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 127008827564131)) (leaf 43432789811215)) (.fork (leaf 70926889607261) (leaf 56498907))) (.fork (.fork (.fork (leaf 70925010280529) (leaf 141303419248833)) (leaf 125909315919971)) (.fork (leaf 4391247) (leaf 475188568873)))) (.fork (.fork (.fork (.fork (leaf 26940249612303) (leaf 125908377215173)) (leaf 99513654485013)) (.fork (leaf 121509793800269) (leaf 57252663))) (.fork (.fork (leaf 4325683) (leaf 742796666782183246296282071052)) (.fork (leaf 99517413531813) (leaf 101717107974297))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 5 (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 24] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x213a5dcc765176f296c1c54bb396f626645458a87049605dc3448b82976b2e8c5048a0714022ed45038a011756099c5698ad7176617ca5dac94f15aa2b6c13385f30d3e02b25d9cba90d3e08cc5d8c92d175f158c4b94bad914a0f825d5cba3065e02b4391869f0ac617cc4b98add04662ea64868ba913962734440849d00fe11725d4cb79108603bc3af807f1102274424e4b9196f6266412581770d122e225d3cb9f17462e9c27b892d0ac6200c0568b8b12e608cc03f8b91093a27ec56b8266972318e427b892d0ac602b44018b90974f2e8c5cf880309ee02b44ff8a05174b099c56985f2973f18e45d1c1f30f9608cc4868ba1174627344e88b9e97472e8c14886f90f960bf4119894f00fe2aac24e4ba381de11744218b79139622045528aa7093a253c30982fd0df12e864e789d3173f26445bc8881173b1d7c4214b9b85660e0c20d4b99881a0cbc083870f1326162406588ef01ca20c25cbc40d15be2b644d480330bb22e562f989fb04cd2e4e1f0849c972317cc5c58add12e61274119807e971b24245c64b8f8c1e2e3638683f497172e2c4fd8a0304ce2b544a74b8b8be62b4c56d826713fa253a5c4cb5116ae2e1e2028a830e352e165428a89170710145a7871a97032e04590886497030aec542886516a610125bfc92316fb230c5bdc99906312de6341858096ef1a3428c4b75863a14625b9c7f10a312dc6274851896df231428c4b6d8b9614625b5c7190a312da6201851896cf00e428c4b6592c614625b1c65d0a312d8610f851896bf14641e481a696bb146447d81a696b7146413c81a696b314643a681a696af146422081a696ab146441481a696a7146428f81a696a314640d681a6969f14641ab81a6969b146420b8746969714640598746969314644998746968f146431d8746968b15dc2fd4b43841217ea5a0c6d50bf52cfe1d685fa967b015c2fd4b3b931217ea59cc7470cf6146259bc7470fb6146259ac74709a21462599c38d0e8d2cc64b58746965f198c3a34b2d8f861d1a595c7570e8d2ca62278746964f1adc3a34b258e8e206421d4b238e8e066421d4b218e8e23b421d4b1f8e8e1cf421d4b1d8e8e10ac21d4b1b8e8e254c21d4b198e8e194c21d4b178e8e0b9421d4b158e8e1ec421d4b138a32070c06a4b118a320d9406a4b0f8a32006c06a4b0d8a3226c406a4b0b8e8e1d441a94b098e8e11241a94b078e8e037c1a94b058e8e20b41a94b03923617ea580c2cb0bf52bfe3cf85fa95fb049c2fd4afb90e217ea57cc56b0bf52bde1c285fa95eb17ec256827495e717ec447827495e30f9c06a4aef810a0352576c91101a92bae30a80d495d31abc06a4ae790260352572c42501a92b8e06a894710452b8606a82db10452b7e06a849710452b7606a887b10452b6e06a857910452b6606a820b10452b5e06a83af10452b5606a805910452b4e06a898b10452b4606a875906a52b3e06a845106a52b3606a80e306a52b2e06a883506a52b2634e85fa958f0cb42fd4ac586a6060c06a4ac386a6234c06a4ac186a6175c06a4abf81da0d4a55ec84106a52aee2998352957307141a94ab786ce0d4a55ac9b306a52ace3568352956320341a94aaf86a621dc0004aad86a6080c0004aab86a60e940004aa986a6014c0004aa786a619dc0004aa586a60c340004aa388fa069a550c559034d2a7e01d81a6953b25a40d34a9b8cc2069a54cc2f3034d2a5e13f81a6952b11140d34a93834e270c28c4a91834e1afc28c4a8f8696069a546c1a711e21462545c1a704d61462544c1a708661462543c1a712b61462542c1a705d61462541c1a70f721462540c1a70f9a10ea53fc1a7098e10ea53ec1a7115210ea53dc3ed04e929e6046827494ef245c13a4a7587a210ea539c073087529c6480843a94df181421d4a6d850610ea535c753087529a6225843a94cf038421d4a65905e10ea531c5f10875298621d887f0e8d297e21d857f0e8d297621d84d90e8d296e21d83f30e8d29660d381291045295e0d38873104529560d3856d1045294e0d381fb104529464d38274949f16d413a4a4d8e0609d2525c3eb04e9292630e8274948f0a7c13a4a458ed209d2521c27500de17ea520c27511fa17ea51fc5ff04e928f613a827b0bf528ee13a80db0bf528e613a85210bf528de13a81af0bf528d613a80090bf528ce13a89c10bf528c613a86bd0bf528be13a881d0bf528b613a850f0bf528ae13a80cd0bf528a62078274944f140c4114a258322208a511c8e3104528862108822943f02fc4114a1d9282208a50dc647104528661d38822942f260c4114a15861e208a509c8230e0e0352508c82301160352507c823122a0352506c61f1045282e411876d01a9282641180fb01a9281e411853f01a92816411836f01a9280e411802501a92806411899d01a927fe411832301a927f641187f501a927ee41184eb01a927e64118499000127de4118133000127d6411887d000127ce411857d000127c613a82f70bf527be0a8827493db227413a49eb8b4609d24f4c22b04e9279e378827493cb0f5413a49e3800201e441149e18002241441149df8002182c41149dd86d200024edc00110ba0d4a4ecc0010aa60d4a4ebc1e10001275600087bb06a5274e000888d06a52746000859306a5273e00083c706a52736000806b06a5272e00088f906a5) (q (ReplayFast.packedGroup 6 0x1fbc38b4d4194fa29fc0024d3f818204dc1aa4d3d98262e3404982f112da2b466388ad0997f32fc5cf4d2f869a1922698ca8916aa2d6c5af84050e3634c44324b8589c610042e487ef17092e0e23a84010b921fbc5c14cdf9832337a635cc6b0da534de47f8d369923324415d8b5119da15a469784049a770ab434f4d0196ba340415d4d3989aa11a269bcc19171a1fe466f4d358f0a1b7a687c6931a1d33066608b9e9a67097c4a14d31991a15a4697c5c9083611d43514d2d8d9a1bfa695c41b0ad132f665e88ee9a5331144304d278f0a1592660cb9319820d125c9cc17172534961b582a09a470ab409c8d2180c6171a68fc1391a3b018c45f4d1b9292263268ccc7503c92e464db8b7f85322e060ae8b8104b600dc5bf8b910565343605187fd1a1a214a68bc5c1022611a468ac6930e39341668285c69a271a4c1d88d118b8211a25dccbb9102a00f2687c24f00e92df61c18b7d014134362e088b908d205243498b8f049e0a0403a4d0b8a0219f25c7c967171e197a684c73f0f65341e49684f708e622fc682c063106204e43ad850d0859340e216813900c534065aa8b5f080a2e6e4328b7b173615a265fccbf048933fe6228b0303f92b465688b0b16222d2c0d84cfd81ea23a267dc8ef19f31c3c0658589132533de3b28506970307e40928b810835337e03b898519be1bb267ac5f519e7255410b8cf18d0a0fdc5cf4cef93222202676cb2110c933ae0a4807511721024674c8530ff9339e28081a899cb2f4c62e8bf719c72654534858a99c3317427c8bf70b15337e3c282d899bb31a4285859d0e11336e1a6886c99b312240904cb3958e32ca66bcc170345335641881b90eb6206a665cccb1396220422e8ba708e61c3c4c98589019623bc072883099a72a441e64cd198322c6c1a186b305aa24fc3d18555181e2b045628af6999f14545598270999b05b450e824099972de442180ef174e11cc38789930b12032c47780e51061332664c894e998f1c3c418899301ca162447780ca998b2a9424e4cc38ac61c8c1334cc1848a32fe4c98589019623bc65ec0e5106132ee639828110ea304c0a14cb9995a21b265bc8e10e4d32d6053836b069d2e4e61e8820974327545c98ba097170cbc33583970ac624b4391869f171532ce32b819a99632aa45568ba8995f2f2c51a89ef14a2283c2c8806901fe08143b18bc4995b0d344e44cab8f0a24ba654c36b07f1329e2808528994b195c3cd4ca385b232863c281e6993f079c3c2851297572abc556894f13aa280c5d0849d17560f845c588a50d3e32743354bb193f627f42f9894f0d3e2ec264ec92d0ac5326e5d184f708e6065264cc97304652e7e0ca8859030a2e7a5dcc5af17712e064328b2116a62d645c08c8d0e362a0c5448c9697031a8c23a824b0b920acc1c18b80992f101415d8b7b192b0acc1c14c93991a1c6a648c24b05660e0c20d839f0ad224dc43289ab16a6323e23a85c9080932364cc868896f72dec0bb4b7d96fa0272645c803173d2e8e0568ba29913026c48f4c878c4a0a9a642c77508d9320e0818854990315240ec4c7f86f200ba63ec9a50d3131ee195880098f313d40c04c7791a2175263ac2510e4131ce20580aa98e324ac31a4c6f857e1e52636c483023131ae1c8804098d325bc3334c6785f21f1a632c4bd02a9318e44f85a498c308bc37a4c5f87b601f262ec0e91079316e29781c098b30d8400b4c57935e1a9a62ac3391011314e46e85e498a309743984b8d89f62e32627c1891719313646b8b8c989717745c64c4984ae2e32623c72b171931165c683f10bf5310e5c680970bf52c0e5818b8c988315145c64c3f83aa2e3261ec375171930ee0158b8c987326845c64c378d2a2e3261ac329171930ce3ff8b8c986313cc5c64c2f82fa2e32616c28917192e3e5c6875d171d30ae5c68455171d30a65c68839171d309e5c6852d171d30965c681bf171d308e5c6835f171d30865c689ad171d307e5c686a5171d30765c68337171d306e5c684fd171d30665c687150bf5305e5c683ff0bf530564818b8c9827181c5c64c11850e2e32607c68309260d4a606c6c9171d302e1cd8b8e981301145c74c0792ee2e3a602c66f171d300e1808b8e98032e3c018827494a329445c74bff971e1a6c13a4bfd8c6e2e3a5fdc797171d2fe62428b8e97ef046c5c74bf590d62e3a5f9c1ef171d2fc61c98b8e97df2e343548b8e97db2e3419d8b8e97d7202c5c74be9971e13fc5c64be7971e06345c64be5971e179c5c64be3971e1ccc5c64be1971a107c5c74bdf971e02ec5c64bdd971e24f45c64bdb971e19045c64bd9971e0b445c64bd7971e26045c64bd5971e094c13a4bd3971e1c9413a4a2994522e3a5e8cb8f04ca2e325e7c429171d2f360638b8e9797252c5c74bc985be2e3a5e3c7ad171d2f1634181cc978724ac31a80ce978318cc27785430e1608fc42981490ffa21d4204807497332e6408f4bb78f1e0a125d6c34d09a52dfe5bf8b7b133200dc2a882b30576092c0bb868917092eae1978aaf155a2aa45d58723129e158c4ea8ba10cd62eb424e4bbf964621943258507177a2c942b4841b177e2dec4cc8b7f164a2c6c125817717661a2417a8b85084e0aec1a0855104b604940ae8bb6977f0acc1c18a5d05752ede30b8bb6977b2c6c2d78bb8977709443908b071616) (ReplayFast.packedGroup 6 0x20c45cb875b1b5e1de25fcc857148e2fe26dec4b710a61b5c3854cef8d7226fc1b58785104a155457b8ac51456146a4e8cc6d0211374e6468aff160604f43fc8c830c062d0c60c8b17146227c46e9808906060b1429287830bfa27426e9cb0315fe374c4f88a311686306458c8b1716c21654257836b0912078c3a489d195ee32de562851a9ba727c45188b4318322c5c5718b0d1626374c65b82550a4a17f428d4c8d95fe1fe46418b4314be31340b08c8c998b184c148845d198a27444e68cee998b33146de4d938e7e1ecc1de8d929be700a41518b7b82d6352e1068b91972203141a08d4b05662dec2308df30b5d33d667a88309bef0d042134cfb906233ec64d4df58cfe02545dbc5431b5313bc3198d579aae0f4c6d44bbd829e37c66f88bbd1b762eda6f9cdbb05e937c66988bbc9aaf00fc377838f1aad332e66586ef0aba2abc1424ba7832a2a9c5d34ccb832a2a9c6654d5797620a125c2c6a3170a11d25bcccb10509276e4ed8d5716f1276e5568284993306545528ba79b7a11cc5d34b79832a2a946654b9d973a2de26dfcdef1b7e158a6f7cdef1932276c4e68dec9bdf27546f5894e9bdb26445d44deb9bd637b406a88b306a537b66f688230fee03526f6c00111920d4a6f5cdeb1bda00042e683529bdb208c19280d49bd703540b383529bd3317c15488a09bcf291462e8a2911aa2fcc2c54de5990e09ba5d0ccb104662abc556866b12e622945d0894e9bc72aa46de8ba708e606526f0c293149e0ee45138dde994b2c245828ca49bbf1d84460802c9bbb31cc5858b050256312c3de4d4b94ba352a6edc6090691376651e8a39028201a45e98ce317c22f126ddca8d15162a1c6dd4b95939e273434082b504762832645cc5f11413306644870497472e8c1334dcb94be2f4c5f18dca9a4f2ffc0828a470425323609e8c8d1a4e0c0a532cc8709c229943434cbf95520a142ae86ef032a32fc66088a30689369e6d3819508e6322c2f989fb0c7a099a64dc19515be2b642398c9b19162e52679c0e519e5375e6438be917c2265a6eaca0f0409374e5868b130f3537464b985a89b9f222464686ed0f0a180c6e6c2d91569372e40b8be1036e2f14272829a9b9324943748a3e9b8f163c2524dc5894a163c3d74dc38f5626326e0c70b10a536c6514821896fb2df415d4ce981461c2c6744bb58c960ec42e084690d261c745ad89d9050a044c0ca85a119961bbc2ae80a30ffa214c385898d12920bd45da8db11061369662e8da4994b2cfc6524dbf93fe28145d281070e1e264c2c480cb11de03944184cb795ee1e6c65b8476977b16bc2308341018a08340b582a300521744433878f0e3a0a143498bbd08d2141c2e0864b076136f6077845d108622044e58b789b7732445c4cd9119252e165c28b889b731bf41d94db78aba08a26dac9930e1d36ce52f8c5d17a6265409d892510961ad45e28be9102d36c63ad82ad1b5f1434681cd030b8d2ad66348985156a15ca5d2c32f125a1c8c34f8ba499c731745148ce29b5b317451481e917fa0862646cc190c0601da64acb09160a2d14308879a97672a345d98c9505752ebe0f585a097632aa4665819497172b8c5708adf15b20cbc5c58bb1114a099c5d08723175e253a5c3c06717c61f9a5bdcb5b16aa092c5bd8c8d170d36ae62981150ec21f7a67dc0e519f536a667a88309b4f2e8c27b8473032936963e48b929b4710dc61288f29b43318c5ff8a21144e160a5fccc6317fe21145fc85829a6b34d40f34d9f98b60f0a6cecc531492157c0b64d9b91361d526ccc24b0c4d365e0bd87ed11e9365616a89bd164d364e0b889209a270d3440f4bb785ea2e44106816b054600a42e88867176e1c745df8d129b232d3c5ab8b59173710145cd82ba9b1f27346354d8d87661bf41714cdb99b6207a6c5cd330fb9362621684a29b0f11cc64585f29b0b009c30189849a97296c6a54ced99da2a0c6484d6382f6358a698cb5f10ca2d742b48d310835347e2168d1f0689360e1b580a69a632d6c6988a83150a1c6c15d8c8d1a030e0c12582b29a6334c46804d8190ea34326bfcc0b138935f623a84010b921fbc5c34d7b8e1603f26bcc2b500162a3a6afc8490a0d33b65c4841b073e15a449b8ced10ca357c15d4d778c06337a6bacc73138935ce28081b49ae312ec3aa4d6f977a141a68bcd17050935b664287129ad717043b882249a5734ac4324d6990621d6c2864d67814210145bd86269acb0e040304cdf98921a4466f4d63857201526b0c557069a02ba6afc9ab16b2357623a871b17571fbc2004b8989c6092c15986a3070611d415d84010b921fbc5c44d4b88c22e042d7838b162e2c646a54d47992216bc23083410c96109c28382f51092351c37f4d4198e6350267ac52b19e933ce0ce8cf299e322146784b7f96fe00725cfc245173d2e465c8826297032e0430b4d439a86216a683c93713560aea65fc1eb0b42114c1a4873f0f660ef426e8cbf1a0e0ab437785630aba0a146588c991755356e00184890d8135661428d578aba1bba6aacb4716960bc26a9cc45168a313c4308cbb056e35461a685569a9f1f746a6c48900052a7663e8697153a075a6a5c2bb10ca0e0c6954d4995a234326a3cb5516ba2d7c20282bb10ca17243668475135624da68bc3b11a2d35163fe84089a4f349c3764d438e36))) (q (q (ReplayFast.packedGroup 6 0x316c10e4f6798c62c0c2844c6198c20ed27b2cc610db53d8e6408b37067d3d8660b8c5d1041335e62e8cd69ebf305c62e88f4999f317460b8cce9ebb317460b82709eb7317460b851499672c046298cb298e331c44fc895c9eb3017424e88810cd6372a5e1c9f91785363e52c8d8e9c07297c09b88991c053d5e52f84890b3e380a7aaca5f069a089c7014d8994be1e143768e029a3b297c0a68e02977b20c40dc8bbd0c121aea679c83119e606e26edc831177a376a740c9b9068a3a0468e4b9f93720d146c48b9e9a4326e47408d209b6b26e46c48db499e326e40658cf09a130d1468483bd09b93d4e1a28b9f0196162269dc1951a7617ca6c3cd870329364e6c981949ea30654156832e9e9f065423984f69e9b099c2ec811e9a03340415d4db785760cd41644b81871600f43b288149bef0e2c17a8b811bed36a61c5803d17021ac267bccf7071533f667e838a96ff0bd401e8b7f084d352e17a84611bed346e68d82f49beb37d416e82f4976f2edc11f81489a7305246a58d3896f72dec31082249af708946bd8da89be70a1403a8df31196044a67ac2850eaa36dc67a4d15850a34540894f4b806617ca7a4c405014217243bf4d439a8610125d5c0a10e362eac3bf4d999b3202825c8cb910af612da7a3c6d7096d351603a8d451aad34b669688649e8b219402580869e8700f423086b09ae300f442488149be337c46b84a3f8dfa165c51f4bc58dfa118c5e24f418dfa1ea279fc6fd008d3cf637e89869e771bf43da4beb8b1e0d8c5f54f398b1e03dc5e24f378b1e086a79ac58f12f93cce2c78678964f04dc2938b2695ef04dc23b8af69e6304dc4e34f2f826e1932796c1370ba53cae24481bd164d3ca6244810d15ed303e2448735181d3c9e24480f29e4b122432c4f2389121042790c34d06ba2c9a616c34d00f630b278fc34d017a303a78ec34d0e9d283606487d71419375606482d71ba93c6e06489509e33032432a4f178192083a78ac91d112628fa669c91d0966334a789c91d027d3c4648e86509e1f24741744f0d8a4a08b46164f0b8a4a1e0c57b4ae58a4a141457249d98a4a0f7c4ec4f098a4a063c6074f078a4a2532782c52512bd3c0e29285869e0314944674eff86d61ce45724efd86d6072277dc36b0935390e317859b1c853846317833d1c213be6317823b1419384e31783051c25275e317878113ad3bde31789269deb18bc1994ef38c5e0f3a778c62f09e13bbe31787429ddb18bc25f4eeb8c5e14ea547c59906b22a3a774c59900322faa773c5990b762832772c5990446334a771c59910f23752770c59910962f1276fc5990e953b762cc826c9db716643384ed98b3204c2662c94f0c9e0e5c0ac4dd1929e193c6e88cc496c31e144488b609daf1e140098b269dab1e144838c2c9da71e142aa8af69da31e141308ae49d9f1e143228c0e9d9b1e142214e09849a3822765c7bf19a53b2644a8cd29d8f05146694ec58d8a334a761c0dd151d3b062918a8e9d7f145c7214ebd85de2faa75dc221147d3ae61e58a3e9d6f12ac51f4eb5825a3752759c4951ba93ac63d28dd49d5f15c46ea4ead8b223752755c8b114193aa60b28a0c9d4f13345064ea5878a384a751c06917893a862578b609d3f20cc5934e9d87ae30b274dc85f15ed3a660c98ae49d2f17b45724e9591ce2b92749c28f13b13a462f58c0e9d1f201c49b4e8d92f61bfa745c1cb11d13a263fe80a29d0f114c1a44e85906e1432741c40d023d3a0639f82e6973f264c5cf4b9d89862e726e5c8a5173b0f845ce4db39b9636ca6efcc7d1bbd36166348d8499bb077466e4d7798d2297c5a18d76999b314c6664d6598fa35926bfcc731afd39fe63980049cfb320c4bc4e7b99061b2a73ccc830ce539de641839c9ceb32240fe4e7398fa0182636cc6d0ef539c65e8873a9cdf29042654e6d98ee16c2735cc77115539a663b82369ccf31dc0af4c5f98be045a732cc530fbd398e62f88689cc3317c2b04e5f990e138272ecc730961396e64387449cb331cc3de4e5798e6050a72acc7305e1394e62b80929ca331d407c4e4f98d20ea2726cc691309392e63482069c9331a402a4e4798d215ca4ecc9d908b5391664389969c8729843754e41990e17e271fcc8701a138f663b85e89c7731f44d14e3998fa075a71bcc7d0a8d38d663e83769c6731cc0d54e31990e0c5a717cc870d0d38b6634808e9c5731a41f74e2998d22462713cc69047938965f788049c4731b420a4e2198fa1a5a70fcc7d0059387662982409c3731a42de4e1998d21c2270bca5f102d385662988ba9c2727643e84e119422203a707cc5309ad383662985c29c17314c0b64e0995261e1a703cc6d0bb5381663687289c07306403b4e0198d21b426ffcc83009137f6629819a9a472ffc6914ac3958631443f14d2798c6349a528ca4d19c537565288dd49b6331746d84cff991233fa672ca4d19c92e4e62e8b929aab31cc6aa4b8f98e62e3a6d1cc871b452f165e98bc499a730046694b87990e2e1a6fdcc73104e2fa428e4dad948a13e46d64da595f636926a3ca5d1a8d37ae6f583b69bf3320c1814daf829222e44294d2398c6017c12185829bbb304c6ee4ba59742158c5d282ad03292e2e62f8792972f317c2404b7999f61bbc41881eb0aba16845bc8b970eb608cc08f850d171610b46918194972f) (ReplayFast.packedGroup 6 0x258470f860d144e324c7b98f77191e28e45f18ec4a07f14f41908ce99926323a81ecbbb1a4a0e1a82ac2c70c7a2b645748a0f18ee2ec45d08b23126a41546ed8d9315a62b645928b231ea2340c8078f4b140e40f46b48ce90b42258447b81eb1d12370468d8d6f163634ac81d903f1472292c6848b3f187a40e47bb8be317f6406452e9040a0ab3a0c81a9055141e40b47e58b25149e412c4f49044a09729745c08d0713d2412c5d2904318fa411c3738e1ca0ab366c8078aab03d6340c7448ba51b82346c6b78d2b170a1b9c8268bdea0a33a246888c77164a2c2c5828d2f1aa22e3c6d78539109a343c8288b7ca0a72c245828b3f0f3541465838b050cd22144727504f8282371c82387af1ee9328e6518e4a97bf27a4666504d9bc629246da4c7d940a27a45278bff18fa281450189e9149e2ffc5118a2503da3dcc108813505c63c445e98f99147e188c8264c7d9c2a1a0436c898f1e2e3c4404c8f7518fa2f7c7f8c90f1fe141364878e1ea097293c68190490dce387269fcd3f1eb941268168fcb141233a2821cb25205a3f2c6838a4f141e2e94821811510ae411c7b982e31b723832823c4e30a7a0c845c15045964634ac5c286e7149e3872821c6e7149e04547065041992e2df43808c4703a63e4c2898e3ea07340ec5918d6f1a562c942378a271c3e18fc81c503fa07623dc4b08a05140e2ffc7ba8f7317be11bc5138e1f0106243c31f8eb71f462974760503b964635bc6958b25207540f66748961148e2b645928b2310ae35a47b985a103d63a246e08d1b1ade2c6c695903b8a7a0c8481cca5d17123402674cad916462e146958d691ade168468d8ce903d540de6818f50a06b2abc6588aa9173b33144e789d313aa2e72819c0111fb540c67a88d691a052c6e58d8fd6975f340c7448baf1ad13f465df83b117622edc6d78fd11a3540be52481151c292e062d7902d16362e02816cbb11b8637d46e08fd09e173c2c5158b390a4a17f465b502b8a163a8a7e5cb2316363f2a814ca5b19ed409e5a180711ead409629887e51ce5408e56e8adb1d9d408652e8d910b5d407e6dd85aea03b0bfc1f28e729fdb311c30888af1f263fb280dc99100ba37ac78450198c7e14f4762501795ae2b5460750159632402a809ca01140e34ec5d1501186f63db2807cdf11ad12e9e5aa8e949933378c64c8ba71d9d403671f8cdb1bf1402e3258a5b1bee33dc69885aea0130b0c64950079a8a37043258d1b07622de46888d0ea00b27944da8ccc9cd335d473f8e69086a0c1c7778c709cd335d473f84351cd1400e69d8ba299d73d3c6c38ad31745355e6ab80110a1633aa5e0cbc11aad40065fb8f6e9fff341c6964ffd98ee394a7eacc0b1fa93fee3d082011ff336bc6a24ff78c1a38d27facbf71edd3fce0c38f6e9fe33e640418dc89d0b32747428d031fde2b4c69d4fef9ea2330a7f6c5131bc93fae7a58cc29fd330fc6674fe79b0e3d3c4fd8ba29fcb3a0c4d48f4b13f63d327f1c9cf13a63f864c88f589beb370c6fa8dc11d122de27efc96114f618fc2628ec517c63dd2669c5e319a53f766068f8c9fb727b45e78ea29afb138c6be4fd9991e2a246494fd794b636a27eace7f1afe10d46384fd3997a33e25c0ca5b17013f467448fc09f9734b47e54fcf92c2138c78d8c8f1b32008c6018eca9f9b296c67b4fcb94b633f2746ca09151a2a2c5438e8d1a5a36dc5a98b591a853f2658c8b211a5a33f2504ca09151a2a2c5438e8f1a0e2d445ab8d429f8f2e3403885311cad3f165298a551c721b1c71b4fc3940e361c5008ad31e9e2e8a7e0c1eb1ab216847dfcd051f513ef65d08ed69f6b3ed464b4fb394022e8c7d98a071e96330c5d08d151a7616846824fb19a0634547d84fbb94a6295470f8e391912119c63b8fb9189238fa7dcca8b150e3ede6cc8d671f6b2d3c6494aab9be235a46818a07140232747d3cfa71a7537466e88aab0c9e19ac0ac4aab954e2aac5d44fb39bb6364a7d8c5a11ad13ebe6fd8d389f5b2c5c5a18cee9f5730dc7b04fa9940e28045d24fa79ea22b4c6614de18c32294c52a8e370c460a947898f3d170e29c470d4a0995162a1c2718b829a7b34f45048a0714023d4469d8add15b62b4c6f68cc3199134f65048a01193a2e8c56b8ad5199237b2639cc7318ae34f263ecc6318fa37826e7cb4314be373a66fcc6914be337a69bca5f167634da6e5c05d093a22044a783971b952e7602e849d1102193c0218b9c9f4b2ffc631837b0b05358e2608c691ac5385e5ea86fd001e385a7d1ca2b0dfa17dc4ab4d29952204dc4948d289f432ce42448749196d3e7e51580c9033e255a7cecb4d0a4a236c05b4f9b97ae18bc02786749f3328ac317842f12ad3e5e5ea85990d6a385a7cacbd70b320e8433a4f9395221e1423c8d289f232ce43c280d7196d3e3e5ea81b71c2d3e365ea81a51c2d3e2e5eb81ff0ce93e26515826912ad3e1e54882b71a513e16548809f1a513e0e548862b1a5138965a381df1c493e065a685e1016d3dfe59c843d196d365e60b8c5d0982365a670ca29149633826a9ca910c22354a6b6cb491ad93df65148c5d077d3dee5148c5d0dc13de65148c5d132931ae52c8c6a9eef2ffc63186dc9eeb2ffc631805e9ee72ffc63183b89ee328a462e89949edf28a462e858a9edb2ffc63182129ed72ffc63185829ed3)) (q (ReplayFast.packedGroup 6 0x7ac2d08d691a0541f65d090491fde340c6dd8d311ad2403c2d081eb1d12370468d88d911822c6a824d049176241f46dd8ad91d12370468d88c1126a2c6a83ec1eb0c7a366a824cbb1209235bc56c8ba11d12370468d8aab0e5a23045c0504983d6366c39688c1170140f652e8bbb135240f47a68e831ea2376c8248a471a4141265928b2315b22eec7418ad31e96281c7a88d031ad216840f58e891b82346c6b78d2b1a0241244b09055126a2c6c0bf80a91ee63dd429a846f17c63b145c4503d964a40b47e58d07174240f47f78d0320ce330c81a907d20f2415483d9034a0fb2eec8378f4aa0f723044378b80a0f32c948168fcb1a0e2e8481e8fef1a06419c661903520ea34c46dd8ba11fde340c6b485a103d63a246e08d1b20aa41de460886f163541d681a8bbb20de3d2a81ed035207a40d483a903520aa24d44608b1aa0eb3a246e0905120aa24d44608b80a07b07ac2d0903d164634ac6b48b851a0641bc5d2503da06a41544608935170141ce68f8e9797ee3dc2837c9610dce293c4f48e6514462aa47b59005192b2f847515055a0aa32548378e971a7e376c74b89fb17763a0c7a88f4b1a062b7c6b48bbf0b420ec40f58d111d1237048398b2314ba2eec74b89fb1d063d2c56f8a011d12370468d8d6f1a562efc1d88af115d631dc592903d17763a5c4fd8e8310de3d2a81ecb1b0a720c6c30c8daf1e8e2df481e8ddca0e7343c8398bbb1d2e27ec741886f1e9541ce52e8bbb1d2e27ec7418f4b15be280468d8f5120de31dc58d903b20e134fe592902d1f9629746838b23206a293c4f390650dce1b644c78b8520ce3c446958d031f7e21bc5c090471eea2f8449c8ee2a0e32c948168fcb1a0e340c833896120e23dd45208a4b1a1230f44b88d3ea0e32c948168fcb1a0e340c8338be120853a5e82a906f192a29745dd8b25205a3f2c6838ba11fde340c83386e713523d348349034a0a336ec6988d1aa0d3293c4f48e1c9777376c6c94e0f9a4227a4817506fa0de340c8078c95164a40b47e58a5d1a0e340c8338e0f206a376c3738bbb20ca29246904bbb992a2c948168fcb20aa29746838d0320ce383c81a86e71742330c2b38bba9a7f150469f4bbb9c1a376c6c98f4b022a3482554c9df155e2aa450181ed1b95383e82a8ddb1b2626a47418f4d13f6159c7a54d3f960e2c1469f8e4e9c1b383451b8e0ea0cf40b47e58b23170a28246958d691ade16840f58e891b82346c5aa8b5b1af941be82a8bb116463ea47df8adf20de41547df8adf177e0ec464a8f511d0640d45788aeb17423fbc7d48a5d18ee2ec46f18b2516462c2c58286e720ca28e45269067208624e45f48bd1179a159c8078df11b36347c0f58e891b8236bc82e8d6f1a562eec6ee8b8f16fa18443e98ec5192d41be5c28d2b1ade346c6e08e8903d6159c6cd4bbb9d12370461e83b11a2231dc23d83871a1634947298bbb12e241ba833d06710de2c6a833cadf1762346c6e08e8903d6159c6cd506593ce387264aca5d20aa3f446818c9520ca36ec69890551fa2340c6b485a103d63a246e08d1b20ce41946dd8d31164634ac82a8b2520d2325c6808d9119263f446818d690b4207ac7448dc11a3640ec5df83b11a222e1447b896118ee2d147918daf0a7203644268d0f1c3e2df42538aa3188e3dcc7bb837317da2904380900c992b09648074f23958e3a246e08bbf0762344463b8aaf16162ab45828611171e218c23d83871e462b946928c9515d62bc42538bbb20df343c18d8f46a0d3419482a906d20d2340c7e8506984b2403a835c259201d41b65918d2b1a6236ec63b906d147229045258657167e376c5c28b251fa2340c6848d690b4207ac7448dc11a3641ac80c9066a0db2c8c6958b8512c241b463c90691eea2f8c53d8ec4a0db2c8c6958d3120da41bc6ed8bbf07622e144b08aaf155a14f47ba8bf71fa2340c6848d690b4207ac82881f71d2d41be2ef8b1aa0db34c46dd8d1b1b823a240f585a11ad2340c0fb8fbea0d734045418c9317de300c5be8767187e074c80650699a6236ec29e8fd11a0635a42d081eb1d12370468d90678bbe2c6a7e8c1f71f7d41968328d6f0c960ec468890551fa22c340fb8fb31f7e346c6818dc11d1207ac2d08d68a0cb177c5c05063883a302c7625053958e414a820ca7b1d89289e4b0903f144e3d2c66190411ee63ddc51b8ca597c23ab2830cf75149635a468f4fd183ee3f440f58e891b8235bc32583b11a222c948168fcb14ba341c82a8fb31a362d545ad8d7d1fa207ac7448dc11ade415432583b11a223ecc68d8ddb1b262e848308cc31e962c9452e8b5b16aa3efc681902d1f96341c63b8b0b160a09648078a2701b236bc5638b8f1ac23292830cfd103d63a246e08d6f20aa192c1d88d111f66346c82e8b25205a3f2c52e8d07209609646f8504b92c22d6c5aa903f20953f466b790550b4241746e08e8903ee2de46b78bb11f82415463b8b07155e2c2c5568b051d2a3bfc6998387171e04747e88539200e129c725505fa0ae325a7dfcba120b6327282ed05d15be3efc68d505d974232746b48d0320b734ec4fd8feea0b3359c6cc90579506324a821c9ef12723ab2825d0411ee63ddc51b8be112723ab2820d03f11ee25844f789391d5a387c5f48be115463dd46498a392032323a81cca4710ae3dca513d03f11ee) (ReplayFast.packedGroup 6 0x340c52e8d0720ce1b9c70e4f9fa0f240f45d08fef1f3e411481a4f9f926a2e02554cb25205a3f2c68389e9174a2aa48238c7d205e363481c4aa9940a293c5ff89e90dce23dc70a902f144a2aa463e8e3917a60c8429e890f1d863e7c75b4fa997423ea47f78ad91a352aae5d88ba11be2366c55581eb1d12370468d8ad920b9412682890491ad140f65dd89a91d063d347a88ad915a6340c7a58a07207941e683c90691dfe413481a88c11636236483c8eff20d2413481a8a0f201e340c83b8fbea09b27ec5dd8e83206e3d2c2b38df0a0f341a477f9079164635bc6958b850dce41342b38de3201e41945248db4a0f341a44fd8eff177640d474190371e96159c6f8504d93f635bc5918d2b170a1b9c6ed8ba1193a34ec8328a491a4141b66b98f66a0d33bfc5d0906915a63fbc6818567201d41a68348b1b177626a45d0906d20d22c6c82688c11dfe40d47418f511a0618f4807504d9dfe41347418f511a0618f4807504da06a3bfc6b78b231a562e143738ddb13d2413470e8a491a4141365d2863d201e2c8c6958b850dce41345ef506d99863d3481a88c117763d2c7df8b231ade34ac5c286e71bb6383a838c9ed205541a677f8bbf126a3efc68188d9201d2efe5d08ad30f3a3fbc83ad00f1a053bfe6b78b231a562e1447b90551dfe2c6c81d90751272388465290351d0640dc7a885a1177e07aa83aceff163641d45698bbb13523d3481a88c11ade2c8c6958b850dce41a25dfce89207635bc6988bbf0762344452e8ddb164634ac5c2904307f62f346878daf10ea41c277fc86f20eb35bc6988bbf07622c8c6958b8512c229745928d0117762e8464e8aaf155a41d44fd8a0f1e9634ec77f8e831a060e1c81a8d69149e279c2d0906d03d62df47448ddd1b5e2f343978eaca0eb41d458d903b164635bc6958b8512c2376c82a8bbb20f2230481a8e831ea23d2c81c8d20a0f32c6c81d8b231ade34ac5c288f7164a29746808bbb1c4238ec83c90351d063d2c3068c930c7e364283cd03b164635bc6958b8512c229745928d01149e3dcc5518c931fbe364283acd6f164634ac5c28bbb13522e8449a8cc31e9a41d2836cbfb1a463dd464980231b21415682a906d20f241ac6815079a0f2283c7e89055a0f2280482a8e871e462c146818b0b1a0627ec4fe8bbb155e32c47a58e83198a2ebc0f585a11ad12c16743906d20f2283c5008bb11f7e2b7c68d8dc11d1207ac2b38d9a96172b7c81ecd1b1ad241266e090490b412ebe7448dc120a223045c04f239d0e41b483c8a0f17623c8c74488d91b8237c482e4f2383d623646cd50499d1207aa743d06d20f227ec4fe90551d0e41b48248d0311b2403a824d079141e27f45578cb11ea23efc741904919893a1e58d8e871a06403c2b38bbb155e32c47a58e8311823312743d05520f227f45578cb11ea23a0c4608cc4a0db297483681eb0b423a1c83c90551e462ebc5c0817f207a2c948168fcb1a0e283c7e88d0320ce25848218be11eea291c690506da0f2280483690551e462ebc5c0864b076240f4592902d1f96341c6378c771d12370468d8b0d16aa2d6c6be904316162c145e690531b5d2ebe836903d20f2283c8288dc1175e3f42791c5df207941b681e9079141e2c945918d6f1a6234ac8368b85192e3f446818d690b4207ac2ef8b1b20863a245df83b1141e2f347918daea07b41e44fe9055155e32c481e90731d2e07ac2d09037198a41f483c903d20e6415474b8a0f03d616844378fbf1ad2340a83ec8c1170140de7418d69206d3a5e32583b1164a40b47e58d0713f627f45008c7717762abc6588e891b82346c56f8b0d161e2d545ad8f4b1afa3a0c66282491a6a2e040bf80a9194934d64f38c6f1616071c6528ead19122f347398d351a1941ce81e9079141e27f4500905518de31dc5838aaf16462c246588d2b20a22e146e086e702823a240f585a11ad2340c7a88fbf1d062bc45768cc5149e279c12490071c8e1e9c6548c6d1af623347324e479bc62c1c5828e4b1c8e25c463f9072a07b41e482a8b231ade34c46958bbf170a0ec4688903d163622d40bf80a9194a40d47418f511a0635a42d08e9720f22c8c6b78d2b170a415481e8b1b02fe02a465290351d063d446ed8c7720e13a5e68781ea994b258452789e7194a3dd281ed079141e40f46b78d31177e0ec46888b231a562e140a08ddb20f2283c4fd89fd20aa31bc63b8bbb160e2abc5568b05196221bc7df8f4b1d2a3a0c6998cc5149e09246878e4b1c8e25c463f8e96a07b07ac2d08d691a0621bc7df5049a0ee415274bce971a1141e683c8bbb13523d348248a5d207a2e847f7906b1a0540f65dd89a920f23d34824903d1ade192c1d88d1120fa07dc7d9507da0fa40f46b78ba120f23fbc6818d1b1b823a240f585a11ad141f681e8ba120f23fbc6818b25205a3f2c683906712c22eec661905515be3d2c6ed907d177641e44d48f4d0bbe412283ecb8102fe40e4690503d977626a483c8f4d20922e847f78d0320aa31bc63b8b07155e2ab45828dbb1a6235a45df85a1076207ac6888e890bbe04740fb8dc11d2a346c6998b1b1c9622d46875053a0a635866b08b8ea0f341e4163903ca0f341e41639048a0f33a0c7a88d030c7a403a824cba120aa40f481a90491fde41e483e8d6f20923a246e0905d1be223644608b80a0f3)))) (q (q (q (ReplayFast.packedGroup 6 0x37b47f1909b1a2a16827f1cfe313aa332284ecd3d1a0635a468a85a0a137327484b8a0113f635a468d8d0315be34ea84cca451ee13d2652d8cfc9757138c5458a8717562d3c7a45097a12e346c5038d691a063e9a84bcad91a0a3fba849d09520262b7456d9092a12b2b5c56a90939fc62ea27decb5f16ba2c445868ca11dae01c45c74d85898236146b18fbca1231fa470e8e391e2e02627d3cfa719393a365048fc91d19331e8268d1b198e326a58dca4913ca2c6a846cc3721193a3e63b8e4a99232e14271839f1a5632447478b5316b22a246a14fab933e333c6738d1c99db138c676508da11a3eaa847cf61211b0b047ad508b99723d6a844ce57105639726e2cbf7148a379c6e28fa4a10f323c0118d98a10b21d41408ab4a1072d0c3018e02a10327ec6ac907c96172f3c585507f968e2d3474e4f9f967e3e7a7e9cfd31bc541ee64e8fd31e9d2e4e4518b92a0fb331c6c34e97997a3d4a839cbcf20a70d1c7514baf96722cd47694cb19322372a585c3471dc12c1659f83151bf141a63c890689e47371c02d4e8782f23572835cbf11f493f2652d8fc89d7b11647c24a7d94fa2a0475e4d9182f2324a6f1cf4f174541de3638f6c9fc73f8c6644fbf9ab236fc6e88c9d197a33e47a74dd19fc63742826ccc71f853bfe6ac8cbca0d30abc705503d98b240f27edc0111fb541766b58eb78f22382a822c78b1f1b29e47c64c7d859a3ab2554cf291f4328ac7d04e0f8f923d72828c63f1806266c7724ba5948a156c6d84db38c6236ca837cdaf1d11388e05286f3025e388a7d4cbc51d652efe30c8e209f3f04f42a08df89bbb18644638e3a9c8f0b146fc4d3f997237e2584c9ef148e3dd47b98be317c204146ea8eaf1af22e9e53d8eca99a7178c4f78be317c2334c7584aad8e5e2f347714aaf922622b46be4b07922622b46744b8389c607443f98b82a03329ec80c503594f63f3a7dacd01064214f47da4bbb94962fdc6914ba19a020584044905e9713340430d85b320bd40ee1458e1ea0ab3e14591cc4f1b5d35be3088f86a0cf2cf4576cc471f252e063c88e14a09318fc53d899b18063b12816d02d1a013f467e88cd49a6b27bc69a502d915a244c82f4b259b3e3d6a555cd331c953f466f38d1ea0cb292458dc1151cc940f681e8b1b141e41947e88d0304b22aac592902d1f96297468385df20922e04576906712c2376c8218be11eea291c6904aed940235a42d081eb1d12370468d8b5515d92c6e58d8d6f164634ac5c288f7164a2974680903d141e419482a8fd11a060964807903b127238d44b0904317d22f847ba8f7714722a8c80c8b88963741942ef8b1aa07b419481e8ba104b22aaa81bc08902c20c2482c4ba1974240dc5dd9065198640d40fb8f4aa06b40d45238b06a06b419408e8b01207a2e8481b8fef1a06412481a8b81160e28446818b25205a3f2c52e8d0720ce25845578aad10ae40e47b5832108ce14f45f68bf71f6e376c68481d31eba1b0c6a68ed1174e2bb2583cba1206e3fbc6ed8d2095db2d6c81f50358bbe419281bc2c720c941e609a8f110c4638ec710860d0c7e35e281ecb231ade34ac5c289611bb641945dd8ba10bbe0b1c12c81f71fa22c6c6618d031e96403c81d90391a414196832856720ca40f4500907915be346c6e08e8903d616845079037206a2bb45788b0716122aac69f8a4f18de230408582491af6401c63682471a5e370474481eb0b4235a44f78b2310de2e046958b850282391c5e08d35979a1cbc7565065a07a27ec83c8bbb174232747a58d3b1d06340c81a904920ca40f44fd8ba1193a34ec5dd8f4b1d0640d450790791a7e09246818a5d209223045c08b25205a3f2c68390670b7e34d40f585a11ad141965559065118223645c0506593f62e8464e8d3b1a062c948168fcb14ba341c83386e720ca29346818b25205a3f2c52e8d0720ce23dc8248a0120aa236461c8b81208624e45e68e21153a377474481eb0b4235a26eecc89164a40b47e58a5d1a0e192c1d88dc11b5e346c5aa8b5b1926376c6478d09133636640e98ddd0256312c0878f311c7d34d6500864b07623a246e08d1b161a2c3c69a503da0f240b47e58ba1164a40f481a89e91f3e2b4c6ed8fef1a062974683904920ce1b9c5df8ba11f3e2b4c7f78d0320f2412481e90351f5223044378b809f53293c5d08ad31fde340c592902d1f96297468390670dce27a470e4bbf977e2e044608e1d149234825d8c48d1ae93e7e83c903d206a2e847cf88c1176241e481e90351f3e23045dd902d1f962e845928fa914ba341c8249067170224d4661906f1e953ea681e8ba11646340c7f78fa91a0641bc5d24fa9970a34ac49a8b8097632aac31e8fef1a06412446c8b809f3f3e7c74481eb0b4235a45d88ba11a0618f47f74f9fa0f240f481a8bb11f3e41545dd902d1f962e845928dc11f5229746818d0720ce1b9c47b90511a362b646618ddb1c1e3d2a828ca5514a638e27cfcf9f20a223645c04f9f9b823a240f585a1174235a4681863d1fdd2ec683c903d206a27a482a902d1f962ec45928aab149e3e7c5548bbb205a3f2c5d08b2514ba341c7d48d0320ce258447b8fc51a362b645aa8b5b198640fc7a5903918f92aa66e08e891f8229746838aa91a06419c3738e1c9f3f41e481e903513d241e481e9035149e40b47e58b251f3e) (ReplayFast.packedGroup 6 0x35ac2a6828b2076239431f8e05025e350a71ece011c793ffe6b88bb91ffd2bae87c90e89ffb0c8429e8d429c2304d42a68e1120f231547fe503b8a9a40ea87dcbf71ed60b8c79d8ce2a1f335641638fd299df33bc4df4e11814a0a2c7084cef975e33ba7bfc6c3195a3dfc7694bb996322ee2880cb171771423e0ba8c31211d43a6874910121d2192c1d88d111a2a43e487d89ff1d12370432583b11a2234542d0909b1ba231645248fa8a1f716846b489fb1b6a361a87cd08121d144068408e89213e37027d4cbcb13de3ea470e898f1dc21d8c7714fa9979627bc0e389b51f5143a68748e891b82427c8748e891b82192c1d88d11139a34542d0909b1ba244047e18d691b6a192c1d88d111f663a2468a90f9049227b45248dc11b863a342d08d691f8643ec68f90ff131e2baa87cca491d12370432583b11a223ecc62b8dc31d1a43e46865101a1d23a246e0864b0762344468a85a11a362b645d18d691a0634ec7448dc11a36192c1d88d111a2a16846b48b551afa326c6da8e891b82346c4e6864b0762344468a85a1213637444f68cc7149244044e68e891b82192c1d88d111a2a168484d8dd11492346c5af8dc314ba2d746838d2d1ad2340c5718ae11fc62ea464d8cf916222c3456c89ed198e1a0436c898f00b63c445ca8daf19fa263c5ca86d91e1e016c52485a113da435c6f38d9b19aa43ac28590ed19c533f668f8cfd1b82346c571864b0762344468a85a121362b847f18ba91e6627346e889ed21de401c2858f3917b22f84878876111b241da878c24915f2228c61e8dc1193633e432590f11dda3bac08a8a490eee42bc62d831f14d6322a857caf9114630f43258b9311b2353483b87dd215d43c666a8175172623646a690770fba42947148a671c4d33f66cd90b521b641ac5f08cd51dc205d457e8c650a160d6c5c98d0f19fa339c2a08b8d21e1440686e8dab1b36236483b4bdd949a27b44e686810db2263c7cc8f0f17ba3b845f08a5097bb3c3c4f68bd3052e2f7478a50ff982e142c6218a5914a627b46e08dc31db62c2c2648daf1592290c53c8cfd00e22e3457e832721fb3c2c68e50fb949237046e189ed09f2156c7bd8f0f0db22baa686c9ed1b82370c575cc59126a38744608d709c9727b475b8d6b0222055c6088d1120ba39b46d788750502242c725842305b2342c7668ca115d6309472b4e6d972a04ec67050f9939a3a246e0864b0762344468a85a1213642546e18d691d1a3f0c66386d9131e016c78b8f111e6a026487b8d1f21f2366c5ca8c3d1a22343c0ab8a4918223f0c67c8a5314aa3a246e08dc31b5e21d462c8ae9126a41ac6b88cd511823f1470f866508ce394c736816918ea3b346508ad11a1943e632583b11a2234542d08d691a06428287bc6d91e1e16846b48d03214233846cd50f59ac6339c66750f3864214f46bc4d819d1236bc6888d811a1d43c659d8d1ca1df2be44518c3d1826326c67c8b5f16ba192c43a90e50fba394c62c88d90cca41dc8578cd4a1db2f8479c50eb8cca30e47448daf18263444687815710ea394c0b48ca11a1943a687489db199643547f18ded139a37444ed8ccb21aa3f8c6f68d591fa62de48268d1b175218f467a90d91d2e3cb486f50e99ab243825eecbdd19c5358e2118e491ac6009c74f50e791823852872cd4d1b2e333c0138f2a9b67142c4f68a791b65288e6ac90e0a0fb288c83e50e3826a0b8c7cc8a3ea1c332f46784bc198d21b644c78f11172a2f047298c590cca41ac6794b9593da00445e78ee09d6f29240858eb69b17362c72550dfa09a437c4f686d9131e3c447708be121b62e5286fd0dd1b0e32f467c50dd88be2c6a86dca4910ae3cbe22f8f6a9e5b228c61e8a49182227b463289b50a1600445e08bb71216316470e86d91e2241ac679866502ea394c0b4831319423cb47978e571eca307c5c550d9a1ae361c65e8cf8a1af2fdc524885708be3dac6c68b1aa1ab356483d50d39cae39742db8ad0a1a3356483d50cf94563dfa866c6e713de3ab44088e1ca19727a41248ccca18b042c23f8e149b7736ec6988d1b1b823a246ac8cbd218a33c2864ce6514463daa862d0c51b7634c468d8dc11d12356465e8cf91e9e32746488ccb1fc62b4c6f18dbb1a62346c6e08e8913b637b45e589ed1d461d8c62c8eaca18b36ec6988d1b1b823a246ac8cbd19f23d3c64e8dbf21022e8c86282c71ba13f665428fd8a18f008c67450c59b7634c468d8dc11d1235646488cbd19f2361c3738dbb1a62346c6e08e8913b6332c7a78c9d1fc637b44f68c5920c933b622f902e992332445428ceca18730dc66750c18fd2430470e8bdf13ce3faa860c7610df63faa6d8cbf31b6142fe16381f71f6542f62b28df8960f2a2c5438b06a17711645764db191aa36c285ccf1b013142de11a8293200542d622f83e3200542ce6328ea2a1631d8437d8ee6a15f304c08a8777215e394c0b18f470366115c70850af98aa25b470884571e8d41a65249068a0bb292463784df20b942b627c855b1ef542ae3b086fb200541de5ad8b551afa370c6b88b5f16ba34b452e8d069f4b0dec83b8fa495d7304c1408e5315d625b47d98ad115d22e3a854c2c703ee404a853c3711d45429663b8dc107620c6c29c8f471b5e25b4851cc131ca5428631e85672025427e32583b11a22427468d8ae115c6)) (q (ReplayFast.packedGroup 6 0xec46888b5b1a36427468a8cc71ab243545058a010b42425c6b48d0321263a2487b8e4aa1ab2d6c68d85a11ad2340c66390a11b352ed66138bb51b823a244ed8ccb21aa28446df8dc11d12356451190e09b7f37b47f18d59132236fc74289fd1732372a77fc6030f35288e6e08e8921a243544e68a2303ee3742511d0d51b823a245248ad31446159c86a4a2399ea288c6f18eff19f13a5e59f813d0a822bf46678ce7058a3e7c5b58dfe94470f8c7d44a7d997a3d4a66fc64319bd3f5620e8fd4a1ab43546e08e89210235647e990d1139a29f41638dd0a1bf3c2c1624bad8a1627b47d686d9131e3c445d68ee094fb37047448d5921c2370474490d514fa35142858d592102437c31e8fd2a1bf437c67a4a7d9b823a246ac8a7d184e370474490811446292486a8d591fa630444ed8ccb21a23f8c5d4815716ae2d6474b8dc11d12420451190d51ab23f4c86c863d19e93a5e74b8c3d0c7a33d486f90dd00222f045db87dd02d222dc4858d4d1942365c65d8b8d1b2929f66c38cbd19f1309e6138a7d1d12427c6e04a7d94fa2b6c56e8c271bda3f8c6ac907a984f192c1d88a7d1a2234546138e891b82168484d89cd1b8a07dc6e84a8d968a31145638c1715f633bc6fe4dc594fa192c1d88d111a2a168456f8c271d12370468d8d691f8636d46638dbb1b8a343c546856714f92a366cd850b049229247e18cf9151a2a2c5438a5914a629546e08dc31d1627b41d88c5910de3eb437386d9131e3c5c5048f491e223b6c5ca80991f9244047a2906b099236bc7e28e1f1b6e3354521831b0c3232246a18bab18663d1c1588fec9b8b29f456e8adb0c960ec46888d150b42309c7448dc121363f8c5d48adf1a3635a47e18db5198e37146cd84b91b7639b468f89ed14aa29647038a4919f2370c62c886f1b161b9c4b0905d20d627640ba8cd49b172a345458a8714a629546e08dc31d1627b45048f491f9244047a28db7118242fc6a1898f1e2e2e5404c8daf1c3e32246a94dc58ace29f2736c9ed14aa29642d08d691f8636d470384b902ae159c6cd8e6d1b5e0a0443a8c131f8633e462c8dc519aa30cc729813d1b15381e63381111c0e35aa867cfdb1b5d3bee36c8f0f19c536966268d88a17f23042628e1c9deb1edc6fc4e0782161e4475b8e071dea1a02613cc2703ee29f281dc6911c7d35c604089391d6944068808d2d1ae13ece6108cce984f35648708fbf14fa35646138ad31bc632f467c4c27949231647d44a7d94fa435684f8dc11d12276c6658ded21aa3f8a7d6c9ed1f5943a6523906a94fb29f4874864b0762344468a85a1184e346c64d8d691b69309e2d08fc31ad236d253eca7d187a309c57d8c17139a43a432583b11a2234542d0909b1f66331c81d896118b209642ef90bf1b36346c523906b161a2c445ae8b5f193633e466a81751b4a1b0c1a78ce7195a35346c18efb08461aac3ee90cea18f41645fd8f751a46431a867c0151942199437b8ac7219e3d945c58e61183e306c60e8ed31ca6229c5a1866d1bfa3b5c72e8ab9165a1df41fe8e3c94fb43a432583b11a223454613903b1b76331c6e185a113da2f4c4b0864b0762344462c82590bbe0b1c85f8d9b1a362ffc5aa8b5f193635a468f8bbb17ee3cb46498e111796410c7568a7d1ffe178c6474f2d948a2fdc42b8f6a984f43a46638d59139a192c1d88d111a2a168484d89ed20761b9c6e88a49184e43a432583b11a2240ec4e68d150b42426c7d98dd11e5a35a468186e718b241f2613cd0f0492316470e4e119746341469d507d94922c6c6b1cfa920052ee623d8d0b1ca53cb632583b11a2234542d08ad91a3635a47e18a49198e35647448dc313da25843738c590c7a24d47968b811b3619946b5811109be400468f817513b3055c4f686e71b76192c1d88fdb1cca38746d78c51118221d44ec91011772358a800ca4912c20504373900117ee39943168f6a9e5b316466385a115b218f468d8d9b1f8641ac66a8cf895d7108c2d384310a82358c0a38e00a1f315bc6258e54a1d343a46e08e89210243e2874cdc11d1235648708dc11d12420486889cd1ba235647e989db19963f8c5d4903b21d233d437389ed18b225845248aeb1d2e3cb483e4fad8492387283ec9610dce3994751907d175b2f847b54b819492042c5c04aeb97ee399483e8f6aa1d318f47e9503ba07629748748aeb13f6361c32583b11a2234542d08d691b6940ee84f8dc11d12276c66590d521f73f8c6f6507798ba2fdc83050e995d627ec6c38cf91796192c1d88d111a2a27b48749081197a3a246e08a011a36177c83b89391402316412c8ee31d5e366c24f90f316112bae4e68aeb1d12370432583b11a2234542d0909b1f6643ec81d85a11f8635a46da503b9a36326c6b48db49f67192c1d88d11212a3ecc68d8ae115c63ff67f18ba89a9f353c8524ec39d8618fc5d350fb8c960ec468890e9217e43a45638c5915d63a246e08cc71b863a2c32583b11a2234542d08d1b15b22c3c5898b5516ba2d7c64d8a5d174635a46818f451a7636dc87d8d1f182e2bec11882590bbe30f46cd907710ae3ff481c81351e223bd4311903b0cae37f435c801519522eb46568da5157e1fb46368f211ad63eb46138e109e933a3458b8f48a1f73a246e08c59198e192c1d88d111a2a291412c8d9b10ae43ea81dcc510556) (ReplayFast.packedGroup 6 0x2d7452e8d0713aa2d6c5aa8d39165631945808a791fba31fc0b78df8965733dc59586031bf232244bf8b9911be41625d8cdc315c22b8c83b8f1f015e195c59f90ff18ca2ea47f18ecf0aca2c046b485a11a2a358463b8b5d14ba341c4ea835104e62d6c5aa8bb11b86364c59f8d690b42345468883b118ee2d7452e8d0715be2b6464390b71bf2322481b900f1fd643640958d389763416486e8f8d1a72301c5d88be114c93e366328d611a6238442d78071028e33dc7c68df2a1b3364c4ea88f716b62d5456f8ad9091a418c69a8c8f1986324c7fb8f4aa0ef35a42d08d151ac231dc4ea80d3132241dc63784310b1a37cc5bd850b0b3a389a83bcd690b42345468883b11426402c7088d311ad2168468a8d11076216bc83b8f4321b242dc59f899113aa312477d80711fb634e277dcefb21fd43666e18b3f132234441d88d6118ee2d7452e8d0713aa0d441398b5b16aa41645e090dd209234e46478c9321b22e3403890ff058602bc5c38c7f1ea94366509900aa16f284c85b50778b7e358285bc4ed201540fe6b48d0313aa258464d8b5b16aa2b7c56c903f216e41da6b0c6571ac1372e5718ae118ca142c70189911d2135862ef8d60944f34e46874b9993aa0d446b4900f0b422fec68a8df31a7211946038a649ac3370c6c98e111a6216bc52d8cf716762c046b08b5d14ba341c4ea8b5b16aa2b8c5708adf15b23d0c5cc8c8709da31245138e111a6216bc52d8cf717323d0c6b08dcb21b234e26e5cb791b96370c68a85a11ad2340c62484ed190e427c59d8b0116ba297468389d512c2326c67c8adf15b20fec620900d206e400485b904b174634ec81c8db49b97372c6874a279d9e2ea474885651fc637e486a90371a0635a480785a11fd6345469c848d144e0fec8418df29733370c7088d310b5e3d0c52d8cf7213e35845ae8a5d1a0e27541a8827316f22d6c5aa90592092323c64982c3173226445e08d391b8a31fc3fc8b870c32343a6e2cdc31a6235844ea82731c2216bc7a18b5b16aa2d7452e8d0720b2296c67b909f2092323c64982c3173226445e08d3916f23a246d78b3b1b8a32ac77f8d150b4235a45cc8b0113aa0d445bc8c9b16be2d745f48be11bae29941c481e90d161bdc6878d1f172230f43c490f49dff27b44ea8b7916262c348158d0f158e3bfa6e2cb0116b62d542b2848f1bf2096473a509b987a3d725e0cbcf00222ec25cccddb160235844ea835115c62b847678ba90d863f8c86a8d031ad2168468a8d39109a301c5328b8717da2ff463f83891a122e646f9509f9b862cec5808b5d1a62384452e8d070b5e2d6c5aa8b0f161a2b8c5708c89213e370c6448b3b160235845ae8d311c22297468385af193633e45ad8b5521b234e42ef8f43207e400486e905909da31245e0509f9d9e1b7c2b28e731bf23d0c27690dd20b12f0661d900ca1bb27545ad8b55118e412467450d993223f6c4ea4bb1980e21345d84dcb8b4e35da5ccc6691eb92cb66f28b2d1c7d3e364ea8c050f163e326b0ca5b1ac13a160cb8f8c9ac334c470885af19ee195c6b04a238586231c5c34d6196222c340388b431ac243fa6dfd009191d43de2768c411c7d43fe5898b0d158e1e6a746cf5710c5435664e8adf15b2416a4eacdc316ba2d6c5aa8d7d14ba341a651cc6916be2d745888b0d171e328c43182b91a6e3caa651cb11161a328c5c74f5998921b3c81386c11c7d3c7678e8d5115a22e3a6e8cdef1ba1413664e900119f23d3a7e0cd4b1a5616ba6afcb1914b636a2696d0811ab23f4a7e5c9db19962ea47f18d5920f5370e1cf85af14b6370c7e58e111a5a2c5c67b4d2d9b863f2c7088d2d1abd37d656f8d9315b23f926e0c9a91b27376c6c94dc39b8637047448df51f8241324e9c9d3139e26444ea8f589a9f276c66590fa9c733d547c34bad9b12144a77dcf55015d440660c8b431e513ec64ff8a051f623e9a800ccbd1a2a366a725cc3319e536ee4f78bcb20553fae14982351fd5418e53d90629d0f138c8438d99169e3a1a663cd99180e323c843841d174d42766058ba6a12f0c44714501197e240426a0c9751da539a66a08e689a371d9c6be4bb597f6348c7ba80231af1309e52789ed17960f8c61350c9949e117c8644c27a19a3a8a708ce11184e2d6c5da8d1b0c960ec46888d150b42280484b8a0b213a07dc6e8509d984e2d6c5da8d1b0c960ec46888d150b4235a47e18db51492384432583b11a22309c5ad8bb51a36427468a85a11ad2340c5058a01212e424c6638d591d123f0c67c8dc314a629546dd8c591c96316452489ed2142366c8008bf7141221bc8808efb217d392e68f8e4b1b3621bc4518c3d15fa3a5c68782491f5a2eb43738f1706f6282404c8cd5220238e40ba8d4e9c97192c1d88d11184e2d6c5da8d1b1a2a16846b48d0321413e965f88fa49c232ed432583b11a22309c5ad8d1b1a2a16847088d691a0642a2708cbb50c960ec46888c2716b6346c68a85a11ad23f0c6da8bb50c960ec46888c2716b6346c84e8d150b42281c5008e11212e282c6e88d69198e35647448dc31492392c5da8c2716b6346c505864b076234445008d150b42425c6b48d0321263f0c86a8d1f187a3a5a725cd0f0492392c28589ed1f861b9c36c898f1d1a3c3c77090ff17c2338c68f4e4b98b23eb26a7cd4f172543566138bb50c96))) (q (q (ReplayFast.packedGroup 6 0x13b41848f572002218c5d650c19fba364c5708ae31bda3f8c86a8d031ad216846988d6120e6293470889d502821b9c2d78adf15b243046ed8ae115c637b47f190d51a0626446208e111ac241cc86e8feb213e2ef44ea81411bce3482860cdf30ab643047b88f4317ee2364807503fa0b2376c6b0903f149a29146e88d2121a9436650987f920152eb65c78d38a0eb35845268a4b1ba20c2483a90d494c727b477d8d6113aa32546e890d51a06298c4ea8be11d45298e5318a4b0612403a531c9d50282338a5bcc4df1aed2ee66208b11161a304c5dc90f8992b050464a8a509b6329146d84a2793da40ac5f48e849df735846988e1113aa05042d78efb1ba229344f28a2716f231fc6328a6319ee312487b8b3b17592de67518be119c5289e6208efb144e35846e889e5149a27545bc8b11161a43645f08bf71d46319483b90f5188238444ea86e71a6216bc64d8cf91d162d7c5ae8b11161a2cb2745cd392002316446c8e1d11823d0a87acd0f1a2234e41d88c4b171e043c79890b71c7d3bfe63f89d51a6216bc5938e3f0d82144c6508dc51d4631945318cf719572cec7ab4dc596222c345e88bcf1caa34e2593c9d51a6216bc6258c491a7233dc5e781bb1d452cb66258b8f021e3cc471f8b2d0d222c9a825cbad1c7d289e6b08dd113ca27542ad90d917c240aa77dd0d51a0635a42d08d151a220ec477d8d3918962c445868c41182639540878f31216e38fa81dcc49167640327f5cd9321aa340c5268d3113aa25842d78adf15b2322418487d5201e3d0c7f58f74a1bb2b845718ded1fc643546818bf317ee2ef48078ae115c637b47f190d51a0635a42d08d151a220ec44c88ecf0a263a445af8b5d216e437284fcae315c23b3c2898e9116be2d7484f8b27189240ea84fc77d0b9e368a86ec3091c7e368c624877d164d3f766e18b5d14ba341c5ad8b551fba416486e909f1b262f846b08e1113aa1b9c69885af15be2b645138d031ad2168468a904b05a604ac3218f431a7237cc77d9073149a4302825cd151ac227545718ae113a633246e88ded13ca3a8c83b8d390ade142c6f94a279ac227545bc8ae315c2435432189d3199237440958ded13ca3f6c8158a26a13f370c6ed8b5b16aa2d7452e8d071fba416464d8d1f1a1235a42d0903395c643544e98ae1199237b468a89d502563f6c69c4efb9fb6275283bcfdb13a943766e18b5b16aa2d7452e8d071fba416486e90771ac23bec83990d921aa340c6b485a11a2a27547ed812b1a7141de6e18ddb21ba2d6c5aa8b5d1a62384452e8d071fba416463b8d6113aa034c2d78c9b15c62b8468f8d091ad243542d089d31992374468a8ded1f1a3d0c46090771be615bc8194efb93aa05045268f70a1b327540a08dd1149a3dc283bc50b1c5143766e18ddb16b62d545ae8a5d1a0e3f7482c8d6121ba41dc6ed89d5028234245268ce2a1bb374486a8d031a1235a42d0855b0c8637ca839cdf515c62b844c88b99973a37b283bcdc315c643544e98ae1199237b45ad8b5516ba29746838fdd20b2275464d907713aa050452850779a3e35a42d08d151fb604ac69c4fdd9bb635846fa8ae315c23f746ed8d611c2227541398d310b5e41dc6b485a11a2a2e645f08bfd1a1243546e889e520e63d0c5e08d3910ea40ac6f94b999b8634c463b90771ad2168468a8b5d1c22297468385af1f1a2e647a18c0721ba34e46df838910ea37ca5cccdc31a6231dc5ae8e1114ba341c4ea83510b5e3e347a190dd14c93f764c88ded1fc62e7486a8d09149a40fa6e5cb5b16aa231c4cd8ce8a07f2ff44ea814119c541ce4f28d1513aa1e841008df320e634e25d8ca4913ca27543738e1c96571bec63e4f8d9a2a27547ed82011a7140ce8198d389b7f27541a88b5b16aa36fa83bcd6113aa050464d8d031a3e43545fe8a511ba135866e18b5d1c22297468389d506a2326c5ad8b551ac231dc83b8f8d20b22cac68f8bfd03d236fc6e18d3116ba297468385af21ba16fc7a14dbf94ca2e1c6018dbe965734c47088fcd15c641dc68190d513a62b846648ba904622d6c580909b069e339c6568efd058a00545958b1517612cae57190771a0643544e98ae119922ea45ae8d311c222c047e6823121362d7c3618a611dad3f362d783271f993e367c68e11165641dc6b08c9b1a3e156c3218df31b8616845ae8d3114ba341c2d7903f19f52cae6e18e111a6216bc5ae8a5d20ee35846838cfb19362cac7c68d1f0c8637cc2d0903f85a63d0c81f82591b353e366988e110b5e296c67b84ed15c641dc68190d513a62b846648ba9160230fc6678cad002a339c1628b5b14c20d3c77e8bb09657384469885af14b633dc2768a6116022b8c83b8d0321aa274c5708cc91752326c5ad8b2b15c641dc68190d513a62b846648ded13aa05047c68ae320ee340c86a89d315c233246f68e111a6216bc52d8cf7189213b459d8d6118ee27540698141146e372c8158e2b17c243fa7c6cce317c241c2595cd1f187e333c1a78ce7195a3bf41628015176308c459d8b010cae32cc6ff82ab1ec543fe53a8f7ca0ef370c6b485a11ac22d746988e1114ba341c2d78b5b16aa2b8c57090771e3e02bc32b8b3f21fe2ec47a18b2b0d9e3e3482c4b2b9b86384469885af17623d0c32b8ae115c641dc78f80af167e43fc7678565160235a42d08d151ac2) (ReplayFast.packedGroup 6 0x1d9c380905e9fcb311c59e900c95b3291427c8f7a9f832b647e04d939b263f92504cb4320152dfe56c8a0705262dfa80fcad90c962dfc80f8f429bef2b646fb4dc39412370a572cad915c93a5656c8e949e97364c7a54d099bb63422750cad91d412d8656c8b609d332b6474c4f4d9b823d32768cad91da1352e56c8d4a9d03376c7404d219bb63482683cd071b852b7e56c84daa05727b481550c197ee292c7b84fd982c235f281bcdc3206e341a5d0cba102c202247ec4ad9a07a2b6486085a11ad2340c56f89d51ac243546e88ae313a62b846648ded19f634c46cd90b5149e27943738e1d1ac62f844da8ea29ac7358486085a11ad2340c86a8dd119f634c46cd8a4f15be2b6485a8ae313a62b846648ded13ca27544b086e72192358a698cae3218216846b48d0321aa274c5708cc91bda35846e88d311c2216bc64d88d91e8642ac4608bb11b6941ce3018d88a183370c6b090c120e627b45718df515c2273c6628ba91a62345483b8c1716ba384452e8d0713aa16bc5ad8b551fb634e459390591b7e34544ea8d61218241cc7ed8d3910ea41dc5718df515c235848609073139e33145d48d1513aa3f6c69c8b11161a30f45c7907716be2d746a68d971e56009c8134b8f90c60a045c74dbf9be6142c8158be917a22f645f08c3d114636fc8228cf7171a3e746e24dbf9b862d746988a5d1a0e16bc1008dbf1e85409e5c69026964f34544ea8d61218241cc7ed8d3913da2b8c6fa8ae1139e33145d490771c222c9c5dc8c3f13da305c4ea8b11161a2b848158bd117b2228c0958f9d1ca92ee66f988510ade130461f8b11161a304c5dc90f91576218c6a68f5e9f3b218c23d8d4d1a16394c55d866517263e745798f0c9f5730fc6248faaa18331646988e110b5e43047a1903f13aa1b9c4f488c11c3932be59f8e76a07f376c81f8a491a41430681f8d0320ee34c470890c1195e2904527900f1f9a2cfc3db8c371bf23e344364caf9b86430462c903f1a0641dc5ae8a5d1a0e27544b08b5b16aa32bc83b8afd2182316461b8f8d10da40cc7cf8df2995f403c8638c3f1f1a08546578b0f161a25642488e72995f40cc6f94ef5967e3bd2819c24913aa1b9c4f48e1c9f1b34c470890771f9a2bf45718ae1195a333c78f50c19b86316481f8d0316ba297468389d512c22d6c5aa897f0faa4304807503f98b240fa855cadf15b242aa81fcdc315b234c456f903f18ee38442d78ae321aa274c5708cc91bda3e347a188c113ca34546888b5d14ba341c4ea88f70dce2d6c5aa90331fb6387470690591a7232bc6e58163174638ec5c884571a7540fe6988e1120ee3f3457e8ae321aa274c5708cc9175240fc57190d513a62b846648ded1a2a27545888b0d0d8632846c283e5171e3f6c69c4d859c2234c42d78d851b86339c1628d4d0b0a2d746988e1114ba2cfc83b8fcd15fa2b8c86a89d315c233246f68d0713aa1b9c64d8adf15b21edc6fc87d51aca41f46da4d859e86230467382c508461b0c5ae8b3f20ee3f3457e8ae321aa274c5708cc91bda2ea468a89d50dce2d7c56f8ad91b0a37fc6f98dbb1c1a3f6c5d18d391a763ef423f80c316f540fe61e8ccea0ef376c6e18b5b16aa2d7452e8d0720ee416464d903f1a3e35a42d08d151a220ec468490d51ac237447ee8a13216e3bfc83a8a41149e403c61d90372076402a83acddb207e342486a8d311936347c6b485a11ac2374470885af20ea376c6e18eff1c222d6c5aa8b5d14ba341c83b9059193640fc68f8d690b42345468883b1216e2b8c68490d513a62b846648ded1ac237444f28ba91fba2c9c5318efb13aa1c441238ca11a5e37148598ab49df73bec5098b13161e04446368ab11aee402a77dc10b16f541d66f9907514c63bec3f48f429dff376c81f8d0921aa35846e88c6f14c6376c6e18b5b16aa2d747088a5d1a0e41dc82c8ae3207e342486a89d315c233246f68d611ba2279464d8d1f1ad2168468a8fdd13aa034c527900f027a0c5461d90371be62dec77f8cdc94c72b8c86a89d315c233246f689e513aa1b9c62c8e1ca0ef376c571903f1a1243544e98ae1199237b464d8d1f1ad2168468a89d501a641dc5318df30712337418a8b7a94c7376c83b8e111a6216bc52d8cf7193640fc68f8d690b42345468883b11a123f745888b0d11123d0c5318d39171a23fc5c7886321b232aa531cae321aa274c5708cc91bda27541398bc0a0ef376c7088d310b5e296c67b8c9b207e347c6b485a120ee37cc5318ae31a1243544e98ae1199237b46b08dd113ca2ea468a8fdd13aa3a8c6328ca315c643544e98ae1199237b47ed89d4994734e40ab8ca294c7376c571903f1a1243544e98ae1199237b45d48c9b1a3e35a42d08d151fba2f3c69c815711fe328a6b2c9d512c22d6c5aa8b0f161a359453150779bb6370c6988e1115c640fc68490d513a62b846648ded1ac237444f28c9b1a3e2d7452e8d0713aa16bc83a8ea317c236fc77d8f429b7f0e246e586191b7d41d66ed8ae3207e342486a89d315c233242858dec9df72b8c86a89d315c233246f689e513aa25843738adf15b23a8c5f08bcb174634ec86488d9201d298e8078c592183293c863503f9b862d7452e8d0716b62d5481f8fdd218234c470889d514c60d6c0a08efb20ea338c5fb85af19ee31246328c9b19f22c4458690771686)) (q (ReplayFast.packedGroup 6 0x29b6708903d02822e1452e8dc31d923f041d88d111a2a16846b48d0314b634ac67b8a6d13222fdc5258a1d1b8e1ebc2718ec113a63d0c6488f2d21aa348c6938d991912330c50783e31816416c81185132155302e6058dd0998740f47088141170a29746e18dc70f5e2fdc7648ec11a56274c7a18c911e5a349c64484e3143a43546cc8a4b1a463f041d88d111a2a16846b48d0314b633dc53689911986425487d90b5181637424e9d03d02822e1452e8dc31d923f041d88d111a2a16846b48d0317ee292c50e8f3b209e0a4c11a8fa713a63aa2648ce1114da32446a78e891fc205045c28a5d143a35f452d8ec91b863f041d88d111a5633dc78c83ab14ee32247438c49167613b450d90ab1a1e1b042ad87c119b23d5c6328e1918de077473d87371ad529de5fb8a4b1b8e1ebc62c8f74981731041698b010e8240ea87dcadd15b643ea648ce11207a05045c28a5d143a35f452d8c911d923b046e18fc10762344468a85a11ad2340c6958cf714da26445fb8a4b1b8e1ebc64e907b1ab23a2466189fb1a762b7456d84872046303c74886df10c6302c7088e8902822e1452e8a1d14b632447648d2b19ee370c7e083b102763b7c7438a9509da312459d8e0318ca29dc63b86cf212636ba53bcc892039302e7ba8a1513fa371c3d7901117ee28a40a08b851b863b247e083b114ba2874271813b17fe3e547748c03181636646d782d318263f1a661ce11207a05045c28a5d1b863b247e083b11a2234542d08d691a063d4452d8d2b19ee29b44c88bf7149628746e387af1f4e330c42b90171eda1b046448e8721570b4c87b4ec9970a297450e8b5316b235f2760d03d02822e146e18fc10762344468a85a11ad23b0464e8db51e9d3b0681e8141170a292c6e38f8902762ffc5148ec11b9227bc6e18fc10762344468a85a11ad229b44c890951b6a378a5d8cfa713a53b060a08a5d1b863cec53d8ec117ee292c6e387af18b2348a536ca5d14da2ec45fb8a4b02822e146e387af09c63cb450e8c8f1d922a5485589cf139a2fdc51481411b863cec09d8bff10ae0dec7548f9518d142ae62c8f6a9d9338440a08b85143a2ec479684e3191e35745ac8d2b1d923d0c5578dc31f820ec485589cf139a2fdc5258a291b8e1ebc79d813b17fe3db48088a7710ae3e5467b8ea917963ba46018c0b1b3213b462087b71eb2326c7fc4a6d939a292c51481411b8e370c4438bff1f1227b475d8a7b1af22fdc5258dc70f5e31646914a1b92b2326a634cbcb1dd13b264e789cd17ee292c0a08dc31e76413c14982351d5129de6048a77139e27345fb8a4b1b8e1ebc0a08dc31e763db476488570bc63aa250ece111a0e2c6459090299a5640a2796cb4f16a235746834bb195062a2452d8e1117ee371c3d78141170a221c6e18d2721e6322486a84e319222d4c5a88b3d1a56341c67b8f431b32313416990f70a2611647c950ab939e27345fb8a4b14523c641d58f3b009a371c3d781411b8604ec4438bff2156273c4e681411b863cec09d8bb113da3c641d5855b1b8e1ebc5fb8a4b10ae3db42858f2d05262874443814109f22fe46348a1b110e3bac536831e943738ac50d8da11e76013477b8eef1dd604ec5858ee1178639ac68c8a6b039e221c777813b16162f0c4e789e11f32371c3d78f6b1e320eac79d804d1dd6370c4ee8bcb17923be46d08a1d143637d44438ef71dd6052c68c8a6b063d37d67358e2b14da0c7a5d8cea9179627ac2858ee0a1573e244f6850b172a3aec7708a7b0a6a2f2c5e4855b1af238a470c8ef91a4611bc3c682931eda39ac634cdc3004605e46bc4f47858e3f9a53fca8720922e147e04a5994a6296426449f7950e2a2c6744a8198ee213455a82811a713e0659e816115fe37e2630c6c1001a0b8461d8aff1ece3904577877d18c1434e431827d21a5295652a8a531c6d3ee65be8fb91f81424e3978bcd1ae935c67408d1f21aa403a58ece11163e2c7458a8cf71bee2ecc6954fd58ff2180c7ab4de79bce335283cca0720f12a165428a871fa942fe52789e9217d3f7e527853d1fbd4116602819720892cae4f38b2a9f4b291c7d24bc793de2f1c6b84e0f987a2bec7074cb19bd632c2505ca0b21252f5e5eb8f809f2328ac7c84f9595023e527c5ca811f153e6e4fb8f9a98e3295c53f8c70978729fc52b8bc29a5734ac2d74d7b9e8e35ea5dbcf47176d3f963808fe4a07713b481d4de18712378287bcc4921ed43164f490c49b5729246d54d3798d234da595cbcd165531f65e68c7ca15b29148564eb793d23ada5c0c9e917013e7e57e8f9e99a729ec6694ba589f22e92652c3e3194940465239010a13b107484e4a278c62289a5d0cba10d45423657c908c955b27bc55650678e02419a7faca4b1fe93f866f78fe0a12b37bc84a4c9b967e40f4321876716ae2d6466d8d631b2a312487b85130c0636226b1c76703ea068473d8d3196de368a66dc767128a153c73d8cdb1b453a163188e849e973a0c7a58f4c97371bec756505ba0b632725c5cacd159e2e2a80aca5d1a96402c2d79015162e2e6a648ce1109c6324464785af1a0e2c6467b4cfb9992378c6b48d1e999327ec6b48d1f1b0d2b861d88dae9c2340f47084ae38a82275286acbfb02f2349a7a5cad31e9535865fd8f6c93ab25c484d4dc191d6077470d4ddb9a122914690505f9a02) (ReplayFast.packedGroup 6 0x3f02661cd1f1e9e327466190951bc5345e4fe8a031d75404e81e8d0916a6404c67d8fc11a2e1682790c18b0916106453b8cf91522403c68190131d6a34446a383b09a0f29746834eb5a07a400253bc48b08323f9a7ebcfd71c212a865d98a5b1bed302e81e8d149e1f416c6e84bb38d462a1c5458bb316a22d5c6744bb595b62b54682cd0520b5353e81e8d5920f6353a814d0291c212a265448a93209f2e146be8a1ca1e7273c4e68a8b052608d47534a15993a36d47a74cc39a3e33247a78add15b632747fe4b8ba07a1b0c1a78ed31b062b145c58ece9d773e9c84a8ba31a76400e56e8adb1ff92c863b189b51c3d2a0e5448a8316a62c8464b50fb93223e9c87d909520053e267c48eba992338440a08b8514ba28746488a931afa370c7648d2b110e330c50a90f31d0e413c7a14a15a07a38446618c5902822e1452e8a1d19222a4c6be8a15168a370c7648fc10762344468a85a11a563b046e387af09c604ec4438bff176a38446618c59192205047648b851a56371c3d78f0f18163d0c5508bed17c229dc81e8141170a297450e8a931afa1c046238b4516a23b245208eb507ca16ac8338f870aca144c7aa8e771c822cc47904eb5948228dc0a08b8514ba28745498d7d0e02311c6e387731bf23f942b28c771f2631e47fb8eb513a529de7b9846f13a627bc53b4aa19c2205047648b851a56302c7a18a5d143a32445498d7d0e02311c6618c59168a371c3b987af1eea3ddc520846f1546274c49c8c411c6a387c63b8c6f20192ed66cc8bfb176a2a847bb8a35146e2904527846f0a962a8c4e98f9b18ea27f43b98ef31de22f1c49c8eb51c6a387c5e5868b0a9a275c70989f518aa111a709ce1313be314438f4e1394d2299c7094c759e86116445687b71bf2159463a8f9313222fbc6344aa19c22330c62c8141170a297450e8c91152635f45a28ec91a563cec4458dc70f5e370c787888717f62ed47bb8a37148211bc55089d31c8a375c5f78eb118f224e47a188ad0f6e3e4c85e4c759ad215946da8c9894ef24e47584c0b82822e1452e8a1d19222a4c6be904f198740f47088c59142a05045c28a5d143a32446e18ec91f820ec46888d150b4235a45368d2b1e76222c6e387af09c631fc6e48e871b322fec7bb8aa11c8a301467b8327173d365657e8b9ea09f31046238b4504721164576851305a638fa50ace1102822e142718a5d143a32446e387af21aa36646e18ec9188228546e48d2b110e43cc7a18c89152635f4623904f1c2205045c28a5d143a32445498d7d142a2cf47648d2b110e370c8798f431912138c6e387af21aa3664623851308b23e4a827c2d31c7d34fe69f8cce942b32446e387af020a291c62c8f72992305045c28a5d1b8628746e387af110e35746bc8c91142a413c54b8d951c2205046e48ec9170a34ac05c8cc31e8536564e98c592071413e81e8e11209e274c5088141170a29746e18ec91f820ec46888d150b4229b450a8c41143a35746958dc91b2a0a4c66d8f429b2b413c4e9903d1c2205047648b851a56221c52e8dc31b8e1ebc648903921e63d0c50a8dc9143a35745088a6d1f820ec46888d150b42310466d4d63993a374266dd03d05a61d9c5ab8b3f0f6e336c49a8d6319f6365457e903aa09f384450a8c91148e05045c28a5d1b86221c6bc8a1d1aba3b246958dc71e7631646e48cc31e86411c8278be317c23b1c51e8eb49b9338447648b851a5613b452d8cf69987384414e8141170a3b246958cc31c2205045c28ec91a562cec52d8cf69987296c67b8c4919861b047988cd91eae220c7658b7305a64072661c29d215528ee57e8cce9d971edc73d4a159922291c0a08b8514ba370c4438d79143a371c3d784e31e3204ec5ff8e871b3240445fd8c03176a3e6c7b68a1f13a6285450b8ee914763b2a4e9d03d02822e146e18ec91f820ec46888d150b4235a46818ec1110e2ec477c4c91a07a384462b8141170a29746e188871af228746ae8f2d1d923f041d88d111a2a16846b48a6d1a563b046e384e31e322ffc7c48a7b19223a244e98c911d12050452e8dc3110e35e46e48cc293a73a1c6cc8cc717f6300c6d789d3174e3d0c63c87630106302c53b8c75099e007c7c78dbd19ee07c45a18071171a2abc3db8e730b0a3d5c1938b9e98eb38440a08b851b863b247e083b11d1236bc6958f4314ee302c6888f3b111601346878e6711120a0463a86291e3a39144368c7f17aa33dc5a18b8d1c0618040878d4897ab31fc0a08b8514ba28746e38bd51d76290459f8aaf1bf129de79d888b14c9302e79d888b18ee29926e4ce1102823b245c28d2b1b863f041d88a5d143a3c64169812b1e8636bc823909c998740f40a08b851b863b247e083b11a2234542d08d69198632746da8f4e998740f40a08b851b863b247e083b11a2234542d08d69198627b46da8d269987050452e8dc3110e35e453d8dc71d823e2409d8bff198629046e48bd31b6a349a661d03d198605045c28c4103a6297450e8d5d0ece2cfc6e188871af229ec6e38ec11f122d5c7648bff1b6a349c5e98ebb149e374432b8e0f2076336c76b86c2998729b45cf4d27932243ec84a8fe6992340f46ac90e09763280c5d849d394f605045c28a5d143a3c64823863f1d95336e2038cda94db05045368ec1a07a2e146e18ec91f820ec46888fb11bdd))))) (q (q (q (q (ReplayFast.packedGroup 6 0x34542d08d691a063d447418ec11322353c68b8e8919621f0470d88eb1b7e35bc6d74f139d922e146958af11e860fec5f38f370ee612a478d8f13146a0ec46888d150b4235a46818f79052608d487990fa9ef32fec4638ddd15463dda578ca891d922e14695838917ce1b947cb8cf7189a222c79d8b27168a297451a83b11a2234542d08d69143a2abc3db84591a3215947558af117f62e7c5258ce2a1ff43fc7154be7970a3b246958be70712186446382c3170d2f9e7a18be715e328d41d88d1111b2400467c886f126a3f9a5f3cbe7170a0e246438a5d143a3a1c5fd82c31c892f9e5c28a89168a0e2452e8a350762344468a85a11d9234ac50e8be317de301467b8be718ee18647a18aaf0f6e11647c28d291a32220c2b288d91ce63aac5788c2d192224d467d8a4b1ef12f9e60282c31d922e146958cf717de2fa45f38be517c6320c5448b27168a0e246438a5d146a0ec46888d150b4235a450e8b8719123a1c54d88c71e8611647c28f871a3215946df8e4318d214d412488471d822d7409d83111c5629d479c8f7d1f120c2c7374c69932228546da8c689c871edc7218b5d062238a2721ca350762344468a85a11ad2264480d9003142a1f047c08c691c360c9c68f87d90d42390a616d003154a2a9c49a8ae49d570c9c57e8df89b7f319478c8f54964f2c9c54482c31d922e146958dbf1d5618642328f43185a2c345d24b2795122cf45938ffd1d1228d41d8846516462c42755cb851d9234ac75586191e862a242328c2d170a3b246958eab0c323d0c1c48a35076234445c78a451a9237d48008cf920ed2e3e51a83b11a2234542d08d691a3e41da586ca350762344468a85a11ad22ff468f907696233b245c28d2b0c323d0c2328a3507623ff47448daf107e0e2452e8d111a2a16846b48a1d155e3e1450a8c69185a33e46618cbd148a35246fa8d9a9d572a247648b851a560e245aa8b87118e3d0c6df88d920052c9e5c28a5d1e5a0e245aa8dbf200628d41d88d111a2a16846b48d031a2e3b246958ec11b8631645938f370ee623647a183fb153a377449c860d1d552c9e5c28a5d1e5a0e245aa8dbf20063b2469582c3170e231c46c8f429b7f297479683891b7e2c9c1c486e51f2e2c42593cb27153230145884b27970a3b245f68b2714be40a2593cafd167a0e245c28a5d1e5a3b246958cf7058631341938b87164e333c46386c31e8611647c94f9794f23e5a588cdbf07123b245c28d2b19ee313459e8afd064e2c9c61e8ccf0d863e4c17f8d889b7f297451a83b11a2234542d08d691e5a0e244c889ed0a1636fc68f8f5316aa40f48004dbf948a2ff47b8813b1e763b844458be915312c9e4c8850b170a297479682c31d9234ac50e8c89155e2e1c7a1888b07f63cf47144b55990e2e1452e8a1d21aa3a1c6bc4b5b986e2bf459e8327189a333c3618f9305fe3622801ca3507623444800904d20052a6672f8a991c612d764f6850b1dc12e9652e8f2d146a0ec46888d150b4235a444584a91e763c6c86a8ba51a3e3d4c81e9000985b2bf460b8b8514ba28745578b3d187a30b47448f29926a21bc6964c2d988a28d41d88daf189e20fc6098f831f0a3e1c6168acf10de24d45728ac515823ca283bc86f126a3f9a6facb851d9234ac30c88d91e853e5e60281971f2d2f26602835b1f2d277651a83b11a2230ec61f90011ea540f62b38da69abf04ac8254e119abe38427d8d03d1f6134b681e8d2c9f9740f47e5504da07a4132800d03d20012bae81e8aeaa1a340f486850e5a07a4392840d03d21013efe81e8fbea04740f4811501ba07a406a80bd03d202d36a66d48e109e3f40f478f4f439e86384268ad03d1a293a7e81e8e9e9daf40f476b4f2ba07a3caa748d03d1d2133de67b8e10981f40f46074df3a07a37ca767d03d1d9d356681e8d5899eb40f467a4d57946a0ec4321812b1aad3a367088ec9170a34ac632835b1cae3a3467b49e19826409c03888631cad400e67c900318d134665a28f929cd732f467c8cea978729c45c34b0b9d922e143fc90289af31ebc79b813514ba370c5fd8b871cbe300c1618d789ddf1b0472d4ef791fe36226d2cb450c0636926d0cee91c8a24c47cd4d1b970a297468d8a1c9eb340f451a83b11a2234542d08d69193a43447a78d0f0ab6347a6a4cc9117ee3dc25eaccf91e3b400c7f34cd198323342845d08b1ced41ce5a18c4920e533463598cd113cf2b2c5678ed49e2f3bb45fa8a5d1b8600d42098e4517b6300c6f48d7893bf40f44ef8a47146a0ec46888d150b4235a46818f171e36385481c89e71d753e3e5a18b8d1a393c2681e8f0898d33d3c7f38c9d2129277e81e8a350762344468a85a11ad2340c22f89f587c63aea709c3272051275e5238c911fe52f1e2af8cb09de32b745ce8ba89d6b0a4c81c4ffda07a276c66590d11ff93c2656b8ad51e11285681e8add15b63c2268dc7011a353f665c28a5d143a02247ec4a6d8df61d846754f1989c62e1452e8a1d1b92366419387f918fe40f470889b5170a28d41d88d111a2a16846b48d031ea23a0c7648d2b1d823c6481e8a35076234442858d0f1ab2438278cc9911a9e345c6618d0f19622ff43e086a11efa3c6453683ab1c5a18647a18a1511b2349c75a8cf8a18332448604ef39b9231247ab4a359d9228d263acbcb046a410a51acb851b86) (ReplayFast.packedGroup 6 0x4d47758f1b170a3b246958f43198e31342ba82c31c1231ec5128a18998f2e1476490289f9f3cb45478fcf198e300c8408db9038e3d026dcc9ed05c636e45358a35076234447448d0f1b5e0e8c4ac8b0b19223b245c28d2b14b636b467b8beb16762e3447f8dcc94d735648688cbd19f2071c6768a771ba1420642b89fb192228d41d88d111a2a16846b48d031ea23a0c76089911a9e32c415e90810f5e3cdc09a8eeb17f63b0c5238bff071235e472283e914d629cc20981cf1f2a28bc77489f30b1e17bc73850819a1e420457e8b8514ba28745578b0b1f3e0b1467389d4a10336b46614e7b9ac2138c5c28a5d143a36647648d2b1e863b0c76e8edf1d82370c7738e7b15122c9c8408da1192236b26d0cda117de313467b8ee513de2f2c1ad8ee09dcb264477289bb21262f3482a4da1a1022a247888459180939ee5c28a5d143a370c7968a8f0bc63f3a6e6cd891b9939e673c8af51cf52fae5858b8514ba28745578a350762344468a85a11ad2330c57e8f9f058a339c4ea4a17992236b250cc57515122e1452e8a1d155e291c3db84591a320c7c36f8a691ce631dc5aa505589ce31c473f4e97967a2e1452e8a1d155e3aac74b4c05967a2e1452e8a1d155e3e4c2b28c0520aa3a5e5c28ec9205130164f78a350762344468a85a11ad2330c4c88bcb18b23ac2840cb8515122cf45938a5d143a2abc6488a35076234447648d2b18f21cbc8408bef180a3e4c7c18cf70aca36b482a8f53197a35647448d0f1b5e2c2c74b5081970a297450e8aaf15122cf463c872f164e3b945528aa7210226445e98a19142e04143d78f3705c636e478d813517f63b0c5ff8a35076234445f58da11f3631fc4988e2f18ee32045c28ec9189a40a2640cf930dbe15947658c811c1231ec739848b12b21b8c6878d451ad62e047df4e9791fe3d5a82ac7b71d5542065078a350762420457290551d113b965c28a5d143a2abc51a83b11a223ff47448d0f1aa636ba6b0c4e3170a297450e8d9917f63b0c5238ec11b86358486a8f7510ae2a3c7738a7b1806285c7724a29946a0ec45c28a5d143a138c5f78c4b188e36bc647841d1dc92e0e5c28a5d143a0a7411c8d7c9e7b0b4c7648b851c7e31248144ec39d86346c6e48b8514ba28d41d88d111a2a16846b48d031e7a2ec45238c9117fe28747608dc309c62e0c5148bf71d2e041442b8f2d21f63a9c64789ed14f63c544b28f6e9d2f2e0c5fb849f148e31647b54ec3970a297424f8a47143a138c6cc8e8717f631647ba4b83970a297451a83b11a2234542d08d691a063cf44c78a47143a31645c18ec3020a215c6ae90fb19d63aec7d68cf91a3e32f461e8d591d2e343a761cec9170a34ac62c8ec31e863cf424f8a47146a0ec46888d150b4235a47b58d6117da42ec6758d1f15fa3c4c81450bb85a62e1452e8a1d142242ec51a83b11a2234542d08ec919b542ee6be8c47167a38fc85d851297073b245c28d2b18b23b0c7a18f3d1706284451a83b11a2234542d08d691a0633062ef89351e1d2e0e51a83b11a2234542d08d691a063e9c2ef8dd09d872e1452e8a350762344468a85a11ad2340c79e8bb1093e291c50e8ec11b86411c75a8f751ee628345f181051d8535865c28a5d143a138c6cc8e871ac12a5e57e8d5b199d3cf679e8a97170a297450e8f3d1d0e2e0c8238c870b72127c5238c9117ee31646918f6b198229ec2f18f6f145227bc4fe8a4717fe28d41d88d111a2a16846b48d031ea23a0c760818712ca32c478a8bcb1d612a5e5c28a5d143a3a1c7648d2b208e3d0c644902921562cec6e486c119b22a5c51a83b11a2234542d08afd10de332254bc7b71bf12bc65c28a350762344468a85a11ad23b244c88cc315fa40a4789c2d30f6e40ea6c7cc4105a63b245c28b010e8240ec8144f3d893e31645238b8514ba28742718f751ee6334c0828f2d191d3cfe52e8dc3127208d45844f41970a0e242718a5d143a2f9c7968c8f14f6142c7a08f3f1e7a27b46c78ec9170a34ac2858bc31e863c4c1c4850b1e7a2bc45388e1895e33b245c28d2b0a162f0c7a18a5d143a2f9c6ae8a3515e2007c6de81f109c63cb46478a970bc631e41c48a7b1806385c67b8b4318ee36e479e89ed139e0ec47608dc31b7e33745e28d6b17c2375c1e084a91df23c6c50890c9185936fe7648b851a560e242718a5d143a2f9c7968c8f1806142c54b85e317863d0c4e78ec11b8636fc5fd8e4507823be450885df146a0ec46888d150b4235a468189351e1d36fe7648b851a56138c52e8a1d17ce3cb4647850b146a0ec42f18bc31e86344468a85a11ad2340c6df8ad31fde122c6e84dbf9d922e14695850b17863d0c52e8a1d17ce357451a8af1003e36f40f8838909c63cb46478a7b1806385c67b8b4318ee3cf470c8b8514ba28745f38c791aba28d41d8859d185a35aa789ce891e51363e2648d8f0b3a38626a4ca4b1a9130b639b8b8514ba287455787b71ce616142508cd9185a2bfc73e4af18712142c79e8e289787138c5c28a5d143a2f9c7968c8f180629ec1c4899b0c320fec31f8ee506221b945e18e1a97cf0e245c28ec91a562f9c4458f3d15e23d0c30c83fb1e2636fc7ec90031322142c7144dbf9d922e146958af11e860fec30c8a8907122f9c3728f9719ee222c79e8b271b7e142c7144dbf989a2d1451a83b11a22)) (q (ReplayFast.packedGroup 6 0x4ec6b08c392002366c6198c3d19e636c47a94d61970a29747968ec91a5635847a1898f02762c9c6d68edb9e7e28d41d88d111c96343c76d8fd92002413467c8ed91ba207dc1638fe69db72c2c79f8a350762344468a85a11ad23b6c64e904d1e9e3c6c68f4edb9616392c7448b3d1e7e28d41d88d111db6400469f8cf913dd3b6679f9003132227b451a83b11a22400467c8a49118229b470e4edb961628d41d88d111a2a16846b48f1b1a3e40f24f7c43100ca37446b58a6d17013c6e57f89d519ce0b147cf4ec3997a33e481e4e4b970a3cfc7648d591ffa33d47ec8e4a9ac32e1479f8a5d143a3b245578d611ab23ff467a8e4b027629145fe8f709c9729f45ad90289ac304ec52e8f2d164e3cfc51a83b11a2234546878d611d0e36c461c8d9b1c9535865c28a5d1e5a2c9c51a83b11a22343c4ac8b0b143a2abc59e8d6111b234fa743cc25170a256452e8a1d155e2cf479f8a350762344461c90011ea63a5c2b284591f2534fe79f8a350762344480190011ea62bf469f4d61827636b283cc79d0e5a34b2510cd0f1ea6356465e4e219c42288471b4f3f9e7e41e46b08d1b1b922e1452e8a1d1d0e411c7618bb1146a0ec47608dc309c63c6c4f78f1b013204d477590791ac2346c6e48b8514ba287474390471d863b6c76c8a471d9234ac7608dc310ae0a4c5478e870526215c508809920f2358468d8dc9170a297450e9047146a0ec46888d150b4235a46818a891fee183459e8c771c3e377c63785751c1232146d186c10a2633648338df916020f747874a8f9aba2a3c53d909d174e2fbc6048cf7167634c422b828b144a31ac5188d611d0e31bc1fd8ff91a36372451a85650a2639e45b787371b4601446bd4a319c4231dc5188c651882412a518c4c914620db4537868e9a6341e46b08d1b1b922e1452e8a1d1d0e411c70f8e3518de0fec63b8ff90aca144c6988e7893df3b9c4f782351dc62ab45f48bcb174e353c6208c8f1d12311c6d7812b1c7e144c30890669e7f2e1452e8a1d1d0e411c7618bb11d82370c75a8f3f1dcd3fe659d8d611b9228d41d88d8920e601c47fc50799ac2346c6e48b8514ba287474390471d862ec47608dc309c631e431f87cf1272323c7738c4720ce3ad414990790a2631dc6208e3e9ac32e1452e8a1d1d0e411c7618bb11d82370c2718d991ac23c6c50b8ee710ae2e2c31f8a8f0c1a2b3a5c5ce87170a297450e904709c636645d88d6110ae3c6c76190350c1a2b3e2ba82c31c1140d65c28a5d143a370c7969035151d285e5c28a5d143a3a1c8238bb11ac23c6c2718d991d8628d41d88d111a2a16846b48dc3141e27bc49c8235155a3b8c5f48bd117962e9c4c88d4f191e2a3c7448c45167a2c9c50b8daf1a1e330c6278875161625c460b8afd187a3d743618d4d20463b543ee8acf17ae394c76887c502a62b045c54e8797622e1452e8a1d1d0e28a45788bcb1b923b245c28d2b1e862e0c4f78ec321a22bc47618ec9170a34ac7a18a2905a631047448aed179637245c189ef141e28d41d88d111a2a16846b48d031c7e144c50d8ee307c63cdc4378f0ea1a343446208f3d1b1e144c6e88a1b07c63b8a743ce871e69286e5c28a5d143a138c63c85e320ce323a578cec9170a34ac7a18b83176228d41d88d111a2a16846b48d031ea23a0c7608cb118822bc45fb89d694533b245c28d2b1e863b0c5d88a5d143a3b046e18ee7142228a46448e8714363b045d88a350762344468a85a11ad2340c7a88e831b1a3b045d88ec31b863b9c5088b85146a0ec46888d150b423b2486b8c41126a33ec57e8f13205136366588c4115e22fdc4eb4a299d822ec47618dc31dce3b245c28d2b1e863cd468d8dc91452363486b8c41217536367608bb11d86370c7738a1114352bb676e8edf146a0ec45c28a5d143a138c6258c471b5e323c542c011179e2a1279bcd1b170a3b245808741207640a250dcd1b146a0ec46888d150b4235a468189351b1e3c3a514cdc91a363b045d88ec31b863b9c5088a5d146a0ec46888d150b4235a46818f511d0626446a78cb11d1231045148b8514ba372450e8a1b1a362cf479b845915d93cde68d8991188e25642488ec1176228d41d88d111a2a16846b48d031ea23a0c6588dc90aca144c74b8e3f19862fb44eb4a1b943635f2514cd0f14523cb459e8c471e6e363415e8a11146a0ec46888d150b4235a46818c6f0dc61d046b58f0f112e277c1bf8e229b1b36347878b0105a63f92514cc41170a353c7448ec314ba28742718d7d191e29ec51482d30f6e39ea6c6c857148e27a4124845f19da36347b94e7b9b92346c7648b851c7e1b047988cd9110639e45b99029167640747794f37a02e0a347c14bb1946a0ec46888d150b4235a468189fd17613cd62718b8514ba28746cc8ec31b86358409a87af1e363c447758f351e6e39ec53d8a8f020a285c2ba82c31c122e1452e8a7b1d9234ac7618dc3151e15d40828a331e86291c51a83b11a2234542d08d691a063d447418ec11f9e3b0c6e18a5d151e0b0c2ba8105164e2fec52383d9144a073c5348b551c8a301c62b8e669f9f3b9c7e784e3170a297450e8a7b191e3b246958a7919ee313451e8ec3179630140788ee0980b11646024fcf99620df40104e7b9ac20b8c78d84e3170a297450e8d991d9234ac7a18ec31b8639ec7e78a8910ae) (ReplayFast.packedGroup 6 0x30f47ec8ccf1a9a339c00682c51ece2dd473c4ba7993a138c5c28a5d143a36646618b27191e18fc601899b174e422c4c78f3f146a0ec46889079132227b462c863d17462f2c6ea5079a0023b6467c8dd103ee0b1c7f35051a11604ec2718b8514ba28746d68d9899f72e1452e8a1d155e330c7648afd1dbe30f46678ce7058a40a459d87b71d553b7e7648b851c252a160388f8e9dbb3b7476f8a84a117138c5c28a5d143a36648458cfb1d922e1469584e314ba28746cc8b27191e330c4c890511e8627b479f8a350762344483c8cc313222e545c284e314ba28746cc8b27191e29ec0f48bc91d9234ac67b8f3b19862c2c59d8991154e2a9479f8bb1146a0ec46888d151d82370c5e88bcb1dce28446008ca90c7a3a52600cd9b19ea3f4c7448daf11fe2e347ab890b21a53cee6618157170a26445ca84e314ba28746cc8b27191e29ec0f48bc91b5a3cec4458ec91a5633dc5fe8bd3180630045d88a3507623ba47c584131e2e38c44cd8c771e86256469b8daf1d123ca283cd079198626445c284e314ba28746cc8b27191e3b2469590511e862f2c46c8f3f146a0ec46888d151b3624d47e950799dc2142c68788d919e933ee4438daca117330c4c88f3f176228d41d88d111a2a16847608dc321162f2c7738a1119f63b245c28d2b09c6297450e8d99164e323c8288f43198626448458bcf146a0ec47608bb11b862f2c7738a1120f23a246d78201154e2a9457e88a3187a3fec1c48f9719ee0c9c84d86c31a9a3b346508ed10fba03ac6394cfb9ea633ec31e9000a0f33cfc83c8cf4a117330c4c889ed146a0ec46888b951dc2142c7fd8157114628827fdcb8514ba28747648d2b09c636645938c8f20a23d0c8148a3507623fec79f908b1ab23b0c67a508b9a223a246878daf12b234da7fece3114e238aa828ca7b20a1330e2718b8514ba28746cc8b271e7e28d41d88d111a2a16846b48ec92006330c7ec8aff170a297450e8d7d186e3ff458a8b3b064e422c59d8c171fb22bfc5818cd91c9e2aa2845c00d1ece2dd48458aff16ea22f473b8d9f10da0d341764ffd9d922e148144cc3998640a45c28f3f20063ff42718a5d143a2c9c6478a35076234447648d2b1b5a371c3b9805b16ee2c2c68788d91e86316431f899b07f62efa5bbcb8514ba28745938d7d1676306479f90031fb22bfc5818ca9001a2ddc61290fd1bf20b142b28f0b12ea362287ecc1902b60f9487e4ca9967630647ec8aff160633645548f0382b637e25bbcf3f20063f6457f8b031ffa3a2451a83b11a2234542d08d691a063d9c5bb8b750fc2316473b82c503ea3c0c7848f0b1952416c0ad8ac7052a374456189d1170235aa727c15b1d552c9e79f8a5d146a0ec46888f2d164e393c0f48e4b1a1e308c5758b8514ba3cb45938a350762344472781e91c96343c6118a33131e31fc79f8ec91a56404c7908e971fb22d6a74bd04d1ba23b647a189591d2e36942b24f2194ba3cb45938a350762344472781e91c96343c6118f3f1ea632348004aeb991a400a809ca350762344472781e91e7e404c5c28a5d1e5a2c9c51a83b11a22393c0f48e4b1a1e10c44c889ed1d1228cc2358c7f1e7e2ec47648d2b1d82370c2718aeb18b23c846d78f43179e231c426848d17823fdc21f806d1baa3be2809cf5320264002611cb851d9240a2809cb85024602d48094a339c9e07a463f8b8514ba3cb45938b3d1e7e28d41d88d111d9234ac76f8a331e86308c7258e891a1e373c5c28a5d1e5a2c9c51a83b11a22393c0f48e4b1a1e3b2464690289b9f400c80089911ea62f0457e8ccf1b5e1b0c6278ef72051308e5c28a5d1e5a3b2472781e9164e28d41d88d11184630dc7a98cbd1ab2343c64690289847393c0f48f3f146a0ec46889001187a3d4a575c4c115fa2cf45a88b4f1d923b6c66b834f19ce3bf41628aeb1bfe0ae40888f629db72adc5464a339c9e07a479f8a35076234445198c39200230f47a94a33970a297450e8aaf1c9e07a463f8f2d164e2cf451a83b11a22392c687895911b234fa727cb8514ba3cb45938b3d1e7e28d41d88d111d9234ac7278a7919ee28cc8018cf51d12343c5858edb1846380c6e74edb946a0ec46888b851e7e29745198d151b363cb45938ec91a5604ec4c78dad14fa3b6c09d8dad170a29747968b27146a0ec46888f3f146633d46878b0b167a287455789591d0e34fa76dcf43187a3b6a519cb851fb229747968e4f14f20b0c2ba8ec91a5633dc51e8a3914662c9c51a83b11a22323414b8d0f1ab2353c7fe8cbd16b63d4c6d684f9110e04ec79d8eeb1116008454f8dd71dc1393e5c28a5d1e5a2c9c51a83b11a223b247278d611a9e343c64690289ac335847648b851a562f2467b8e4f191a29747968e4f164e28d41d88d111a1e356465e8cf920793d567aa886c9c9f35845c28a5d1e5a2c9c59e8f3f146a0ec46888ec91a56400c67a89911d12343c5858c23179233dc7018dcf9e86313458587a11b9d380e4c88edf146a0ec45e08daf189e055c43a88ff1c060c4c0608e4f157a428a611cbed184a308c5c28a5d1e5a2c9c51a83b11a223cfc67a8d0f1616400c4c889ed1d1234546cd9001167a3b246958c33187a33cc7a9893111aa36c44438f3b1dda222c6f48bdb17b22a647228c77118e3d0c5ca8ee11b5e20fc7464d619e7e28d41d88d111a2a))) (q (q (ReplayFast.packedGroup 6 0x34542d08d691a063302598ce891ab232f467c89351bc533064378cc09f03142c5a88b57209e0d440698c7705a641641c48f8117d22f847fe4f8196a22d5c838904e9b232d445ab8dbb209d421e5a88b5720b236448435097918e266c84b49dd96a62d6484bcc93191d379e7a18da9162e34aa5cacc49187e3eac4cf8ccf0d86346617f8d189aaf330c4b08d0116fa435464950df9a2a16825a7cb4f16ae325a615cd391a293c9e59f86571bf14076441901c99d333a450e49f793ee2872796ca5d1e59417e52e905ea10f421c50e503794ba40da863d0c714392c1e5838a1c9f6b29747da5059a0b22872557caaf14392e2652e8b88a08f411c50e502d94ba40b264bca5d192d359e6b38a1c991f323c50e4d0194ba34026aecd5d14393ede7db8a1c9b33366450e4b7d94ba2df2837d06f19e92d166238b4508b23e0a763cbfb149e3dd27fbc60d1fee1f3c71d4caf8bc6410660190409d7f1f041be8ebe9cd32b247694e9b982e2be474d4ae1a03e39a45704a7b943a27b45e989cd12c2138c6478a7b21c5287652e86a31439413e52e904ea1cf27a48734e1d93d2230470e4ff394923fca6d9c4e71b7938364608e0c9cbb01c472e4f2399ce2752834c0711b11287e50f8f749de731040958e3e9f5332c47d88fe0943f287c7b64d3f998a2ea2801c4b51cb13cfe08e8e52993f38fc64f8e5697bf29344608bde95eb3d3c64e8f1da12a3c7259ec9e9049236726bec9e90ec2439a5fcccc312c22fe27e8ccf9198605046b48fd09edf330c0a08a4517fa3dba7dccb37205133a6044816119d12b0656e8adb181d2b165628ac11da5341e52d8aa1162e297458c8fb91a0d43f657f8f3d8ff237e2593cb271a413a565528aa71d292c9e6d68d0893e32fec0118a64a17b2d043db8f9321792c6658c8a8794b62a827c9cc4d08b23e4a6fbca5b1541272e4e58f4f193a349a5ccc99115ba2b6c5cc4d639e9e29dc6b1505795422c646838b1714ba27dc7e0901520ae3402550ca5d154237dc50e9029150e2a2c5a98b5919d13cbe3488aa114ba28748148b5316b2296c4fb8df6a1d3330c4b090e897e32fc40ed8f2e99872e1452e8a1d1986372468d89f119b22c9c79e851321fa35f459e906715ea2c9c79e851319862e1452e8a1d21fa35f48338f3f146a0ec4688900119f2400c4c8904d1a7e29147648d2b160237441ee84591bc63d0c37d8fa895eb16ac6fc50fd9e7e2c9c801899119ea27c466c8d3f148a2e146618d1b1b9228d41d88d111d9234ac87e8af51de634fc51a83b11a223cfc593904d200643f45808dd1132227b467a8e89198637242d68737193635ac68790691e4642b2779ce79027a0f946878ef31b6633da87ec9f119b22e146618d1b1b923b248148b3f18923d5c6b9c3e51bf12c9e6618c3b170a2bfc4f88cd91a36372452e8a1d164e001c6b98f6721fa32bc6be4b27998630ec5c28aff13e2336468d8dc91d92297450e8b271afa3b1c7208c4920512c9e6618c3b164e3c9c4f84b2795fe27c466c8cc31a36372459f8df893e334fc5228b851986346c6e48a5d146a0ec46888d150b4235a46818ec91a56287400686c113e21b0469f8cc31e7e28d41d88d1118de2c9c360800d170a330c68d8dc914ba28745818aff18763d9c87e8d7d16ea2dc47208b3f02b630ac86f8e76964f400c67a89911d1231045938c771aae190c0958d0f1b5e156c5ca49f19e7a2c0c57f8c3b11b23d9c7a18c5915de369c67c90fd1afa2dd45b888bd1cf2390459f82c518563c2c4f88ac9158e3c3c6f388c11e46387279ecd3f170a330c68d8dc91e7e28d41d88d111d9234ac8018cf513223a246208f3d164e3d0c63b8d570c8604ac6878daf0ab60fec5cacb95212d34fe79f8a350762344468a85a11ad2340c69f89dd209a159c31e905a93bb330c4ee90fd1f021b0c2d5906693bb330c79f89dd170a346c6e48a5d143a35f459884e3170a297450e8c8f19863cfc51a83b11d9234ac76e8c7709c62e1452e8a1d191e04f46618bb1146a0ec46888ec91a563b046e18ec31ab23a2468787b70cae0c547a18dd11ad618fc4f48a491d6e263c8589091107601446de4edda00633d44c88e8905a604ac7a18daf1dba263c76c86571ba12cc659386c1000e353466c8d731f022bfc6578f669a7f330c68d8dc91a7e353466c8f8115fe2cfc6fc4d3f99863cfc4ee8d1b1b9234fc5c28a5d143a00345988d7d19863cfc4ee86c1164e346c6e48a350762344468a85a11ad22bfc7b387e116ea369c73c8d1f058a339c3b78f5c9a7f2cfc69f4b3199863cfc4ee8d1b1b922cf487e8d3e9e4f2bfc6618b3d1a36372466c8f271cee311c5a785ab062a419c7b1851316623902657cb75195d3e066618f3f13ba372451a83b11a22400c8008a3b1ea543f65c28ec92052330c6238b3d1b9243f42b2906705fe362287eccc3188e2cf457f8b031b9243f47c04ec7970a330c68d8dc91d922dbc8148b3b1ced2c9e5c28cc31a3637247648e3f189240a2661cf3f198635647618cf49987330c4c884e3170a297450e8d99164e323c6018a7b146a0ec46888ec91a563b1c8288f3f146a0ec46888cfb1ea623648004ec79e8618fc4cd8ec7174e31bc7a0813d1a1d2e9e8288cc3170a297450e84e31b322c9c6be8f3f146a0ec46888d150b4235a45d38f4f19f2347c8008afd1dbe) (ReplayFast.packedGroup 6 0x425c7d4903ca12f3ea458c83b11a22345484b8fa91e9e32745a88b57209e05045288dd103ee0b1c7f3509794fa366c6478b190762344468a85a11ad22e7a647cc87210e2d445ab904f12c243545238c93143e323c6578cea9ab72d445ab904f06a2356c7089097170e40247838e5f17ea2ff458fcfa91ca22c641d88d11163e3ea47a78c9d1e3a2c641d88d111a2a3bf457e8cb519e640f46cd4efd9f522c641d88d111a2a29f481e8d9a963f343c81e8cf4a18f3ea47a78c9d1e3a33cc53e81751aa9356e49a8fa910de3f9a783cc8716a22d5c827835117f6421c72f4fa996320ec46888d150b4235a46da8cf91f522c641d88d111a2a16847838cd51ca232f46ac8d0f15fa356c863900116062d445ab905912e230f460b8b1f027a150459f8f5d1e361b0c1a78ce712fe3e447698efd08460b1470889751bfe37b476a4fa996320ec46888cf91a2a16846b48d1f1f522c641d88d111a2a16846b48d1f19f22d445ab904f02823f446708c331ca22c641d88d11197a3564687879905f6055c7448ac1148a2d445ab904f02822d245a38b1f18b63da47bd8f6f1e4a31fc7779058958313e46198a4516320ec46888d150b4235a46818b5116ae413c0a086e7169a2d245a38f7b1ede31fc82c8e5b0d82001c2898ac1202e3c046508f0f20b6398c4f487fb200636bc7ed88d91fc238444608d9c99c333848004fa99fa232f46ac8fa91fea316c6198e5116320ec46888d0f18be001c5ea4ff59f522c641d88d1120022d445ab8c5b209e05047fa4ded9c0204447b150c796a22d5c8278961210e4042783ce5116320ec46888cbd1ab2343c7838afd1ab53c1e7288b190762344465e8d591a1e25c461e8b5116ae416457e8cb51e0e394458c83b11a2232f46ac8d0f196a21bc8638d150b4235a468189351e1e37b446c90009e0f384476acc1716320ec46888b5116ae413c4b08b4d168e41246478c9321aa40045818541167e3d743618ed5158a2b2c7674cb5987a05d48478cb51aa9431e7288b190762344465e8d591a1e2d445ab904f12c22bec6ad82592002291c62c90c69ab725c461e8b49168e190c4288e5b1ab63d725eaca4516a22d5c827814116922d1c7bd8f6f18fe41643218e5a98bf30cc5a68b49163e3c047828f69154a2a9c3328c5f0b8a18f45724fa996a22d5c82781411f5230cc7288b190762344465e8d591a1e190c5ea8c33197a35645a68b490d82001c2898d331e023c1c6508b971aaa398c560901718aa3d9412c8b190762344468a85a11ad2340c82d8e511a1e3a245a88b57209e05043738f0f13d241745a58ad917c231fc0b98e491c9a319c6328ea31fc2157c7524b4b96a22d5c82786e716320ec47448e511a22343c4f4905d02822d2c7f99099203631fc7ed8e4d05fe36027b2cac116ae3d927d4cdad20b12f565a48b471cb602446f24c7d96a22d5c8278f4f19d6327411a8d2713d631f26aacb4d169219947315003968e2d2c8018d54a0132d5c5a88c032012323a84bcb5716a2425a728ce5117aa3ea458c83b11ab23a246d78b5116ae3e047088a2320b231045a48b47182604ac72a8e59012237925ead07b197a42545ea4e59968e2d2c2898ca11aaa0bfc72c4e519ca22d445ab8f811c22288c82c8bb71f522c641d88c7f0ab63d4c65e8d5919ba3a22728cb5116ae3e047088a2320b22edc58c83b11a22264468a85a11ad20fec82786e71ca242d47a98d1f197a3d3c6ac8c9d1d12429437b8dbb1ba233ac85f8a111b4e4002852cc7716a22d5c7c08e11144641646208fa916320ec45a38b4b1b5e42946098e3b02d139465a88b571f0238444c8850b07f6413c0698e2899bb36bc76ecc131cab31045a48b47169604ac72d8e3b0a2542d62858b5116ae413c069814120562f847be8a751c3138ee6508d5505fe3962511cb5116ae413c1a890490c32323c649838914452ede0e98f811c222bf44518c3d13223ea41fd8b5116ae413c47b8b1907622d245a38f5d1a9a1b0472d8e4118ee01440958c89176e36bc7448d59197a33e41848cf518ea33ac22b82931c753ea64758f811c2214e45a88b57209e0fec0698fa916a22d5c7ed904e9f533ea43e08e2696633f6c87d4f8196320ec45a88b57209e034c7c08b3118ee0b4c100905907123ea44e587c119f232f46ac8e891b5e23ac7154b318bbe3e04598899116320ec46888d150b4235a46818f511d062e746f688d9216936461c4835101a623ac60384651ff932661c48bfd0d423df27d4cb190762344468a85a11ad2340c7a88e831322345c7d450b596320ec46889001209a33e46934ded96a22d5c82c904f12c2421c4fa4b9d932237445cc8bb51e1e2e7456b8dec93eb2fec5278ec7143e27d250acf09142a3c3c85a8ec696633e0462085df16922d1c598899116320ec46888b5116ae413c37386c1000e144c80b8ac12036326468a85a11ad2340c7878b3d1b692cc672d80911bc93e065a88b57209e41c47c08b1907622d445ab8bd1179e2cc482c8d911d1236bc5a38b4b1caa31045a48b471dba043a72ac5311ca93b767988e5b012237926c8cd911ab232f467c89351bc52cc66c88b3117c2142c5a88b57209e0e241a88be901a63ff400f8bcf1f022c641d88b49169636bc6de8edd0492337470c8d6b18ce29c41ca8dd71ca2322469283bb20493b7658c83b11a22)) (q (ReplayFast.packedGroup 6 0x37fc5cf8b6b182e13046ae904f19fe29b46e88ac71db6316466b8dc3145a3dfa5e1ccc321c129b65368a4f1b85349e2718ca71a3636647ec8c891d922e146958aaf1e8628d41d88d11027a195c6938657027a138c6538d1b1b323f646448ec9170a34ac5578f43146a0ec46888d150b4235a46818f511d0635646cd8d0f17860e2430c850b1af226444fa8b9c9a4f41ec65e8dd119f229b46938bd317fe329c68d8ec9170a34ac5578f430a162f0a5ffcd0f19ea2ffc5fd8a4f1fe23dd2653cb511d922e146958aaf1e8628d41d88d111a2a16846b48cc318ba365487182c5167e340c7a88e8317623b0465390351d922e146958aaf1e86317451a83b11a223b7c78c8a20a06b37e473b85ab07ca36d46788b9f13962bd465e8cb11ab2343c2858bc31fd23eac3618e9f20ce25148274aaf946a0ec46888d150b4235a46618c5d1b2a438c1628b3f155e1edc6fc8edf173d317651a83b11a22330c7648b851a56317481a8f43155e33c465e8d591ca228d41d88d111a2a16846b48cc31b6a33c465e855b218240f46cd4e519a1e329c57f8e50a06b40d487182c519862cfc51a83b11a2234542d08d691a063d447418bb11d8236d467889cb1e9e32f46588c9d1ab2372451a83b11a2234542d08d69198636d47a78c9d1a063d447418ec11762272c6588cf114822c0457f8dd1200213145ee4dc9994e343c2858bc31b9237e432b8c911ba13c666e48cc31d922e146958bc3032e3c6467b4c91949a29b45ee4ca7a1c60b1459f8b0b027a37e25eecbdd1c3940d651a83b11a22330c2718d1b1fb236640f48cf1218240027f8c49f1fe2370c81a4ff1893e04d46618ec11fe1438e51a83b11a2234542d08d691986438c6da8af4a1c728d41d88d111a2a16846b48cc321c636546738b9f1dbe30f466750e3a1c626446538c9117c22f2c6fe8ae518ba28d41d88d111eb228d41d88d11198629345ee8d491a1e156c86589d31ee135266618bdd1d922e146958d5919ea32f485f8cf91e8624d46f14f599ba241347ac8d489923438c6538ae5132232444f68a350762344467a904d1a1e142c2ad8ee102760c446fe8eb895cb2a9c552863d0ace2b9275ccdd10492293470c8a751ef537f632b86f71bf9394651a83b11a2234542d08d69198633c45cf90011923324458c50e3a1c6330c09e8ca7146a0ec46888d150b4235a40ab8dfd1ba232746da8f4e9bfb28d41d88d111a2a16846b48cc3158e2c046fe82c71ca1438e661813d1616264451a83b11a2234542d08d691d922e1469584e321c636d4678900117fe293c75c8f4314da411c6e18d5d1e5a326c53d8ec71b313ae65538aa5126a21bc57250e3998628d41d88d111a2a16846b48db52079370e4f68bb11d82370c82390e3121e14d475c8bcb1baa3ac404c8f111f453ae675c8ef90c1a11bc70f90b91ee5438e8238bff13da2f4c6618ec121c63dcc7ba846f17c23aa449c8eaf1d663e6451f4eb9826a04047d1ce1f15463dca754c9ed17a6330c5d88ec11b863be47548fa31d712f0e2718bc31b313ea652d8aa09ca311c46da8fe696332fdc5258ce296af1a842ad8f7c97e3293c5f85053979e27948294b5196a22d5c82786e716320ec47288fa91e9e327478e909720b2310455e8b4d02ae228c37b8ab31a8a29f46e88d551f523d3c64e8f1d169a1bdc6e88abd114629f45268e5102ae35145a88b57212e4164693904f02822c641d88bf31ee231fc76e90ce9aab33cc6aa8d8303422d2409582d31b5e38445958bdf19d52d367d48f4f193a349c58c83b116a22d5c8278b4d1822304c7f38de320fe37444378e11207a2cac685906ea0ff3ea45a68c1103ee3f9a685cb5116ae31d48274b4d96a22d5c84b90591f523d3c64e8e5116320ec48278b4d0c8604ac1698d451c2236bc6858b5116ae425c82c8b4d05a6384455e8cbd18823ea47a78c9d1e3a413c3738c43141e33ac1638b471ea6305c57e81d320fe35347f44d0b9fce378c59581f71ba12d1e5ef8dd0969b2af45a88b57212e41646208fa91e9e327478e904f0dce2d345a38b49000e342c72984b91fce361c62182c7126a3c346e88e11182e2f7c53e4b4996a22d5c84b905918822d245a38e5b0122379255ecb5116ae425c82c8c411f523d3c64e8f1d1ca22c641d88d1116922d1c6ac8d0f0c86055c1b98e5b0d82001c6998d0b157a2c641d88d111a2a3ea46ac903d1b363a246088c131fce36bc508886f18fa384255ece53157a04f47245097a12e3ea47a78c9d218e2c7c0f48f53190e2c641d88d1116a22d5c827896118b240f416390011ba2421c76350c79ca22c641d88d11218e343c7d48f4f193a3c744518afd187a2c7c63f8f5d1a9a40f467382c5059e321c5ab8b511f3e39d449a886f1fcd425e62c8fa91e9e32746938b5116ae413c7f38de310de2f2c8218e10a18f3ea47a78c9d1e3a228c57e8c3d163e31fc7ae903d069e360c62e8c8716a22d5c82789611ab2431c67a90872022438258fcfa9207a2c7c7d48f4f193a3c7484b88a315fa356c7288b19076234447448d0f0a822b8c67384231b652c7e58f8fa9210a323c67a50859f523d3c64e8f1d212e228c57e8d5b18ee394458c83b11a2243846ac8e891a1e1504571813d19ce108c8424db398ee0ec409e9085a10a39246d787891b65425e84b8b1f97f62fd45fe8b1ea12f) (ReplayFast.packedGroup 6 0x341a6f5cb3f027a3cbc6fc4c0f932201746f58c0ea1c7341c6ab8023169d2c667648b1896af3b245ab4bf1a1c62fc2829d05314692cc65988a349b23364451a4c999d9232624fad0e313e928568718a149aaf2d446ab50ff9d92317487f4ff7994e3fda710cca71c413a267448aaf15c133b67648b26943f438c50f4acd959a33b2873cacd21cd3afe75f8a34967b2b3459e50a7a14e28d2820d041146938365668e0c9c3b2b3470e4d1b9a3631747fe5011a1c640426decdbd1d113a167428a34a1272abc8494ad99d922b626b8d0e31ae1435687190d49d6b438c75a4b21994e2c8263acc751469417e5a8905ea0c7418c51a4bc1955e2f02513ca27146941168228a349b7736ec51a503796a240da64acc951469309e6138a3497432d445d04fa5a1c63e92866d0cd146942b676490aca05740ac51a50e596a2439285fcacd217d436e87190daa18b2b3486250cb959a432a83ecacd20f92c6e5668b1a9f5b2b347d64fb596a23ed2838d071146929768718a5d16114016566900497132d445c44bbba1c62eea832cacd20c941868719060a073438c81c5019a03228d2817cacd205d41268248a34a087410c51a4ca5994a28d269acd35146940b65a8902c945728ac59c813704ee32da64bcb51192d3a8e7518a349fb73f6c51a4fdf9fbe28d2756cead146936be6d78e889f5f2abc5298a5718ee04ac7d74d23a1c6348a750cb511d412d865a88b609d3f2d4474f4ed796a23b5a795cb511e5536b67648dac9bb3376451a4b85970a37a26b5cd6b1d113f2e6878fca9a032d446804fc5994e3f12762cec514692df65a88b7c9b572b346d54ce39d92338a528cec914a1299668d8a649baf346c6eb4d7f955e35fa672cec919c92a766538a9c9cff2abc73f4f7d9d923df27bdcec91ef53dde8718f769eeb438c7ba4f73a1c63dca732cacd1cc93dc67648f709edb438c7b64d959b2a13225c3cd1b170d38de6538e369c6b329c71a4e33955e38ca6fdcaaf1bf538c668d8e309c5b31747164e2b98ba38aa714cc5d1c51389e62e8e269c37317470d4e1998ba386270acacd1c29382e5668e0a9ab32d046964a0b9a6e282a696ca5b154132be5a88a35190e355c5a78023195d30965a88b3516763b5a6a0cf911a8138060138e01199e0b646128d889cbb32b46978e0189823802568cad11cb935d65578be317c235d2855c7d5215529f66cd8a7c99eb309c51a4d7d959a35f2744ce891f973f2c67a863d1f9633d42b38d2c9f973f2c6ac907b199a37445858cef21c6276c6658d591f9641ec7f18ba918b2351c8748cf3199a37445248b0b1cd63dac5fb8a7d02ea305c57e8e690d8632fa677cde3197a33e2666c1f719993ece00a8cad182e2cfc7098fb319dd377657f8b3f1bf22b941624b0b984e28d26a3cd5921c133361638d2c9e332d444ee8f191a5539ae42b8e6a9f6f438c7b58f7317f6359c7a183210a7a3eda760ceab20513f2e4c88fca9acf2d445be8d6716a22df45488ec120b1359e6b38b531a552d9660c8b3f188a31345b28afd064e3e147858975073238e25b2cec91a4242b46844f85989a347417f8f849a6f28045038fa695171fe45458ce91f822d44816901f20be341c6808bb319122cec6748a7f202a2d3c5b18c931a3a0b0c4f886031be527c668d861907122e1a601cd1b180627c2700ccd7157e3802610cafd064e2d0c60b82c50aca339c7ae8c21184a3c2c4ba8d88968f36d46754ce9962e3ea25b3caaf146a329c64488c1132227947638bc120922f0c5b38a8b1f86295467c8c77197a33a46cd90011be634e409e8b4702ae296469b8a7915412d9e51a8991191241247638b9b1a9640548108b6716ca2d8c6668d47149a324c0b0900f16162abc653899117822e6c46087611fee18346ee8c770d163f4c68a8df31a2234e40ab813d050232ec5c888630f122aaa7e9cd9b1fa63f6453e4b0b9b6a33aa5e1ca351a3641c430c8be917c229925a3c9910a160d6c6f98aa102ae04f443a8d36999b26445cd8ccd19d6058464487011a0e3b1c8078db4999b2b34460899113ca33325cdca3513ca24e45e58b9a9d8f438c2628ec69fb32b246218fd915fa2d1a7eccc3d1146305c6088ad518861f7474e8e530cca2f5a5a3cc171551377e5668ca721c624d480f8fc313962a446a38c93191231645078ceb1fee18347a78c9d058e37446ef80d918ee2bd45a38b630c7a30441ee8a7d1ea61c046838ec70d1618648008d9b172234e46f9878902ae0a04869813d1555272e52d90569cbb2e3472e4c4f96a22df46278b8d20b233dc760cb591a55369e5698da69cd3310c7c88b3f1cd135766dd8a3497cf312434890829e3334045d8cb4f1925349e56b8ad51d9d29666ca8a589a370d4451a4ca791ee28d2557c2731469365621c8a3498bb034c51a50e392c228d25c2c65b14693b260a08a34959b1b9c51a4acb95962b347294cc395de3d9a51aca350762344468a85a11ad2330c7648b851a56138c59f90e3058a31746ca8aaf1e86329c68d8d991a4e2ec478c8be71bfe2dac6ae4bb1946a0ec46888d150b4235a46818f511d062ec476089cb146a0ec46888d150b4235a46618db49397272c6588d27194e3f6468d8ec9170a34ac5578f43146a0ec46888d150b4235a46618c5d1b2a438c49d82c5167e3d3c57a8c9d178635646cd8d0f1616)))) (q (q (q (ReplayFast.packedGroup 6 0x3d3c64e8a771ba22bd44c889351fce378c4f58c2720012b4e7a18ad31b0e3f9c1638dd1205e1d846789001149e2fc46be8fad218a33546288fcb1ad619940ba81111d262bf47344b7996f224d44378fe6a05f2bd44c889ed173623045a88cea96f32de45998ad31fce361c57a899113da34542d08f4f193a40bc56982c71fcd40be6e88761118240bc67890011fbe30447298f1918ee0c847fb4ad395ea26445698de3179631648214b7996662de48009005149a3f2c7f38afd182e39a43618dbd13a929365268f4f193a37446c390cb149233c2526c2c71fcd36f60138fd6a00b07dc7a78c9d13d63742866c6031c0127ae6788af513222b4c6f189eb17963a8c5248c5921992de65998f4f193a2bd44c88b79166634542d08f4f193a40145998c77203e0ec460b8f4f193a2bd44c88dbd1b5e00446bf8a4d1636374457d82c71bc6424c6068c071bce36a46b38c97133e2d047f48c451f5635043615005a00a3d3c64e8af513222b4c6f181f719ea3742802cd871fce304472982c71ba12de65bc8ad31bc607dc67a8dd096f33d3c64e8fe716f2401458d8a4ca00b0b1c6e84b799fce361c7a78c9d15ea228c1638dd11636293c80f83b119e2432c86288571f9635ac7db8b791fad394e57a88a3187a2fc466a866502ea394c3ee8d4d15fa3d8258dc3e308be33aa526cc7715ea264480f83b11b7a36bc0088d7f1e9e327469a8ceb1bc60b1c6e88a4f20a63f2c78c864308de3eda6decf43203e31dc43a812b02c63f2c6b38dbd18060e240588f1902f22e1a599cb3315ea26445698de3179627ac751876318b23ab2599cf4f193a2ccc6e88af51322361c5268c591635293657a8d871e9e32745998dd11322293480289e5192a34542d08d69173d29365278a4d1ea5369e0118f1895ef30645a18af69eb73c647a14b33858e3f9a630cce91f813d4e8008f5296c335b456f8b5b19d22d845b88d2c96c330dc57f8b3f16c230dc57f82c518c2339c3b78f5c96c32d8473b86c316663d6a6b6cd6d1a0e0e246d38d3f1a3e2b746848d1b1a7a352c7408a95177a30bc52d8d6d1a0e0e246d38d3f1a3e35a42d08d1515ba2a845ad8aff160633445948c4d20da2c12668cd3f1b4e3a0452d838915ba2a8459d8ce91a12346c69e8fc11a0226445ad8aff160633447b388bd20ae324c1618575170e3afc463901b1d7a407a54acbf5082600d45c38e31152a2f6c5c28f18a0db415c16288bd20d92c1659d8c19160a37e45bd83e502b616747c78c5d1b813e3e7858f8f1a7135b652d8d6c9a37346c5f090709a37346c52f8d2c98c321b466c8c611a26311c6d1854f1d41346e6b68d0715ba346a6b6caa1163a2d6c5f38b709c831fac2898e3f1c821dac6b64d199a3236225b8cc491676306457f8b0316e129d660c8b030aca35046c44d1b8a160e248388be91a3534fe69f855b0a1641c45f08f7d14ea38641fd88d9203d34fe69f8bfd1a0e2f9c5f18b5b15fe2c0c59f8e8515422c7460c8c4916e134fe4c88d3f16b62bfc2ad8b571fc2303c0068f711efa29341988bbd185e3d9c6ed8aef1ea2345c82d8e83016a2e526b9cb3b058a35cc68e4d3f9b4e156c56c8db495bb186446c901e972b2e5456e8adb1a7d2e567878ad715aa34fa6d3cf4f15ea26446ae8da71745386e1c486192092386c78c8a7119cb231c5c34bc39be616826bfcbcf1afd382e2d08d691a05275e5fb89d69aff10746bf4be789da34b2850c7010ece415a75acce9140e3f047da8eb495cb2b9452f8d2c95cb2cfc5728aa1163a306462484ed21422c0c57f8b5b16e142865728aa109da428409e8be70c0603043218ab4a1432b9467490a11f82417c5508991203e2e6c4f288c116a233ac59f8e0b178633947ef8d1f202a2bf45ca4b61880e2cfc6fc8e770b5625148338b6098c330ec203886d19b2344c630854f1c812dc65b88d411b112dc661d8aff167e1acc29b85650a263d9c5828e771c822dc47b14deb89da41cc2b28deaa143407c705901f15ca26445cd88c113ca2d4455090a109da33ac6208bc319ca13147dd8a971a3d3eee6538fbb1439382e85f900e97872a844c8901f173627944608b5119d633e465e8b3f15ca366c8008df320a642b469c8d1f00e22bf47d550a189da04f45f386030182190c55a4ae5a03e23044c88d071b5a407c4f28b5117362b9464484670fa6231c4cd90a11e3234546a58a5714a62ecc5e18df31dee382c69c4ae59322279480f8b51173633ac6838dad1d8e2b948078d1f214229846124e0b987233a459f813d0502382c57e8ec11cba21b2705cceb1a3e37748074ef7979e301c7194bc39786142c4c84bc3871238a2612cadf15fa426c3618d151a0e26446968c25178637cc5e08d39171a3bda5e1c3890c3227c45388e2c95cb264476389e516a242845ad8ae518722f0c6f94ae595fe2b941628d15132227945248b0516f61e447054c398ff234b25adcce91742058404489f71f812abe57f83271676430c3618d4d19ce2abc00682c51ece39dc5ba8b5b16c142864c890a11872366c65e8cf9173633aa850c5a11ad2340c4c88b9b19d633e465e8d9b15fe428484d8dad1a3d426e451909b15bf0c9c69650a195fe26444e789cd154e2a9467486c31a9a00345578f670c7a2bbc8508ade955f05840448b6096a31d848174a87804e2a1a51acaa11f56) (ReplayFast.packedGroup 6 0x417c8168d07203e29fc53ccf1913e30b0c4f84a5998ca27b42858a5914f241c46ec90a1160e341c6f0901e9bb331945b089ed0a16296453c8dd91a122a848158d690b422cfc5038a011a2a3ebc8388c6516c227b42858a59147240ac6b6900f17f631647ba4faf9a0e31247d7904b00e22cc469c5071991231945b089ed0a16296453c8aa1205635a42d08b3f1ada403c68a8d1120e23f6c7138bd11a7231dc5c680711c322e3463f8389204e341c3608ef29c3338640a5859d17222dec8258d0708ce407c7e3839519421b7c812504b97ce31048254c65a0562d846b6900f1a7a2c646844b619a5a40ac6b485a11a2a297c5b08d0718ca0fec80f8fc515be23648078bfb1b22403469c4c6596c2341c1c4902b1ad2168468a8adf15fa31945818b5b15ba2c147168e29058a1f04285901a98cb2d846838a5f15be40ac6b485a11a2a403c5fd8d911a7231941c4861908ce38b45388b8698cb407c8068fc5915a244c82b500d95fa3d5659d8b8d00e23d5477a4b61a0562d848078c49187e297c6b485a11a2a2bf48508b3b201a31dc169901f07f63f146308e2718ca23ac6af8d389c4f38a45338e26a05740f48158d031ea23a0c4c88d1713fe32c43e08dab18ee2d5c67c8dab144e31dc8158d031ea23a0c4c88d1713fe32c469e87c1207634b46248c6116c2267c57e905f1ae6339c7bd903b05a636aa7bdd01f07f6389c4758e0f1a722e5485f900096af347c2ad8e2c9b5740f48158d031a7a40ec6968c4918c236ac81d8d2d1892340c8158d3d1ea23a0c4c88d1713fe32c46308b570d42156c5f68f7b148236ea6d5cd1f187e2bf46ddd05f2019289e095903aa05734b481e902b2076289c68f8afd15be31044f689cf1a063d447418a5f189242846b9900d19ce3fa47ae87c905a636ec5ca901f1b563aea815cdb52079289e67c850b16c2289c8158aa117c22c642ad8c4919c637c47be90ff148242841988c7719aa30d4806503ba07a341c81d903d1a0632645028ce5203e36ec75d8cc1219629246da503b9a3e36b46da4a059932339480f8a0518c240b461e903a940b30f4583903a99cb142c68383890c320fec7144c99a07a341c1c48d031ea23a0c67489911a7a345c6a589ff1962326468f8ce51a0634f4630902d1ea23a0c4c88d1713fe32c45048df7064e2bf45028b3d172a1d046fc82c519ce383a502cdb52079339680f861914fe3c641618ce493ff27fc50290fa9c5b38b42268e2a9d8b301c2328a649b27304c7e34b2f9eba2cbc7b04e99954a2a9c74c4b7996f2283c4378d9296f33a0c5bc8f511d8a0ec480f8ce914023f047da8235127229746904ec59d063d446818d690b42344468a4a3d9eea3dcc5f18be1020a3c6405c8ead147a3b126b1c1051ee52de67418b79201e35a42d08d631ad2168452f8d151a2234b41d84d639ac63a0c5008ce91f822a8480f8f5116862e245508ce916c22e846838b6514fe325a5c4cdf30c062e245008ce914fe323480a4b899a0e30ec6248f2f1712190c8254d638762344468a4b799a063d4286fd0df1a053d1e6828dd0a01b2f9c59f900d1c7e0f942898d891a5933e667c903ca1bf437c6b4503da07a3d1a6bfc0111afd3f0e69c8fca9e8f3d1c7e18b791a220ec46a58d632016375c6b3902f1e9e34441d88be715ea264454989cb13c23f6c69c4f4f9e32407c7a78c9d1b0e378c6f98dd11fbe366c870502f96f234441d88d63203e3d3c64e902f1e8e37426ebcb791a220ec47e1900b1ac6407c6748af5132229fc5e090151a72375c63f89e09baf2de457a89911a220ec46b1901f178234e46098fc31a9633a453f8f190586231c4f68f4f193a375c5c38c770d162e444b68f3f16f234441d88d63203e1a2c5c88af513222f0469c8c131f86402c6748a7f202a31346ac8d4b20423d3c64e8c3d211230f45f68b791a220ec46b1901f1f86352c6748a7f1e32231c6c38de31be63b1c5288a7ca113374430880712112043c69481f71bbe3f9a79fcf3f16f22bd44c88d110762358c80f8bc11a72304c7e18ce914fe405480581691942395a79fcf3f18b237448218ea31c1a33ac5128b2093c3304c6268611204e278413e886302c62b4272bcc4d0c2201c472b503b95be2f2e57e8ccf19ce0b1477a4d63926a21bc7f34de39f862de468883b11a962bd44c8850b1bc6358c5bc8d1107623d3c64e8de31ba22f2c5508af51f8626446748fc120be40ec0958d39179e40aa6b1cd671c36358c80f4e1b87f6386a81dcb011882195c81d4bcb9a220ec452f8df69bc73f0c5bc8d110762282457a89911a9633a47e08d5d20a609246f18d391796297c6fb4bcb8a162a840388d5f1ace386c49a901e9abf2e34620905f09da357a6c3cb791a220ec46c38d2c94ef2f0469c4c0994f2302431f8ec49b0f2de453b8d869e8f07dc7a34a779a220ec453b901f15ea31644c88bcb058e378a5e5cbcb2085361e5bc8d1107623d3c64e8af51ba2361c5bc8d1107622b4c3018b431e9e32746e8813d1f86352c6748af5132227ec6f18b3319be24d46b38b67203d361e6758d8710de2e6a5b3cb6714fe2f0480a8d531a712b4e7a78c9d1ba22bd45728ad313f624d46f14ad39e9e32746e88af515ca21bc6c34b3382ae2bd25cdd01f173626425bccfc316f2352c1d88b33182e34542d08f4f193a2bd44c888a315a6)) (q (ReplayFast.packedGroup 6 0x40647ef8c0917c62e545509061160237ac5e14bbba07a3e145dd8e809d6b282c6308fb51a96291c75a8ebb046a28f2626c45f07c63aea7c2cf85189a2bf456f8b5b1d563bd44368d13187e0b4c4f34c4d989a2cec52f8d2c989b33e46268cbd14b22a1c6f98d9b1a0e2fec52385a11ad2340c5058c6121c632bc50f8eba9f0b40f452c8a871be616846b48db4950f2a1c7c28afd15c53aae67c903d203e313465e8a5915be3aac57e8f6715fa2b7c5ad8a591ad216846f98f9f058a339c4ea4f679a0636d47c28f6719f23d447418a0315fa29647d28aef15fa2d6c7cf8f2305892bbe6f985a119aa30c466790bf17293d9e6cd89d51be53e1657e8b3f16b6339c1628df91f0a34b2755ce0f15f62d6c67382c515be3c9a4f3ce3f189234b2723cac70cae3c2c7234d279a4e2b144f38ed0989b313452f8d2c989b2be45ad8b03182e2a845a18c4d001a3364554815b1d55313657c8aa116b62c0c6268b5b186e2be47b38aef182e2ba45508b43163a415c45e8b75064e3c12626cc4d1686305c1938d731a323c2c2b28f029e0b39dc1628cd919ce3c1474a8b2495d32a845a18b5b16062b545648f0b15520b140068f6715d22b9c7c19057117a2dd45eb8e9d165239da73fca5314ae2f3c0088e7e9c2b157c70a4f83989a3e0a59dcaa116762a141938aa0950b2bf45428ce721352cee550832715fa2a8459d8a59146a339c7f48d07219a2bf44c88b5b1782228c80f8c211de9433669c8fcb027a43327c2c2c516760c9c5ad8f850f6e35cc5428f9f203e31246838ec72092405253bcb3b064e30643618ce7058a3aac7c88d7302b630a47694a3593222a8459d8b5b058a3aac1938a590f6e2a147cf83e5203e3f2c53b8a349e9732f467c49cf93fa34441d88a591786273a4fec9cf1a2a16824e7ca031ad2340a501ca03139e27f487d4b7996f23d2a7a6cb791e9927fe4ff85a11f6234441d88a591be527fe4ff8d691a053ec67d88dee93ff27344ff4b5b99122d6c583901f1c02295c5298a012142297c7d44a019a0e28045ad8c891766403c5fd8d21148e31647ba4a01940234e4603884d1c662f845324a0199f2281c5008d15200216845fd8d69168e291c62c8f749d8f294c52b8a591f9637cc69c85a1109a3bdc6b48d031a7934866908a59176635a42d08df318723454583901f19122d6c8078ec71c0234dc6e88b01158e34b459f8c19171a2a147648c451e153b267648ca7167e1fe43018d890aca04f484180c11a220ec452f8ce91912415c4898b6b0ece407c6ff8d0716022bf453f8b27202a28045038ebb1f4e2a046e888c114a92ece81e8db5207a38046818d3714162ecc5838ae51ba236b468f88a313ee2b7c60b8b011c02282c6228d590cae2b1c5468aa9156e11c466b8e951cd21b0a4fbc9f716d62b7c5808ce9167e195c5638dff1f660b146598ce7156e335a700d03d1a9633a4630905f1a0e2c1c80f8a7f1e322d6c7008d71207a3184674905f1a0e2c1c80f8a7f169e38046ab8db51ad216846448ec716b6352c78c902d202a29646f9813d18722a2a6b8cd7118b22eea700cc6120be341c6748b07203e29fc80a8d2d19f240f45ad900f1b6a36b468f8afd14b232f46cd8df31872369436189d4951729646f98f511d0635646228c1715fa34b46d28a8b0c061b0c7858e01158e345a816cd031a4243548074d179a2e2e52583cb07205a318252cca5907f6407c5b08b0720e12d8652c83fb203e09245b08c6517ce341c6768cc098cb31948158d690b42345452c81dd16f60fec80f8c6f1cf22cfc2b28c6520d237da73cce790e6e34b452f8b3b171a01c42988e3920ad41a65c6906898cb31948158c5914b20fec80f824916c235b48078bbb1a123302632d02b1ad2168468a8d3918ca31846808d631b4e2f9c8388a0914b207745bd83fb203e324c85587371d95358e81e902b1ad2168468a8d3918ca369c5f390711412352c52c83fb203e31bc5b08d6d201e418c80a8f19168a316466c8bbb1bf23a045208d6298cb29642268a5714a631946fd89ed179e429a52cd02b16c235b48078d690b42345452c8d4b2016407478c8f931aea29646d3901d202a311c5f39071141218447c190271a5935d669c88eb0a7212346ba8dfb153a38dc71089f9046a2a8c0738f6d18e228e451b85111b2a278c506501da01629646d38be720e240ac6b485a11a2a418c69c901d1a5a29646d3902b1ad2168468a900b20c634e46258a9113962f9c5048f5716e5407680f8c091542407481386c0a03b312c7794f578aca01c46c4500b94b231848158b611ada403c7da901f1f262a444e5900b21562dce6d38c4917ce41c45048ecb16e62dbc1698da30d823cc480e8f56a15740ac6d3900b18c22d846b6900f1f6a407c4368d1321553e4e80f8a591b4e40546238d4b1e322f9c8388a0920562d846b6900f20163e4c85e851314820b4c71f8c5917da348a6d3cd4b20562d846b6900f1a0e369c683904520562d846b6900f17f637dc8388d4b1ad2168468a8d111d8a34e453c901f170e2a448208c0320ae31e463b801f172207c43db8e730dbe32846c94b879a96341c53c901f1bee40ac6b485a11a2a2d846b6900f17f63b1469c8b8d071241c45048f19202a0b0c41f8b871f0e31dc6a88c131f8d369e0bc8da694f333a453f8a78a0e3352c6308ce91912) (ReplayFast.packedGroup 6 0x8c46da901119aa30c40ba8f610d8632b4768801508e232ca61fcdf3187e400468a85a11ad236646b38991191236d4523901119aa30f40ba866520be0d3c6c18b6920b2324c45681051e863dcc63a84c51a2237425b4cb6916da398282fcafd172530fe5538aa5191234542d08c3f200235a482f8afb046236d48088cd502ea3d843618cad1da200542388cb2a0bf40044c8905f0faa379c63a8d11217e37427ebcd150b4235a481e4b9996b22e647eb8b7d16a6384c5ac8afb1c1e339c1628f269c1f383c5ac4fd783a62bec79382c519ce383a6f3cde714be3f5a5cccb5917322df45a98e131a2a16846b48df31cca2d647cf90de973339945ac8b9921bd34167a68d150b4237446828bb51de12e667a68d151be63d2c6cd85a1173221447e589fd1ad2340a5cccd150b4235a47cf49ed9e9a34542d089ed13d22e647a34f9f9e9a34547a58d9b1a0627f47e58afd1f3e0b1467389d499eb27a45238acd1d7633d41f18e151f6127f64fe8249167a27a45668fb119ea3aea732ce651a2a16847f78f0315f630fc53b81d3199d3c0e68a85a11ad240f27f7cb7d1ad22d4c81e8fef14be40a27f7cd6719ee0c9c610c23115f630847934a77954e2a9436181f71da1399668a85a11cca2df46b48b53207a29dc52f902894ef30f45a98b7d1ace33dc57e8e1314ee333a74ccc211f3d39967328e991fde3f2a74cc1d3132234542d08e991e062a0c5088c3f1a2a16846b48d031dae228c61f8991162a31247af8b43189227b468c9069192e36bc5e7841d166231647564f5f8d86144c7af8e3f1de605d463b8daf1c8235fc5a74ed794c23b5c3618a3a9d333a646828f311ba23bcc8298dae9e0730fc57e8b3f199e3c0c6738c29058a35cc7dc8e769fdf214461f8fef19ce0b147cf4fef95fa333a732cd150b4235a481e4df384b237cc68a85a11ad2159c7a68d0313fa316473250df9a2a16846b48db49a23344486f8fee93fb27f45ca4c0b9a22302a826cd1120994006688900119f136be52c8dae998b27f46624d159a22345281ecd1f20793f2e6888fca9f633ec44fe8cb099ab335467c4db59b6a40f25e3cd5d21963aea732d03d13fa3ec46da8a491a0627a47a68e6520fa2f1a5accd11207a34542d08d691a3d2d4e5a98b5920b137ce6f98d2d1a2240dc63f855b1f9604f46ee4cc39a2240f468a85a119852a0e6808b591506324a779cc4b1de534b66f98c7f1a5a2be461b8ccf1a9a40dc74a4df39a2240f468a85a119862b646f94cc39ad236d26f9cdf31a593a560068e95186e2be46614df3a06e296c557cc3715f22c0c7818d6719ee2c5c5574f03982e2cfc0e98ccf0d86339c7c88ed3058a3c0a696cd11207a34542d08d691a3d3e1661b8aae93fb34444fe4fb19f6234466888a59876240f452c8f851a5a37cc2d08d691d6a347a696cc391a593ad681e8eb51a0e36b46da4c39a07a30e409e8b3f1d6a2d6c683901f207a297c09e8b3f1d6a2d6c6838f8517da2fec5fa8bfd1a3e403c5de8aff191a41b487e501fa03e36b40f48ce31efa29043508f3d058a159480d90691fb634e468a85a11ad236d280fd03d0c06407c61c813d167e2d6c7c28d1f1a1235a42d08d151bf240f47c28d1f1a12180c80f8c39027a3ad468382c50aca21b46d28d2f156a39345059015142a40f480f8c39027a180c4368d2f156a2cfc2b28d8918523e1468f8d690b4234548348d391a123d447418a0318322d6c57f8dd31d02391c62c8fdb172a34d483290fa942b403c01182fb142937e66fc90fd1602403c7408a6513222ad416c8fb51d6a341c6038e7f18c2352c6ab90e320c64082532cf511d06280c75a8d0714162e5463090e313e9407e81e8c39027a2cfc75a8b5b1a0e3e1469687a1203e29945fd8bfd1a3e403c57f8c8d21fa29d47408b8d207a36b48248d1f1a1240546b48d3d0b422f046154a65a07a1e8480f8d2d18ee30e409e8b3f1d6a2d6c6838f8514ca34b43018c39027a2cfc75a8b5b1a0e07a47188bef1b1215946fc8a411ee138c675a8d0703d231dc7188a731ef9299668f8d091ad2168468a8a65207a3e1468f8d690b42345475a8d07180e21d469c4a6594ca119c4cd8cbd201e295c5298d3d21fa3bdc2b28fb5a0d234e265ecd4b1d6a341c80a8f19191a05e48074eb59a5a33e452c8eb5197a3ed46cd8df316b63cbc839851321ee33e475a8fb514b232f46cd86431be53ed67da8aa1163a2d6c5f38b709f6b297c6964eb5a07a3e1452c8eb51f6a33a42488fc313fe273c6f985a11ad2340c68f8f511d06275a674ccf91f6a291c6748eb517ce2cfc5ad8a591a5a31245a2903d167e3e1452c8fd51be616846b48d1f17ee338a5a2c6c1168a279c6d18ea1186a2dbc7658c590aca43a48398bc319a9275e4eb8fdb19613ed658c8fb49f871b3c2488fc29f6b40f47c28e809d6b3ad47c28d0917ee292c6714eb5a03e3ad47da8c612152407c75a8fb518c234dc3638dd1149e387275aceb51aee316481e8b5b1f0a29647ba9061148216846f98deb1a5935de81e8a591f0a2fdc68f8d690b4237cc09e81570c8635dc6964eb5a07a3d447418a03203e2d6c7c28a59141631846a58fb51d6a2dfc5058c611f6a352c7a88e8314062f9c11a8939208632946208be917c22e5480c8f771602195c78c901515463f9463b8e3496ff3aec5bf8bbb1e32))) (q (q (ReplayFast.packedGroup 5 0xc9c67b8e1b0e5a379a814cb99188634542d08a611ad2400481e8af9182e2b248148a8316863a7c59f8f0aa0532e646218ac9182e2be48148baf0d86150486150299f0a40a25a1cb9918862b2460b8af91686009c86186c31f223b4a557d037155d283e5078b9895ab2b545cc4c4398862e6256bcad71733437c5cc8dad14b63c6c7a68d0321bd3d3668a85a11ad240f2681cd150b4235a46818f4d1eea334c5cc90d5004634042338de718a633027bacf4d173243547ba8c89004634044ee8f1919ee384c6104f75948e2e645fd8c591ee93d365cc90d51e9a318c7e58f9f1a0a27d46448467004634044ee8de715fa2cf47d890531e32384c6d78f5519ed3e7e5cc8a4717f63e7c5cc90d51912119c0118d0113ba379c7098c3d17953e7e62c8f7498c7318c68a85a11f3e2e6486a8a4717f63a6462c8f749f3f34144fa8c890a8235a47cf49f5973234542d089f51ad2340a74ccc8900463c6474c8cf69e37296c78d4d019762340278dd0df1a2a3c6c8008991173234542d08d69207a2c0c58c8af9186e2cdc59a813d0a8237fc65c90c2986f30dc57c90e51d412c667e5850b16322c5c5418cf71c3625fc6f34b03986e2be460b8d150b4235a46818b031d2a353466c8b2f1d2a353457c90c318fe34cc60b8b03173234542d08df30982009c846908f166a33dc55f8cd515522a540ad89751d1d2cbe7e58b2f1322357452490cb1746159c69d4b2f91462cbc7d08b37166a39f45544fa19f422c0c7959101158e159c7874f1b9e962d646cd8f1b19122e646938cf7190e36a461b8af90cd22e842a084311eba339c69582c5166e2cd46ff4da99f9625fc6d4904913e23c62643cd2719ee3d3468a85a11ad2340c78d8b03186e2be460b8b99190e34145e38fcb174215044b889d51a561b0c6a68ce7166a408c3ee8ac49a4f09647a68d150b4235a46818d051a4e009c68a85a11ad2340c78d8af91a0a27b45a1897f154a3d0c4608b5113aa3aec36186fb1a6a41a2693cbc71f9541a68348dae9e373d3468a85a11ad2340c78d8fcb178e09646824bc7967a29245e38fb09e37150478d4ac5958a349c7678b63159621d47124aa5962e2e846954e9989823a6258ccf8516313a860b080891d4139f60ad8e7c963333dc5d08d2a9be730dc8728e9497332e6468a8df31e962c646cd4b999be62e645528c4d1a2a3d2c6cd8c8919a6437a626cf4d1a2a37cc5528f4b1b362e646448d051a2a16846b48d0321be313481c8cf51d76071c6524cd39a2a16846b48d03148e31642ef8f751ee640e45f081051d76334c8218f5a954b2e646448df31a2a16845528aa71fae35a48008c3f15f6) (ReplayFast.packedGroup 3 0x27a45668b7913fa34547054ad595aa302c66285a120623a0a826c935173129865cc8a610c7a4132530ca61200242b461d89911732296c6618fdb15b236b46d78c7f189e359c60a890b050233dc81390d2a15b3f2c8568cc2987726445cc8c3b19863f6c56c8daf206e31fc62550379b5a40da625c90b182a0a042b78c4b193d41365cc904d212929865cc8ad715aa298468a8f4b20523f2c8008b9918862b245308a5b1e12305c57c8aaf21862a0c7c28e9f167e3c2a784cd150b4235a481e4f4b9e962d647848e911e3e366c5158b9918862b2457c8af71d362cd474f50c397322be460b89910a16296c73486c32186)) (q (ReplayFast.packedGroup 2 0x437c5078bf9209a2d6442b8a07148e405c3608ba915aa2de44f4845f21b604545668fcb1ee6439c7db8be317c22fec4da81c70a8232247798e889a2b34542d08db51ad240f26dacb9914c234542d08d691b6a305c57e8e690d862e4c0ba8cd518b243a2507ca0f1a2a382c75d4b7995ae29845d48ad50492) (ReplayFast.packedGroup 1 0x17ee2e646718b99149629825fbcb9917ee29825cccb99058e2e6456b8a611a2a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2000000002000040040060200000000000480000020040400000400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000002000040040060200000000000480000020040400000400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro d mem z inj adj ends l holes seen dbl _s _n orient j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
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
    exact Bool.eq_false_iff.mpr (fun a => (j6.mp) (eq.mp a))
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
    exact eq.mpr (j5.mpr trivial)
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
    exact Bool.eq_false_iff.mpr (fun a => (j10.mp) (eq.mp a))
  have b76 : plus l z d 76 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 76 = true ↔ _s 11 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 11 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j12.mpr trivial)
  have b80 : plus l z d 80 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 80 = true ↔ _s 15 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 15 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j13.mpr trivial)
  have b81 : plus l z d 81 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 81 = true ↔ _s 16 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 16 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j9.mp) (eq.mp a))
  have b87 : plus l z d 87 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 87 = true ↔ _s 22 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j2.mp) (eq.mp a))
  have b93 : plus l z d 93 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 93 = true ↔ _s 28 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j3.mp) (eq.mp a))
  have b102 : plus l z d 102 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 102 = true ↔ _s 37 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j8.mpr trivial)
  have b120 : plus l z d 120 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 120 = true ↔ _s 55 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 55 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j11.mpr trivial)
  exact peel_all [8,34,58,66,77,103,106,153,161,162,174,186,205,241] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b29,b33,b38,b51,b53,b76,b80,b81,b87,b93,b102,b120]) rfl
