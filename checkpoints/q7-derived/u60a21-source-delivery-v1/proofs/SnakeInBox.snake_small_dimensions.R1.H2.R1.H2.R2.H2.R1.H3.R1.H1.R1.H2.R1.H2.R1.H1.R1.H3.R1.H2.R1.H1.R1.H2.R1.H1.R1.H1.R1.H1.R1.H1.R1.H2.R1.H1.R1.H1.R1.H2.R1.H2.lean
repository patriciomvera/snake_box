import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 476665144109)) (leaf 48933703852101)) (.fork (.fork (leaf 138003407790235) (leaf 123708011454617)) (leaf 67626341195803))) (.fork (.fork (.fork (leaf 802244386511814693861076803650) (leaf 1238016210762704572061983604852)) (leaf 4440573)) (.fork (.fork (leaf 4374789) (leaf 112705378295877)) (leaf 4473289)))) (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 96216999387271)) (leaf 812149115899509316028228730888)) (.fork (.fork (leaf 53205321) (leaf 18144022454287)) (leaf 4555191))) (.fork (.fork (.fork (leaf 55450203) (leaf 66524279136309)) (leaf 111610833232003)) (.fork (leaf 4260169) (leaf 4424081))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 226)) (leaf 4309265)) (.fork (.fork (leaf 132503030849709) (leaf 35736342732825)) (leaf 767577834835439091427274276886))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 139103322218709)) (leaf 131407277777123)) (.fork (leaf 99509359501333) (leaf 140200551833775)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 4309289)) (leaf 464718308107)) (.fork (.fork (leaf 57662313) (leaf 1129071441495734758279226654792)) (leaf 4473223))) (.fork (.fork (.fork (leaf 65427854778423) (leaf 625)) (leaf 18144022437905)) (.fork (leaf 48856629288) (leaf 886434585716887172541300916262))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 50, 98] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨⟨(monoC true 27 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [51, 43, 27] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 472235418401)) (leaf 635)) (.fork (.fork (leaf 4440533) (leaf 1049843277800703140339202981928)) (leaf 732911280207620468745741565960))) (.fork (.fork (.fork (leaf 460020114175) (leaf 4473337)) (leaf 45631544647683)) (.fork (leaf 4489725) (leaf 110512261177481)))) (.fork (.fork (.fork (.fork (leaf 141303956250857) (leaf 1084492905179650891422031331382)) (leaf 645)) (.fork (.fork (leaf 444985893593) (leaf 70927023824991)) (leaf 48185458718))) (.fork (.fork (.fork (leaf 54352341) (leaf 4538849)) (leaf 1049843277800734667185996464168)) (.fork (leaf 655) (leaf 1129071441200555326253214793800))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 911196409186092210184164016176)) (leaf 4522421)) (.fork (.fork (leaf 4276601) (leaf 4555261)) (leaf 4506089))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 35738356146207)) (leaf 2431034422976244434814670925645829369170640906)) (.fork (leaf 4391271) (leaf 112711552966797)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 673482904471784551806394269704)) (leaf 98416693764227)) (.fork (.fork (leaf 58384725) (leaf 85218258296859)) (leaf 4522493))) (.fork (.fork (.fork (leaf 58384741) (leaf 445120127705)) (leaf 473980461859)) (.fork (leaf 4473315) (leaf 26941055115281))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(incC true 9 19 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (leavePort h 12 (sub (by decide)) [14, 15, 9, 5, 29, 45, 78, 79, 73, 69, 93, 109] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(incC true 9 19 5 (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 43354087511)) (leaf 473846227747)) (.fork (.fork (leaf 136905372803241) (leaf 4522395)) (leaf 139104127393965))) (.fork (.fork (.fork (leaf 59929625468997) (leaf 140203773255855)) (leaf 439079592649)) (.fork (.fork (leaf 69823216672815) (leaf 841863304062557166928214392852)) (leaf 58384695)))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 96210421899279)) (leaf 58186665)) (.fork (.fork (leaf 4210971) (leaf 125909316690019)) (leaf 472369652513))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 4374835)) (leaf 4571547)) (.fork (leaf 100617059360903) (leaf 1138976170883411369896294056012))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 128108474425541)) (leaf 4227373)) (.fork (.fork (leaf 130307497500845) (leaf 812149115899509319876720754696)) (leaf 1064700371882249584611865968782))) (.fork (.fork (.fork (leaf 4506097) (leaf 4522495)) (leaf 141304224555201)) (.fork (leaf 129207986053219) (leaf 131403384971311)))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 42280214599)) (leaf 58384717)) (.fork (.fork (leaf 4440475) (leaf 54499815)) (leaf 26941189365777))) (.fork (.fork (.fork (leaf 48453926946) (leaf 4292891)) (leaf 132506789159081)) (.fork (leaf 58384761) (leaf 1178595087880760525202285363292))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩,(incC true 28 56 10 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 54] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(endC h 26 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 4407707)) (leaf 4243763)) (.fork (.fork (leaf 31339772813353) (leaf 125908377215173)) (leaf 4325655))) (.fork (.fork (.fork (leaf 4522401) (leaf 4358523)) (leaf 58384685)) (.fork (leaf 128106594902153) (leaf 80823165411331)))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 4342045)) (leaf 4407731)) (.fork (.fork (leaf 132506789404841) (leaf 66528305913909)) (leaf 18144022437911))) (.fork (.fork (.fork (leaf 96214717030447) (leaf 121510330671253)) (leaf 4596271)) (.fork (leaf 583) (leaf 732911281978507899821858521096))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 136905775325399)) (leaf 4309361)) (.fork (.fork (leaf 51407077454) (leaf 4440525)) (leaf 96218610196615))) (.fork (.fork (.fork (leaf 4358521) (leaf 1257824460501553204927940493436)) (leaf 140204578889919)) (.fork (leaf 68727597867061) (leaf 91818415939715)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 70927023743041)) (leaf 105015105675311)) (.fork (.fork (leaf 61029808365639) (leaf 473711993635)) (leaf 4424141))) (.fork (.fork (.fork (leaf 4571585) (leaf 136904835915945)) (leaf 31339772813337)) (.fork (leaf 1223161534459014884902752075886) (leaf 5014111))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 74] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 54628696190)) (leaf 665)) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 141303956119769)) (leaf 4227357))) (.fork (.fork (.fork (leaf 109412615250051) (leaf 78624276406403)) (leaf 1084509830362490931464203714614)) (.fork (.fork (leaf 4407767) (leaf 4407779)) (leaf 4358465)))) (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 475188568873)) (leaf 96217938911367)) (.fork (.fork (leaf 822053845287203943693542834188) (leaf 464584073995)) (leaf 69826975162423))) (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 4489713)) (leaf 103915996995637)) (.fork (leaf 132505178595533) (leaf 4522489))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 70926889607277)) (leaf 732911281978543928618877485064)) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 141304358904033)) (leaf 121510062301261))) (.fork (.fork (.fork (leaf 42817151055) (leaf 911196409186092210183895384112)) (leaf 4210999)) (.fork (leaf 120406926319643) (leaf 114912858316945)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 1158785629216065251710269030484)) (leaf 54876693)) (.fork (.fork (leaf 4530727) (leaf 87421711769627)) (leaf 4227441))) (.fork (.fork (.fork (leaf 52228882915343) (leaf 851768033450251791294591041560)) (leaf 4210991)) (.fork (leaf 935920755438411884356153589818) (leaf 24740957921293))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 60, 12, 108] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 99513654517813)) (leaf 4342093)) (.fork (.fork (leaf 55614063) (leaf 97318389293101)) (leaf 58384669))) (.fork (.fork (.fork (leaf 4571533) (leaf 841863304062557166928214507588)) (leaf 4276521)) (.fork (leaf 127007083520135) (leaf 4555183)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 4555249)) (leaf 66528440279095)) (.fork (.fork (leaf 58203051) (leaf 118207768879239)) (leaf 172))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 141303956299993)) (leaf 139105067163771)) (.fork (leaf 4211023) (leaf 463107498759))))) (.fork (.fork (.fork (.fork (.fork (leaf 4588023) (leaf 131404458745903)) (leaf 139103053652125)) (.fork (.fork (leaf 4292909) (leaf 66528037642313)) (leaf 106115691372703))) (.fork (.fork (.fork (leaf 4563499) (leaf 140204444672215)) (leaf 4407799)) (.fork (leaf 95117218521101) (leaf 134702322573365)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 4456951)) (leaf 35736342749201)) (.fork (.fork (leaf 95115071037453) (leaf 657)) (leaf 55777923))) (.fork (.fork (.fork (leaf 139105067229307) (leaf 96211495673871)) (leaf 118211393167559)) (.fork (leaf 593) (leaf 119311039013061))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926084186193) (leaf 66528440148023)) (leaf 66527500755017)) (.fork (.fork (leaf 4489613) (leaf 133606435217507)) (leaf 46440415236))) (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 55531042054213)) (leaf 136904298930377)) (.fork (leaf 136905775308983) (leaf 4440517)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 66527500738633)) (leaf 127008023044231)) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 836910939368709853920291733522)) (leaf 114912858317003))) (.fork (.fork (.fork (leaf 4456857) (leaf 4211019)) (leaf 42336097181701)) (.fork (leaf 85214097530891) (leaf 97318524526737))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 30239992635415)) (leaf 4309317)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 69823216607263)) (leaf 4260225))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 136904835670185)) (leaf 138004616012003)) (.fork (leaf 58384693) (leaf 55990941)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 136904298930391)) (leaf 70926889607285)) (.fork (.fork (leaf 137997233119323) (leaf 127005338427527)) (leaf 681))) (.fork (.fork (.fork (leaf 450892194535) (leaf 461630923525)) (leaf 123710025212065)) (.fork (leaf 140204713140347) (leaf 4334095))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 64, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [107, 115, 67] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 11] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(monoC true 18 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 80] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 54893079)) (leaf 69826572574767)) (.fork (.fork (leaf 921101138278652443468940214356) (leaf 4440501)) (leaf 4506085))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 50064736314)) (leaf 4358525)) (.fork (leaf 57613155) (leaf 138004481728683)))) (.fork (.fork (.fork (.fork (leaf 127007486173319) (leaf 29139004497941)) (leaf 52229017165851)) (.fork (.fork (leaf 55528894341157) (leaf 4276569)) (leaf 452771472107))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 4555237)) (leaf 599)) (.fork (leaf 59928820162629) (leaf 95119232573485))))) (.fork (.fork (.fork (.fork (.fork (leaf 65427854876711) (leaf 1208304440340565946931072008296)) (leaf 141304358772929)) (.fork (.fork (leaf 4571573) (leaf 57629541)) (leaf 4325657))) (.fork (.fork (.fork (leaf 4325757) (leaf 807196750615330164414538596358)) (leaf 136905372803301)) (.fork (leaf 123709622509721) (leaf 4456897)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 101717107974297)) (leaf 45501833335)) (.fork (.fork (leaf 139103322218653) (leaf 4227381)) (leaf 4555265))) (.fork (.fork (.fork (leaf 4538769) (leaf 649)) (leaf 4456945)) (.fork (leaf 48934106505241) (leaf 4456911))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 42, 122] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 54] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 43, 3, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 96210421866511)) (leaf 458812007165)) (.fork (.fork (leaf 4407791) (leaf 577)) (leaf 4358451))) (.fork (.fork (.fork (leaf 601) (leaf 39058595863)) (leaf 693292364427837485998026178568)) (.fork (.fork (leaf 141304358969569) (leaf 47832447000599)) (leaf 46732801155093)))) (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 62127843434569)) (leaf 124801482793059)) (.fork (.fork (leaf 121510062301325) (leaf 51132458688581)) (leaf 85221614641283))) (.fork (.fork (.fork (leaf 42145980485) (leaf 438945358537)) (leaf 56628003282983)) (.fork (leaf 4538777) (leaf 139105066262651))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 140204578791547)) (leaf 4424161)) (.fork (.fork (leaf 4325683) (leaf 88521357615247)) (leaf 435857973953))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 52642485)) (leaf 454248047345)) (.fork (leaf 4432411) (leaf 70922862583841)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 137997233135739)) (leaf 129208120270947)) (.fork (.fork (leaf 68725718556701) (leaf 4309321)) (leaf 18143888220177))) (.fork (.fork (.fork (leaf 123708011454609) (leaf 92919001325703)) (leaf 4227333)) (.fork (leaf 123709085196433) (leaf 4440549))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩,(incC true 18 37 8 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 70] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 51132995575837)) (leaf 123710025162959)) (.fork (.fork (leaf 66527500754985) (leaf 4342101)) (leaf 4301323))) (.fork (.fork (.fork (leaf 673) (leaf 58384753)) (leaf 4260161)) (.fork (leaf 4211071) (leaf 4243789)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 66524816023605)) (leaf 29140078370853)) (.fork (.fork (leaf 44535388905489) (leaf 62129454243913)) (leaf 1247920940039705221737177612408))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 123709085556937)) (leaf 250)) (.fork (leaf 53959077) (leaf 817101480593356630685620125706))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 467671458581)) (leaf 615)) (.fork (.fork (leaf 130303739125805) (leaf 693292363247137775041065943048)) (leaf 56351433))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 1143928535577249675704961974350)) (leaf 114912858317001)) (.fork (leaf 56630687948871) (leaf 4440565)))) (.fork (.fork (.fork (.fork (leaf 106115691389089) (leaf 931005867666333557035696324664)) (leaf 139103322218701)) (.fork (.fork (leaf 4276565) (leaf 458677773053)) (leaf 693292364427729395758477246472))) (.fork (.fork (.fork (leaf 4571561) (leaf 58219437)) (leaf 4440493)) (.fork (leaf 101716973494325) (leaf 950815326183454880137596502112))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(endC h 55 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 80] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 29140078338053)) (leaf 4424149)) (.fork (.fork (leaf 44964896879) (leaf 64328745918563)) (leaf 463241732871))) (.fork (.fork (.fork (leaf 4276485) (leaf 47830836387863)) (leaf 4530727)) (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 4473257)) (leaf 1158778375661147563935220793428)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 693292364427837482149534138376)) (leaf 141304358985975)) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 132506252353737)) (leaf 38655893521))) (.fork (.fork (.fork (leaf 4325659) (leaf 4243741)) (leaf 30238650343447)) (.fork (leaf 140204578824383) (leaf 1228113899115955198964373520496))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 452637237995)) (leaf 4210967)) (.fork (.fork (leaf 56548065) (leaf 4366867)) (leaf 35737416605713))) (.fork (.fork (.fork (leaf 470893077275) (leaf 114912455614661)) (leaf 4342043)) (.fork (leaf 123709085556881) (leaf 4407751)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 92919001391241)) (leaf 140204578857083)) (.fork (.fork (leaf 99515801968661) (leaf 123709085573321)) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 129207851573347) (leaf 4292973)) (leaf 136901614280857)) (.fork (leaf 4555177) (leaf 53188935))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1030024147065341137164166103072) (leaf 47782756376)) (leaf 51129237069845)) (.fork (.fork (leaf 53565813) (leaf 4243781)) (leaf 4211047))) (.fork (.fork (.fork (leaf 846815668756404478836625522710) (leaf 124807791796355)) (leaf 4522491)) (.fork (leaf 4588017) (leaf 62129856897103)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 4309323)) (leaf 99509627953173)) (.fork (.fork (leaf 4522423) (leaf 1228113899115955198962762645616)) (leaf 130307497681093))) (.fork (.fork (.fork (leaf 1124119076801887445821395845190) (leaf 114912724066501)) (leaf 4571537)) (.fork (leaf 83022322917507) (leaf 4260217))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 85218258280459)) (leaf 122606352326811)) (.fork (.fork (leaf 453979579121) (leaf 138005287166179)) (leaf 141304358985919))) (.fork (.fork (.fork (leaf 4489723) (leaf 66528037642341)) (leaf 70927023743073)) (.fork (leaf 4506031) (leaf 70926084186217)))) (.fork (.fork (.fork (.fork (leaf 53332555800661) (leaf 132506789388489)) (leaf 123710025179351)) (.fork (.fork (leaf 99516339658901) (leaf 4243805)) (leaf 106113677893785))) (.fork (.fork (.fork (leaf 55531042021381) (leaf 44535522664463)) (leaf 53582199)) (.fork (leaf 37934560485379) (leaf 113810124955783))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 96, 16] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 98] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 103] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 55810695)) (leaf 4440461)) (.fork (.fork (leaf 70926889525313) (leaf 34636696870927)) (leaf 69826438291503))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 4506059)) (leaf 35737953542169)) (.fork (.fork (leaf 56187573) (leaf 95115071037483)) (leaf 4374825)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 846815668756404478836625522758)) (leaf 4407759)) (.fork (.fork (leaf 62125695672361) (leaf 47380054034)) (leaf 136905641074869))) (.fork (.fork (.fork (leaf 4407727) (leaf 97318390276241)) (leaf 99513654485013)) (.fork (leaf 62127843385361) (leaf 58384765))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 65428391780451)) (leaf 72019286728707)) (.fork (.fork (leaf 69826438291535) (leaf 4473303)) (leaf 822053845287149898848545570828))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 4243717)) (leaf 822024830477183337389646970892)) (.fork (leaf 29138736029701) (leaf 62128917192721)))) (.fork (.fork (.fork (.fork (leaf 66528440279127) (leaf 4358503)) (leaf 48934106603603)) (.fork (.fork (leaf 1134023806189555049689116655690) (leaf 4260113)) (leaf 467805692693))) (.fork (.fork (.fork (leaf 4538779) (leaf 62126769446957)) (leaf 70926889394241)) (.fork (leaf 4497955) (leaf 41743278143))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 4 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 1134023806189564056888371396682)) (leaf 57449295)) (.fork (.fork (leaf 53332690051161) (leaf 68727732084829)) (leaf 4309293))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 95110776004621)) (leaf 4391289)) (.fork (leaf 641) (leaf 141303956119745)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 132504104607917)) (leaf 123705863938193)) (.fork (.fork (leaf 4391295) (leaf 110512261243017)) (leaf 4538835))) (.fork (.fork (.fork (leaf 48934106603593) (leaf 4440571)) (leaf 1153833264669796396540917596242)) (.fork (leaf 99517816021045) (leaf 792339658304644129070137147424))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 141304358969585)) (leaf 35736342732817)) (.fork (.fork (leaf 4276503) (leaf 66524279119897)) (leaf 54335955))) (.fork (.fork (.fork (leaf 4260137) (leaf 57990033)) (leaf 105015105904687)) (.fork (leaf 437334549187) (leaf 39192829977)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 478275953455)) (leaf 57088803)) (.fork (.fork (leaf 70926889607261) (leaf 980510172086854270676569718796)) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 4342041)) (leaf 455590388467)) (.fork (leaf 138003407855771) (leaf 812149115899473287231209766920))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩,(monoC true 26 8 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 139104933028021)) (leaf 100615985488007)) (.fork (.fork (leaf 4424109) (leaf 4325715)) (leaf 4522465))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 451026428647)) (leaf 136904835801289)) (.fork (leaf 4235779) (leaf 100615582834823)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 455858856691)) (leaf 54494462076)) (.fork (.fork (leaf 70927023349823) (leaf 34637770743847)) (leaf 4489627))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 14844950634499)) (leaf 4391251)) (.fork (leaf 458543538941) (leaf 136904298930389))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 4407687)) (leaf 55401045)) (.fork (.fork (leaf 54663675) (leaf 58039191)) (leaf 4243821))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 1089462195056333739222426124344)) (leaf 673482905652376172523805573128)) (.fork (leaf 1158785629363652716749034520660) (leaf 44025258081)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 138004750229731)) (leaf 57731273482279)) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 1262776220732490710621275799678)) (leaf 475322802985))) (.fork (.fork (.fork (leaf 4424185) (leaf 140200686117047)) (leaf 1143928535577245169356555534414)) (.fork (leaf 4555201) (leaf 57252663))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩,(monoC true 15 4 (by decide))⟩,⟨⟨(monoC true 11 3 (by decide)),(monoC true 29 11 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 84, 76, 124, 28] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 1247918824308831417896466317432)) (leaf 86322065793051)) (.fork (.fork (leaf 88521357598865) (leaf 5021876)) (leaf 24740957888517))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 85222151577731)) (leaf 4309351)) (.fork (leaf 53332555767837) (leaf 56498907)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 127008962797667)) (leaf 132507192058031)) (.fork (.fork (leaf 827006209980988204657079271438) (leaf 99517815234611)) (leaf 5021748))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 454113813233)) (leaf 123709890928845)) (.fork (leaf 56908557) (leaf 4260119))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276549) (leaf 679)) (leaf 4538839)) (.fork (.fork (leaf 767577834835412069279418597398) (leaf 99509896421429)) (leaf 136904835915977))) (.fork (.fork (.fork (leaf 56630687899719) (leaf 55630449)) (leaf 101717107974313)) (.fork (leaf 18143888236565) (leaf 55530236715013)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 95118293082253)) (leaf 1143928535060736335292688089166)) (.fork (.fork (leaf 911196409186092210184164016208) (leaf 109410601984131)) (leaf 136903761928345))) (.fork (.fork (.fork (leaf 4342109) (leaf 827006209981051255601953849414)) (leaf 470758843163)) (.fork (leaf 70926889525345) (leaf 1242968575345848894931856703606))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 141304358985967)) (leaf 136905372803273)) (.fork (.fork (leaf 112706183635021) (leaf 4571571)) (leaf 1267728283084220674327277207680))) (.fork (.fork (.fork (leaf 452503003883) (leaf 57809787)) (leaf 4587989)) (.fork (.fork (leaf 66526426865689) (leaf 56924943)) (leaf 56711925)))) (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 1143923699357457876775989264462)) (leaf 139100905971885)) (.fork (.fork (leaf 53330676293661) (leaf 4506057)) (leaf 43488321625))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 140202833862863)) (leaf 53942691)) (.fork (leaf 138004481728715) (leaf 451160662759))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 4243797)) (leaf 792339658304644129070137081888)) (.fork (.fork (leaf 67626206978075) (leaf 4260209)) (leaf 110510650499207))) (.fork (.fork (.fork (leaf 455724622579) (leaf 109411541508227)) (leaf 87421443301511)) (.fork (leaf 136904298930329) (leaf 133)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 132506252353741)) (leaf 46732801122309)) (.fork (.fork (leaf 4473267) (leaf 62129856897071)) (leaf 53002939))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 767577834835439091427274276902)) (leaf 911196409186092209084383756336)) (.fork (leaf 46734143692805) (leaf 51272843340))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(monoC true 28 8 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(monoC true 22 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩,(incC true 2 4 1 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 4440499)) (leaf 35737953558581)) (.fork (.fork (leaf 4587973) (leaf 72018481422339)) (leaf 132505178595473))) (.fork (.fork (.fork (leaf 4456889) (leaf 1049828770395719859609753681960)) (leaf 46843117578)) (.fork (leaf 96214716899371) (leaf 66528306044981)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 42951385169)) (leaf 53778831)) (.fork (.fork (leaf 4489679) (leaf 4473285)) (leaf 55024167))) (.fork (.fork (.fork (leaf 4587983) (leaf 4227369)) (leaf 58384743)) (.fork (leaf 112711552868493) (leaf 62129856700463))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 112706183602245)) (leaf 69825364418591)) (.fork (.fork (leaf 58384665) (leaf 135804250415303)) (leaf 123709622067353))) (.fork (.fork (.fork (leaf 4243787) (leaf 443375084243)) (leaf 445254361817)) (.fork (leaf 52212482138) (leaf 442032743119)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 123709085573325)) (leaf 40669405231)) (.fork (.fork (leaf 44) (leaf 136904835899561)) (leaf 4235779))) (.fork (.fork (.fork (leaf 122) (leaf 4538831)) (leaf 74225826193411)) (.fork (leaf 4506001) (leaf 4587991))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 27 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(endC h 50 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 63, 15] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 11 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 123] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 440556167885)) (leaf 1059748007188411278803332268172)) (.fork (.fork (leaf 136901614280873) (leaf 56875785)) (leaf 87421577486363))) (.fork (.fork (.fork (leaf 467537224469) (leaf 88521223397525)) (leaf 1138976170883411369896697167948)) (.fork (.fork (leaf 443643552467) (leaf 4555257)) (leaf 141304224768245)))) (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 945862961526514563876414799934)) (leaf 4301323)) (.fork (.fork (leaf 4227437) (leaf 54843921)) (leaf 68725718491165))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 119311307448473)) (leaf 56892171)) (.fork (leaf 58399683) (leaf 64328208916533))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342089) (leaf 116008879808643)) (leaf 940910596906454227163330347068)) (.fork (.fork (leaf 120407060602907) (leaf 106115557138605)) (leaf 141304224751809))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 1163730740281207899548793618518)) (leaf 123709622509769)) (.fork (leaf 4358441) (leaf 70926889590897)))) (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 4440541)) (leaf 98)) (.fork (.fork (leaf 464852542219) (leaf 732911281978543932467369508872)) (leaf 698225385127853240133640929290))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 128107668906181)) (leaf 56138415)) (.fork (leaf 130) (leaf 84122371432583))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 8 16 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 0 (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 22 44 9 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56628540203047) (leaf 59930430972003)) (leaf 123709622493385)) (.fork (.fork (leaf 140202833862871) (leaf 65427854876743)) (leaf 1119161876109595754168954421316))) (.fork (.fork (.fork (leaf 4506029) (leaf 688339999733990172990103502854)) (leaf 130304007577645)) (.fork (leaf 69827109511271) (leaf 18143888236557)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 4424137)) (leaf 68725718556749)) (.fork (.fork (leaf 457201197817) (leaf 4292941)) (leaf 125907840344261))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 4342039)) (leaf 4555235)) (.fork (leaf 101716972740661) (leaf 132506252353743))))) (.fork (.fork (.fork (.fork (.fork (leaf 121510599237829) (leaf 70926084087873)) (leaf 822053845287203943693542785036)) (.fork (.fork (leaf 4473317) (leaf 69827109511223)) (leaf 476799378221))) (.fork (.fork (.fork (leaf 58384681) (leaf 4522453)) (leaf 96214716899343)) (.fork (leaf 1228113899115946189564484649072) (leaf 4587979)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 85214097530899)) (leaf 66526426865737)) (.fork (.fork (leaf 50601672770) (leaf 103916265447477)) (leaf 138005152948451))) (.fork (.fork (.fork (leaf 49796268086) (leaf 457335431929)) (leaf 123710025162911)) (.fork (leaf 121506572230797) (leaf 123709890896033))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 17 35 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 104, 80] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 132506789404873)) (leaf 35738356211759)) (.fork (.fork (leaf 747749031476021552104815771662) (leaf 4563499)) (leaf 1129071441495734758279361364040))) (.fork (.fork (.fork (leaf 52828443) (leaf 708149458509379421723259224078)) (leaf 639)) (.fork (.fork (leaf 68727060930605) (leaf 4456849)) (leaf 133606032564323)))) (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 4571565)) (leaf 54303183)) (.fork (.fork (leaf 141304224751841) (leaf 29139004465157)) (leaf 827006209390692394298373619726))) (.fork (.fork (.fork (leaf 57285435) (leaf 123705863954585)) (leaf 861672762837928402911926845468)) (.fork (leaf 931005867408065628105368862776) (leaf 4456873))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325721) (leaf 124808731320451)) (leaf 114912858284177)) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 62125695688749)) (leaf 4391281))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 57072417)) (leaf 110512261111943)) (.fork (leaf 464449839883) (leaf 931005867666333557036501631032)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 4391293)) (leaf 132505178546321)) (.fork (.fork (leaf 34636696870935) (leaf 56515293)) (leaf 88521357615255))) (.fork (.fork (.fork (leaf 4440523) (leaf 141304224686305)) (leaf 1163737994057491022557568221270)) (.fork (leaf 64327403610181) (leaf 69825364353055))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 1 1 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 34, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 17044242358287)) (leaf 1228113899115955198964373258352)) (.fork (.fork (leaf 1084509830362486425114991837238) (leaf 4587987)) (leaf 4407803))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 139105067032699)) (leaf 114912724066449)) (.fork (leaf 53823291506) (leaf 4260185)))) (.fork (.fork (.fork (.fork (leaf 123709890961569) (leaf 123708011454623)) (leaf 138005018599603)) (.fork (.fork (leaf 4334095) (leaf 633)) (leaf 742796666782183246296282071052))) (.fork (.fork (.fork (leaf 476933612333) (leaf 103915728511021)) (leaf 95115071070253)) (.fork (leaf 473577759523) (leaf 4342033))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 48933972287513)) (leaf 4571527)) (.fork (.fork (leaf 4243837) (leaf 643)) (leaf 5218911))) (.fork (.fork (.fork (leaf 54696447) (leaf 4489633)) (leaf 58383297)) (.fork (leaf 631) (leaf 4227421)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 127004935774343)) (leaf 911196408632676376074215096368)) (.fork (.fork (leaf 4522451) (leaf 33538661785629)) (leaf 43085619283))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 135804116164807)) (leaf 57731273269289)) (.fork (leaf 4276533) (leaf 901291679798411096616602468428))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 99, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 827006209981051255601953849358)) (leaf 52883652708)) (.fork (.fork (leaf 44535523156041) (leaf 55040553)) (leaf 792339655980340863884071403552))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 133605898084451)) (leaf 4325661)) (.fork (leaf 58022805) (leaf 66528037642343)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 53689057392)) (leaf 62129453998121)) (.fork (.fork (leaf 106115691372719) (leaf 58384705)) (leaf 132507191861423))) (.fork (.fork (.fork (leaf 56367819) (leaf 87421577420827)) (leaf 55056939)) (.fork (leaf 132506789388457) (leaf 4276531))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 123709890863261)) (leaf 4424085)) (.fork (.fork (leaf 4489697) (leaf 443777786579)) (leaf 4243739))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 56154801)) (leaf 461765157637)) (.fork (leaf 4588027) (leaf 106115288703145)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 4374811)) (leaf 124808194449539)) (.fork (.fork (leaf 4243795) (leaf 7129)) (leaf 123709890961617))) (.fork (.fork (.fork (leaf 4342099) (leaf 673482905652448238364382052364)) (leaf 4505997)) (.fork (leaf 4243835) (leaf 822053845287203942044074016780))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,(carry (missingC h 49 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 132506252353681)) (leaf 132507057627309)) (.fork (.fork (leaf 4424177) (leaf 69825364418639)) (leaf 55433817))) (.fork (.fork (.fork (leaf 4538837) (leaf 4588003)) (leaf 121510330736837)) (.fork (leaf 132503030833297) (leaf 4571545)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 4292929)) (leaf 4587977)) (.fork (.fork (leaf 4587981) (leaf 141303419248833)) (leaf 4424117))) (.fork (.fork (.fork (leaf 43756789853) (leaf 4538773)) (leaf 4358453)) (.fork (leaf 88521223397517) (leaf 4243757))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 460154348287)) (leaf 35737416605737)) (.fork (.fork (leaf 623) (leaf 53332555702301)) (leaf 44535120453701))) (.fork (.fork (.fork (leaf 51809779796) (leaf 118209782145159)) (leaf 55958169)) (.fork (leaf 76425118900227) (leaf 4243813)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 43891023967)) (leaf 443509318355)) (.fork (.fork (leaf 4456839) (leaf 138003542139035)) (leaf 99513654485043))) (.fork (.fork (.fork (leaf 134702591025205) (leaf 30239724216359)) (leaf 106113677910169)) (.fork (leaf 4432411) (leaf 62127843418185))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 4260121)) (leaf 101716973658265)) (.fork (.fork (leaf 57056031) (leaf 99509359386645)) (leaf 136903762026697))) (.fork (.fork (.fork (leaf 123709890928797) (leaf 762606125262424593148619816980)) (leaf 62129454227497)) (.fork (.fork (leaf 35737416622125) (leaf 4489665)) (leaf 47245819920)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 136905775440055)) (leaf 5014110)) (.fork (.fork (leaf 4358513) (leaf 140203907735783)) (leaf 440690401997))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 1138976170440675999679115264076)) (leaf 134705544077493)) (.fork (leaf 105015642808479) (leaf 64327672045637))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 4473299)) (leaf 54532587)) (.fork (.fork (leaf 123709622493337) (leaf 53332287234073)) (leaf 35736342700049))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 35736342749209)) (leaf 629)) (.fork (leaf 4456905) (leaf 54483429)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 4555259)) (leaf 114909770817677)) (.fork (.fork (leaf 575) (leaf 132507057823917)) (leaf 121510062301381))) (.fork (.fork (.fork (leaf 99513654485029) (leaf 822053844696854088489839919116)) (leaf 4489727)) (.fork (leaf 55073325) (leaf 55417431))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [46, 34, 58] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 10 6 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [70, 80, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 58, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(monoC true 15 5 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 38521659407)) (leaf 68727329169461)) (.fork (.fork (leaf 135805190037703) (leaf 138005018534011)) (leaf 831958574674898568059919368264))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 26)) (leaf 4588001)) (.fork (leaf 693292364427837485998026178580) (leaf 1228113899115955196763739390064)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 1138976170883411369896697168012)) (leaf 4506061)) (.fork (.fork (leaf 100617059377319) (leaf 135805726941411)) (leaf 58384727))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 4325753)) (leaf 841863303177095435342177665044)) (.fork (leaf 131405532717255) (leaf 139104127590573))))) (.fork (.fork (.fork (.fork (.fork (leaf 831958574674898568059919335440) (leaf 4342021)) (leaf 767577834835439090877182820374)) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 118211393151111)) (leaf 673482905652448238364382052360))) (.fork (.fork (.fork (leaf 4227393) (leaf 62127843434573)) (leaf 931005867666333555936184696888)) (.fork (leaf 118208171548823) (leaf 57826173)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 53331750363153)) (leaf 965653078595662189055595044870)) (.fork (.fork (leaf 140204578660475) (leaf 106115288703129)) (leaf 4211015))) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 140204578889967)) (leaf 4473301)) (.fork (leaf 4325725) (leaf 120406925860891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 48, 56, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(endC h 42 true (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 119] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48, 56, 8, 104] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 4538829)) (leaf 4538821)) (.fork (.fork (leaf 35738356211743) (leaf 46734412161093)) (leaf 125909315919971))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 881482221023039860632889884708)) (leaf 123705863954577)) (.fork (leaf 44535523123217) (leaf 70927023825007)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 118210990497927)) (leaf 4325759)) (.fork (.fork (leaf 461496689413) (leaf 137997098901595)) (leaf 52228882915351))) (.fork (.fork (.fork (leaf 4309357) (leaf 61029808201775)) (leaf 1109271653573455062324326301760)) (.fork (leaf 70927023611969) (leaf 470624609051))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 134702322327605)) (leaf 1119166712108040132263515553860)) (.fork (.fork (leaf 4374801) (leaf 46173003905)) (leaf 119311441764553))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 57730333745221)) (leaf 4358509)) (.fork (leaf 4309329) (leaf 136904835899593)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 141303956250849)) (leaf 4440531)) (.fork (.fork (leaf 48051224604) (leaf 931005867666333557036501762104)) (leaf 460288582399))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 4555241)) (leaf 671)) (.fork (leaf 841863304062539150880236142612) (leaf 53328528777233))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 52] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(incC true 19 38 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 4 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 133606166782051)) (leaf 1129071441495703231432567619656)) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 117110136348821)) (leaf 56630151028807))) (.fork (.fork (.fork (leaf 4424189) (leaf 65427989127267)) (leaf 1158785629363639204299945443412)) (.fork (leaf 88521223381137) (leaf 4276553)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 56695539)) (leaf 4497955)) (.fork (.fork (leaf 647) (leaf 57432909)) (leaf 117110136316053))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 4260199)) (leaf 452368769771)) (.fork (leaf 4210975) (leaf 58384657))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 62129722662957)) (leaf 66526426767385)) (.fork (.fork (leaf 42334217707533) (leaf 123705863938201)) (leaf 70927023808625))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 53286355050)) (leaf 85214231765019)) (.fork (leaf 141303956250817) (leaf 121506840682651)))) (.fork (.fork (.fork (.fork (leaf 95115071037477) (leaf 55974555)) (leaf 56171187)) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 585)) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 4506083) (leaf 4571575)) (leaf 1138976170883411369896696709196)) (.fork (leaf 105015105871919) (leaf 54319569))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 1 (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(monoC true 19 7 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 4473271)) (leaf 141302345244833)) (.fork (.fork (leaf 57729796874309) (leaf 4407755)) (leaf 44535523156043))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 51132727140421)) (leaf 140202833862815)) (.fork (.fork (leaf 45636067449) (leaf 140204577906811)) (leaf 132505178579089)))) (.fork (.fork (.fork (.fork (leaf 114912724033677) (leaf 4465183)) (leaf 99517413531813)) (.fork (.fork (leaf 123709622509781) (leaf 4374849)) (leaf 123705863905425))) (.fork (.fork (.fork (leaf 851768032564776548909739212824) (leaf 67626072694811)) (leaf 4596271)) (.fork (leaf 4473335) (leaf 70925010083873))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 50467438656)) (leaf 138004481663099)) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 86322064891931)) (leaf 57269049))) (.fork (.fork (.fork (leaf 4276597) (leaf 131403384938543)) (leaf 851768033450251791294591041608)) (.fork (leaf 4325697) (leaf 478410187567)))) (.fork (.fork (.fork (.fork (leaf 827006209981051255051862458382) (leaf 135805324288227)) (leaf 1247920940039705215139034103928)) (.fork (.fork (leaf 140203907735727) (leaf 1105924)) (leaf 141304358969537))) (.fork (.fork (.fork (leaf 59930162520133) (leaf 136903762043093)) (leaf 85218258313243)) (.fork (leaf 4424105) (leaf 767577834835439091427274178582))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 52] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 70] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 60, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424077) (leaf 140203907735759)) (leaf 106114751783085)) (.fork (.fork (leaf 42682916941) (leaf 48934106112023)) (leaf 4268551))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 119311441764563)) (leaf 4260177)) (.fork (leaf 31339638497305) (leaf 757673105447744466510940487698)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 123709622395033)) (leaf 57645927)) (.fork (.fork (leaf 4276505) (leaf 437468783299)) (leaf 68727732084845))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 4358445)) (leaf 4325755)) (.fork (leaf 861672762837928402911926845516) (leaf 4456929))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 26941189365801)) (leaf 114912724033613)) (.fork (.fork (leaf 1119166711812874212685653246020) (leaf 53762445)) (leaf 4506063))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 4489645)) (leaf 66526426882133)) (.fork (leaf 121509793800269) (leaf 134702322065461)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 48934106603545)) (leaf 4309253)) (.fork (.fork (leaf 117111747322053) (leaf 53975463)) (leaf 53746059))) (.fork (.fork (.fork (leaf 4292987) (leaf 48933166964805)) (leaf 1084509830362490931463398277174)) (.fork (leaf 70926084153425) (leaf 56335047))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 62, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [52, 64, 40] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 123708011454621)) (leaf 455456154355)) (.fork (.fork (leaf 96210421899303) (leaf 1247920940039705221737177874552)) (leaf 54680061))) (.fork (.fork (.fork (leaf 119310502125765) (leaf 51133264076869)) (leaf 120407194820635)) (.fork (leaf 97318524477487) (leaf 42414448713)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 43433863553039)) (leaf 457066963705)) (.fork (.fork (leaf 113811198697607) (leaf 1158785629363652716749034913876)) (leaf 57731139264581))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 127008827564131)) (leaf 4456953)) (.fork (leaf 136901614297269) (leaf 51129237069837))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 53328528793617)) (leaf 24740152582149)) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 4268551)) (leaf 812149115899509319876720771140))) (.fork (.fork (.fork (leaf 4292893) (leaf 45099130993)) (leaf 140200686117039)) (.fork (leaf 70927023825015) (leaf 35738221977645)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 4522393)) (leaf 44535388905541)) (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 70926889590881)) (leaf 66528440164439))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 123709622460577)) (leaf 140204444672231)) (.fork (leaf 55530505150469) (leaf 141304224751857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)) (by decide +kernel))⟩,(incC true 16 32 5 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 23] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 6, 46] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [108, 104, 80] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129454243881) (leaf 58384719)) (leaf 56531679)) (.fork (.fork (leaf 57465681) (leaf 121510330736797)) (leaf 41877512257))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 40266702889)) (leaf 51944013910)) (.fork (leaf 4522497) (leaf 4227345)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 54712833)) (leaf 1015176725534081272640691126410)) (.fork (.fork (leaf 136905641205941) (leaf 51129505521691)) (leaf 65424633258007))) (.fork (.fork (.fork (leaf 53926305) (leaf 42334217674757)) (leaf 91819355463811)) (.fork (leaf 4424129) (leaf 1119166712108022117865006071876))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 34638307647519)) (leaf 68726792233005)) (.fork (.fork (leaf 92918464454791) (leaf 4465183)) (leaf 55827081))) (.fork (.fork (.fork (leaf 4588005) (leaf 1084509830141125496230477217846)) (leaf 653)) (.fork (leaf 69826572574823) (leaf 1193447346517305449837751713954)))) (.fork (.fork (.fork (.fork (leaf 57731273482311) (leaf 441898509007)) (leaf 58006419)) (.fork (.fork (leaf 57105189) (leaf 62129722695761)) (leaf 18144022454295))) (.fork (.fork (.fork (leaf 40132468775) (leaf 139104664461493)) (leaf 106114751766697)) (.fork (leaf 85214231748619) (leaf 125906229502117))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩,(monoC true 21 7 (by decide))⟩,⟨⟨(monoC true 26 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(monoC true 11 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 40] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x241c6684d1b99a216346674d1999a2071c6674d1799a2281c6674d1599a220a46674d13999e12d46684d1199a2036c6674d0f99a229f46674d0d99a21bec6674d0b99a20d046674d0999a22af46674d0799a20ae41714d0599a220541714b6d96da3342681ccd105aa333a680c4c319a133fe0718cd099fb2a2c6684cfb8e0a334267cc34d19a133de45c8cd099eb1d0c1044cf38dd215ec2e987ef052e256c0bd88f71326127c03d4cf1913a0bca662ccc50bc20caa669c87319a22e5c5c98cd29827337c66e858311fe29bc06485f5155e304a677cc6b12ee1c0c2c98ceb18da17f42578cef198a31b46318ce506c6130419583bd0bc20b040aa818b19d933be18d8411065533b63668ce699d7318c3278ce990ca339e5d0841a99cb330456d8bcb17920aa40d5874f1991338e6608adb055206ac3a78ccc99ab337c66e8b410b0629bc2fa88ff0192304c5578281011a33542918b37181e0b5a66ac6ef0b0629bc2fa80c911fe33525a0ccdd19be23fc2c180c916762d04670c2d718161a8266fc6ef19bb08d466dccdb19ba2c645674cdd97ca2f9c2918a8d0d860db43ea4cdb96362b3a66cc31b082212ba66bc6a1166e0b5a66ac6a118263054557852305020232669c28300bd333e51e8cce99a31af4667c7f1090d304e6098b37167e0b5c6068a8c98271a846058c1305ae2ce45464ccd99363284665c49d178e2022664c49d19322022663c32b18d225da662ca5d19872794660cadb072532fe3a18618997b0e542d24cbb8ae2169265cc1af0b4932de4f385a4996b19d42d24cb390061692658c4950b4932be01d85a4995b1c4c2d24cab84ce1692654c5a5089e078a653c5a5144e078a652c5a505ce078a651c5a5108a078a650c5a509aa078a64fc5a51256078a64ec5a50b52078a64dc5a503d2078a64cc5a507b2078a64bc5a50956210264ac5a501a22102649c5a514ea2102648c5a50de62102647c6110d51323612886a899171e9c3544c8988761aa2643c0550d51321656386a89907210439c85a4990321041c185a498ff210446e85a498fb21042ac85a498f7089c4204c79954e210263bc8cf108131d62a0884098e71ad44204c7190a22102637c77f108131b6420891b09a531ae42081d509a531a64208a1909a5319e420883709a5319642084c509a5318e4208a9109a53186420870b09a5317e420835109a5317642088bd09a5316e2d2820101e531662d283ed01e5315e2d2801701e531562d28afb01e5314e420884b07a5314642084db07a5313e42080fd07a53136420893507a5312e52986a898930cec3544c47915a1aa2622c1570d51310e4c686a8988317fc3544c3f84821aa261ec7990d5130ee21786a8987301243544c3788261aa261ac6a900720b8a619c6a90a660b8a618c6a913560b8a617c6a904ca0b8a616c6a90f720b8a615c47501e530a604980f2984f29140794c258d9603ca611c3f301e530863bb80f2983f0eec0794c1d922603ca60dc4bf01e530660798349124d305e079851f124d3056079899b124d304e0798613124d30460798253124d303e079843d124d30360798057124d302e0798ac9124d3026079885307a5301e07984e107a53016079893d07a5300e3b086a898030e8c3544bff91fa1aa25fec3d30b0203ca5fdc3d3037a03ca5fcc3d30d0a03ca5fbc10907a52fd64a183d297e716fc1e94bf195fa0f4a5f7c77107a52fb61da83d297d724241e94be987a6013c0004be787a61cc40004be587a60dec0004be39542078a5f0c71703c52f7e1af81e297bb01d40f14bdb945a078a5ecc6af03c52f5e17681e297ab21240f14bd389b2078a5e8c1e3161e16925e7c1e30f0a16925e6c3c903c52f2e0f182d90b492f260f18a970b492f1e0f188c50b492f1623f82e2978702741714bc18daa0b8a5dfc30b05c52ef643b82e2977701e42694bb99466134a5dbc2f109a52ed642684d2976713742694bb181fe134a5d7c93709a52eb60e784d2975728542694ba98d3e134a5d3c83309a52e96269899f10812e8e269861710812e86269848510812e7e0f18159124d2e760f1898f124d2e6e0f18601124d2e660f18243124d2e5e57582e2972b064c1714b93939a0b8a5c8c65505c52e3e14682e2971b1f841714b8b88f60b8a5c4ca4b05c52e1e36882e2970b0c1c1714b8390de0b8a5c0c2e300e21aa25bfc2e314521aa25bec6ab05c52dee17182e90d512de617180f70d512dde171892d0d512dd617185ab0d512dce17181eb0d512dc61718b0d0d512dbe17180eb0d512db625282e296d707244934b69941a249a5b3c697124d2d96165892696c720ac4934b618972249a5afc0dd124d2d76540892696b71bfc4934b598f3e249a5abc435124d2d5655f892696a71ccc4934b5186fa249a5a7c9270fce03ca5a6c927013603ca5a5c927149e03ca5a4c6d3124d2d1e493887501e52d16493811d01e52d0e49385cf01e52d0649383ff01e52cfe493802301e52cf64938ae101e52cee493839901e52ce649388f301e52cde493857701e52cd6493852100012cce493816500012cc6493899d00012cbe17183690d512cb60c182e2965726fc1714b298c7a0b8a593c27705c52c963e482e29647117c1714b2187ea000258fc01b00012c7600085e307a52c6e000844d07a52c66000806f07a52c5e0008a2307a5) (ReplayFast.packedGroup 6 0x3b0e6318c6b18da106c4bb832b02262bc43ee8a790f2d3b0670687c70bda2fa41794eb19d622b0275fc0030a2a1e2275ec2f30bda1f1a75dcc91192a0d7275cc3cd0bcd3ade28a80029cc71d6428c8e629d6b0cac4bb8eb3882239fa758c4bb1c6e2882757cdc90c053ab664f8ca71952127419589770ce61e5c27f8af114f139b621f8e6c9d571e5c4bb4ea991ee127a73cce790f893a9e2ad887a9d4b202447688009d0728ec6d68e829d47037c750c16907a93a7e6a58d8f01460d745548e9d9b62314a706ce0d19bd3a6e271866b045d3a661e687009d2f13fc664c4910ce623b46644e2f9aa638ba74acdab0f493a265188e889d270f345264d4797f2351a741c24d06ca27f26e9cdd30656326c71d85fd1d061272748c82111353a3e18987629d1b05ec03d855b056613dc3ac4e4f994e393c1954e8b8ab613da744cd531b1e23d47174e878eb2398a707ccdf1c36336c70788349d0b0b245414e838ce612bc27f87669d031e5c3ee4e7f895e17f2705ce0b143539f62608e669cf735ec4b84e79911e17e2707cdff1c1e0f026ffcd511bfd39de4a984451ceb0fec1844e7382d6018c4f04cd19b3e3342738cdb50269333e5448aca99a3119c3e78cd102b6333a737cb0305fe338e0c58cc7998e0b04662c037198a338c18d4e5d817e23dc72e895a9cdb1994735c14309ee39a63ac880c9cab39543364e678eb210fc732c66509ed398e159807a9cc3104466180bc9cbf282c4544e5d8cca276427b817b0eb2396415982ef00f5396e2c7873a9cb32a7c6b087149caf20e445f4e5580c624e40b588550b361322729c4c902d6018a728c3fb0319393e64f8ca9093a33664bb8cc119b217f2706ce0d0541314e6048c5318b232540f64e4d8226284a725ca1b1c931fdc074861f15a1391e4328592998f08fc0aa8cc7095d391610e8c369c5f01fc5608e2f0f89390e63f83f09c83370c2754e3f8d4638f6549825d0e8e122c66f4e3b98d225da71cc17b00f6276424f895b11ed38de2c781e49c6b34146ce8d2b1c672b4c5d986209c6336742c28d2b0c4138be44783469c4f30f46008c5b18aa389a716c3cd131138ae28a81509c53011461a81d69bf730046fd4e278e1e17dc6f681d69c4b35440ef4e238536388649c81f310aa247270fcbcf08a538764a48b7505f92fbe2d08bef05bd33565918d93071a2d760ce8b5d053132fe65f89450216335427d87f715a2187c0748a1b020624e270dca6f0b0613ec70cc7f712722b44081861f143603a270bcb191272040c50d80e90c3e2b443fb84fb1826191470ac6c31c272f942914e118bea204c16b4e0f85423836568861f01d2286c705c10312713826440827f0ce230046a9839b0e1e37e40ef4de59bca2c526fcc3d51bf2075a703cdf71311381606183fb079d380e1ee8169134138066e189cb0d362ad26ffcd73124537f633889229bf71c3c0eb4df9941607e26fbc3cd162937d64478a709be7054428a861c9be30fec2464def94160f726f6ca71111e2c2a6f5c58f0b6937a61a38de7911e08826f2c3cd0021378e58a8de1879a2c1a6eeca6f0be9375666e858309f6074266fc1d112c606fc66f4ddf9bbe331c257823f1baa37746e6897718be31ac65483631792374c67485930e0610fc33284f70eb220340a182f29bbf25dc634832a99d3193c6744ddd92ee328c654880917960d8a663c97718d232746518cc71b9a20245e38dda998f0aa418d8411198d376e24e832b1982376618d84109baf37344044dd592ee33b60c58c5f18d60bcc0a1880d0eb213dc332843f098233b41de4dd385520c6c20884af085a17f453c897715e232746e8c4ff0ce612726e7c229017e23dc4ad87ef15962a242c9864f19d613b41de84c1087e199427b8759101a050c1794dcd95b61d3a660ccc10355330e66180b29b9723fc66f4cdd8192337266dc98519b537260548a569b8f1b641874dc590fa13e26e1c12512bd37062eb82149b7f10240154dbd95d21d726ddc3a111f536e62bf81ba9b6f27e43414db5856e20426d9c4a1018d36c653586ea9b5f0cb44514dad8a1605226d5c421008136a6555871e9b4f0dac4684da58a8e06126d1c9c10c7d368613d87cc9b3f11940434d9d820a24fa6cdc5b903fd36661f480129b2f2bdc3b64d95876224126c9ca050d29364616388269b1f161c6674d8d8386333a6c5c9ff199d36263468cce9b0f0afc6674d85903a333a6c1c7430c6536063a1826e9aff1d0c3df4d7d8e86115a6bdcccf09061aa26bccccf014e1aa2625cc4b199d35de2ea8cce9aeb084c6674d73880e333a6b8c029199d35be5738cce9adb1d6c6674d6b873e333a6b4c8f9199d359e2be8cce9acb06e46674d6385ee333a6b0cccf10ae33426afcccf03f633426aecccf07ca33426adcccf15e633426accccf0ed233426abcccf075a33426aacccf0b1233426a9cccf0ffe1aa26a8cccf091e1aa26a7c7430101353651b8cce9a971adc6674d4985ea333a6a3c74315d935163c98cd09a87109c6684d418086334269fcab119a134f63918cd09a770dc46684d3999a200b41714b97972e334269bccd10ebe0b8a69aca6d19a134ce3768cd09a630cbc6684d2f914a3342696c50d19a134ae0a58cd09a5326046684d278be23342692c23119a1348e2118cd09a43333c3b78cd09a3f333c1d98cd09a3b)) (q (ReplayFast.packedGroup 6 0x1acc71dc3471e853da60d28bc105113d6e61d8c39187e30f45bf8ca319422f4449c8f5b017e23dc4ad87ef159622dc5098207012a0cac4bb8f691c76011c68381d119d22cf45a18b45168e3d3c7a084ff09f63b0c7638af10fee0bcc2c980d515a21c0c44d861f087e2b3c0748665143613dc0818759101a050c31d89bd17ca2f9c42a884f0a462a342cd86c3099205ac031866d13c20c4c1e08ce10a0e34ac2fa8aaf0c8a1c1c5918ad30a52124c02d88bb1b323d72674cf5b017e23dc4ad87ef15963da45d18bd11c7632941b18a8919d2164a7b4cf6912722f4471d8ca51cd60d8c6e7863b10aa166c264816b00c630fc6668f5b017e23dc4ad87ef15962a242c98eab1042226c76384ff19922efc69c856b05520744327886508361b7461d8c39187a2dfc70681d1187e226c5df8d39187230f45bf820d1ec6386c5918ace9c372b3c6828c3b187230f45bf8e1b187630e461e8b7f027222447b083c113c213ec7ab8443069e0aac22088e09c372df43dd8a5f159a05b42928e350782278427d8f57088627a44704f638e0e304c27d89e1078234ac01f8f6315862182706c84f137a383470d8cbf02060f0466d8d051c2e38f43838b231ece38cc0b6852914be124c3dd805b16fa22446cc88e09ed32c645674f679a3e34cc6928d31017a07cc41a83051b0e0d0c097874107221c7416e85ef1e0a077270aca5f0f762df2609cc130c8a38525a9c9a30a520c7424982911176096402f8b5f16a62d227b2c6250a513d8e5b68091092614a42c2825e9ec334ac71a82591ebf14a431288ba9cd73d6c05f88f712b61fbc56588b71426328c4bb8ca106562f4471d8939187630e461e8b7f167a2d0c5a28b471e9e3d0427f8af114f2074473584fb0c761fdc42a8ad10b362f945f38acf0c3e13242918a8d01d205ac3618a1b00c6040c33689e1137a0c4c1e0884f19c234ac2fa8aaf0c8a1c1c5918e350a52124c02d88bb1b323d7669b8c3b187a2dfc47089e90c353d6e0e88c3b127238fc77b884f18723b041e08d2b1a6e30f45bf8be9159e0bcc2f687c71c2e040c3838a1b164603a430f8ad10fee13ec7ab8f5b0c363d74294849300b627a44704f5d96fe38ca7adcb2316da30e461e8b7f11760d3c24982ab0a521104310880511c13d666cf86409eaf13a42368f409eab22dc5654f538fde256a7a8cb6d04bd3986730832a9e9f2f245e58cc89e9b141468986e49e97193c27683bd01c209540cd830d004e19fc4be889d101a0bcc3ac8ceb09ee164c3328703087d374e6e98f1b1bad3d263ec84409e8f17b413a4f45874a305c6088a6f10261d8c66b4ce589fe2e645ce8bc91796339466486dd05c202f469f81e69ca7394c3364f439b522b045f8860a99c30e9453788130ec63382719cd9d16da38ca7a0c5831b9633746704f3f9b3a2db41128d3304bd3ace6a986b300fd31b66368eb319d53cf65df83fd021d37666728dd90655332e0328d1511c937366528c9f19830aa46608dcd19953cee6c9814510be2382725c1031c953ce671f89389e6f14541f14f3599ba160c27d81d09e67133c6af8a1e9e57368c69b8f2a9e631fec2754f2f912a1ac409e4f2d9b8632241678a4915693cae4a38d2d0c353ca64de884e99cf338c6734f2785521b72673cc6119cd3c960db88eb144133be15989f30eb2050c27b82f30cca33bc21f4f23868a2c246374f218342296a78fcc3b1b46312c58389890b2e21a455a4f1d9b46312c20785969ccf0f344904ee195ca101477084f699e30d8c737825503360c34013867f12fa33c44068cef1ccd3c6e64c8ca11946336624e8cd906553c662208f178fb20d3a716ce2d124131b6636832a9e2b368c625855f012e0b3c2cb8ab51e2738ac0054f1189f6372c3504f0f804a1acc5604eb597423ad2786ce3b178e374a785c62505c93c266fb825a9da306dc7684e4f995225dc65385fd1c9e12ba739c4c91ce60f02783c80d02853c161fd80c29c9f32947278bc710120cac6e68f0388220aa418d4ec79742193c4328ec708353c065e08ac31c813bfe6a18b109dfb13fc248867311da332a77dcdab049d3b0e5d08ec29df31fbc0904ef784ea17b45f482f29deb0b3c3284ef3863a00245e64ef19296164a766cc7f1906194271dcccd095e10b42fe8a791c7625dc766832a9ddf36cc1eb4eed92e204dc280834514fe2c242cf80ef0eae19f46374eeb8d663b52774cdb316213b9e57880d49dcb163c0f84ee38a8a213a770c665101a10fc0a18cef05e53b4e6e1871b1da539b673682f29cd71e5c75587dd0b26044c381841b087e318c3328e6b05e53b7e6e287fc9dbb199443d82709cff39fc4bb4edb927221542cd4ed9817a127466086dc9daf103c0304ed59b0e1d5c7174ed38cee387272ec66509ee1d64159807b017e2b943e188f712b6276472e817b0bce0bbc25b80cb198d3b4619480509d9f179c1e680ca9d9b2bc46518ecb89fe2024764c8ed092133362b582a906361d9c20884ff0656124433988ed19993ad62768ce30c9e106c62f8c611d693ab66e9864f09da0ef438184c10b260d8c4a58ead0fb9331e2898c35029938fe2db8e3e9c7b076471e4cc5998a1a4266fc2a119bd39be73782d299c7338c3664ced998e33b2664c56b19913a96752896c9d8f3aac6308ec594f22bc41954eab929633a43ee8c5f1d55) (q (ReplayFast.packedGroup 6 0x3d02822c8b11e81410e3048f40a08318a47a0503f93a22d2281ec195169140ee2aa8b48a073219c67a50378b8a33d281ac06d19e940ce2e38ceea0632544677502f82ea32aa816c35b195540ae29a8caaa05324ec63750278d76358a812c4611ac5408e4b78c36a043073460d501f8d3a306a80eca111835406e0458fc2a0330bec7e15017920629e280acab70fb9404e1038a12a02323dc05f4cdf95a2337a807c8b3068a20c428b84ad183538a63118c491b26370c34d80ad1c513c7e55d8dc31912230c78f4f0f9b523c3a7c1cd3f1f053bae6d48ba3191a3baa797cd971e5d3aae6e38eaa96bb364c5ae4f3d9b863cf276bcdbd1dad3bfe6d98efea01b36d4446500b9b660012804cdc31569401e6e18794a00b370c39350039b8610aa800cdbd00c136b66d683149fff36b427e4ffd9b5a220a7fdcdad12c93fe66cb8a649fef36bc3134ff59b5e019a7f9cdb70a9d3fc66db89c89fdf36dc0c74fed9b3e051a7f5cd9311c13fa66cc80349fcf367c4bf4fe59b3e08aa7f1cd9f0bdd3f866e385669fbf36cc29b4fdd9b8e20f27edcdb311913f666d981769faf36cc1ae4fd59b2e028a7e9cdb512a53f466da85ca9f9f36d408c4fcd9b5210da7e5cda915813f266d4824a9f8f36a40284fc59b52182a7e1cb1d09cd3f066e38ad69f7f2e943e04fbd9b3e09f27ddcdc70d493ee66e380ee9f6f365c09e4fb59b2e0c9a7d9cdb303cd3ec66e3838a9f5f371c3a54fad9b52027a7d5cda909013ea66d48a509f4f36a414a4fa59a4224027d1cdc3021d3e866e185c29f3f364c14c4f9d9b52197a7cdcda90fd93e666e188609f2f2e8c48b4f959b26276a7c9cb4d12153e466c9855c9f1f364c3334f8d9b2606727c5cbd111253e266d680ce9f0f36b43454eed9b5a27f2660cdad05793e166d6881a99cf354c03f4cc39b521e826efcdc300893b866c981d699df2f4456e4e179a6e385a73ccda31cf133b65c68e329e832e5c7a04ce59b6633927a8cd9d1ea13b4e1bf8ed29c6b2e3471a4dff9b3a37fa75dcdb31d75334e6d18cd29cb336cc72c4f339b8e3cca6a7cc051a9d33d66828cf49c3f34e470f4ccb9b8e332a7a6cd971e99304e6d989291a36169a70ecdc31c3933565ca8cd49e7f2e0c2c28f3e9cef36cc5cc8b9d078634042d34ceb9b860dca7a2c17b13b2256a7c0c5150cdd3e0e6d98a1709e62c4270bcda300be0a7430d4b639b7e21e279acd9f11413dde6cf85089683392c3e385ed168137f66a88d9d04fe37f27bac26300da33e47ba8f771e5e23bc181886b1c263d5c65f8e6f15363df467c82631e5e36dc58d8f3516c6191470b87c703a23e0c60c8c5518ae316449c8f81151a2abc2fa8f45062619b4031816b0992166c5f4885505e618ec2a28bf117da050c675884f101a01ec3ac840509ee1f0c33289a50c2a3b5c73b853e9f0733e41318f2f1b6e2a6c7be8f3516c6385c5a1836317d23e0c65f8e6f1eae385c3e382f30bda02fc60981d109f605cc1318cf919da33bc0a18ee100f620343e1875909ee199449c843f0c2a130429f8ddf077a0c6c6618ce7017a3e1461d8d711b3229946ca8cc10e5a35c46258bcf191e13946c28eec998333042af823312d23c741ee81690d5a11f42e58db1181216b27c2c84f0a8a21542cd84c902d6018c4f0854b07822e0c7194f838c7626f44278e1303a2191458d8be7151a2abc2fa8b37127221542cd84c902d6018c3368313074a204c40f82d69bc337844904e179c2e074279ac4ad166e0b5c79a81c5109d3e062f68be905e533be7b88cef04513bde1e6880e9e6b38fc79a87f715a2187c0748a1b1dee3e0467589bd020624e27c0c64300f533ae7b882b30eb213dc332843f0e06164c4f98cef02860bcc7278cea9eff10141594f7d92c22e147954f7b90b6331a7bcc53f12b61ea43f74f779a0a2cac0068cf49eeb043408b813c96c7098c67c87070b8229945b187b70e0e2c8c5c388e09ee736b40954eb3988e23d46e18c8d1746362c0c88eb29c271b0c7098b19159d3c8641c88bf088e3c827b8c027197f0c346e6c19b1d6b0954737ce6f01c20ef475a831b1b9a13b465f864e9c7f38fc49c4f6f877a1302725c9391c9637527b6c73d1ed702947b3c5d319e315ec79cc6e91ec33d8422e8f389e9706047abcf571e96374c6784cbf9ba60d8a7abce4f1e953d8620f8be905e52d065f482f298272d046094e1b96322b3a7b1cd9f0622270a706cb831b3a2db44fd8d250c4133266e382dc9d5734fc18185669cd736b42ee4f5d8d720f1a670cb7b16ea05cc0368d051c66344c67a4dd397962f246e94ec796362c6439f831d05222d2266bcd9f1385383e6e487e499bb337416b4e799a6e049c5c282589d6705bc7598e7906e52ebe6e38567175e1d2a760cbe905e617b43e38d9703a23b0470789c50781372e79a81d109f6160c6e58a6f0d42336c59b88350dea0b5a6eac1d1182e304427d8dd51b96335a73ec43909d531b65c28d3711e210e443082591e2f3c5c2384e3d820638f26e7cdc71a36344c56b4c539b6224bc6294ddf9bbe373c2fe84af045202fc47b895b0fde2b2c5448593082231b419582f319ce050c1de8e7d10193b0e6008c8918921c3c0eb83731cbe07e27a0cb4b04913cc65528f309e9f34ac7394b47973e2e645e085990a992d16557864499d3269475987c5111e) (ReplayFast.packedGroup 6 0x394c7349184a3172f2c5e491899e4e3b6464c8dd6a30f3b8c76d8e5316862cf46ee917da2fa3a3a709cbe71c25461631d8edaa307304c74551819ada44ea8bfc18916f6271a8bed113181638428bdcbcb179215ac74b4e9f9b66365c74f4eb19b5235447584e2f974636a47174f2b8c8e364c5c88f2b1e322382674cc8d174633a276acda917463b52744cba3190a3a22704cd931b3a38228bccd371b46102c30d4f319b862f047984f159b8630fc78a4ed18a9636a47684e279b2632247134e01990e30fc70051779a1218943cd872e9cf72f3c0b48a611cf545d668480e713221cba8b9cd0914aa18143975171992e16c450180d6a2df325c1fd84b101ad45b668486e3009a1cba7cbcd070c5e1dec7cb516b9a1218bc218872ea2d32f3c44785011cf53e96648888f0eca3e928b3cc97111e208c06b51659a0e07847cb51639a1209143975161979e04dc73d515f979e0c8473d515d979e02d473d515b979e1b8473d4eab9a6a3aaa796c8c3187e3cb25a3c7fb16562d1a6fccc431b3a35d46008d511b261c8429589591bf20b7a792cd511b3a152c7924e3196da2e2c7184edf99263b7a8accc931b8a069a627cda7189e06d28abcb6d1b3a11228aacb6d1b3a1ec28a9cda712f145466d281009d2b2e7c74a4efb973e3bea8a7cb991b72162a8a6cb991b720eba598cd95166224ca8a5cd371b461eb28a4cd371b46017a8a3cd371b46110a8a2cb6d1b3a2b4a8a1cb6d1b3a18828a0cd371b46096289fcd371b46186a6d8cdb118b216b289ecda31896165a721cdc11c8544ee6a88d9d124538966ce8e24a27335446ce8a2097df36746a88beea26f36746a882dea26b36746a885a09bf731246c98dfa9b5731546dc87d098a331446d58c5b105944ce6288dab18b60b32898cdb1166a2a62897cb2f0a2a176c6a3512d965e16c40948d46a2572cbc447840d1a8d44a668189bb1a9d35fe59782191a8d31366d28c4d1afd360e6d28c4d1b0535f66d28c4d1af936066d28c4d1b01449e5c087d9032e1faa892cb8114aa155c3f55123970218bc32e87eaa2432e044ea87eaa23f2e0414987eaa23b3484312814f0471339e5d181691372339a88dcba30a2a18e4673511997460f341398ce6a22f2e8c44787c519cd44565d1817f19cd3d2e49c81f31e961ae43c14e3d927238f40f94f5d92723d2c7ae4e578782395c223856299bf0f0466f80e90c3d3a3e0e88e8f0d413c4678881d09e433c840e8511383a20c4c1d24e3f83a213ec2c14f0785ae20d4343851099b70b5c41a881319b53b9e1958ee711353c0e781832a9edf0cac1d5833899c7106c1b18ce31edd391e723841a9c9b393420d4f6b86c614fc7b58a8900b133c61b184ed1edd333e66783629edb3db41a583629d4f05ec1388eb51d4d3d9e7b3829702f53a2e0bd8eb51d1537366e686d704e13be61388ef919e132fe17987c3197e10147834f7185e601ec7b889f302853d1e179884f1e8e38fa734c2f31cd2050a888c0310d413a96752849c9d9302f44048ec911113c9e79380bc9cdf39bc30a853ea21f1ea429f4f7f8f8601ec65f8f7ea21b1f0c03d8f6115ca127a885c7c315ca02fa79ccf39073a1f0a754c07b1d523d82662c977113633142fe4e819d0225da7abc977008e0252771cf571dc52df63ec862d16f933d63ec84ef19e944263ec8356a20f1f6445a51058fb21162881c7d908e144063ec8ac4a1ff1f644604d1d8c4a0fac68e50fd8c4a045467a50fb8c4a098287cc625157143de3128736a1eb189403e50f38c4a0aba878c62504d932ae0b488c7195531be0b485b318dd43be0b486f8a1db05a458950eb82d2275a874c1690d01439e0b48728a1cb14540fb8c6e986f14540998c36a1c7145433050e18a2a243286fc5150079437628a8374a1b7145425350d9879a0f846374d63879a020c6b14fc3879a1b047e150d7879a0e3a86ac3cd108d434e1e68aa29693039c46d8b48a1a3039c1808cf4a19f039c54750cd81ce1c32865c0e704ad2f3652a89311799432652a88cd1f7d431e52a85bb1a39431652a89af16f9387e52a85391c3d430e52a8286a18329540b850bf94aa1c2285eca5506a542ee2d882791ac542e62d8888b186d306e2d88591183542de2d8846b1f8542d62d889f699df0fec00f8ceea1670fec3158caaa1630fec4188c1aa15f0fec42e8fc2a15b0fec2b450ab87f60812854c3fb01f1429e1fd8a0ea14b0fec3aa4f8b8dc60c947c550a38dc618d47df4f938dc60edc7c950a18dc60a445a4509f8dc60ea284ec6e31331426e37186e6a1331b8c22a50978dc6152284ac6e30b91424e31783db1799424631780151a39423e317865b16914236317826b1c3d3d0631789951e81422e317894d19e942263178af4a10f18bc42150858c5e0b6a841c62f0e4942063178162a0ff18bc51a507d906a128c2884b45906a29bc66d4e13951a1c1c5a28e12a0f7223c4d68caaa0f3223c0078c6ea0ef223c51c8d62a0eb223c2f28c36a0e7223c1688c1aa0e3223c469506f911e135a836c88f039541ae4478718a0d30ab47c55067892e3e2a832c8cb1c3d418e0bc8e1ea0c31e3470f505f81f62f3282ec1ef1799416e2d78bcca0b30d847df5057936e3efa82ac5a31f7d414e57c8d1ca0a30d6468e504f84d22df2826c45116f9412e2988b7ca093057c7a050478a36)))) (q (q (ReplayFast.packedGroup 6 0x442c7a98b41199e465c7248ebd1c154b7e75e8e0aa5bb0c5c7c651b3801a46ca96dcb871b5e1ecc96ccedd25af227c7c652d58ae63e32969ca951d0d4b4644c8bc322c94b3e6ab8f349e7b15ac79e8e1d1ba215d464c8ecaa59b201482a52cb91aa44da964d0c31f454b1e37b8d3b15be4232962cb830bd63d42961cd31171e126c8a252c19656412a95fcd3507a2098c53484771fc2346c7db52bd9a62450a95dcb8f0176451295cca471f6d4ade67a9046a56b05bc959c5d119d54ac623c85511df94abe86187aaa55b3c4c67552ab9a22343c82552a99a864232953cd11024e04e470a8bdd1de54a9644f87a31f094a8e7038ceaa4a730fc7248d1f1a5e348c6958f271c42494c73952a1978a419294dc7ab159a42fc94d8f40a53f36dc72c529da17e411294dcd132291387e3498b2d1a2a344c70f9044a53334b489f52979be633aa94ac82519fe3d02949ca4913963bf2948ca49139648b26f2cde522753a5e2b5820d11e23a5a947c56b1726452470b820d1d2d4a3610688f11de54a2e45d90f31f694a2618191d0a50f2e2c6958e16a4773c0c0c8809724754a1678186cf0ca648ea941d15d1b1a3d12940cc8724ff36148b44f95913e3e5293ed27d1e0549ce69d9272a4fb0c14145923aa4f749ec7815269a4d2388292dcb2d24b5345e5968b85172e2a6c3498bc52082345c689904b027244fa93dc9cb149248ea93cc30319f63eda93bd1c9016e44fa93acd3f178212cc939c75320c149c69388f02a493143c16792489f1f40446d788e31dba227c7c7527188f2154491d526fa27e49b64f48feaa4d72c9c1528f9ea4d338347395267970e49960a28feaa4c736bc6634ded9bda3b82930c09703220ddc91b525f970a34b48a4525d8ef244f28f7cc8923dd496e67f88252081496616790029bc744f46f1921c9d473a8c661525799f2495659591a8a4a7084490e5251a406394a927cdb90b7a410467f8f449d9f3b3c72c524d91e2492e106922ca49338ac0979030979b42fc59e8cf71a5a3d048a48e1717ae2f326b0cfd51ac23ee2873d0e713c53e463d18fa29f1f3e3c5b98f90a48f327c6528efca48b2f047205243824e451a91fc693247d49062598d4320c148fe67b8b2d208148f66528c9f1e0648ee91a8ddaa4733a3c59b91c6a46f3b647939235978e375a919caef1e0e41f459b9110a4632cb453d9040a45f2e144b09146a45b375c6e84de99bd23f22915cea1102d48a62b585cd072e3a5a913c00d236548968898edb1ca5378661d8d7112d21b3c6648de12419318e5c381451f2946a62cc9034a2df34248b74c6b98d6318c8d452239742391a910cff9243f43cc45d521d854e44d290dcc8d00ee446a90ccd3122ad485e2de88e320013c6e78d864e9ba7374c3275215971e2e4c9018e72a42735d489a5211a30a39ca907cebd1c1548362af913ca417193c63e8e7f199a24946428cc523432e248d0520998c247da903cb3d16863a3c66e520588164502901cee31db5480660b90b2a3ff342464b83cd0586035a8fecc9f203947ee7dc8e2d19d547e671f8f11168a302c5208cdca3ef1c0c5d08ce31c8e393c32751f58666375a8f9cc3f0d36377a8f8cc3f23df1a6c80451ed84fe271483e8e12a3d73aa47a98703199e10fc5a08e651d0d47a653b898b239f3a3c66e4e398b7a26941778fc91cb2225c74e4e8d9c7e3c446058cdc9d6b3ad40fa877d1d193d867b0800d0b3238e2679ccf31ec1475e5319158a3bb3af47a391bb159e47747058e48a3bb2c8c75e8e3f23ba38fc5918ebd23ae38fc8cb8b231a0a34dc59b846d19fa3c448e787ab159a42fc7a09147024e04e48628bdd1799473e2448cfd08da19c461c8d9d1646341469b8feb1f3e27a42b988051122451c0b3834f0a4a22ec8678cf516fa42247a090f3175a2f74893874d15fe453448f878723a22d146b989c51d82150c8e783cf1b4e3c148f491771de61a2482c51e9a122348c71e83871fc6371482c51d799ba302c78884e912c205148a3834f1e923faa8eed1dd164613a44b08145228e475c1a751dd9e22302c66e846d1c16337c6959149069e43fc8ee5199a22646628f3d0f31f6e34741e591dea3cb34ac8a151e3a39a37fa8f0cf531df204fc75451df880245428eecf4923b7450c8ecc8051fd5475e7a48feaa363350c8d851d5915e091c8e9cf451d5147466968fb6a39f3b042a191cda15e0f3a8e5cfeb100a47266959142a38f444c70851c59cca404488591c523663d128e2ce652022442c0068f44a373444c8dc51c3987247066ba8beea37f3c4471f8b3719b946e666d91b9168946f661e8d751bf946ee58d8acea3732cdc7474f6d9eaa3db47a99011168146de4ba9164a36b2b0c38d8f989c3f1a4c70f51b39656340481a4efd8ad63bf28d8d00b1dfe133489851af9c1639228d4ce81235146b654d856b219e374479380211a7641928d5cba11c8d46a65d08e4ca34f225c7e951a5a18610a280ad01717962f2480a8e811ede32746518ea4a34731846348e811c99405e8bd8bcb1792405c7628c9b19423a928d0cac31e61467e8898b43167a46628cecd8f00ee16f47ec519b973e2e648bf910aa3332d1466d8c0b1d1d465e5a18f11167a302c71f8cdca32b2fa475e519397d241e28c8cb3d19ba2d0c5f48e691d1e463e31d8e54a31b2d0c5a28e8f17d2) (ReplayFast.packedGroup 6 0x375466e8e491db6394c7398e8f238e2e0c69892e526822c8c2e087ab159a016c99d90bd211643cc7108e23268e3cbc7fc8d651d0e36dc5178d95265e443c74991a6a6c74b8c6678e191ba949de87991d0a6bf09fc4408c01187a37f46fb801106aa3b82997cb071e394d260db9078a6832e1c59181450b823faa932cb871646499297cd2f926924d02627ca4726c135566f38fd8a6732c5c5208d2d19ee2cdc8e88ff9145e21ac5238b3116721ef26f2cc010a561c846f28ee0a14b1edc131903521933e7c2008fb6a6a735b49a95349a5c23af47058e491c7e37749a492e5265612245678b291a0a33dc5cb8b3d168243240a98f471a5a29045c290a5170a09fc3388c01187a14ac77080111bee37f46b38e3d081648846ca8b05267142968f590a5148e47444f68679100e42fc67a8f4119a644fc3be80d922463efa852cb85148234b49b08e3d083a09fc3388d51180230f42448b29162e33dc59b8e3d070e359c6fe878b079e37dc7288f05214a42bc0088ecd1e6a3f8c63d8ee11aaa325c3a49193189e32346da907516de4cbc40387bd16623fe2864cebd1c16392471f8ddd26924b949958be509122b3c5948cf7167a4b8466f8b831a62432475e8e0b1c9238fc6ee934925ca054c99550c99e8e290499b8e3d070e10741c890c923d64d7c9818b39148e47444f690bd217e49da7dfc1391c294d8667b8b85148234b45948d05172e102c97e9221069e149445d8cf521123d04981932f21e64534191821f1f6e2f6c4f7895726c21f6429e8fbea6c31afc848535f970605b4292927696732ca46828b39172e42247a0914d17b645ac84850c9980230f429586431dc21e045858e51214e42ac97a93191bea3b3462890c9185e3234644865120f2328472150c99652261c2fb8da51b724ada97acad925e94d2699593491a5a22ac7a353499d7a382c567935919be2e1c3628b291a0a2c5c9958b41167a333c67b8b972692122461290c8a6933d1c8ee8b3b1fd63e7c4f4889125320d3c2928b7d19ea3d045d68bdd26914d765ee935ba24e0f9c8a64ff395c62fbc95cce3722292cee3d59355217e4bf2864c67118722e1c3628b291a0a33dc5cb8b3d2192227c448934b16762ca467b8acd00b64ae49974b3b9f3e4cc447388071f6e1004435903919ea43141f3932d208d4326864867118722e1c3628b2919ee2cec5cb8b3d1fd61cfc3d58acd00b6427484f8f41211643cc77d8ff91f6e28bc86080d9018a291c1168ef31fe64d2a864c67118722e1c3628b29162e33dc59b8b3d26aa3fac44f934b2662201c3de934ea57343cc95c4ff382c23e12860cd05123e43e4844907f218245345ed8bd717ba347470a86bf10b20c8c7f9895713de43227f9d1511fe62ea47e04f0d8ad63c32873cc7f19023b348738f72a6b32e1c3628b291a0a33dc5cb8d3126b238340b690bd20fe3d0484587ab13da3fac9988fb71122247c9ab8e14a6b334c45c386c516522c5c67b8b3726aa3fac4029143134642f484c89ed269d4d5e5d69150a6ab33dc59b873f00b64264879934ea6833af49a05353a6a646027e1d13b26a70cc489a53519c0e44d29a0d3411816337471f92df1c914d0697c91af263a2b3c9a09351159e33e497091af180635e49a98fc3170a34b47be834f21fe38ca7e1cf111c1639229a9d30b1b32308460e935304fe19c46a88b85110230f45a092e3199e2f949708961243e4c3c9108a2f1c7a36547b58d671f8637f48f5878b079e3adc435906d1bea4c1485793211ece299c24c8c511e46323403b8236a6a73c447058e48a6a33d1c06991aea6834b949a0881f1e8d38e62198e38a69f3edc7fc8a2f16614d3608d9140a69747ac8f0854b239a46029a4c01922454d163c89345046d4d1e698914512ae3cba9a2c56518a14d0e69385951ff14d06591933f1e22382c724533f828a2584795533d87863eaa99dcd311c1a165485e89ed1ff14ce67e18f6aa61f251c2ca92209f8714ac44b8ee11f86004290fcd2d1efa487c79752219a5a488489f52f9a5f24cac890930f1d7a46bc98e833725c94cde6958b831c1a3d7c8bc53359ba200847935333991a1acc67351219d7a4c6e98d8b44a61f4be499592f91d7a4c3c37a91aea1eb2eb45ee833d0e9a454487a9120a6632c945c38feb1f3e2244473932f99fa34145cb90891e824c0c70a932d97ba4532995cb371d7a4c32994c585007e4552993cda5198d4c9638e8f34a647340498151679a12459a990cc91192e409295acc8925694c6609f829f215d46be8d792f0a61f3d1c75e930f26322b3c591930109d23c447058e48a63f3864978531d9bba4c6e8d78e3ea6334c2c98bcc39262b2714989c6711bfd4c464e28dfea61f2d045f38be50f1629dc839530d9c323c42985ce0b19bd4c266809307878640d2982cc8318fa41d297ccebd1c1639244c592f8a6070f0c84552dd913e4b72980cb87239627a405b8feb23ca3d9402d52ff83663b2a97ecd2322f13cd61c88f34a3472e848d151cb964634ac5c3913f069e43fc7a491caa5f7323488b52f99c7e2d1297bcccd05c21d9c7748eff1a7e3b6464d8e60a5eb0ca485752f38366375a978ce3f19b94bbe89f92ed8f1e4502975cee71ead4ba661e8d1f1a5637f473952e79d7a4b946ee8e0b1c9238fa972d1bb1c254b8e70c9196a5c31c0c21f8e651e72)) (q (ReplayFast.packedGroup 6 0x4c14990902e9fbf3f647ef86571d39413e5c38f9f1fd60ee4402904f1eca450a9c5cebd263934963db8b2d1a494e268ac8fe2a70f1edc67e8b2d0d8a2e1c81a8d25a082243c7cf4fa5a0f6317c7d24f5f964e0a945ae51cb9fd62da489f5301804248b28f4c4e918c5314e5858de70f0242a47ef8c531fb14b8667c8b2b0d8a40d44319040a13335b45f752f9a5f240447a9909926c64b84381843f1cca47a46088c171baa39245678e690c764d8476d8e532602347c6b98d6f1ad239cc7948e210816472c9728f5f02e638327afc7d31102389c5a78ca9194e329464f90111ea63d548098efd1eae3b9c7068f5f251a268a96acb871f4238745bd92d4a52f235c94b90009c07388c70153799a4a4de2701c8af1e3a380c76b53678bf233aa948cbcb17924a42915c1731c69472e9c191caa6f327ec7a85301a1321a3c8f492f920223d4c6088c170e0610fc7328e690c764d8476d8e53159e375462d8c5521324d8c97092e516464c045009098a6033ca49c1930126f239cc9c08c39138a19c49158dfea6f332a47a98f5520263d5c64f8ca51dfa4b945918b871db637547248b4f194e1c0c21f93011ce630e44e286711bfe1e2c71b8eb709760cd446f937923d64d9c3d58acd217e4c8c97e8f451c42352c38e86631fa94d9e7f58f9f25ba4d9c4f48daf071a3b7429291471dce37248f75385a1862a9470e538389d211b48e753818f6e2c8c5c392651f3e3a3c6d78cdd198e33f49bfcda520694df634d8f72a6f712f46ef53799952329c4d288af26d94b765c392dca5b32e1c6d7856525b14dde3d590bd26eb16142f59154a3cf316c62b8d91113e3b7409f90b703463ff2981c7d7239d47a68f48acea1332b3c381843f1cca42648f48e691822305c9815123a222290470852ada55a44f29b2cfb7145e3fe2981c63b1caa46e29b3cb2316362c649339331211d476e5c3816d159a476a8f4d2f920223d4c3819099199e10fc7328e690c763b6c729919f087e3994734863b1db6394c8f452ed88164bb48bc4f5f9706102c7068f5f22814b2675b88df1fa943662009034a3d32d0c59e91e8979b352c7ea4e5d8ce244ea9b7ce690c7542666cc870325c24be48088f5326c642649b78b3d199e397421f8b291cca39a467c81c51e522e148e889ed179a201a7c7ce99198e38944e9936ca6c337749318b3d166e3b6c6678e53182e3a3a72ec43f1cca39a46548ca718b6316462b8c551cba21ac5238d9919f207147948d2d26c24ce459c8806a6df4b8484c8703087e3994734863b25f240447a9936326de3ca47c78b851a5a33e46088c171baa33747248edb1ca63a3c7be8961069e4c3c87f8e211c6643627c7cccf1db6394c2568517240d3b2664680770f213a4e5d08e4ca34f323483c5263a4c6333c5a18edb1ca645f2931cc111caa471a86cce731ace4d7a9b7c1c5213131de33893529f9f32a46538c5918aa379c83c80771cb139766db8881180230f48088f53087e399474386430a563b8472e8781161600444778e751bea3a6488785f7112e32347e78fc718ee464a84cc703087e3994734863b19f22c5c97c90111ea64d8c9709099167a2cdc5948edb199e394c60b8c5518ae316462d8e8f1bba4b943628b8726de1c0c21f8e651cd218ec84c8edb25f240447a98b3d199e375459b8e53182e3a3c6ee92e526b239cc61c86710d8a39246548ca7194a327c62d8c5918ae31545948cf9162e4b846b690d91ada30e43388cf926a61e2c1e78df71bea39d49978e231a4e498c33c8fb71ff236dc6ca8a2f234e443a86cd1eb21b235b461c8671170e1b145948cf920223d4c21f8db707f211dc4358a47221e3d1474980cb265e498c71183e7208e349c8a68bc717ae2f7485290111ea63d548098f571ede096c5c38efd1d921cb478f8ed7242e3b9c6d78f8f1dba1e8c96487aaa1b34cec7db8f4d1a4e36547108e23265e37dc77b8eb921ae2fbc79a8fe31ab2355c63b90d918e22b8c7ef91591e8a36d49819366a6df3ca46968b3b26de3fac7db8ff913d2227c6db8d95145e4a6476e910f069e299c7e9926321b602629b3c7bd16614cee33c88071e924cc2749cdf71d2646045f88bed1fa5498e5c38f4919ea3e7c6d29262a1331c0c21f8e651cd218ec67c8d05162e4be48088f5326c64264381843f1cca39a431d92f920224cec9b4843f1cca39a431d8edb1ca6207c4559206a6771c0c21f8e651cd218ec97c90111ea64cec9b38ccea1333ca469b8d2d170a42646088c1719ba3b6c72991c71d1e4b94591933ea133333c5a18bc91db6394c8be92e50c8e2c8c9b78fb71ff228bc9b98f9f1fd627a42b9880511224a6444f8167069e149445d90992136441467a8b7d26ca2cc48a98bad2246479c57f86bf21454dce5c2873f0f56426485f917916614dc65c2926f8f6e2a6c937536f970a27b433c90bf1e9249ba9b6c54b1e1e3b448c9536b86062eba9b4cd6d187633e47a98703087e333c6088c1718aa31646ea8cdd1c923b6c72991c71d1e4b949a08b230b822b3402d908b0ce243cc6d293431c42388c9978df71dee3ae48c0935317da47ac79a93031ab2355c7ef8f44a2fb45f46ee52a5815e4a929b3c8ab087e399440f9190a6cb2c8c7cf840121154d1e6988b8302e638ca80ad0172346405299dcc3b19f240447a9843f1cca304460b8c5718b2) (q (ReplayFast.packedGroup 6 0x422c72653bf978a43129d8d3910d1e4e44381843f1cca4ec42569190a7634e444408c3d1b324ec48088f5326c61c0c21f8e651cd218ec97c8ccf1822327c6ea8cdd1dfa3b6c7298e8f237233e40e28f291a5a2e147be834f253e39cc13f8671271e3a1c1e28f7d117643cc1a7910302ce25846968f53199e32a46538f5520264be438193bf251a38941e78e3727823e4c9d353c59dc24e960088deb1bee38940db93a4a71f33e4595938ea51b2e147ab8dbf0ba23b9c5e0928d15863e627c9cf53087e04fc44b8edd221e03047c953c19b2a24549e053c39a6227b485e8e32a783443c44b90ae9d27405462f8e92a77f36dc2a98fb5122a443a9decd2d1716450a6fdc67104fe220461e8c010e1e38246fd93bb0f0238941588f22a7634e449d88ebd066e46ba7c9c0851f254eee6fb80112773220477053b1a24236649d853b78352359c7e153b199f23af497192f916564e448d791e723d6166484585251676034c7a351e79d7a46bc5ff8cf916824b8c66792f916562c6c58c80d31e8e34dc6968b851676059c1a78525117643fc67a939f21e636947b38fb71b6e4c6c9858c4323ce4d0c85051e79aa235346828d79163638f48b58d67035242447e18d210f164e346f380891fb12cee7be8e191e214a7e1a790ff1c654e465679391253e40447a98703087e3994734863b26c24b947638b8719fa4be45968b3b054a16648458acd1b323e7a59dcb371e223664381843f1cca3a1c0c38b87167a40447a98ccf1952329c62d8c5918ae3154734863b1db6392467e92f9165a2cec5c38703087e3994743818720223d4c9b18b3d199e18ec5968a011e5234ac99b8e210e3a0e449d18f9f1fd636bc8f34b3b9ce619c461c8d731bfe3c941e789731be22cec56692d71f3e3fac76e8daf1b224ec294fd32b27214ec609f8ffc96774e7c8458f451b4a264c72c53a399fa2cb459e8acd27461a4c7a04ec79ea61c0c21f8e651cd218ec9b092e5170e3b6c7298cfd25f22cb45a58b3d23721b1476392f9166e3d4c381843f1cca39a431d936125ca3b6c7298b4b23722e1c3628b3d199e3c446738e730ce232a46538c5b18b2315c62a93631c9233f458b8b2d0a962cec61c86710e0610fc7328e690c763b6c72991b925f235b46558c771e4a388c2788869079e25cc6938df127622b3402d939f211643cc7a28da5253e3eda9d8d2d71cd63b7259dcf291a5a2cec7cf8feb1b5e27a48f38d9524413b1e8f5926b8b3249ac9d5d0fd00b539ae09f8e6a9c9b05b47194cab9ada4d4c6fb932ea56f33f459692b71f3e2b3484588631e81339e5c38cfd1a0a2cb45cb86c51a62339c6988b170f564d5485e8e0c99cf3fac40288912286413e8279369a11605b295bccfd165a080c58092b6a7232b3c9c890111ea61c0c21f8e651cd218ec9b092e526d22d0c381843f1cca39a431d8edb1ca63a3c8c88ce714ee2d129b4d39120223d4c381843f1cca39a431d92f9199e304466e8edb1ca63a3c9b490111ea6333c64f8efd20223d4c381843f1cca39a431d936125ca4d8c65590111ea61c0c21f8e651cd218ec9b092e5170e333c6548f55194e3b1474090131eae3b6c7298dd51c92316462a8c1125f22cac9b1873f0f562b3485f939f1e8a3934566939f0f5642f402d8b870c762cac9c98e0d1e5238848748599275638ca726ce7314023ca49c18961228e4e5497e928d1a263884773908b035231146d2859907be4c447438e4d1c6e17446c78ec699574e5c5008f28a6d340447a98ccf1822337431d8edb1ca63a3c8dc90111ea618ec9b092e5199e3b6c6ea8b2b26c62e1c99f93411e521eac85e931b26d239ca975d0130fb6271c5e08bc31b5e39347448c5f25d54ed69cf816d1c61339e67c90111ea63d5480b91a30e0610fc7328e690c763b6c80a917b232e2f2c5e48b43169e4be45958b8719ce4ed46cc8703087e4be459592d71dba2e1c67c8f531cca39a458b93631f3e0694655908b0a4a201c3de881f1e5234b49d853b59d0e0a942cc90fd15663a6c8cd53b3804a4ae29d8d2fd269d4ebe706934e995736bc7a98f552026369400683df1e8a39346a68433020e317c6c78fd91eae25cc09d8ee71c5638046554ce799f22cac8088f531eaa404c73287ab159a42f49cf908b1e8a36942cc83df1a9a3a1c7268c5f1b1e4c6c7ab8e731ede009475280891916339c356813b1fbd4eb61cb85cd1de53b1e6429114a757344c87e50e98e3a35bc8088f451a963994743818713263f540cc83851bce43a47eb8d591c464c9298dcd311c654e469c88acf26363af45a092e525f24e6c7a392e3199e4e749858d73138a19c461c913b1d6e237c9d091eb2756166459587ab159a42fc8458d13272a3b1a9d5d3971e22382c72453a99c6e4e9e25d8fc71da24e9601290289e4b3adc7928bef004a43929d1c73f0f5642fc70b8ef296d32da498653a1970e46bc6a493a1272e3c447058e48a74336a43d58acd217e4e7c6798fd51b321c7497e8e3ca73f2cac0068d0121154e769c98f111c16392296bcb87025a4b5a9cdc6f5235d4e6658d8b191c1a268c85e90a10f5649929cbc4e924c94e565c3896109d244fa9c9cd2b170e2584274913f1e3249929c8cebd26394c6e75e931b27164b949c88e491d7a382a9c8d2f916563c44978933f103e3d1a9c7c59919e94e363c58df71d6e) (ReplayFast.packedGroup 6 0x4d2c61c867117962f248088f531eaa404c5958b171cca33e4696864724d63a1c2a5926f202e45ec74991a31eae3dbc752937325ae3e7c7f58edd1b5e06944f48ee72442174464389cb19d6365498c823aa697262c8cc4f87825a227c96b8f87213e1cfa9b9cd2d00b643cc9b293731ff1466e74382a50b32466c21490bd1c65478669b91e11b32413a8f0c7ab217a38d2878cd3719f2191c82790f100b54a7694e913ea7774eec28b8b68a50f34ac67e8b2b14824a7c8789287227e412405b8693257a3bcc4d152c99c3238fa679ccf920694eee5b492e7170e3af49b192e325f22cac9dd8cf3172e33f47058ce70a8617ec7a3846d27464b5c9e48ef923d6413c8f28cde99e72da475e8c0b25e2382c72451e58ce2479a827cb2b170e3fac44888051a0a34ac82791e4a74733f45958acd27464e7c8458d1f1a563d9c2cc8cdf1a9647ac67989c50ce230e49648fc299cf3af47058e491c7e302c9de8b451d7a382c97c8ce719be4b8c5c38cfd24d647ac2a58c390ce212249b18b2b182a30946158c2923c2309497191eb0a9630e43388cfd09124d8c5958c17269631dc09692d7079e1cfc5668f49215e427c7a0908b112e1a4c5428f6b1d06416a8f0cf471a5a4e8c96b8f9f1df247846d790b7a16e439c3b981a322663ff2935cb2b24d54eee74d92f8a77b38fc97886c516892da65b48acea3b32f145eb8472a7932cac9e45179970a4bf2874c13f053e15947fe53c58a564f12980d2371a5e452470b9300a7372b8c4f8907896d32da4347939a9bff337472a8e8ea56f2e1c93292b7239d4ec62818e5b1fa94e6e381843f1cca39a431d939b26c24b945c393631d7a4be459593b109a21edc74d8dff25f21c0c21f8e651cd218ec9cd936125ca2da49b18ebd21d24ec26ffce87054a16647af919b206a333c67e8c1119ba3b6c7298e8ea1d3061c6d48b8717ce2f948088b2b15361edc381843f1b323e5476e813f053e43a461c867123ce37fc38e878b079e37c48bc907318ae316c7fe8daf1f3d43a66cc8b8726c618ec59581730f6e1c0c21f8e6521d236645c393630c7605cc3db8c110dea333c79491971db639cc8ec91e4a1d346446678c5518b237547248edb1ce638348d98feb1c4243a440291e51e5145e66cc93630c76304437a8ccf1e52465c97e93c19c4239225b4d39b26c61c0c21f8e6527623b1c5b48ccf17362e7c8cb9191231a1c0c21f8e651d7a4be492b8e871cd218ec76d93c1202230f45ff8e490c763b6c41f8a9b02e636640698f291a5a2e1494c9179016e27a40d88e21277a39cc9db93bb1b5e112c7c28edc9f232f045c48f9096d34e6c381843f1cca39a431d8edb1baa4ec497c8b2b26c63af47638c1118aa31647248e532372495c7438e9b16d239cc3388881187a190c6cc8d17170a3ca463b8d6d0f160f3c6f392949a2f3664381843f1cca39a431d8edb1baa4ec497c8b2b27364d8c75e8ec71822315462c8e491ca646e492b8e871d362da47398c3d1952329c64f8f552026341454d8d170e064ec497c8b2b087e3994734863b27364d8c75e8c5518b237547248c111db6394c8dc92571d0e3b1c3218e9b11022da473986711b3235b461e8c77079e1e2c6f392949a2f3ca469b8d2d1efa4a6492f91791c2e3a3c09c8dc91c42375c7ab8cdd20964edc68b8b81178238dc6e883351dce0f1495953898c0e36247eb5295a15a3c1467c8263087e40d48e28da51cb24a546db86570c0e349c7a68e211c46365497a938896d322043218cf902e6098c21f8b831a624af481a91c51b3636946cc92959ff23edc9b28d951b6e443c72c88971bce4062763d3631d7a4044381843f1cca39a431d93610f6e4b94763929526c63af48088703087e399473492f916561edc6088ccf232e463492b92271d0e3d1496b8edd170e18ec54d87b716d204fc6a68edb1af22e1c61d93911ce635442a5867118ee35b43c583cf1c6e3adc98c93211b2a152c6a88d7904c61edc6cc8c1f1f3e3d349828daf1b6e4e9a5b4cf290c8e49b494c529599ba3b6c72991b926823a3a9c8cb8702e64c6a9cdd39b1ea640449c8912126563af419b91aea61b2584986539b9ea64044995938b25ca3af49c8912125c64be49d8939b1e8e2e1c59587b71b324a543db8b2b1b323e5477c8a9b170e4bf471e8b69261606a438e91e6a52b47ac9e4c2a51f3d4f1e689913ea3cf061c61c9319079e4c427cacb87025a3e525b4cd2b1fd62da489f53919ea640449c593b127224b949958ebd25c64be49d8925723d636648f353919ea6404475e87b726823c447058e48a7632b3c9d8868f27214ebe5c49328a7634ec4381843f1cca39a431d8b4b166e3c449c893af26563b6c72991b9187a1c0c21f8e6525f22cf47b68ccf1cd218ec76d93c1194e32a48098f571ede327c77e901118b231549b18cfd166e2e5c5958d05163636640e283c51e524f1c9e48e7302ce0d3c292867122064e3c94a8e871e8a4a342198e250f1638dc6f384bb1cb23b445189192a75f4ec47a99011265543c67b290f321e22c5c69893aea7932e146968b971c2e497c97e8ea50d262f4c82491771a394f1e5c28d2d1656341458b93c3253e4cdc9b28ff91c2e4a645988ea5027218c45e28b7ca6fb316c62b937c9f27360c88b5369a6d238329e0c27f0c8639cc7438e4d8b3233e45958b831a62))))) (q (q (q (ReplayFast.packedGroup 6 0x37446c5855127853fde81a908b207233d42b58f0d159a201c29790470c9e4b647f58f9f1f6e031444f88911fee3b748628bbd177e391c75686b3004a3f129b7d36f19b9343e8a6939da2a244141f353c3a232457a7e2d3651f6e443c6db85e91f894e6699783f726a54d267888e491db630547394caba22e167a7bdcacf25ca170459b90f11cca33e459193411cd22b3402d908b21e636949a18f7b25ca33e42e0934100b643cc9a18e651cd218ec76d8b371876207c9788e49195639ca7bdcf29261646bc71e8c391ace4edc6bc8c391aa2300c3c593051bea41b475b854b181e30746109321268a26947bd8c2f18a204fc9a44c15987632ae7108e23054e32aa8c6d11901953a8e194854b26a606dc75150f19cca43c47328b69231a30547328e6927323994734863b1bba4f0c7328e690c762cdc76d8e53103e471a9e1ce8f1db6394a9cccf292639463673492c90c763ca4912907d1b322d149729399231943c68788e65278637749ce8ddd1cca39a431d92251a1e46329cecec71c9238fa878cb4522423a1c734863b244a41f4972936f159e43c485e87ab1b324992878cb8326e9343e59b881f1c214f0e70d92e523764dcc5678d3117064f0c719517b9aa6323461b5399968a38fc7248b831de22cdc0a28acf16463fac9cc87b70f562b347108ccd1e1a42f46b2864f22f6343c689908b21e2391c9948c5f18c232347408ec51d223acc0b78f151df943c65c18b6d17522eb48aa821f1c2945ee3d590bd170638ca763ce0b1cd23ca29b7d36f23193f367e689b51f8d3d5e7948e0aa31b3a3c76d8e52982b2b3c70d92e526e646ec6ff93c3934642f43d5934121414dce9ac8ace9f0f4c7478885c125c94d365c291971c92359c6ba8e212316102c9a64ef580ba3bd2935cd691c792cc65968cfd235149065e29240a5ff15ac99a8f2719324bfa950cf271a7e374499a84b325414cde6a192a0963b1b3c6c489691991309e2958c01184e3b82925cb931c2e492c8a452059a46481297cccad1df93da65938f689bff2e3498d536390da3bf2931cd2f1c2e45240108ef2999f2e445958cfd08da333a8e5cb9109d2472a667cd25206930ae5c38f9e96d31c0c21f8e6516d232946158ccf167a39a431d926326c64b9428b8dfea6c737fc5b48ca51856333c381843f1cca2b3c734863b1db64d8c75e92f9163a4cdc7298b311b322e1c8088b2b232e2e7c5a18b9b1cca33e49358e871f0e22ac794937327864b5c7cf8e731dba36bc3388c390a963052598c98b233d4cde74d92f8a027328465182cf1bbe23d44059078a5db348c9764dff98561c0c21f8e6516d232946678e690c762d0c59e8dff095a404a9e1cd2d170a33e49e193371ff24d9459889b3217a38ca809cb6918561c0c21f8e65194a333c734863b16862cf46ff901314ee4632809c703087e39945b48ca51856333c5678cf91b2e2cf4734863b24c64b945a18dff1db64d8c75e901125f22cac6518f5520263d5c8cb8b9f17362c746508ec7170e45ec8788e73103e3ca49ce86471d0e4dcc61c86710a963e1c96b8f9f1fd63b746d781a51b22260c4888ee71ff617440d18e371c4943c65a1881f21e23ca2615cacf1ea640449c58c2b1676145c9725287970a4a1a59dcb871ea6404475e92e325f22cac6158b3b0a86339c7a38d371c3233f42368e0b27463e5482793c91df24f1c8f291ea9c333d4c8088c2b18164bc496f8e4899cf30ac2fd8b3b96763d4c8088c2b1816339c97892df1c914c36644816f0ba231145f78e37066a4ad46598dde96773a6c97c53c79c16337a964d2c9168930ae7a99011159e4cac75e91af271630ac97293c72616034c7a38337224234b497192f916762b3c75e932b235e034c7a3930d170a19c413f8c3d11024b8c58d8b19066e448467c8e1902ce22ec8798ba52442251c850522196d232846518ca524424d946ca8f6b112e42bc80d83cf18de00947124b3ba3d63d4c808932b1d7a46bc0698f47271e0d3c59d4e199d7a4cac8d780d31e8e3df470c8f10a78f3d4c808938b18564b949958ebd235e4f1c7a99011271630ac9728b8326563af48d78d3101a63d1c94f8f7d1e22382c72453c7866e44829d0c6fd1da94d266a8878b1c6e41d425d8c8d2692330a8d8c4b3236130ae7a99011159e3af497c8c2b1d522e1c9d08f47261a4f1c2748f111c1639229e3c59916564f243d58acd217e4f1c845539d99f2191c93553a19ea630ac7549011159e4cac75e91af25c64be49d086f522414e865c38b1b163233e49c7926b0b8240f2615cf5320222da4567932b1d7a46bc6508ca325f230ac890818727422b3c7a9901126563af48d78c2b22424e7437a8f46a7434c2c61c8d730dea3c947a388df274130ae75e8c2b159e4cac75e91af25f22cac99f881f1e8d30ae7888e0b1c912da65b48ace9f0f369c09f8f871db930960c88e90982b122460a8c25185630a485b4b6996d21c0c21f8e651cd218ec9dd90111ea64d849a5851725c947863d590bd1c654d2e5c38b6926964eea9dacd8b222d466e4618ceaa6971c0c21f8e651cd218ec60b90111ea6333c76d8e53167a465c9b18b4d25f222ac794934b1d362cf45a68e651a5643c48cc919b20224ed47a28e9b1ea63d540c3899323c22c849158da9173e2e64595901722f640548d192eb1c6a3d94559534b9ce6) (ReplayFast.packedGroup 6 0x4dbc492864f1baa392462d8c5520c22b3c600936f1682316c62a91b71b4a0f7c75a852b1bd94186723871b191a0d548308f55194a327c6538ec5246e48f47488f551bea1ebc15d8deb194e3b149b7817318ae315461e88811e7e3b846cc87d304fe3b5c8dd5061914e17dc3598bc120c22f0438d936f124a392c769867706fe1fec7cc8f711726071479450619bae37443a98d3b24ea418474582031f422e4c0e28ec69c0730f438d8f3f1c322f045df8cbf2216374431d8e8b1bae3b6c69f8ed3066619dc7298e731b5e332c7e08eab237235cc2798d2f1a523dfc7018f289a0f3d54653923d1d222e24762936f124a329464f8d07177a46dc4ba904f17124dbc4928d390ea63e64191904b163e2b3a827cdd11bae4e8e33b84391f31386638d936f124a329464f8ac317123db47cc8ce79ba219dc6eb4ded8c8630f44408ded198d2cee7398ee798862fba7e2d36f02e6375460b8c111ca639cc8dc8d311a1d41fe92b91b89a1f2e3c8a2532f97424cba877cf5d182e304472b90ef23714d161538f7698e744f41fb9134a1df4dbc6ea8e731db618ec8778acea48f44f443490029fef15e46bb8fb8a1df3dc492b8cbea65f0f145b48e4f0c9e391c6c7932f18b2315c62a90ef1fee36949238b691c9e193c72390ef1fee30f4639932f1d6e38ac3478d99273207147aa8ca71d8a48f49b78a9b02e637546528c9f26423a449a28ceaa48f25cc30e8fd71dae40046ae8d031a9636649238f55194e3b1491e936f153605cc6ea8ca5193e4c849a28e90a48f30f49b78acf110209fc5f78df700223b845979034a34f4dbc54d8ca5193e469a9cccc3d04fe19c4712534591ae4d1491b4ff79eaa363c9978ca7247a316462b8c551cb225cc6f38f3722361ebc6198c35190a3b5c4408ee11d223664347827f264143be7aa8b691c9e193c723932f194e3b1491e936f153605cc6ea8ca5193e316462b8c5518e2396409d8de721de1ebc76b90011b321a3c7fb8ca5193e2b8c1cd8eae9fef4c8474880a1246e4d1679f8e732406469e5c29300a587316c62a8c01114d4c867aa8ca71d8a4dbc0b98e4b182e30448dd93211e52480c7b88e53258646e2990d36f1536329464f8d2b249546ee7ae936f153637546528c9f182e30447398e57240646e4696924aa65f2da4727864f194a327c62c8c5718aa36a407686431742391c5188e891cb225cc09d8de71d0a43bc3d78f431dae4cbc8004c0fa23625ca9a4cddd182e304491c536f9eaa329c6528c9f1dfa3b128dbcbbd1a7a46da997c7571d5d3e464b38f909bd3316462a8de91cb14b8e64390089edb2e243a991b49d03361c3ce921b1d3b1e247dc520d9876483286ad0d51d723a7472c4ef19bba3b1c7248e3e9c2733c473f864e967f2cdc59f8e3f25e237740698e12a6874d0c67c8ace98d74cac75e91ae9eab10b43278ba11eaa31ac5b48ef118be391a778cf5518d62da47408ef09ea72bbc790cf5d1e413d567aa8f5320223db48cad19525c53dee58d8acea6172b3c9858f7b21e239947888e491d8e3994972881f218230ec7328e690c763c447248b2319f234145c38b691c163b6c7108e231d7a394c7398d65054e4cbc7438e8f1bee3bdc66e9181243a2e5c3628bed1b7e3f8c6e2936f0d8a2c8c58b8b871b4a1df49aa93311fd63e7c40285730cf6415a9b7d08b207233d456690471fd63e7c5d08891071a3c3486250c19a4e39a431d8f111c922c8c67c8d05170e382c76d8ebd1ca63a1c7478cdd172e1b1499d8fb7148e21ac864908b207233d456683e7208e3fac8a6889117ba4312864ccf91a4e1b1499d8fb7148e4d947fc8b9716462e1c86487ab159a016c8608f409e1b2f7489253558f6e4d542b58f0d1a6a4dba864cb2319f24322985cacf1ef64b948788e6516d233e459193411cd21edc566805b0ad63c3484590f31b4a4c2c9728cf90b824d0402d90f326862c8c566908b1b4a3994734863b1db61edc786856b166e2da440f91af25e23af47248e731d0e388c3be9349181e4dba985cf291e8e4c2c743877d26de34d423b8f2e981f34d4797536f8c9e3bc47238c5f18c232347408ec51e4e361c57192b923854d266b68c3b0c9e2da4778877d08ee391c62f8c611e3a3a04762800b0ef23c9c75b939b23853dee5678f7b21e239947888e491d8e3994734863b1e224b945918cf91a0a36a45c38b6926923994734863b1e224dbc6938c0f2022300c70d8b4b1876312c5918cf9237640fc8508edb21e61cfc73992d91aa235b463b878b1c6e3adc98284bb1aa2366460e8fb7264236dc9b64c0f9c923af4705536f9c363c447248cf923764dbc8088c031696303c61d8c4b1cca39a431d8e49164640fc8508edb1c4243f439f8e731aca0a9c6d292d91aa231dc751878b1d6e3074610906d1bea4c1499091a726894dbe75e8e0aa6934d24693936f172e4cac3628edb202239cc7a98ff71ada30ec25d8e991c6e4e627fbcff70d8a2e5c6938b2319f234146d48b87248e1edc13190411fd63e7c7db80c51122247c8258bdd175a343a923cda51ea61b145cb8d27164633e46828b871de215ac786864f248e2e5c6938cf91b521eac566805b20fe3d048798ff926ca3edc86080f517424542923d2d91fd6227c4488edd1742391c62f8c61191a00947408ec5248e33c47e289ed100e43147a08bdd1b72)) (q (ReplayFast.packedGroup 6 0x391c8dd8b81177e37446eb932f246e14643ce8d8715c64c8496191bca3773d549218b891bd6329c762936f124a392c6528c9f158638647cc9237249a4c8465f81c51e514b0e7c9878aa4873d546f58e03194e3b149b789251c96329464f8bc117122b0c7cc8e41249a1fec70c92370a323dc40e28f28a6bf4dbc4928ac31c3937ae7aa8ca5193e329c762871b246e37ac990ce030a320d0c6cc81c5264235d49af4deb9eaa2a946e18acf1c06329c762936f1682329464f8deb246e14643ce8f7f1d0e46cc74550ef9eaa380c6538ec5247a329464f8edb0c7643bc7489243154a3dc46f58519246d490e7aa8ca7247a43bc7488edb0c76490c76292c3249a07149014deb9eaa329c91e871b1d214b0e7aa8ca7247a3a4465f8bc117124dbc4928ac31f31341e6838ed58a3248da921cf55194e48f48778e9126de24949218ed51eaa393c76d863b25863dc45b4864f1742391c64683551802329c91e90ef1d2239a462d8c5718aa1fec44285f71b9a30f415d86f1015a37ac6f88ee117e23ff276aced51eaa329c762924d038a480a76acac31c394cbe33b833319954dae4928bbf1ed94b0e7aa924316d2393c3278ba11c8e32341aa8ca7247a43bc7488edb0c7639a47328e031b6e3b149b783d1194a327c35992c301964dac91b8553265e39ba9b5c51d1b0e4462921cf5516d2393c3278ba11c8e32341aa8ca7247a43bc7488edb0c763b146528c9f1b7e1c6c55292371ee2361c35992429a8b35145de891922cb05048b2532f819a332c673c75319cd469e3be91b69c4f21a489e50ef9db618ec7348e031b6e4dbc0788acf21de36bc26586230e1e3dc46e68cbf0b3218dc7d35243a31a4b0a7e2cb4f1f8943be7aa8acf1db618ec7348e03194e3b149b790ef19122b3c6248edb0c7639a4732843f1c062d3c92188d70f3a3a2c7138c8918024dbc62d8c551bea46cc2fb4e278bf23f1467552439eaa329c9218ec4a1df32fc921879d23663a2a830c07720c13f162bc91f6a48736640e292429c073d546538ec518b6315c62a8e031f8a20ec8778edb0c7632fc6008c890bee37d43d790011dae366446b9242a1df3d54701883b1f8a31246538ec51c962d045a7888121de09fc7138d99038a32fc8858f291cca469c21f929723ed43be7298dd51ce64dbc60b8c110d1e4d1c8dc5243a34e480a7e2ce0310763f127c9d06b1f253f167278b690c9e2e847238fc51eaa329464f8ca71c9e2da47628e031892193c5d08e47252e48dc921936f02e63cfc8778abb1c9e2da47018c490c9e2e847239297265e3664347936aa0c34dbc1e88edb240618ec6978e691ee23a2c2798d3f175d43be7018c851892315c62a90010c3a436c715868f19d631c41cd92c321dd4a5e6428c5718aa15e494b52439c062da4727864f1742391c6428c49265e315c62a88f51b321a3c0e2929726d73d546538ec526de0f446ea8e49194a327c60b8c11246e469c76392031d16394c69f91b91a6a4daa86bcd73226d3f166e48e03265e3f147458e690c763b6c7298acf190a31249b78b4118ae315460b8c1120021874715868f19d646e447a8deda4ae3a1a7e2cacf23664dba701ce03265e3f14745936f23662b3a701cf55194e393c5b4923d1d22380c6f68ba10c9e391c1aa8c8d1802316c62a85f7187a0aec71b8deb237a2e944408d991dc21f4c0e293209f8b3d546538e4f16d248f47488e031bda2e843278e4706aa32346008b4118b63154734863b1db62e947438aa51f8a3d5486b8f55194e48f47488ec51baa392492681c51d8d435e5a08e031bda2da4727864f1742391c653923d1d220d545d28e870ff63d545b48ca71c9e48f47488e031bda2e843278e471782361c9b789251baa39245a090d71f422e4c0e28ec69f8b17dc61e8881057638dc6f591bd1dc21f4c7e24ba58c863baa86bcdbf154a33a47434f0986523f1a6f6cba11eaa329c7278b69247a3a446f68aa5007e36fc701864f1c8e361c61e8e4b1baa3c2486b8f55187a37b46df8ca7247a3a4401f8aa51e122b0c5c48e03265e3b149b789251536329464f8e69197e3dc47458bc101da49047d18dd112ce375c6e68ba51b3207149219202a1af18ec76d8e531ce635d45f78eb70f123ee43968f2926de2a6c60b8c110d1e366492f91b8974b37546548ca71ce635d439091371c6e04fc9d34f099eaa380c653923d1d223b147258dd518ae31546e481c5249a3ca49018f711ce603b43908d7520023c2489b524d994a327c9264ded9eaa329c91e8e9115862e24762936f124a392c6528c9f1bda3d547018b691c9e193c7238d87194e48f47488ac3174a2e249b78925194a315c62a8daf21ae3d546d78e0316d2393c3278e471b0e30f4653923d1d224cbc9b78b411baa2dec5c08bc1197e442c31d8e8b1db62b3c830932f1d162b3c6808b691c9e193c7238e0326de190c76a8da5206941867bf83c319c239cc6ba91bd20c23fca86bcf991b92400430e825b1d6e3a1486b8e670d1e46f48dd86430eae3ccc7e38fb9112e3ad28ddd36f02e643bc2c291549bdb38740e28e4117822efc65f8dd11e5223c46eb4eb59ad63b7a830c78b20d6360a701cf55194e48f4748932f1d8a4dbc1e8892502e637547248e4b1682329464f8c5718aa305c60892371c063d546008ca5193e329c7278b691d8a48dc91e8e91265e) (q (ReplayFast.packedGroup 6 0x1edc60b8c1116ba3a3c66e8b31118632fa939cacf16464dbc49287b7194a327c60b8c1119aa2e547698e8f1f3e375c66e8dd116aa2efc9395321971a375495e8e731db64c8431d5251a4a24dea990cf55194e3b1491e89a5152a32fc7488bc11c312e367aa8f5d1baa4af47398dc721de395c9a492e52376329c7628b8d2642344c5678b2326de2a6c3db8c17182233e467e91b919ba3a3c8e58f00a6433d7495e8e5726922b3c87792e516464dbc81a8da5257a2b3c6ea8e731db618ec73491bb26de316c62c8c550c3a1ebc86d8de71cb23a2c8d98cc7197d2e369b78a9b194a327c62b8c551dae2e32767d2bd159e37547398edb0c7639a48dd8c5b18b231546d28599078632fc7458ecf198d469e5678b2326de2a6c3db8c17182233cc81a91b91a2633f466e8e8f239628049014b8da4063664701cb9126014af67aa8ca71d8a329464f92bd1eaa46ec653923d26de05cc5678e03171a16148aa803f11ae3a4295ed23717064af26a2c29b227949465a788f523ed2e367aa90ef194e48f45c78b8d17163a44972837724a24d22775c5651dd54ec66bb8c5918aa352c9d89388a6f32e0c9bc537b990a446a97dcc5918aa340c6808fd71d154c269b78e4f0c9e36246c38e8b1c8e34040fa90349c07380c87792e5171a2da49b7817326123d545918ca71c9e48f49b7864f1b7e00fc74892fb1a3e344c81a8da517524dec72352fb971a4dbc0b98e32a61316148aa537b9b0e3214655ccab1f71380e9a48e531db618ec7018f211eaa4d247298edb0c7639a4732843f194e48f460b8c1126f62e0c984537ba46635dc5c1937b1d2200fc92192fb169e061c77591f6a5f73d5476d863b1706329c91e937b1d2200fc762936f124a32fc5e08ac31f3249347804e039c063dc2780ca012405490e7278e6916d24dbc492864f1b5e490c6d78d870eae3ee42cf8f01136a4bea780d36f124a3c0465f52439c8e2ef47208ad50f4637329bdcedb0c7639a4732843f152a30fc7e28d77169e47dc683cd87190a47ea784c16f191235dc6548ca719d647ec2fc89891b0e41e474c81871e114c26698936f02e638ca8ddcf55194e3b146528c9f237648dc9848d071a624dec2f58c171822490c28c8f70a48718ec76d8e53068646e29bdcf21182e3044698937b1ca63b6c31d924324661bf47018f70a48743bc9b7817325ca2e342c29154a6f743bc9b7817326924b945c6858522a9341e7aa8f5d2612344c6528c9f194e3b148dd92371baa39cc72b8edb0c764d2456790ef25ca2c8c734936f206a341c56783c30a323dc2683c79d1d15380e9b7817317064dd2984d3091c064dbc0b98b832289380e7ae8dd51ce6395c76d863b1c062b3a984cf5d21de4c247aa8ca5193e329c76291bb246e146487785eb1ee218ec76d8e532692341c97253099cae4d249728d07959e3754683936f02e633b2683ce731db6380c31d507fa0fe3dc28ddcacf1eba43bc60b8c1123763b6c31d8d071a6634d472b91b926924c249724d079eba46ec76d863b1a0e4dbc0b98f3e9a0f395c70152bd9a664dbc0b98e329c0743bc9a492e51b6e4dbc1318c1718224c248dc8cf91bd63eda984cb231cd24dbc45782471ee24c247454deba6de1edc60b8c110d8a4d048e75303970e2c8c9b787b71f3d3cee5c38b2326de1edc60b8c1111ce3cec9818f9e9c5339a49b78e2926de305c6089257236646e41238e8a9c533dc421992271d1546ee877936f02e637547298e73269234cc67692e4a1df3d546538ec526de05cc6ea8ca5193e43bc8dd92371c523d546528c9f194e393c5b48ec5237648dc91e8deb1d2243bc7298e03195209fc8d592bd0996341c3c58e371bee0cd4008937b159e305c608868f237233e469a8c85099609fc6248db726de0f44131878b079e38dc19a8ceb1b9236645d78fb5110219c46908d95222e047c857537ba6f641e2683cf551c9e2da4653923d1bd63a448d593989c533cfc73952bd9eaa393c5b48ca7247a37ac74891ab0d1e4af28d5c64f073646aa95ecf551c9e329c5b4923d1bd63a4432792bd190a2e8472352bd9c9e2da432792bd1eaa329c91e8deb1d2231247048f55194a327c6538ec5237648dc60890ef1ca6305c8dc8d35247a37ac7488c491c0636dc9b783d1273238dc19a8e291a422ebc6e492189c533d548778e53273237dc008827f194e48f46f58e911c6e0cd4714878b159e304460b91b919f2329464f8ec5237648dc7018db726de2d0488b8da51a0e4dbc0788b410832490a683cf7f165640d295ecba11c8d486641d8ceaa37746ec90c8bb321de394c701936f02e6375460b8c111ce60d0c8dc8b8325794866701834321de394c6ea91bb1ce64dbc0b98c17182246e42c29218a377380c28c8f55194e393c5b4923d1bd63a443278ba11c8e15e46248d7517de46ec3c58d87190a380c3ce8f92a487495c8858fab0c6e37328ddcc491c114dee4408c491dc230d49bd4deb9baa43bc6f58e73171e4dbc0b993289bd73d546f58e031b6e329c7278b691d8a4dbc1e8864f194a327c8dd8f552486370c7018ca71d8a2d046528c9f1a0e3d549218acf1c06329c762936f1682329464f8d45234e48dc3ce93211d16442a683cd071eaa490c440827f1886329c762936f194a327c62d8c5518020d549908ee1246e2c2c8db8df5264d341e6838f7ea377) (ReplayFast.packedGroup 6 0x377c67584bd1b922aec46b907920c248da891cbef2622470c68f8d6d246648dc9018cf908ee3df48918fb69da318dc20c8fac9fe735d46c38ff2a49b3d5495e86711872393c65f8e691cca10fc6538b69247a152c92690ef244e4af43388c39197e4b949a48e531b323b447aa92bd194e3b149b78a9b194a327c68f8d6d2496480a768cfc30f1638dc25d8f551bea4af46538e4f16d23b149b7864f1952329464f8c5b18aa26946638da50d66391c83c91b71daa3b42926ce91235638943c58df5169e316c62a816f198e1acc8fb5227970e3d546cc8ca7247a4dbc3db92271d222b3c591924d034a3e7a926cf55257a49349b787b71b32329c91e92271d222b3c7758f710a9637dc9c093a91ca6315c62a8cbf1d9e43a478790009dd72c8c1c68f9ea1d33d5495e8c39194e3b149b78a9b194a327c63b85192602480a926cf55194e393c5b4923d244e3a449c08ec526de193c6528c9f18b6315c62a80cb04b649347b890e91eaa49347b8825b12d6329c91e92271d224e046cc8e69257a43bc762936f0f6e329464f8c5718aa305c60881a51dd6400445785191fd248dc6b6871b1eaa329c7628ca5193e315c62a935f19ce48dc28c9243200143a665f89a52002331c28c8da50d6648dc8db8e469dd72c9c56a8f951b9949367aa82a3160e329c91e92271d2236649d48e53257a3b149b787b7154a0e349af924d240631046b68f1d1dd643a45938f9ea1d337047348c5b18ae32fc27887a31b9a238c7b94eeb954a0e349b789250f6e39045bd8f9e99cf329464f8ce6a44f3d549c08d992752394c95e8ca71c9e2da4762936f1536329464f8c452356489c7278b69257a46ac62293811b3235b47018b0713123c7477590e91ee22a5443490049dd73c7c65f5227a4064c046ba8e0304b626249138c5718aa2a5428c9000a44f3dc48748cbf233732248cd50e9854a4dbc3db8b271f3d380e7278b69257a46ac6228df717dd4e067aa8d992752394c6538ec526de2a6c6528c9f27022aec46b8e0324054e067aa8dc9194e48f474893811eaa329c91e8e91172a37246cc93a91ca63b149b78a9b194a327c874871b246e1cb49018d372496451c68881271bae37445df9226a1d33d546538e4f16d248f47488b951b9236649d48e531cd24af48778ec526de249454d864f194a327c60b8c1126be06940578cbf1b9a43a4098833f1dd6329464f8dc7081e3aba775d2370a321cb47f49203155a451c77581b11c8e2ef47cc53819ee22a941c6935ea44f4dbc09c904b16462b3a787c61d1d0a1ebc95e8ca9194e3c3c7689078a1d3316c62b8f8121d13b3e5918e6926de1edc4d288e31ee24b746e653a99b323d549d48ca7247a3b3c7488e69244e2b3c9818daf170e2c8c9b787b718b6315460b8c1127023fac3788d9113ea37c49be8dcca44f489c7148acea44f3d547278b69257a329c91e8ecf1d2246ac6228acf26de305c60892271eaa38dc19a878b194e393c5b4923d1d9e3a449d48c89257a46ac6228acf1cd24dbc4618ddf23663a2c25e8fcea44f2fbc9138d730a9641fa913cf552752393c5b492bd194e48f47678e91235631145678b231cd24dbc60b8c1121ae38948dc8bf724ae33cc9138f711b4a3a2c0b78de8a7533d547278b69257a329c91e8ecf1d2246ac6228acf164639a49b787b7195232fc3388b871b324c0c9e48f951b5e3dc46e6854b027e38a49d48e249d9f2b3c7678e69257a32a46538c5b18ae31546cc8f8d1b5e0e340d280af1ee237342a58c390ce243a40d187f9054638dc6fa8f8e9f1b2e545678b2326de1edc7cf4ecf997e06946cc93029f8b305c60885c10d8a473a95ecf5d1eaa43bc653923d1baa4af47398e571db64d2431d92e51cd23f147488b951d9e3e347aa8f5d1d9e43bc95e8e5726924b94653923d1f8a3a445678b231baa39cc76d863b1cd24dbc3db8c17182233547478cdd166232fc96e88e31b993e367b88daf159e2c8c9b787b71f1a2b5444f8dcc9d9f3d747aa8ca7247a3f1474892bd1cae4d2456790ef25ca2c8c6ea8e731db618ec9b787b7182e30447678f5d1baa4af47398edb0c7639a4732843f1cae4d2456790ef25ca2c8c9b78b4f23ee2e346d28a31206a34047454b8d9eba3d546528c9f194e2da47628b8d246e375495e8e731db618ec7348e65087e2d3c8dd8e5721de4d2497291f70eae2b3c591930926de316462a8f43068e037c6f393331cb249cc65f4ecf9ee23b3c66a90351d1e33f466e5273a3663a2a7e2cf5d1eaa329464f8ca71d8a2e3491b8dd5257a39cc76d863b1cd2399421f8e57269243bc97291bb169e3f1493991a716fe2e449018d7124c2341c8fb51a79eba49cc95e8e57269237547398edb0c7643bc97291a71eba3d549398b69194a327c6538ec5171a48dc6ea92bd1ce63b6c31d8e691cca10fc7e28e5726922b3c87792e5164646ec9b787b7182e304498493211e124dbc3fc82a31bce3a6497d937f1e853c267848c5b18ae04fc14f8ffc9e13373409689f5197e3fac61f8deb11ae3c248dc51a79ee23b3c8d352739eba4af472b934921de4b946d793211eba4af472b934921de2e1c9725321959e2c8c9b787b71b323e7a5c6cf5d257a395c9a490ef25ca2e1c7ae8f55194e48f476292bd1cae43bc9a492e5171a36bc6ea8e731db618ec9908f7124e63a445678b2326de)))) (q (q (ReplayFast.packedGroup 6 0x3d7472b501f9822407a815cc11205540be608902ea05b304481650b3982242ca83dcc1120f540866089020a0e730448394f07982233c27a9cf531e0d3b167628f54a01f304480750ef982215829b7cd2b1716451260bc59908e530967aa8ccd184a3bf2913cf551d8a498474892851cc14aee69992ba98232fa460892270c763b6c7298c1726de43bc9a492e5159e392c9848f29270646ac97e91b917222c8c95e87b71baa392462d8c551f3e36bc9b88d131a4640d47108da5160206a46638c39057638dc9885371a1de489c31d8edb1ca64d249728e4b26123ca460b8c1127062b3c591937126dd4bf65918d2d26e146ae87792270c763b6c729934925ca392c9848f291722305c6089383159e2c8c9b791ab1eaa375472492270c764dbc54d8e4b26123ca48778edb1ca64d249728b91182e30449c192fd1c422b3c98192bd0ce2329c91e87b716821c748f38f55194e3b1464f8c17244e18ec76d8e53182243bc9a492e51c964c247949383194a4dbc54d8b9126024af43388c3926221e2c6f38c591c6e12ec1e78df119524e6c83589c5159e4c0c6d78b4126fa380c37e8fcb252e35f28f3ce911dd606940578f7f2216479c6e651aba37234b49375309a1de489c31d8edb1ca64d249728acf261236bc6cc9302a6133d549848c11244e18ec76d8e53182e46ac8dc8f3b21de4d249728acf16464dbc6798da51f8a4af46b68c41194e48f43db8b4118b6315c62a8b87256e4c0c7f58cc71c9e36444fa867105761bc47488e371be23bac89d8e8717e23ff46e64f3ba1de489c31d8edb1ca64d249728fc5159e2c8c9b78cf319f234143db8b41182e30445c393411fd63a3c4488cdd172e3494820904b1efe2eb45ee8f3b1dd60f0c9ad51aba6124af462092270c763b6c7299349159e43bc9728b4123563a8c7aa9309257a35b462092270c763b6c729934921de4b94653923d1682316c62b8e4f1d220e340578e871b9a19c414f9311079e3adc6f8800b1ee621a478e4ea39b32489c31d8edb1ca64d2456790ef26064b928d5c67126220f3c6f891ab26fa380c6cc93029c07380c09683171efd380e6e68e87054a442a8d5cf5521de489c31d8edb1ca64d249728b8726122b3c653923d26de1edc5a08e911b324c0c77581a51efd393e95e8d6d18822da472791ab1c0632244c48abb19d54c26913863b1db6394c9a490ef25ca2b3c9848daf1b324c0a984d2bd1882489c31d8edb1ca64d2463b878b0ce24c242a58d6d159e43bc9728d9d26de098c6ea8e491952329c60b8c111d4641e40128eb11b6e28048dc8c1519f237ac6938fb6a613489c31d8edb1ca64d2487792e5159e2c8c9b78c17182236946798a0123714df614f937c98333234926c6b3222d316662c8c551a9636240ae8fd6a44f3d5479090ef244e2b3c9268b2b18324b947278e69257a35446538b691d8a4dbc3278ca5193e305c60891b31d164c2491b91a91cd24dbc9268acf23663a2c2198f551e424af48779227159e152c6528c9f194e3b1498492371cd24dbc9268b2b25ca4d247298e650e22305c6088f591eaa329464f8ca71c9e2da47629309246e39a49b7924d159e46cc7458e65087e4af491e864f18b231546d283df1cb2391c4b980251b1e446c9288b811c323a427acd0351a06342c6898cf919fa48cc7088d7322223d6495e8ca9194e30e47924f5991be3f546ca871d15523d2c73788191eb146a67b8859924ae46a49198d1b1a06342c6b989c5048e4b447238d8f1cb64bea7acc87f1eb1486e6c7921aa6133c847278e6926de49348779227159e46cc7458b2b25ca4af45b4864f1952329c62c8c55182e30446ba930921763c846ba8b2b1aa24dbc62c8c551832305c6089257235248cc6818d0b138a057472d8fd6a1773dc4303895921762564303854b1aea316462a8d4b27624e245f98c3112e542ee9198cf9206a36941ef8e591c8e25cc7928c33223530c675b91389cb725cc2818eb71cb63f545f9871d262245c461890baa49b3d545678e4f1cd2399495e8ca716d23b1491e936f01e2193c6528c9f197e30e49268f7122463a445528ce7246e4d7c76a93a91b922d3c46c8e6f02fa3eaa9d4cf551e42393c3278b69257a43bc9138acf197e30e49268f71194a327c6538ec5247a448c7488ce7246e3b549728c1718224ea47aa90ef159e2e246528c9f194e3b14673923725ca4d24729872d2406492c9c053a9969e0d0c9198cf927032e24552936f124a40d45bd8ac31f313b566d2877d1c8e32347f9535f9eaa329464f8ca71d8a43bc9138acf249a3dc491e91231d22339c91b8b8925ca4d247298db7169e3724396920324963d546538acf249a3dc491e91231d222a945c4936f124a4d7c200903516f62b0c7cc524b9e424dbc54d8c171822344c67e91411c2225848884b4f9eaa4af46528c9f194e3b14567924d1ee248f48918e9119ce48dc6ba8e691cca10fc5a791f715c6361c8e190619d6e3a72673cf55154a329c762936f07a2329464f8ce726be38645bd8bbf1ba2375c99783330802373c81a51239eaa3c84727924d1ee243bc9138acf257a19c461c92e52692394c6538b691d8a4dbc54d8263194a327c60b8c112356448c7aa8e4f197e32245b492bd2356493461c90ef244e4b949a48e53194e3b146548ca5193e316c62a878b1c6e37d419a88c3198e) (q (ReplayFast.packedGroup 6 0x31666668efd1681418674893011989473e28b84ad239d4c065e38c9d18d2376a911ccc524454c0e6cc8be902e63334981856b16824c047b288bb26123c9c80b8b531c2610fc7328e690c763b6c8308c591efa329472992631d2e3a447018dc917a23bf46c28b852226016c70b8b5917d241840b98ccd16824c045e88efd24c63a5c7488c8716a6405c6e4856b1eca22ec9848f271b0a384c21f8e651cd218ec3c4859f1d6e45a417c925325e12d667dc834320fa336c6fd8ca9895a4b926fdcc871936394c8898b4519b637ec71f82f918c639cc93f8daf188a4d9a830cbe902e615ac6668b4126023d9445d93091e4e498c74b8e911c062f4477e8c8716a637246c28127170a326c98190bd1b32385c94c8d1f1a26418459290451b7249fc8ad85f90b3e41947dd8c7921ca446c5678da5207141865f481731c06333480b8b531c2610fc7328e690c763b6c729906113163f2e729911320fa2d149728e3f189220ec73992a3a5462fba931d3011eca22ec0938b851b32451a830cb4b270648e48dc92e5068641849654b3b9ca6444c83e8b4525ca2cec71f530182e6333480b930316823d9445d89a31d963bcc98092631f962f5c9028ca902e6333480b89a31de63f2c5ee8bd7170a2d047b288bb02da34dc5ac8f65117605cc80b89a31de63f2c5eb8d99245d2d6662c8b5516b2451c9478d111f7d32a674881731c0632a26bece3f16ef37749724dfb97d2394c889907d168a2b3c8908e3f16462cac8858e731bf64b927e5d263260205cc666901713463bcc5a08ecb26063d9445d8d9922f23f2c0b98ccd16823d9445d90cd1d2e2efc5bb928e9f973a446548e0396d22d4c6668e7f0af22e847234ca997d22da41828173199a405c5a98e13087e3994734863b1db6329473f8ca916d205cc6668b531cfe32145d08e4699532e847238ca90f1238ac1679064a6fb41f49724ca997d2361c1828ccd202e2d4c709843f1cca39a431d8bd91f762d1409793c1a78238fa5bcce3f1689419661f9002a4c72e140b98ccd202e268c7798b411eca22ec2b590cd02da34dc97f8f27240a34bc69d926322da45045af8c5916a22d548488b7920c931660b990171c36268c7bd90a096ef34548324ca59aee35d45a28e731c7d4c060b9901713463bcc70d90ff0cf23d9445d90bd1a5a4c046528d1b17a62f6c8a4914b16e641147bd90a116ca3fe2652c173202e268c7798ca519ee34b47b288bb02da268c69b917924be45b45eb909116ee4122652c1731c36405c7b288bb21fe3df4652530182e6386c80b90ff128e2904652cf7b2079479e6828cf921214c0e9818ace97b30d0c7fb4b53999a2d0464e8ca31df94c0e9818d2b171605cc6668f65117615ac6538b411ba22d4c5e98bd916362c646958b6d02e6405c87f816d1a6e2584205903d22d6479a5eccd99227d2d4e0b98ccd16824c0c653856b1ba2405c58d8b191a562e2c5b68f65117643fc0b68d37228248144b0916b207a33f48488bd916a531567328ea90f66230c41d8edd18aa443264fca951c59479e67e909096832da47628c6118d248f673f9222994f326464d8ecb1d894c0e5c58d2b1eca22ec6cc8e16a6e32fa461f8c871cca3d9402d8ceb1c022a5441d910d1d0e3aa49c58edd18ab4b5c9724c5b9c0e38926eacb99173e153266ccbc9179648b29dcc64327713e966438191188e33aa7efc97305d63f7a7b3ce612316384a899c82519fe3ba28bbcb6918ce319462e8e4719c6376473f4f55967a2d0c7aa51719c1a38825a9cb851b462d4a852cb2321492ce667e8b3898db368c6e18c6ca3632f248d8529f970634c494f50f591ce243c87a4f759b2e36cc7ba4ec39b26370c7614e7d9712370c73e4b1d9ae2273c58e51ef987e0e248f752ed970a4bb2965cd7318864b2a684cd0922e12cce5999176a2db2ccc8b65167980e459a8ffcc0723fd32066408bfd226531466408bfd18a144c65ce9130998b33143274e7f9cfe193a887d10f1ecd494e76d9252a4df2e149374eb19b3a3ac2919c7df2465341e2bc8d069fef361c7fb4ba58a562e92608cc9118223e926f2cc431bc94c966b49324a61f085c98751b5971246d2744cda91d1138266228e08a65f1c6c9974d0f8936343a775cb951dd54bf632392fca6eb2e0c9ba4c77987231da96bcb2725ad3e565938f94a6532e2499452b5988a4ad270fcbc51c3d4b162c292c4a57b34c47194dfd988637f2700c7b31c0148165c29204a66f12cc99b535398824d4a679cb2319e54a063ef9280a3932e2c8e4518198824602716cbe90dfa21b46508ca31c5a30cc64282cf200a17e44c490791cce4af2716cbe91aee1bf44368ca1194638b466c8f23187e341a95ec5df1e653366436823b03ba401c65b8f329c5b21b454385df200e38b479952cfa59e3f5291cd2391bb9482678391f70c9e482462f8cd8a3574e0c9788edb1ce54e0e59b8edb1ce63c427b6cbbf1ed92da65f48b68a61334bc0d98e789c9744ac83a521d9872359c90e53499a5e4502660c9970c6e330272bd141016e3d427aad1111c2148ce6c28c8723f5482e5c1858522a92d4e7b288bb02da34dc5a98fbf2281384e6088e12a71b30449c64cf1982233c490591f69e433c849194ce39822338a748ce911ea9405e80b8f549837304460d501d98224072858cc112161444679091109ebb) (ReplayFast.packedGroup 6 0x4d8e666936316814be65f492f91c5a339c5678b4d24da3a3467e8b291c7e492462b843f1cca442c74385eb19be4a3c5928d2d13162d12947d2e5047a2d148fc8d2d251e0d3c45d8cf521e6255c8e84ce79d7a339c9e34e2d97d22e1462b843f1cca39a431d8edb1c5a377471f935f1ce538b65f492f91c5a2e1462b843f1cca39a431d8edb254e3af4743935f1ce6337c71f8c4f1a5a262c5a24c4f959e2d347468cfd1c7e313c592823d25c9313e5a291f9251e22ec87991d1189e4ce2953cb8526064f1c6959144a4db2fa462b843f1cca39a431d8edb1c9239cc70585eb1d0e3af2924cbe918ae10fc7328e690c763b6c6ee938b1c7e3a1c2f58e72a51f2fa45c28c57087e3994734863b199a2d048a48e17227e4a3c8bc8dc925fe37ac7658da11d2249247104b25959e2ca45c2846d23522c9489f8acd24d94d7e981935e9c5b2fa45c2930318ae10fc732910b1d7a4f1c9afcd2b22894be697c935ea55f0a2c93f5333969a4cca9afcbe926062d3462b843f1cca39a431d8edb26de39cc66f8e3f1d1a382c6ee8ebd2022442c9998b53199a2d049af92ff1d2e37ac74885f91c06493491e535f959e33f45948ddd26064dbc6d48ccd16822d4c2b5935f18ae10fc6668daf02de14ac74892e526b64abc96c535fa6be37747168b69254e2b3c5948da9170a34dc6828b53199a39fc5a0856b1fd622444f49147069e30545be8dd1177a391c93b8d8b1e4e1d5c5d44e2da5ca190c6008c27161637d47168acf19fa2ca46668b410ad60d3c2928c1519ea3d046e88da51b72323c3c84e2da4be08f45a2535f9d224d7c61f8b53199a380c716928924794d7e793923d174649da999c46d23f21a3c9724e2d97d2380c6668c57087e3994734863b1db62d045a28ca50dfa38b49198efc9753146467452a7959e2ca495352f997d22d345678ccd18ae10fc7328e690c763b6c5a08ce71ce6337c71f8e8d1c1637745948ebd2022442c97c816f0a563a449728e9708da4a9c96c52f99b522d345678b53199a2d042b592f916d22b3c67e8b291b7e2c5c5a98ccd1cfe34b452092891c8e2ea48458525100e1ef48bc934ea5f32d140c3923d1746323435993a11e4e4bfc6cc9276a54f1eac85f92a6a4ef34bc67e8b29170a45241a785251176441467a8f4121f645443c3891f175d4a266d48ba30d664a2492683470bf237ac92f8f43117636dc93b5289959e33345a0856b1e4e4bfc92f834f1176441467a90f325124542860cb69199a00fc748816f19122d4c73f8b410ad62e841128e471e4e1acc9d04ce7a60638c272bcbe917ce2f946668c57087e3994734863b16822d4c63591bf203a40848858e491c563b1c5c28e5719ce2fa472b8be517ce407475b91bf1c922b3c62b843f1cca39a431d8edb1ca619c461c9399243a38949888d111c42152c8dc8b23267e4302673d1ab19ce00fc7488c3f191217ac743816f1bbe33ac91e82cf25f24cca72bcbe9170a2f945f38ccd203a3adc62b843f1cca31ac734863b1db6394c5678b1b1682386c80b856b1b7e395c45d90f319ce46ac3388c3927623d649888f271d0e46e4697847719f247447978a4121dd395e5f48b852606315c21f8e6518d6442c5f28be7203a38ac6f58e690c76395c5f48c57087e3994734863b237e3924635910b17ca2f9c80e8e2b1bd6481471083911d6e3b6c7298c391ace4c446fe91b91a22191c92f4e57a35634ac72b4ce7a60634ac8a24ec9991a01dc6c7918d1d91448e3a98e90986334c45c19144a7133d940488f98a6a321a41fb9351200549366468d8724994ec65a98ccd15c648f2789cc3b059e48347899002a17730146039076a5f7425c6949017006612a47e08d0d1a763d8c77952d1977a34f47cc92d11f81396e6288cc6a5a343ec0484e19a1c2436c11b87910d323142928cc8d1b1e4452613cc3d184d396672491be9eb32d4c666802524794a6e1cd923c964b33f42368b25199a2d04844932326623d049538bd724524532953cacd0e7e2e1469b90172292451c953929aa3530d3c7a4852526622b3a6f5cccd1682372497f8e971d2230fc64488c31c0633aa60ac34f220633345a08e97170a2efc5618f989d4745b4848535b958638727fecc3f191226245a98ccd1bbe1d4491e8d53204544ee6668b410ad6380c1cd8f271e7e4f1a9b1c7df26c5393e6e18ccd1682025c6124e7b980611a473d88170f214ade7018d872235315e5a98c56a447224487a904a9fcb3c1464b8c93070e0e4420e8fe4a46333f4141923098d32da46348c612445315e66690171c2537fe40f8a011a2246ac6ff91b89cdb2fa47ae8c9d240e46ac7098e6d0c753f165f48ec69f7f326c64c8c9d0eae48f47818dd717c223c47df81c517d2327491e9297087e39947638e491e77145c25691be9f7f1d5c64e923d252e10fc7328ccd124a25646df8b8f0eae327491e8c9919363c0c6eb8ccd124a2f046df8e7d0eae327491e8c9b034a3efc64c8bcf1bb23ab46eb8c9d199a24948fb88f50eae494c7308bc10cee46d27dfc43f1f7d4a5e6ec8ba119c53efe7328fbf0c763b6c729881f115634427dfcbe91cd1344691c92e4971f2fa45e08ec719be2e3c72081a51de24b926ecc76717922f2c6ec8c9b194248b2929ce91198a37647834e559caa48e25acc77303463ffe6408ffea47b48f45b4526397a2))) (q (ReplayFast.packedGroup 6 0x1acc6468543030e2b3c5a68ccd1c923a3467e8b290912315c21f8b410ad64ed492691171dfa37447938d211abe363c69484a91e8a0b148ed82c5030e315c66690af112e3de42b7930d159e33f459487b51b323d02986cbaf1f621d4c8608e91261a337a8edc781079e309c89c92e519be36647a091daa0331e2c80c8da7027e225c76e8f79132e07049898033030e38348608ea2a627337c61c9312982b36fc6668b41202e15ac3ab88f51e4e3a4497d8f6d0cee3bca751d0cd20b137ae5189116a667395c97c8e071eb230e4338854b1c4a38dc19a878b16a633349998deb276a48f26f5cdeb169a33345a08b530ad63bf46e8928f1d222efc5928ea3249a48f2751cb85199a2d042b58f271d464d22999cbe91cae4be47038f59187219c42a58e251c6e0cd45c28b4d199a315c21f8e65168215ac8858ebd2716382c7248e8d2666305497c8f59187219c42a58e251d6e237c1e78f05199a2d042b58d1f1a5a34bc69192c91e4e38f42a186fd070e4b3a60acc1517d233346538127159e2d3462b843f1cca442c75e8e0b1c923a3467e8b2927164ccc7ac8c390ce2152c712878b170a2d0494e8db9185e4bfc74b92811d2130be5f48ccd159e315c21f8e6522164e2c5a68ebd1c1639247469333194e2e1470b88bb21f633f40938b29253a36e429281671e723d6461c86710a9638941e78e510f1634dc6828b410ad632cc79392811d2230bc145927e982b3bf46e8924923ba45249738c151d220b3c265900526c63a8a7c5cbe918ae10fc7328e690c7634b469193c1a7822d129dacc8f0d664ed2947c16f19120b3c6ef5249999a2d046e48e971d222a54167900499672da46668ca718ae10fc5a98e7f23be348469f8d3d1e8a391c5188c8b222d381e72b8b4d1c0e32cc2b58ccd16823c9c69792ff170a492472b8b4d1c0e15ac6668b4119663c9c97f928f165e34bc69b8acf1a0a2c6c70d9017024e4c240b385251176428487d8cfd23be34fc97d83330c1a3e2c6658d991e8208b459c5249994e3a8c6cc9148a51f395c5a692f91c0e32cc9478ccd16824bfc924856b199a2d046598f271a5e4bfc7038e5725f230e46a88b851a6e2d345678b1b1c36405c6bf8e371bee0cd46cc914902ce0d3c29288bb214243ec9538acf165233f47a091031a0a35ec5e78ca7191e408c5b78b7d23be34f489392fb265e3b4c69f80c516714a9e77e8dd1182a3cb4748528f97d215ac6668b411e4e4bfc5678b1b18ae10fc7328e690c76386c80b8d671ae6339c0b388bb214243cc87d92fb1c4238f47248ebd1c7e3a1c99c8b4499cf2fa42b58ccd16823c9c69792ff170a315c21f8e651cd218ec90291491c4239248fc4ea38ad633345a08f271ba234ec69792ff1a6e3a8a8efd0911f8229cc8b64d7f98722fbc5b48d2f170a34dc5678b53199a39fc5a0856b1742391c1cd8e911afe2e846978d37159e049c9848c6d069e149445d8ea316f6440c88290fb1a3634fc845935b23be4cba6bfcca71ba234ec7b68bbf1d4635fc09c9140964b2e1469b8acf027206c46bf8f989d472b3c6828b1b1c36405c0b385251176428487d8cfd25f63a8a659cb691c0e395c97c8c390ce22e1469b8b53199a39fc5a08d7527622fbc1e78e511dea3a4474b8c2f19662c94653812719ce391c7f98da5199a2d0474b8e57170a2d345678b1b1c36405c6cc914702ce14948508b2919fa422a924cbe9170a315c21f8e652216477428b92e699cf333472b92f91dea3a4469b8b850ce230e470393b11aea2fbc1e78df716823a5c6598b25194e10e40938d7b1ca230bc6a88b4d159e315c21f8e65177a31b47cc8d15148635fc7cb8b6f0efa408c673910c964b39442448b4d159e33345a0856b1dfa374402e8bbf0ca22dbc6bf8ac31f3135fe6828b1b1c36405c3648a4321422ca470a4cb39cae4be49d88c391aea2fbc75b8789199a2d045a98cb30ea2370472b92f91c0e35d49d88c3917de0f3c7288ccd1dea3a446178df71aa235ec6539023024e339c28b8d7e99673bf465b8cb3247a361c7dd4ce797d22cbc6668b411cae4be477a8e911d2e2e1462b843f1cca30046738e871649339e5b48ccd16823a5c97c8c39169a2b3c58d8b531cfe386c80b8ed519ce0e349c2903b19fa40e2673cbe9199a2d0474b8b85159e315c21f8e651cd218ec76d8e5325ca471c67e8d99228e33d41a74c2f999a2d0474b8c390ce22e1469b8489169a2b3c6828b1b1c36405c5c08c2f185219446e08f990d92290c32590a1219e2ca470a81391b32451a592d1dd25cd3bd69d88c391aea2fbc1e78e510ce212246668b411c5a30bc6438ef51df938b69b193b1187235d45f78e37066a3adc3c4878b20d633345a08b53200633ac1678efd247a49fc6c28ff31f721b1c8d4c0731b05381e5f48e5725f230e462b843f1cca33345a08b530ad636fc7038e491c163af48858e87154a3a4464484191e4e470c3c58e37066a4d8c8018ceb059e3bf491e927f0d8e3fca703cdbf1cae4be461c8671169a315c21f8e65199a2d0471f8e8d1bba381c8858e87154a3a446449293118633ac19a8e3726224e648e18b4523f24b9497f91a924bd381e5f48e571b7e4be47038e2d1cae2d347468e3f164a34b44c58b449c5b145c9734e0797d2333471f8ddd170a315c21f8e651682443428b92e523ba4bfc6f58e072385) (q (ReplayFast.packedGroup 6 0x3b246fb8f45243a13cc710933f240939ee20c8b85181638fc788896122824cfc23b8a771689487e6668b251d22230c5d28c8d10b62e146018c0b159e315c21f8e031c5a29dc764926d1e8a38fc7888d01168a21ac90f4b25970a2d2c5678b1b199a2d0470d90170ad62a9474b8ac3164a2e945618ccd16823a5c5528c8d170a2b3c62b843f202e15ac0b3834f0a4a440c7cc935b16f62efc6d78dd11de6362c73d88bb21f60d3c6668b411d2e2a9499f83330802373c67a4e7b9e4e0a2c73d807726463d12592cb25170a329c0938d99228d2c966e88bbf1f321b2459290a096f349b45bc4ba5999a2d4c91e4b259b3248ba78bc757247946365a98ccd11ea48f2826c9a510b6300c5a98ccd168241344d2885b170a300c6058b4b159e33345a08b530ad6463478b8e3f1e2237744b08ac31c0e3c9c28c8b25069e3d2453b8b4526824b945d2923ca09b3a4461f8c89252633ac2fc8df50f221acc91e4b259efa29dc5a24f17934a463478b8be91c9233345a08e97170a34dc5678d051636315c21f8e651cd218ec76d8e531c36405c09c8127081625847658e21214245f45928ca10722413401f8b231ce64f149724f1795862fa46668b411d2e2e1462b843f1cca39a431d8edb0ad6381c7938f1723864ccc3c54f179ce634ac01f8f16a31b2da45a98ccd1cfe2d042b58b81177e2ef46e8918d1c8d4cce5a98ccd249a48f2703cccd16823a5c697871b1e2f450478b8f98a31b1acc6c5918d0f214be66018d4d05de363470c8fdea67f22ec87d8167202e34bc6658fe11a760ccc779526d97d2315c21f8e651cd218ec76d8e7324da4d7a80ccc0b18ae10fc732910b203229dc5f48acf263a4b945918e0b1c923c4462b843f202e4b2499f930aa033382c7248f3aa78b2fa42a58c3916a622049e24e5797d2315c21f8e651cd2395c80c8e5725f2381c9998c1917d23d6461c86710a9638946fb80111c6e0cd41e790ad21563944782878b091233345a98387083a359c79a8fe3215e4c6497a8d59112e48f48098be9199a2d4c91e8387170a122462b843f1cca2d042b58dc31d2e1c6c793812f249a3bf4721910b191619448ee9117185a4b9c4aa93b8a0273a44642911712aa33ac809936322b130664c593331cae4be47038f59187219c42a58e250f1633345a0856b18322fa472b92f91c0e3d6461c86710a9638946fb80111c6e0cd41e78e51170a12246668c57087e39945a0924917d23e2c5f392f91eb230e4338854b1c4a0f3c8b78ea10f1635445a68c57087e39946668b4116a615ac9318d7b190e48f46c59117276a28c48858f3922523d1475e9077259235d479392ff19ce34fc18188bb21f62eba924cecb00ba492494782cf221619448ee8c2d25ce132c9dc4c199d221c6c7938c57087e39946668b531832442c926923c98332fa46668b411d2e2e148ee851725cd40667a38ec71e523bc44c58b692032333471e851725ca10741c38acf169a39247468cfd1652315c21f8e652216404458b8b531cfe2d042b592c9277a4dcc66f8c191d0e4cec77a8b69159e2c5c6668ba326ee359c5678cfd1652315c21f8ccd168215ac3c583cf1c6e3c1419a8f351ab24d546d28077211643f47a28acd20920b1477592dd1ba23a447008edca6ab2da46468ba3159e2c5c9aa91171dd6429a9bbd21d18e20e6c9aa8eeb1d213bd6723877d21162b343de8eeb269e3a4469a8ef4a3c730e44e291e2a14f0e6c7484c199ace30e41c88b53199a3d647e1878b079e3c1479a923d1ab2306280ccacf169a39247468cfd1652315c21f8e652216404480c8e87214e4ddc2a18c57087e3994743910b09122b3c6668b410ce230e44e29311079e38dc85783351b4e08f497293ab191a4cc45b48033159e2e1c61c8d9716a6333473f8b410ad62a941c68ac320ae422c76a8f27095241646cc90cb1dd5415e5528ccd16820e04521872b20ae3e6c7d68f3d095207041e18ff0a6633a441cd93312022315c21f8e651c3636bc387816f07124b947438edd16464b7444f873f213a427c77d8cc0a6634a4c675537799be2e0c2f5937726f205b4998823d25c9429e80c8ccd16a64b2491e8b4d1c923a348538d27169a333474693a11d22432428b92e4a14f337c9b9851725c94cc65678d9926614eae5a98ccd24793bd677a8f26a1932e245678cfd16520e349de90c927563e7a9d0cc8d159e33f46668b410ad638b47048f2725ca11dc9de933b1f6d40665a68ccd1c923a345a0901925924e848538f5919be38344d18f6521fe02444d38c14a14f429c7fd8be920324e843598c8d18c22b3c5a68ccd1c923a3467e8b2918ae10fc5a08b530ad6429c66f86711872152c9d28ff31c4a309c793878b1c6e4b949da9251277a37447a28f6d058a3d045214ffb99be3a443388c390a9638943c58e37276a0cd49478efca14f1acc6468ccd16824dcc97286430a5630046138781161600448538df11bea4ed474c89871dfa330c62883a7053e04fc4c18ffaa74333345a9923ca183152c7124c278c86309a80ccccd16a640646df8f5919be4de44d18f6521fe02444d38c15247940660c38b53199a406418f8bf70ce248f466f90c126f2268c87f89a7134a1acc6468187199a2d042b58cc327420d1c06f8f27276a397c97d8efd1ba24a3c8915019999a2d4c91e8543030e122462b843f2032) (ReplayFast.packedGroup 6 0x428452c8333220541de8088f47103e22ac63550cba65e487c66f90c314023b1a90fd10d1782329c21c86771f32192c3648c57087e3994734921f221a2f0465384390cee3e6432590cb18ae10fc73290771d0e3af49c58e3d17ca2f9c0d48e07221a2b3c595827f25ca06946cc8f9e9c0f46041e7881f115642c290fcf471e523bc47438b5108ee4b9434792c8a0ef315c21f8e651cd218ec76d8e5308ee4696500881f115646e2868cd3d03a63e5a5a8d10d1ef62b3c2cc8b50a2a73adc8c0520f9a7a0f7c7cb5067a21a2f0421c86771f32024487d92fb0d91440e6d48ca70cee44345e08f99012243ec87c90f32206332c7e08dcf20ce34fc2318b6716c23fe47f74d199a320ccc7e04b6985164064653910d178231b45f48b69241e40646668ca7221a2f046368be916d236145a98e7f1e2e454c6d285191f721e2456783df1d82322c88d51539e2e36148a98d75259614647dc51539e2e36146538439221a2f0462b843f1cca39a431d8edb1ce6337c5678e3f1c163b1c5958b451d7a35c48089153191614647dc90d11956167c09f86b322d23b746dc896708e6469473e5153999a2d4c91e520fa1862b3c723cd852762391c7dc8db7241e329c8868bc118ae10fc7328e870ff6166473e809121ee3ea2907cf4718822fbc75b800b227a30a440f8c6a9c8f1e2475b93b12385430e8868bc118ae10fc7328e690c763b6c7398cdf159e38fc7058b2b168a3af467c8e870ff6166473e90c320712fa662b843f1cca35c46ba8ec719bd4b2e3c48eb71e2e470a868cc57087e3994734863b1db62b3c67c8d711ce638fc6ee910d16563c5c5e08fb90f123a14868864b1c8236bc0d28fc70c864b9278bcb53199a3c5a5b4cca7221a2f04636901918ae10fc7328b692762337c9ac8ec696d340641458b691aee3614653910d178231b462b843f1cca4b2c6bb8d850dfa3ee43c48eb7194e44345e08c6d18ae10fc7328a011d8e470c66f52cba596315c21f8e651d8e0d0c5f452cb9c92337c71f8ddd1ef62b3c6e58f471d0e1fec73e86c90122192c87b8b5125ca4b2c75b87891c8e3ee29accc57087e3994734863b1db639cc6e54e479b6e391a5a8d0cb221a2cac70d90171ebe3bac8508b5121a1372e6cb85fb1b95391e62b843f1cca3ea47434be99aee36147dc80071dca1e2475b8c57087e3994734863b187617ec89e86f507ee44d48d54c6d824e31b25b4cacf16d22fa46d28d771b0a443462b843f1cca33345a98e7f07be16647238c8b26b232ac9d8875719be3a1c90753a597d24e92985cbe9261531ae5f48c6a9de32fa47784ec797d23b1a878cbe921e14e6e5f4939aa7172fa49c54f2597d23c929d3cbe9274d4cae5f4932aa5cf2fa4973512197d2448296fcbe925bd36c65f48c091b6132fe5f48cbe9cd32fa4734502997d240a2791cbe91e4541e65f49078a1cb2fa48724ec19c8e2da27b8cbe91ee1426e5f48b9f173245fc65f4ebd97d23af27a3cbe91e8d4d668868c57087e1bf40ae8f60981f2da48868b53199a39fc6d283df1fb2303c7235019999a2d046538d9d087244345e0901926b202447b29144a6b33e6474b8a0126b14066666910d1782329c21c90191c823e645ef8b411d2e1fec4b381a5159e2c5c8a289a321fe433484d86791d8233e42c2905922a636649b24ec197d2315c21f8e651cd218ec76d8e5322264b2483e8f29038a4b929acd10d18ae10fc732868f171d40660488f652289395e6479168a21b2fa48868e572032368c62b843f202e4d6476088ab1cad3b0650090f0a6b32fa472b8c57087e39948859359103e31aa9accbe9159e443462b843f1cca442c9c592e51d7a382c72490191cae302c97893590bf64b22886c1c51cad4d0e7058f879c923a32761c88122163a1c3218ec2a56333349588b4098a70bbc62950199cae22ac5f48e5718ae10fc7328e690c763b6c80c8ebd1f0e2fa462b843f1cca406475e910b1cae30ec734863b1db6394c6b6867126863adc6fe9311221a2fa472b8da318ae10fc7328e690c763b6c729901726163b0491c510d9d8246e29a1cbe717ca3b0480e4f87a35639cc71f8ddd1b962fa462b843f1cca442c72b8da3202e365c069930a9d83207c72b50199cae30ec5678e0b278e39246b691bf1e22034c59f90191d6e002c7608f872682016c87993431c7a0a6c78e4ec19b96395a80ccbe9199a382c7248e57278e3c4459f91bf203219c46b68c3b159e2d042b58ec1226a443489093b119f24d04793805b1a6a11dc83b510d97d24f1c72b8e0b1c9246fc06990190ce24c7461d8da318ae10fc73290171d8231dc890930b221941de8798f2ea2cf459c83b4e5797d2395c605921f1d7a3d1c7058e491e224e2c7038acf1efa0d3c7a493411e764b92703ca77224141362f5935ea43f2fa472b8c57087e39947348ccd1682404488590191e52487c5a98ccd209a3c5c666904d231a3a447ac8dbf10b62fa42b58ccd16823c9c69792ff170a4c0c6058c57087e3994734863b1db62d4c80b923d191a2b0c79f8e731e2225848a08e0702ce22ec5df90fb1ba23bcc97c83331e8a34fc7e0521f9d0e487c97f8be90ad633345a0921f1e4e1064601885b174a32345928e91118639ec6668b41170a15ac6968d2f1e4e38b453b8b789cf72e146bc8c57087e3994734863b1cf63924936839b1ffa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10fc7328e690c763b6c729917d23321a3c9724cb3999a2d042b58f2725fe4d225e9c5251b3245e2936c5252606333462b843f1cca39a431d8edb16a62d049368dc925fe3a5c7488e0317a645e4520846d247a32147068ca519662f647e54bd3a4da2e145e98ccd168249b497f8e972452371c32c8525170a4c0c8868d2b1b32385c89f8e0f178a1a4c8a18b6d221a2cb45c28d37153a2b3c8628cfd20892f4e6cc8ccd16824bfc74b8e911c062d4c6e48acd18ae10fc7328e690c763b6c8868bd31a3e34b4567923d1b0e32146598bd91f724b2428c8ebd1f964f247434bd3999a2d0497f8e972452371c8868b2d0cb2149469b8e171c1e1a4c5e99043159d32ce6428d871c061e242cf8e2b187e33ac54a88c319653fde1a18e031b0e3fdc68387890b3e2a544618e2b1965410e6828cfd208641248b68d1ca0ef35dc1a18b53199a312441d8d07247949b62928d991c3d432e7398d7c9c3f2e146668b41221a15ac8a491471c3e049c6538dd0a43f33345a0910d0ff62a9474b935a9b1b35c49064cb3999a2d049498c8520ca3e4c16790671df9300e6668b412526315c21f8e651cd218ec76d8e5310764024715861d2002143c34784ad23712de65c58e32964b0e6c6228ceaa43310648868ccd2432498c5928b53199a39fc7608c57087e39947348b4116f2300c23b84f30a5a433c9499309196638b46c6935e9967487c65952199d222f049d1809121f64864997535f9e524b22592cccd16a62e8c91e53a397124e8a601cccd16822d4c73f8c0324c62e847608c8b24323a4494984f308ee10646e38c57087e3994734863b164a0e6c7168d8d168a4b2471f8ebd1e523924808930925fe3d140b392fb20ce38843c5921c964b300c23b841918ae10fc7328b2517064d7c8658ec724da392483b4b2598ae10fc7328e690c763b6c7398e3f20ee2d1290fcc57087e3994734863b1db634cc7398e3f20ee2d1290cd263083236a48868c57087e3994734863b1db62f045c492191a6634bc694921f1ce641dc8614c03a4c633349978e9116f3329c20c8b79180644345678599165610644d387b521a22c946898cf49807300c5ef8d3d1649300e6668b531a3e300c5d1923c980731146438da9199a2d4c73f8ec11b160e6c6018bef0f1645a44a084e51f2543465e190d0964b2de420c8b53199a39fc7608acf194e4f14643910d18ae10fc7328e69188a0e6c6018e2d1e8e3ca48088b251ffa269c880938f259235cc5f78e37066a33ac8018daf0d362e925bccca708322b3c8868b2b0b322de49e28c57087e3994734863b1db639cc66f8ec71cf632cc62b843f1cca39a431d8edb194e1064567910d165616645bc8e7319be4f147638e7b199a329c20c8acf221a2cac2cc8b7919be382c75e9011278a315c21f8e651d8e32646e18b41184a321c5ef8d1b1a4234fc7a289411c0e456c1c08fab1f5218dc6d792f89cf738fc69a8dcb16894be697c8edc96f32e0c699914502da43fc84589a71a362f7a601cccd25262d0290ccccd20323a445a0921918064a4c6668ca7278a2d4c73f910d16f23b047168b53199a39fc8868ca716f23b046c5839b159e31146438c57087e39947348f471e52404459290871ffa269c880938f1cf64b247a28d731a323b245f753c59b8e33345a0930925fe4cfa764cdb922d21e2a7fed10d0b322cac6538bdf1a36422a592cca70666315c21f83810f6a2f7c6658d3f1e8a321c62b843f1b922c925bccd3d21a21ed45ef4e2d9ada3114643839b17de3adc71b800b066a44f443490029cf7315c21f8c87164b419c2fc8ceb1b5e1ecc5d2ced11db92f7e7f08bdf1f61300e90c8ca71966300c653910d06663ec468d8acf165616648454c0382da0e042929309159e443462b843f1cca39a431d8edb0b3245147398cdf1c7e3b1c6ee8fa9054a071497252f99c5647c2703cacf221a2cac2cc908a9967329c8868c57087e3994734863b1db6269c29690ff219e4c249628e7319be2b3c71f8ec7271e372c5a24d199a023e0a90ccccd20323a4490c847718ae10fc7328e690c763b6c865926d20ee39247398ec726064b1290ccccd16822d4c73f929309e611dc6438ca7221a315c21f8e651cd218ec76d8e53222631146c68b45159e41f49648e3f1d7a39248088f4520ce17e46cc91a51d8e4c241a785251e9243449e48ec125ca0e6c90c4d8d988a35446668b412526321c6b98d8d20224b4653b898b18d5301e6148d4918d536366bd8c57087e3d146c689411a96456c8ae915f1ac6301c4c58a771836440e5fd8bf9186d41de4c58a77237d49b66d48c57087e39947348b45259238fc9368f28a19711dc8d250679b1a25048b451a598ae10fc7328e690c763b6c72991a498db315c21f8e651cd218ec6b78d65278140666668ca7221a315c21f8e65168215ac5e08439203231b45b48f270cee3e6404890fb20ce432c653910d178231b483b8ccd194e15ac5a08b691e4e2d4c73f910d178210e433b8f99012243ec7b28a430d9231b480c8c57087e3994734863b1db6394c8818b9706664b447e08dcf1d82348469f8c8b1e8a25045188d191d8e4ac48af81c5115644647ac8dfe9a3328c44a08c8b194e346466f8f591966446c2a5878b1fbe30e46ae8e5ca2073334653856b16822da47938dbd221a2f0421c86771f321b2470d90171ef6) (ReplayFast.packedGroup 6 0x2d04886856b1b1236147a28dd1212b003468091b09afb315c21f8e651cd218ec76d91ab1ce612b46be4e1f98ae10fc7328e690c763b6c7299113237241f4707530f970a315c21f8e651cd218ec94f8cf919be4c3c710528b887e39946db85190f3a23647438ea91e8a3de48908cfb122a34b47be8947251531269b18ccd16a6312441d8d0724793c669b18c57087e3994734863b1db6394c53b90771a2141365678ccd243e3a449b18e1b1ef62f6480b908f170a44348268f191c3e0d3c84a8e0326c6386c7bd9017211e2d346668c57087e3994734863b1db62d04886856b069e433c9c78ca517ca2f9c7e58dd1178a4cdc7a78f450f3a3ee43c480071d6e306c53b8b3aa12b4e3c808938b224241dc9724e1f9ef6366470f4fcb97ce2f9462b843f1cca39a431d8edb194a380c9b18c871f962f4c003859f18360be493f4f1992c22e1459382a509d247a478c9146a17f380c9b18fb90f1238ac1679004996715ac6668b411e4e2f6488690171966059c45d90cf217e425487990f921f630cc5e29093024e18341999069221a2f145ec901716e2386c8228bd9202e424c199860d024e48646978b8508c62d9c5b58b6104162ecc9e28fc11b9e34fc7fc8feea08b423c567910d16f62f6467e90450222422a619ccb3069e3d24867856b199a2d047938b531cfe487c7488bd9170a315c21f8e651cd218ec76d8e53222644346198b4d235a2cdc5ec9089178e49b48a78acf17b24e7c886526da4322584867834f243e2f648419081221a386c306833320d21f2c5b08e9524da2b3c59591091e920a249338ff4a35b329c76591ad254236e4567932b08324e3c7af90d1267e3b046db8c85187e0b3c6018d1114ee4df2995d32b18ae10fc73290111d0e3d142198a95231a2d4c6668e7f17423b046428d8f146238ea995cebd1c1639249c5834f1e924e5c79d92e4986732cc2b58ccd16823c9c5ec8e1b202e423c619932b217e4112619cccd1682443480b8ca721261a4c8d64e3ba22e38ea802d0051866401a936ce9b2219316e6228a950a96316c6755283a10a421c774856f2262402a69ecc87199a2d049498b25199a2d4c91e5045a21a2cb45678cfd1b324112995cccd243e3a449318c871af648648868b2d16962d049498bd9170a4c0c69b8c57087e39945a98e7f1b7220945678d051c2a2dbc9958d211a7a45748b4915b1d8217e479f928319be382c75e90111d0e3d148c6926ca65733345a0921f1d224a4c9318c871b724434412921917ca2f9c9958acf1a0a2d5c5aa8127117643ec1a78f49219e059c6978bd91a6e315c21f8e651a3a477c8b68dbf14e63ebc6db8dbb199a2d4c6c5923c9b7745a43d785f920ca37048348dbb2002145c54a87b31d0e3aa476e8f9525cd49b6518911aa507354c6228b25186e230c41d912ca6572d2c62b843f2656306c9419010996715ac6668b411e4e34bc5ec8b85221a386c80b8cb3261245244b09093211e2f1469d8b552119487e567921f0c96433c58d8d991c3f2f6470d9017245e387c847521f999a2d0490f910d17822e1462b843f1cca2d4c73f856b24da36fc01f871b1e4e2e845618ec11f46361c0d2903b218a3a1c75e938b1c164b947248f3aa0a743147a7cc57087e33345a0910d0ad634846c48d851e8a3744259908ca77f315c21f8e65218a3a1c75e938b1c164b947248f3aa18b35d481e851925963ee281dcc57087e3994734863b1db639cc71f8ddd1e764b92936d10d17822e145618f9897b314946668b4117b23a4474b926d1b3248ba936c525199a2d045ec8e911d2e443462b843f1cca39a431d8edb1ca649b47bd8b851c36405c5678b492076341459590c5148633345ec8e91243e315c21f8e6524da3a347248e0b1d7a3a1c734863b1db644345a08e971f22404476e8525240a38845678b2b1a0a386c7bd901720762d245c2871d277e47947a79140a18b466469693bf228140f66668b41060a0a2c77e4bd386862d4c6668fb91b0e48f25eccbd926c6380c666926d1ef62e149818d371682443470d90170ad62f4c5b68d2b207a049c4b08ca7159e40ec6e88b2b178a431454e9142a07b2f4c6958525170a366489f4bd9a4da3dec2928b85221a386c80b8cb312c22b3c5a4903b1a0a2cac9df53c198ae10fc7328e690c7635dc6b593c097a72f4c62b843f1cca39a431d8edb24da3dec2928b851a6e443470d901717b234b47be8acf1d1a2d2481f903b207a42846828b2b19f239247398b33271e382c7108d67188a2fbc8298ebd1d6e34847438789277e327c6594bd9999a49b47bd8b851a6e2d048868e1b202e15ac5ec8b271f16049c4b08ca7159e40ec6e88d05178a04e48624f8b9f162f645a98ccd1b3249b45668525170a315c21f8e651cd218ec76d913f1966347c6548e8d1ce631147fb923c993f14647dc53bf970a34dc8869017024e04e49df905e99530d0c8868b27199a2d046318daf054a32a462b843f1cca327c74392d099533bf461f92329f172f645a98ccd1b3249b45668525170a315c21f8e651cd218ec76d8e53168244348cc8b45259225849ca8f5f1c7e3af46598f8b1d0e39cc6fd851925963bf40978f3297b3315c21f8e651cd218ec76d8e5324da444c5ec8cdb20fa32a2707c4ad25c92f665ec8b4d18ae10fc7328e690c763b6c72992298d1e29dc6884bd998ae)) (q (ReplayFast.packedGroup 6 0x4b949058be919be4ec477353899d0e146478b8c79271244345678b2b22fe2e245e08c3119f23d9484580911b4a3e846d78f42a7133b2c9645385a70a45fc5c4910d178232cc28c8f171d2e35dc5f492c9007e30c45619388a70b3a1c3fd8aa526b602447b2920b17d2337c9d88fbb1f7225a46db8f79154a05f4561938500a63eb2965cf4718ae10fc7328f5b807e2a947ad4ecb931629dc8df526396d2329c21c8cb3159e3d1c80890cf207a45fc5c4910d1782315c21f8e651cc63e640488f6527263a1c28c8f171f71398e81e8c57087e39946df8aa51cc63ee25b4cb891966347c5f4803f16d145fe6668cb318ae10fc7328b410ad637248bf92630cee3c9c6c28ecb1b7e00fc5528be921863b1c7a38cdf1d0e14649658fb89d9715ac6668b4122fe19dc7938be124c637245c4910d17823b2c6d487fb1c8202447b293931c8e4ebc9ac4ecba2fe498c5c490190ad633345a086771e4e37246598c57087e399476591b11d3a3d6c7a350c399662fa46c28c57087e443474e8fb923a64e7c5675359a6b2430a723cda91712406468f8cb31c8e2b3a9c9cda91712406468f8cb318ae10fc7328ec7159e4ebc7238cde9eb731e474351b19e32498c5c490191a3e36146598bd31f7214648618e47159d3a7662b843f1cca333440f88ab18d639b49658e869d9734c472ccc57087e399473491a51e524b2453b8c57087e39948d2898b1d8e39628bfd17f202e33348498b411d962d4c73f8cb317423b0474e803f236232cc5a98ccd1cfe2d047659017212645fc5d08ec11d3a16142b587531e4e361c5618dc9171244345e08c57087e39947ad8f171d0e3aa45678f47165635c46c6939300162c1c0068f6121c23e0473391d3265232046648b1d13463d946e28cb719723de404890a31c82369c1b28daf1b5a3b727adcacf199a2d047658b531cfe3d6c6599017212645fc5d08ec11d3a3674561856b0ea63c9c6e48b89221a2f0462b843f1cca2cac9c98da5001a474c9948f65012239046d78c351ae23d1c5c78be517ce3a1c8078f42986b361c62b843f1cca44346558fb9186a1e240038f371dca48347a38b8f27723a1a9c7cee51b1931e662b843f1cca3b1c9658cdea3633a6c8864e9d8ad633345a087531e4e361c6e48c57087e39948868be91e323a747ad8acf001a474c7dc8789000e3adc772920d1d8e2fbc66f4e9d8ad633345a087531e4e487c78c8dc9210a421c62b843f221a4e4c74e91b11a022b3a9c9cbd7210642048868bc11c3647643ed89671d29487e8868b2b159d3a768e98e9c9e33315c21f8e651e31474e28c879d23a53a766c3921f1d3945fe80b909317ae2e2488687fb154a2b0c798809121ee45fa7a0d10d0b322b3a943d10d16562b3a8bfd0832102443470d8e9b20ee45fc74a86371f3541de8868599159d3c6678b93b117b33a1c66f8ebd1c1541362c28f50a43f323490d911b1e8a1acc7544e979f7232c47ee4cb39b7a3dec6668b41196633345a08e97243d32ce7488cb3199a40f4886904d165a2cdc5ec8b8518ae10fc7328e690c762d0480b856b1c063c645678cfd20ee34b49438a411e8236e434993931ba2424c3d785f911d2167c64c8c871b0a385c7998fb920ca0d3c63c8d6b1aea4e3c76f938319be17cc705900125a63af283bd04d159e33f4701903d221a2cb45ec9077159e2f648268f192606315c21f8e651cd218ec76d8c49194a38349e04c49a022433c67e8e03207a44345968b4b18ae10fc7328e690c763b6c72991131f72167c9c98f4108da312468892e5131641f283bcebd27164b246bb8bd320ee167c972939308da3d02659d2ff19654e4e6668b41221a15ac6dc86932502374278ccacf0f3a14648868b2d18ae10fc67e8f61211541366668bd91ef6315c5a0910d1c36405c8478b4d209a372497f8e971d223c645678e1b1ef62f6480b908f028a44345938961169a333462b843f1cca39a431d8edb16a64e4c7958ca5224229dc8d58c451fee48f2890ce1b1ef62f6480b908f2726315c21f8e651cd218ec76d8961221a2c9c0a28f2b194a380c8908b45202238fc7398c4517de3adc3c490cf1f721e7494593231e893c6678c8acf1f964a2c70f8f7d271e0d3a7e5cacf169a33345a092ff1d2e3a4478c8e031b92315c21f8e651cd218ec76d8e530ad63f2c8868acf169a33345a092ff1d2e3a4478c8c57087e3994734863b1db6394c8898bcf178a2f5c77e930f266e46e483e84ad25c94c3e5a68f1917b2315c21f8e651cd218ec76d930f1aea34f46ba910d1656380c8418c57087e399480890cf218a42fc7438daf1186305a69ed38b18924b92987ce731c7e37745a292e51efa31246b5930e9f9737446438d851f962d3499b8e1e9f973f2c69e8f7d1ad635d49874d3d9f721e242cf8e2b24fe0be468891ab107634f2826ce1b1ef62f6480b908f12c22d4c6668b8518ae10fc7328e690c763b6c5a0910d0ad6487c6598e9126c6380c5678b2b209a4a7c9c984e9228e0d3c7a491e9268236bc6528ca9251644846fd90111dfa374485f8bc51e9d4a7e8268ccd243e3a4470d8f7b17b2405c8478961169a2e1462b8f19251636648a38e1f253e35f47078d75188a380c62b843f1cca33345a0910d0ad640447438a9520a648cc5e28dd09c1f4e2c7078c6aa66f4a7c7be50cfa10a421c62b843f199a) (q (ReplayFast.packedGroup 6 0x44348e98ca7178245fc5218fa31cfa069465992b0a43f3c9c38d93a29f47474c5b48d8522fe2b345c48cb31f460fbc90f92cb1cc63d1c9c581c525ca36647cf4fa3954a00fc6df91d316d23614653843922fe290c5c4910d17823e8c0d292cb1cc63af49df93c6a5972a9401f91d319663a7496551d3999a2d042b58dd123a61d4c38d90cea3a73c9c8bf8acd171232cc8e98f19207a33345a08efd22fe290c5c4910d178232cc62b843f1cca404474392a91b5e2b5476e87a31c8200fc5f4908d000e4e3c96552a998ae10fc808903d199a2d0477e917f14862e248868bc119664aa462b843f1cca3c647438f170a3240f48618db3199a2d0477e917f02da2e246598b53278240f45a98ccd007e2fa491e8d871cc6001c9658ee51b194f069e08ccd16823bf44c18f170a3240f45a9859f21da41c44d09001184236ac926923ca78348f46c38fb91a3e41345f452a99dba259c3d18e41007e2fa4846800725963b946c651d39e8e3af47058e49221a2b3c595938b1156071478892e5034a2d72846cb53199a42347314f19a21a45fc5218b8917821fec5528ac31c81430e2b58ccd1682374477e917f14862e248868bc1218637243a98f271e3237246598c57087e2d4c6668dbf007e2a945f491d3255232cc01f8be9000e4b2c772920c9e333c643fd8ac31c813c668bf8a43171244345e08cb3158639040d28f19221a2e248bf8a4317822b0c7208967034a315c21f91d302da32cc7328d9d18624de49e092b120223a1c7a28edd1e2e36244c18fb90f1243b48708f811342485c8d28c81171e24440568e6a9e333c6481d90fb18ae10fc73290111d0e3d146c490c4a1f74d647a350c3a19e33345a08efd196600fc2b58ccd16821c6c7938be918ae10fc861856b199a2d0438d8f27207a315c21f935920223d146c48e63000e3b9490650c39e8e4b2c8088e631b123d12958cf472716071497252a99d2e42366c3923ca19f45fc5218b89221a2f045618f98a2ff44345e08ccd168215ac8bf90cf211a36fc01f8aa50e363c9c95492b121854aa677e8dd125524d642b58ccd16821c6c7938aa5007e44345e090111e9e43ea846d17f171244345e09017211a424c21c8f9901223d949058e470ad633345a0908d1ba2405c8498f5b1e4e433c95891b0a6b322ac40f8c6aa55312cc95451b19d3a46c2723d17f221a2f045c49017199a423484984391f3202447b2856b168237447ad8f27219e4ac46d48e4724164d62846d0cf0ad633345a08f5b1e4e45fc8419081171244345e08e1b179e3bf48468d151a42350c5ed8ac31f3202447b290f7209a43ec3fd92871e82153474a86371f3542368868bc1211a3e5c1ef8acea11b44345e0917f211a40642598ccd16822f3c77e90cf0ad63d6c7938b531cfe3b046c3935b1b7235c49588c57087e44346d787fb23a636345838def1cce26846648cb91dad4d6e9ad907701224a1c87b9083210244345e08e1b1d36193474a86371f354d6e2b58ccd16823d6c7938b531cfe3b046c3910d178245fc846901901223d942598bcf1dfa433c6b892b118ae10fc8e9935b241943ee6b892b118ae10fc8e98f191d2e4e3c003535b9ae24ac45838e671f723c6461891a4a03345fc5c4910d17822b0c7cc4f5ba2fe44345e091b5199a433c8bf8b89221a2f045a0856b1eb633348678b89168215ac80c935b219e34d48d2535ba6b63414567535ba2fe4d6c6668b41179e3bf48868693096634ec69c8db9012243ec36490cf1b7a3f047f086df25f636dc70d8f7b202e423c5a6809116a6333473f8c57087e3994734863b22d634745d08bb91a063b0487c8e0b1c423af44ee8d6520223d147ec881f235543e670d8f7b202e423c87c90f7221a392456791e716422cfc7f781a51f3540666e890191a6a46927adcf5b1ba2406469a91a49eb734ec8464fd99b1e310478e800b0ef23adc6f38fd918e22fba9adc0911eca3cfa867d17f1b7a2e248868bc11966315c21f8e65199a2d042b58ec7159e341459590cf1e4e1c6c9ad8f5b0ad633345a090cf1e4e1c6c8868cb3159e2cac6828c57087e39947348f2922fe2e245e08b511a3e359c80c8e3d1ba234e470a92630d92024487d92fa96a332cc7a38c57087e39949ad8e870ad633345a090cf1e4e1c6c7638e491c7e44345678b2b1a0a40447348f2922fe2e245e08b511eb2152c69a8d29259238f438e88af035244e475b88df27092d4680c8dd11a72385493186c9012243ec62b843f221a34ec8468db909661a4c7a28cdd1a9a3d642a58ccd16a648f45188d8f25f63f7c71e8eb716a13d6e66f8d332032374469c8d3b1c2a4234259926301223d9487c90fb18623f047f086df1fdd498e5c48bc106463e629c2cfd5131635248df4b51835244e29adc56b199a2d048678f270e3632cc62b843f1cca3b1c7248ef122fe2e2488687fb26b61b243258b511e764b92867ccb31e8e40445678c57087e39947348f29199a3b1c8bf8b41221a40f4867938519663d1c62b843f1cca498c7ad9263194e10e481e910d1966315c21f8e651d8e39247a38e691e5245fc5c48bc120323e640488f6527263a1c63c8d311d964b229c2cefd270a32cc62b843f1cca3b1c7248f471cd23ca48bf87891d0a4b2c9c48cb325961e2475b8c57087e39947788ec7171244343fd935b0d9202443258b511eca) (ReplayFast.packedGroup 6 0x363c4c9911b1fbe38bc6dc8a3f20b142460c38ccd22fe3a448868acf273e15ac5a08f27194e37445e28225241e3cfc87f89a716a639fc7608d331a0a34ec69c8f7b18ae10fc848916309523ec46db8a951d123d1480892d0a6e34dc48868acf273e33348bf8e910ad62d047938ca71ba22f14112920f1e7e43fc7b2805b16a639fc7608c851a662e0c963908316563bf47bd8e1b202e33f4590908f20c63fbc6018daf11864762601cb53199a39fc7608c851ade3c527f7ccb318ae10fc7328e691e5229dc8d75063934e012c6cb8ccd0ad62d047938ca71ba234ec8868bc51dfa45fc7488cb318ae10fc7328baf20c63f046db86df1b723fbc7af8a011de230fc1678c0325c94dc684585991d0e46947a34bd9959e32cc7bd8c57087e3994734863b1c36405c5ec8cfd211e2d349b88b53199a39fc886856b16823c9c5678bd91a02315c21f8e1b1ef6405c67e908f169a45148088f45048e2f9c5f2917f1d2231144e28d7323aa10648688ec10736435c3c58eb720de379c83988df020e3a7a9b8ccdf23561bd4763514599664d647a34bd9a21a2b3c5958c57087e39949cf908b0b3247540c389c517b147566668b53247a315c21f91d51b2e33348bf8e9119664a8c75e91451e8d4a8e73290111d0e3d1454a8e8897733ec45dc8faaa58f2f14963526b999a4a4c5a050599b5e11ca90cd10d1c9a2b3a653cccd194e486462b843f1cca4164112926b1d0e36fc8bf8e91190e2d0495192930ce2316a951cccd18ae10fc7329059044a4a8c6c58dbf22fe3a446598cdf1d8e2da49b852a3999a2d4c91e4e4fa21a2cac4038acd1ef6386c80b9341206e3edc36290a0a0b33334653921922fe3a446438cb318ae10fc7328e6916a639fc5a0910d20b22dec5e18ec10c1a0ccc6c58e4f1e523d1c56790111d0e4634951927921994a8e0b68f3f0f6a33348bf8e91194e486462b843f1cca32cc7278f471d0e46348088c8716824a4c54a921f2545393e6668ca7243245fc7488c57087e3994727918d1d0e4b445a98ccd1cfe443482c8bc31d8245fc7488ca72432315c21f8e651c9e46347438ebd159e44ec0b6833325924b8c8f04e4f999a45fc7488e4f188e2d4c73f910d20b22f0c7608d8b1aa6321c6bd8e9b23a633ac801875121024a0c111915d222a2a54618c9411b0542066c58d531af630848ad8c1f186d4a0e85c84c72259474e666917f1d22393c5a98e7f221a41645e18ec11b16321c2fc91171b4a419c5a98ccd1cfe443482c8bc31d82362c8bf8e911c9e321c2fc91691b72329c62b843f23a640447a28d3f234a34d41818cfb17be4a0c3da51d396a6333473f910d20b22f0c7608d8b22fe3a447278c870bf245a417c88ab18d5416682c8acea48f311c88d9117001617e49235059a0b246948868ccd22fe3a4482c8e4f16a639fc8e9920f1d82362c65383331656420c8409219190e386c8f092e318623acc54a8fa50bf245a488b8db91b4a1f6c239860f1d2930c667c8d8b221a2cac666917f1d22321c62b843f1cca3a1c9c58c311eca016c8458c551b4a3e94713d11913114b8e6b28ccd22fe3a447278e2d194e315c21f8e65231a3a1c75e8c311c1638f49e389a31c9227ec188909719a216544558f10a3c334d46c5910d199a45fc7488e4f188e329c90c8c8718ae10fc7328b6926e246347548e87271649ac5c1939f23c23d1462a906725c61de47135371999a45fc7488e4f188e329c90c8c8718ae10fc7328ceb152a230c743926b26e23cfa5b4cbe717ca393c64385f91c5645a417c88ab23f941668e98ccd194e48648bf8e91190e32cc62b843f1cca39a45a98e7f168244347948f47159e40447438b2b231a49e49078ec10c1a0ccc6c590cda5262a549518f3f0b0a433482c8da716d233348bf8e91152a2d049498d8b231a315c21f8187115e3f1c67480df1cbe4dc25b4d2c919f24e7c8458f451b4a25049e15279999a329c90c8c57087e39946598f471d0e40447348f2922fe3a446ae8d5f24f2347c6af8d5d199a45fc7488ca72432315c21f8e6519663d1c743918d221a2b3c59590111cd23ca47638c871ad235cc71e8cdf14e627ec9bc89a321fe425c4d38f631a1a342c5ef8db7273e422c7a28941181d49e69648acf19f24634643910d1656315c21f939f21163d144a08433181d451670592c91c92372a935cccd22fe3a446598b531d7a3d1c727926aa3a733348bf8e9119662d045a9929323a63af47a3926b02da2e0c6999144a4d74f1c716923c98633af47058cb31e8e35b46b78cdf18624b228e9c7b502da329c90c8cb318ae10fc7328e6920223a1c8e9921f18624de46368f2924d64b228e9cccd22fe3a44653921918ae10fc7328e87152a46348088b412526201c64391d325463e942fc906724f23d1290fcccd22fe3a4454a918d16824a4c6438cb318ae10fc732921f1a3e33345a09293190e329c62b843f1cca39a431d8edb1f4a35b46b785f91ce6419c71f8f45168a0c0c69f8bdea43f3b1c66f867118b549e68d28d991a6a49e2951cccd22fe3a446598c57087e39947638cdf188a4a8a8e9c16d1e7d45fe6668b41221a15ac5e0917f1486474c653921f23a6329c21c917f148605b45c4910d178232cc62b843f1cca36145b48fa31cfa3e643fd8dc925623a1c7df85191f7231e46188e5898f332cc74e8c78a563)))) (q (q (ReplayFast.packedGroup 6 0x42046a992472506360c003915d00e6329a65dcccd22fe3a4467a93631c0632cc62b843f1cca39a48868b5319763ca48d2935f26d2321c6758be9199a45fc74891a526be33d49b18e0326d2321c6758acf18ae10fc7329359221a393454a8e8697d32fa49e38bef0f163adc83592810f1248f43248ca71fe601cc3f48d82a34b33348bf8c3f1d214da66668b411dfa4d7c666917f1d2233d49b18e0316a648f464282cf20054d7e6598cbb159e33e48868b2b18ae10fc7328e691e5233348bf8e9119ea380c5a98e7f0bf24d7c6af8d6b17d238f49b48da507be3b046429116a6bf262473383351c6e32cc65d8acf199a315c21f8e651cd23ca49ac917f1d2233d4701910d17de329c9e38e4d0a323a1a65dcccd22fe3a4467a93631682311c6b88cbb19ea35c4666917f1d22380c0058779160e38ac7338ca726be4a0436d8fa4a6bf33d46b88b071cce002c7158ccd22fe3a4462393631c062d4c5a08efd196e3eec6c3923c997744f45ec8d8d1df92f6667a8ccd22fe3a445ec85f91c564a040558cba97b333d4666917f1d22321c62393631c0621a48014cb7999a45fc7488cf526c6380c5a98cb7247a32148014ca7999a45fc7488cf526c6380c5a98ca6a6b332cc9ac8f46994f3ee46c3923c997733d46b88ccd22fe3a4462393631c062d040058789227a3ee47998d8519763bf267accb319ea33348bf8e910ad62d047938ca71ba22b3c5ec838126be469469a87b51a76463481b8e4f08322ee2727cbd9199a45fc748856b16823c9c6538dd1159e0e049af91a5231a33e469a90371c9e483c403910d1656341469d8d391ef6315c21f8e651c36405c74390cb254612cc7748a251e16431c7da917299eb4d647a350cb98ae10fc7328e690c763b6c2a58643219540de666917f1d2215ac5a08f27194e37445678bd907024d7c8d2918d19f2483c566910d16563dec62b843f1cca39a431d8edb1c36405c181847725463a1c2a58643206e33d47398e3f1bba4b949a090a10d261b14823518da0222b3c62b843f1cca2d4c6668e7f221a36942cc800d07be3a1c7a28ec1231a10cc6428d8f1c753ed66cc8fb52092165481f52a398ae10fc7328e87199a40445a98f4508664a8c91e51a598ae10fc732910d1b5e2a5474384190b3211dc7d4535fa41e32cc62b843f1cca4d7c66f91a51d8d483e5ec816d0ad633345a08f3f1e4d4d7e6668b4122fe3a442b58f27194e3bf4659935f059e33348bf8e91241e31145a0929320222f64566910d159e2cac6598c57087e39945f78e37066a46948028ef125b54d7e62b843f1cca39a46b98d6d26bd4b6e41d92db25c9483e5a98ccd25352f662b58ccd16823c9c6538efd22fe3a446598c57087e3994734863b1db64a4c5ec920f18da483c886856b199a2d047938ca71ba22b3c842917f1d2232cc62b843f1cca422c84b910d0ad633345a08f27194e3744567908522fe3a445a98c57087e399484390111e8a3a1c2a58433254648f2843ccb326b23d1a84bccdf1c163b1c75e8c4720223a1c7a290971b1e421a84bcb53199a48f2636cb45259238fc7948e731ada31b4642839b1e2531b65a98ccd2479422e67c8b2b0b32422a87fc07724a1483e886856b199a2d047938ca71ba22b3c8428bd922fe3a445a98e7f25262cac5e28cb318ae10fc112920f1d82321487f8d5f18da43fc6af856b199a2d04793910d194e37445e28acf044a483c79f89a3212e16145a98e7f1d822f648bf8e9118ae10fc73291e7188e359484390bd1d0e3af470592c91c7a3924254921911563c428f3d0ff1abe15ac6668b411e4e44346538dd1178a2b3c112920f1e7e268c8bf8e9116a639fc7608c851a6636745ec8d3b1a7232cc62b843f1cca39a47948f47259239348f38e8722da46346cf8deb0246347c4ae4c6d9e8a404475e8f472592311c85e8cf91d52422c8c68a951b4a445c9b3521990fe165466850bda1fe15ac6668b411e4e44345678f3f1346425c85e85851a662cac7bd8e1b202e48642cc8c6d207212a46858cfd19ae3ef45b2908ea10f32146668b412526463454a8deb26cd43fe2b58ccd16823c9c8868ca71ba22b3c79f90ff165642147bd8c57087e386c80b90871e8a38545a6908f0d2633f46cc90469c2b33348bf8e9116a639fc886856b16823c9c6538dd1178a2b3c112920f1d8232146a98d051a722cac5c18e1516de2f645f38be51966315c21f8e651cd218ec76d8e531b1e303c63590b1237e46e47248e4d1d8e3a1c6258c47038a46342198ce91c8a2cbc0178d46a10f33348bf8e9116a639fc886856b16823c9c6538dd1178a2b3c112920f1d8232145ec92931dfa32cc8088ebd1e8e4b247268ea9231a3c4a842d085210e4252607cb53199a39fc886856b16823c9c6538dd1178a2b3c112920f1d82363c79f90ff0cf245fc7488c851a662f647bd8e1b202e2d2c6a68107211e207c8868b2b199a45fc7488cb318ae10fc7328e691e523d1c9648e4d19f23cbc743908b1b6e46346074bd997b244345678d97165632cc62b843f1cca4dc48868acf273e33348bf8e910ad62d047938ca71ba22f14112920f24d62d4c73f8ec12122061c666917f1d2246346429083221a2b3c595856b16823c9c6538dd1178a3bf46598c57087e39947348d0319fa2c848d78c851ade3c4a8d7cf291e8e46bc8088f451462) (q (ReplayFast.packedGroup 6 0x3dc47988cbe9a7311e462b81731156481c79f8f5d1ada483291cce65087e2e8494b8c5f17c62f4c62b892517922f3c7838e13246a49c491c8ba1179e48d45e9929718be2f24709927118ae05cc9b59253140234e427983031ee22d1431d8e3f1db6321479f8e7307363d5a69ccbd317424a5c62f8c5726d6494c5e7923504662f247098d3b1a72371c6da82e1242232dc7bd8cfb25ee3ecc8408b352262076c2ce8b6d256e0f0c5674f7b9b6a2e845e79235046648445e9929718be315c9b592531a72371c7bd8d01159d48e67458e031eda3312701cc5702e63cfc40f8ba1252e08cc70182cf188e32146c78c4b1aa648e46d7883b1856002c3bc8e2b225e379c832907518e22fec81888ab20e530ae62b87b7241a22ac6b691ab1b323d7431d8d11197e2c9c615523998ae1edc78a8d6d1eba22ac8d592391b32071431d92e51ee232fc59382a5185540c66048c051fb5380e2de8e029eaf35b47894cb797a62e8494b8c5f18ae4dac9298bcf246a34e46e38d131a6a3dea908cba1252e2f4c62f8c5726d6494c6428bc91c2649c45e792351a760f446dc8bd709662ebc68f8d351a66380c7898b45197e0e6c9088e3e97c736d4732843f17a63b1462b83d11b6e0de446c84f5051e154c7458ce517424a5c62f8e131cc234fc5f18d39179e4dac91a92531492321461f8cb71eae2f5c5d78d1f059e157c789920d1b7e0efc6658dc519dd3d5e46c8db706f2154c6da8f57190a29245e988d91b6e3b146728c5f1c26398469f855309ea36d462b83d105c234d467d8fb3166a44c40ed859d21022db495b84191f623714167855f206238ac4ef90089eaf3dec6808ace996f315c1e88bd31d8a339462f8e131cc234fc65b936b24a630fc6428db505c2098c7ab8c5707a205cc1128d331f622eec8ab4f579dc63d5c1cd8bdf17ae44cc6898d3525ee4b2456783c31df944ce8998cfb25ee3ecc6d28b352262167470d839b190a292469f83d108323ec46e282cf20ca17e411d911719de357c9a84e1b9ee23ca470d931d1c1639247978fb716923c443628fa4a2674b245678f291a023dc41e192f697bf292469f8c5707a22ebc68f8d291a6a4d445a282cf1c7e4194724823b1c4202c46774f5799be382c5e98e6118ae0f449018f571e5239cc7b88acf1c7e0f0c6808b4525ee2f5c7554be39d16399421f8bd31b6e3b146728c5f1c2639847818f0724123c6c9238dd724f62f8c61f8d3f1b6e315c1e882e121a636fc1cd8bdf1a6a34cc6978b451eba38fc8898acf1ce600349019133103e336a5f1ce65087e2f4c7628ce518be384c7838f1b248e49ec7818dd72412322c6c58e6118ae2a6c0b98c3f1e7e4c245f18dbf083230c47b88ee50c764d9c7bf8f471d7a37fc6b693c69bff3b6c7298c3f18ae05cc45581c5227a4d446ff4be39cca10fc5e98ec519ca317c7098e611e063c1c78d8dd718ae2a6c984860d248e30fc199927b2412322c6c58d3f07a22f7c6658d1f1a2634a469a8be3168a4b2471f8ebd1c922b3c92e8b191cca10fc5e9927b1cc234fc62b82e1107e0f0c97b8eef1b7244c48b48a1d0bf2441c7008efb1b9a18dc9668f88a4bb3dc47bf863b1e5245fc710829b24b93dee5a28e3f1ef62f4c7628ce518be384c7308d3f18ae0b8497b8fb3210244c40ed917307862b3a8b9cf710c763b6c7398d3316db0f445b6822520a23ec42549172a56f3dc431d8edb19f6315c1318e73159e38fc58c8ddd1e5e3edc5a48f110d8a3e92840cc8514920e6c6b68f129f4b145c9724efd9ee23ca265bcd2f00422eba7abc2250832337c7b88f56a1a7322c6c593671f2617e467586db22be434c6c19118a6cf322c461917f26cd2f4e6308ca797424a5a923cba118ae0f4494b923518c22f3c9298ec519ca384c7568e61265e375a672cce51a022b3a65dcc571c2648249b58e60a6c735346a58cda9c0729244618f2d1be6400267acda500ee3a2c2798c12a2ff362c272916899672e8494b4c319916088c8ae911509ca30c25bbce3f1e762dda916c28b060a48d2671ccbf0c7548d694b8c611d8a317c66c8e13241248d47815297a52e338c5a0923d17922f2c64e8ca324592d4e3ab9297168248f464e8ca31742336467153799db633340b98e491ce64de47105179999a2a6c8bc5273999a3ca47639273197d44365678c0b1e222c8c3db8d9924cd333662b843f1cca39a46668b41221a2d4c659917f1d2233d470193631976491c7158ca71d8e3ca45e98e492592001c2cf8cb71dfa35ec64392811f4a33348bf8c3f1d213e9667590030c921d4491e8d5320ea308c8df823d225932de666917f1d2230fc666917f1d220b3c9238e2b199a45fc7488cf526c6380c5a99003190a48f25ecc46f19d5329e67a8d71199a45fc7488c4726c62d0465380071dca44f45ec8d8d1df9329e67a8d71199a45fc7488c47248e38ac9b18e0316a62d046538efd196e3eec6c3923c994f33d46b88ca71f4a33348bf8e91248e2d4c64390810fd24adc91e4fa5999a45fc74892471c5633d49b18e03168240147d282cf1df9491e666917f1d2233d49b18b4100161e245e98c471ae244f45ec8d8d1df92f4e65d8ccd22fe3a4467a93631c0632cc62b843f1cca39a479492c91aee2f4a840cccd22fe3a446238cf51b0a321c6bd93631c0644345a98e2b21be400c74d8751247a) (ReplayFast.packedGroup 6 0x1edc53b92f11c9248a46cc8a0127922e447635229931648a2725cc9b19422cc462c52f3841a4d4a99acc9b194248dc9799334a31f3884763846d22f13e566828ccd0f6e4bc471f8b971652377497293bd170e412c4488fea9be739a431d926899c72f9c5f2901d915640725fecc9d19464d4e6eb8dd09daf10fc7328ec6a47f361c6ba8ff315c62fbc3c58eb722d2395c3c48fb900e614647c94e5786de395a818cccd15363c0c73093091bad4abe76292af24113396734863a9bb732646508dda968333945a04cd999b22d0299ad33516814d365a08d1f26994a469488b40a46f48dc5a05261a4c22d0276cced9168137466e88b40a31346245a04f279e4e2d028c5d18b1681323e6c28c8f09ca456a80ec81f203936ae60e9024a0e3194c61d913c997735946a251119a5e2e448a44cfb903e344290ccd8d1ae22c1c7338e96a3ff33343db8acf1c7e3c446ee91ff1689357661c93b696831d9c5a0537980ee445a98ad315066e3adc85c4b5f96be45227abcd7702ba3ee25afcb5f2281358e29d8fdaa3ff4d04972511988d2395a9e1c6071f71351661d8d449bc70a6c6f1517ba2f6023c14293c2a2f7408c8bd91190d8e456a769cccd15363df278dcf071d5a3c6c7698dd6a4d33924666817324d137867348e3f0c763924934cedb24d144be6668173170634cc8a15075999a2a6c5c28d2d148241045eb914897f335ac0978fbaa57b33340b98b8325793cc619983d10e2200cc6948f631a1a3f0262bcac31712315c4928f3097f72fec5fc90749ecf1e2486f8e2b0b3e48b494b8d87190a30fc2bc906519d6446c1678a95246a419c6c150019cca10fc5d092971aa6317c5f18bd320023b146c3922d1ae2207c7b38e65087e2f8c5d090011d8a207c45591bf1ae248b494b8d871aa6315c492912f1cca10fc5f18ba120023b1494b8d871bc2399421f8ba1252e32345f190011d8a207c6b8922d1b0e312c6a9917f09ca167c8ad916122be332418c91ff1ac630146da4de19bc248d2897cde117122b0c91a8c8b225e33247dc83191b7e1d5c5718f5726f13d9e9298c85188e15e46838fb9118644be3c4912f000d3b165d0929718be2f4c7b38ec4a003399421f8ba117c648e4800923504663574732843f1742400491a84792472371c94b8c5f17a63b1490c8c8d10b626942de8e8b1b3228044558cfb001638ac8888cbb2206494a67dc85b08f2315c131920d1a3e35b467d8c5702e63cfc7ae4cfba3720c0c67d8fb6a433399421f8c5702e63cfc5d09001246a11e43888d991842280445591bf243222ac6108e65087e2e848009239252e2f8c3bc83bf1bce41c46d58d8f146240c45f290b0a43348346b28d6d1ce63d748d58f4b240e46e431d8033095248649048cbf1d1e48fc66e4d5d9cca10fc5d0923508f24a5c62f8bd3038a207c4558d5d1156207c5008e65087e2e8491a8479252e317c5e98c8d0d66269476b861d0a4e1ebc86d8e2b1bce440c92993531d16363c8188c1b17fa2fe44534d5d9876357462b892509a23db49048b99173e481c7aa8e5325ca3b6c7b48ce29abb494c54a8c851aba37cc76b53539b8e2e8494b8c5f17a63b148888cbaa207311c6ae51119b8e2cf45a18ce522220c0c66d5001a472399421f8ba1252e354c5f18c8b0aa230ec8008e65087e17645d09297191615446c5915b22c2354c40f8be71b69400680084e505f2250474588ab2206315c0b984e51e7e0be42a88ba1252e322c3db93531f2a312c6a98d6d004a463c005913d038a15b47254f959eba46ac31d8cbf1b3207147ca8d10a6a7139417c855117424a5c6458c5f17a61e2c3bc85f90fe6357492993531cd9440e6e685e915aa36645009103225a1de45f28be720e544b689e80e509e221a48968b58a0031544732843f17424a5c6458d8b1aa6317c5e9916922b645743d79001134a2b5454a881f115644bc6e692531ada39b2881d1bf18ae05cc79f87111aca35b47398f5d23563d2c8dc863b006612a490c8cbf1d1e496c66e53539ada4d4c1fb913c9cdb315c0b98f3f19322f4c4928e6d23563c0c31d8dd7197e259c769518f9d6e35b45f74d5d91ea33aa91cc81f2472399421f8d5d1d16463c6ae8e8b1cca10fc5f191030aa22e8494b8c8b1b16354c86f8d391d6e30ec2a88ba1252e322c6c58c991aa62f4c7018c091ada0e6c8978a2b0fc645746d88db9159e39746808e531f06461272ecdc717424a5c62f86711cba4c445f88bed248e3f4c18185f32371302662b81731c063cfc6048db9159e34047c1863b115646aa604c55117424a5c6458d8b1aa645845f38db49a73446c6c184e522c22f9c6da5103915642e28c7d20914022d0c59e8dc717a63b1467284f306063dc48c79198a1732f945f3901ca25b30ec62581c5227a44b485c4f8398ae0b847b88f83197d380e2a88ba1252e322c6c58d5309ca45845f38db49abb399421f8ba1252e354c5f18d8f1aba48e45f18e65087e2f4c62b8925193211e49048ddb1c063a448818e65087e2e8494b80771b1e34e43bc8de7206222ac5f29072a2072e2456191031ca63d5c76d51039156481a6aed235191615444a0915d22b645848af8eb91aba01dc8188db49abb312c61d88ab225e35747eb8c09220536d66258c3b1156440e88190b0a25f30ec7728c4b038a44f489790b98ada42e27abc63b1e63))) (q (ReplayFast.packedGroup 6 0x38146cf8c9b1942316498d8ebd17a610fc73293071d0e2f4c21f8e651cd2325c64991d119fe2f4c21f8e651cd218ec76d8e531936328462c8b3716963fb47248e7318720a9c6b38fc3079e3c147f2934523724bf47944fed99fe2f4c21f8e651cd2326c6508c591c7e3c445a292fd11563ca28e8d1d11e52359461d829b1e3a2c1c77b8fed17e63dda702cb231a02326c6508c59206a46cc98d8bd3087e3994734863b04c638847028b4b231e372c69386c51f6e247c8204e059b262f4c21f8e651cd2326c6508c590f6e47447948e051b324992702ccff17a610fc7328e690c763b6c7298c9b194233648be919911564c2a7f3d31b17a610fc7328c9b194231646c98cff1cd233647248e3f1bba2d1497e930b11563ca27e8cca1193625642e88c691fa248da6e5ccff17a610fc7328e690c763b6c72988ab2371474667f8bd3087e3994734863b1db6394c64d8ca118b21edc97e939723314c1e6808b23260d4c6e6808b231b2633fc5e9843f1cca326c6508c5902e6098c3db92c91c1633cc72483c3268247fc5c3931b1d1a337c3628c392082247c8e88fb71a3e349c71e8fe5070e0f3c1df8f1d1aba3a1c7a34cff99fe262c53b91be99ff33fc5e9843f1cca39247058ebd1d0e39a431d8dcb1fce38847028fdd1d7e28047634dcb97a610fc7328e491cd218ec76d8e7324d22e0c67f8bd3087e39947058ebd1d0e326c6508c5902e635a46e58d9b216a45548978e4b000e3b946a29261007e31a285acdcb17a610fc7328ec7193632846cd8c5902e647227e8cfd11936328462c8925178246d275fcc9b1942316454d9335240938165e9843f1cca326c6508c59153631046228ec718d24bcc9024fe7987233fc5e9843f1cca382c75e8e871ae606a49db8e051fcd3f765568d731926324437e89591fba3afc89b4e4b9706326c6508c5902e6324c6489155225e36fc91b86fd1fb9372e64d8ca118b205cc6e58d6919fe2f4c21f8e651c163af47438c9319221bf47258d69192e324c00390b51eee0a6c5e9843f1cca36845c18c9b1942316454d8ec71a56366489f4e4b99923f746df8e4b0e5a3b1a6e5cf3f246d392e5c18c9b194231640b98d2b209933fe67f8e4b17a610fc7328e690c763b6c64d8ca118b22a6c6e58dd1225a39cc6a58b4b1d1a36649174d4b99fe44b45678bd3087e352c66f8e0b1d7a40447a283c31cca39a431d8edb1ce6326c6508c5925e22ca467e9034a25b326c6508c5902e634ac9624dcb99fe2f4c21f8e651cd218ec76d8dcb225a39ca67fccff1402318296ac9250f6e0e3496a4cff9c96326c6508c59153633fc6cc922e99ff326c6508c591536392c9028d4b17a610fc7328e690c7633fc1538d731fce0ad475b931699ff38f47108ebd1c9240447468f4519fe2b3c1e18df498c3352c5e9843f1cca3d1c7638acf202239247a283c31a0237d664d8ca118b229dc9788b2920693f9e64b8c930e3a3f9a725cca11936324c6488dc91c9631a47e89237068635dc66487891d6e4c5c7258c6925e6324464d8ca11fa248dc6bb8dc919260d0c66480071dca37d46e852f39942326c47892f29c9737246a58e4b1b522f4c21f8e651936328462c8c97192632446308c3f1fb640448858c891dd2397c6bb8e5b1bea3744461834314ee33243c4800721b638ac86f90e1216a47bc8048c4d18a2253c4348cc7130e3ddc5978c011be638fc9788ddd1bbe493a72fcee9266a28046e84ddf88da4b9272dcd77192632445838e67068633226facbd3087e39946a28df31b9537465e9843f1cca3b1c8968cde9dd3392c5e9843f1cca3f6c8858c891a9640447a28dc91b52326c6508c5905c231846b98ee9187e324c64882111f761e2475b8e2b1ba13ba691b8d3f09e6230c5679317078634043c58e371dd241ac8368df5066a36e462691ef1cb53746909894f20053f6e4c58a7718d544b664d8ca118b205cc9ba4d4b9c962f4c21f8e651942326c6a5912d246e3f6c20c8dd11b924cd41238fd118d2377c72f8eba9bbf442c5008f469ba3374464d8ca1225a48dc6ef801d1b6e352c7258bd3087e3994808910b1ef23aec20a8e75192a29dc8df92291c91374653b898b18d5397e8888e5f02753f466508c9b0cee1d4c9a95111987e466a914cbd3087e3994734863b1db6394c64d8ca118b22a6c6cc8a01245244447634c95992632541b385f31fa1377e64d8ca11bbe375c6e88e4b17a610fc7328d4b225a48dc62c83d1199647d47f08b59221634cc6978d1f1fb624941238ebb12e63ae475b8e2b1e3e3db46344ddf99363284896923718b20f441998cca9e3f2f4c21f8e65187e32244618f1f1bbe3b1c4a7931119bd3aee6488c951ac63aea8facca1193647d27edcfdb225a36a46338c6112e63adc871931716c53f6e123912d1a9636a46488c67192a318475d8fdb0a76360411184171c6e43ac98b8b62a3eb34ec8fa8dd096b33af47058e491a5e372c7a3534597a610fc7328e690c76325c6498e211c464d12896cc911aee05746498da91a9644b46648c9b19423f746df80a118d237245e9843f1cca39a431d8edb1ca6316449287b724520e3496a512d9922325463087890b3e437c6f38ebb1fb614ec6c04e6da3662b3a725ce4b159d2e4620c83d101e2285c69f84f31771392e7258bd3087e3994734863b1db6394c64d8ca118b2) (q (ReplayFast.packedGroup 6 0x4b9264dd2bd19ff2f4c21f8e651cd233fc9648c9b194231640b98cfb0c763b6c5a28e3f1ce6394c75f8f871e524c6c889907d25ca2d2c0a991b89f0f34ac5c58e3299f72b3c75f8cfb1f0e324c5a5931b17a610fc7328b2919ee3bc49728355180230e45f28be704fe220477087810a2e42c267bccf71936328462c8a9b26a533ee75f8b4b263633fc5e9843f1cca39a431d8edb1ca6444c83e91b90a2e4b927c3cebf16964c6c67f8bd3087e3994734863b1db6394c8898f871d7e2f4c21f8e65192633ec8858b2d1cd2326c6508c59153633dc7be93531e513df698d931d1c164b947248f3a9f0f41f48dc851725c94d4e5208d2d170a41d470b935299f733fc64d8ca118b22a6c75e8f47259229046968b85159e33dc70b8b2920ea4d4a649cebf16964c6c5e9843f1cca39a431d8edb1ca6324c0a98cfa992722ac6884ebfa6363afc6498bd3087e39947248ec71efa3e1a75fce3f25e2377425692e49efb4c6c5e9843f1cca39a431d8edb1ca6326c6508c5915363df48be91cf25c93e1e7c38bd3087e39947248e0b1d7a3a1c6498ec7263633fc734863b1db6394c889907d2332336c9728c1d1d7e326c6508c5902e617ac9b74ebf9ce63afc5e9843f1cca39a431d8edb1ce635446bc8e491936328462c8a9b192e324475b93351af22f4c21f8e651cd218ec76d8c971922347c6958e731aa236aa99ad025194a359c6cc93351c42085c8a54ebf9bfa46f46b38ebf1c413e1e649931b19fe2f4c21f8e651cd218ec76d8e532226326c6508c591f0e2d14567907d2592466466d8e3f25ca3af47948d79187a2ffc8e28cff1f0e4b2475e901117a610fc7328e690c763b6c729911319b64c6c83e92e517fe30f46498f29168a38fc8cc8acf1936328462c8c910a564ee40088df725d24bcc8d98f4526c628fc62951c5a38a25845c2936318d2347c69592e91ce635449c64c699936328462c8a9b1b3244fa979cda917a610fc7328c9b1942316454d8961170a45046e4933525e631a42018ec29f0f324c98d8bd3087e3994734863b1db6394c64d8ca119b23e1c8778f291da62b3c8be8e8d16322c6c972908f187a22043de93b70c8633e458b8ed31a5a2f4c21f8e651cd218ec76d8c9b194231641318e9b1656471481a8da5257a39cc3388eb11b324d3a9dbd10b0a5630049dc80111bee4edc6cf8ebf1bf249a29dbce4917a610fc7328e690c763b6c64d8ca118b205cc71093b71c6239ca877ce0b1c924bc498d931d095a4b92758cebf1aea256430380ed1d613e1e75e8f471c163b4c7c34c93959e2c6c58c931b17a610fc7328e690c763b6c7298c9b19423364649917d17ca2f9c87792e499272d3467d50ef82a6034c8774cfba6362f4c21f8e651cd218ec76d8e53038a33ea98dcbd3087e3994734863b1db6394c67f931b192646645678b231936328462c87b71b32499a649cc93159e2c8c64d8ca118b233f481a4c9399fe2f4c21f8e651cd218ec76d8e5326362b3c5908da5170e4b2475e90111646324c8898c9b194231643db8c911b664b5c92a8e9b1dba3a1c6928b3716ba336c9b18daf034a0a7c09f81071fbe31a48708f810d363ffa692ccff26362f4c21f8e651cd218ec76d8e53159e2c8464d8ca118b236cc5c391991b3234926d9ccff17a610fc7328e690c763b6c729931b159e2c845c38b231a0a2d146498db31936328462c87b726ae1df499691991d1e2e5c8828cff17a610fc7328e6926364b2423688ab1e5144167f5904121ea3bac44883e7224e412a9abcacf1646326c6508c590f6e4d5c6cc9266a6af33fc98d8bd3087e3994734863b1db6394c5678b21170e2c8c6828c931b66326c6508c590f6e46645cb8d991fd643d444883e7209644149ab512797ba449a996cacf1646326c6508c590f6e366493350f5972e2e1c3db8f9f1fd64104448904b21ea4cb298dcc931b66364c67f8c9b194231643db931b224a36649a35125a21e3a345678b4b19ee2ca48208cf3170e4e1c7cf8f95175a43d489253479c92382c75e8bd3087e39949a3910b170e326c6508c5915362b3c59187b71fd627a494c8ec711224c6c6798cf91a0a324c6d98d931b7a3f445cb904120962eb4892cbdd229a07f41f39125220a3bac8a84fd199fe2f4c21f8e651cd218ec76d8e531936328466c917d11564c2a9a3cbd3087e3994734863b1db6326c6508c59159e4d1c7398e49170e2a6c59187b71fd627a494c8ec71ada3e7c6d78cf31b4a382c75e8c9324ae3a1c7e8854b0ce210cc758531b9936328462c87b726822b3a649ccff1936328462c87b71926404475e92c91c162b3c724910f24ca324c8088ebd19fe4b247058e49221e4c6c69893c71aa2349c71e8d1f1fce3d1c6258c9719223a347888b4b1fca409c681845b1a9d443e2e086c51d194c6e64990111d7a2b3c98d8c9b1942316467f92c919f2098c5e99365221e33fc8088ebd2592326c6508c5904c62b3c67c8ff91b2a3f9c7a38b230f6e2e1c8528feb268e3aa46c893c7112e31dc338854b23993f9e75e8acf164633fc9648c9b19423164696864724dd324e5678bd3087e3d1498d8ebd1b2633fc5e9843f1cca39a464d8ca118b205cc66c8c93192246cc8e28fe71b3a4af479f920b265233b471a8b45246e36fc6348d1f1e5243c46f092611fca07747dd4fe79936328462c91b31fce) (ReplayFast.packedGroup 6 0x4ce2792d31b1e494e568b79394a72f2fac9cb534197d64d027afcbeb1ebd4b5e5f592d6a5b340445f592d89ec74c6c9d34cf399e63332970d2e119994e1e9c38ccca6cb4ec49b2526597d64992852d0a5199949be9378ccca7932fac9e453299e464ca294cd16f25314aae9558ccca58b3c8c9625255a4aa333295fd2bf1999495e92b8ccca4fb4c6c93e5285a6364a12938d31b24e1496e92d8ccca4eb49d4666527ba63649ea92fd16f24bd40d681a8ccca36746cc6665041a0823332753cea720213d167a29010a30740945cc8b9d1b6e05748c14e79a2de39e270bd16f1c2d442e885936e9eff3dfc9b7502ba63640aa816d31b205942ce98d90b2a0f74c6c83d5029a63640a283cd31b20f1415682a8ccc9e7f3c8c79f4ce199c23332641cc831ec53b7676e9010a01b3a1c9b74f03a6363c0a8dace4523693aae6848eaa9e5f4ec4797509b9eea426a825d04b1999398698d8e609c673c8c7194baf9a122eba6e7cd091b9d39f67228e7c9ea33c8c7a84b479eea2d1a668cc8319a130de61b900c9ce330dc738500ba04a402a8a4d16f2291451e8b791469fd72fac7f55141a2de450277fcf750fb5335e6418cd6999734246654fc19a123f027a6d3b11e993ede9d88fb69f6740947d94c13a04a304a7d8cd091f613eae7118faa9f53388c7d44fa79c463e9a7d0ce451f413e7e5f58f9e9a9b3dd42394f9b9c463e6a70ece451c393e667228f989c8339147204eed9a9a3bb266acbeb19a939de8128e691ee23a2c73b8d01078648245eb8efea0c32a9431b88851c8a35347208bbf24122e6c5cf8eeca09b3c8c5c4803f20994d0e645913f97424a5a976d16f1a5e2e146cc9148a58333345e28acf1a0a4b02635d31b18fa321483c502fa63631fc167902e9ea733e467e8f52a4034c6c63e8c8724012fde0128bf717de0d1c6af911697ef152c5fb4be19c8a3e845f08e409d7b1d5c9264f479a1234fc27984191f61333e6678ccca6db22bc98d89a526d94046808936fa6de3d1c75e8c6b25d946566b38dfca5db3d1c9768d9922f1324e98d8bfd192639fa976cacf1d7a4bb47a3936f232a44fc8b78b85268636648a44cc5998a328c830513fa2de3d1c5c28d99227d4d0e6668139170a341469b93431652412c67e8e3d024e1d145ea90411de6417459990511756044481a4bab9e464c6c5d58d210ed636e45ea8bfd1b922e048a6911f1a7e1dd48c4904d1ad64f1c6fe878b079e3adc8b4939b21661e245fc52eda2de33345678ebd1a0a3d1c69b936f232a2e149768c6b25de049c09c934319fa2ca4918828319a6412c820914917ba4eb482e911f16662eac8284c6b987a34b469592c9278e08f498a52efa2de4bba7a3cf4726de054c0698c6aa0c34c6c74890611bae3c0a9b7cd991d7a4dbc9c593c71ae64c5c33889c519220f3c75b8f0511be301c9b785fb0dea31aa603cf4722f238f438e92cf180e3f529c5cbeb1e46333498d8acf27164b945c38d9916463af49b78e0d1f3e3fac71e8daf1b2220144488d690722450c897915523924aac6898dbf174e3d1c5c08aff206a30ec14d92271b4a306c6a2833500162c1c67590dd1dee3b349928cc51ab2446c7604c918cc64dba9a1c9612685325e98d923b19d54dbe75e8e0b1c9247fc5f5916f159e3af4964938b25ca382c724910f16462e1c7f589e9253222ac7a3539da76233345c3938719f22c8c6828d35214a3edc181939d21e9488e5f58ccd19fa2ca481a8d05172e1f5c8208b871f3e488c7f54f7d8a3230fc54a8d069dc335dc6ba8f5d23314a966a68e651b9a10fc7838b9b173e4a92596d31b1cc22cb498d8e61179e3b8491b4b2d9db2327473f4f9d9c4616647ce5353967a2d0c8be4bf79c4a2fdc6614ebf988a0e6c19a8e370ce23892717cd0919963f046db8d211c5d317e62f8ebea1632e8491a4ee1994639fa6f6cccd1bda442a778cb311999324e67f8f02a34339148d04c598f123d9c715919a994333345618aa520a933fe6ed8dd697a74c6c0058bd3033e41c4815531f972e4c7a632d31b18ca12f46448cff200533de7838edb1ca6481a6eacf751ba933fe3ef886d205545966668bbd0efa459264dcd8505163ee2813cccd263a4b2467992e49a130f446664e45924a333261bc6a7199940961708ccc9a9b20fc6664f7589a23332711c0f1199945be54d8ccc99071c446664f2382e633329d8c26319992fae3db8ccca77314ac9dc4c29985244f260dcbe717ca1bd42fd8c1aa77330049dc50c18ce24302606cccd0f6e49946799198a1cb31046b68d791aa2439498d8671159e2c6c6208d6d18162d2c6068d511ca22fac98d8c411ada35e46a8878b1d6e002c5e98cfb20f6307c9824beba62e46048e08fc317d64ec457189f11e46320c63e8ecd053647fc8b78e491c163af48088ebf087e39947348e870c7648947118edb1ca63dd46bc8d891a9a409460f8c369eeb3d1498392e523da45f46938f74a1cb0f3c8e08ae313e243946418c7d183e3912872d31b077e2f4c6068d79205248f48729285205635146c28c1d1a12409a75fcba1252d33ee6bc8c1d19f52f4e367920c99f73adc005878b1b0a41c414d9166a6374c6c67d8bd3087e39945678ebf1d8e326c66f4ebf9d7e33fc5948cf6a63733ec75f8b4b26362f4c21f8e651cd218ec76d8c9b1ce646ac71f8ddd02a6))))) (q (q (q (ReplayFast.packedGroup 6 0x3f2665f803319ae36840d8913d20aa002c31b8e2b1f91301666a9297190a354c8bb8e2d1b52312c6108d87180a3c4c91a915d20d6459c88b91691cae26c46c14c05a52e361c6108c851aa638b46238c4b18be32fc789917b246a17e4715911917f6459c5e98c0523f94576474859f1f723eec4388ede9caf395c88b511b99aa4a5c6f68d0f1ce63b6c31d8e2d2236335494b8c851bda343c7398edb0c7639a4716923922ba37b46878e731db618ec73492391a11457665f8d4500161de471591ef1b9a3b446d78f14a2373b147aa90df22f632fa86fd2971b0e33546108c851c5a311c6d48d451e26002c772923521be446c5ec9219235245727aac3351dca351278acf1522fe48d2684c5990832495468d8d08a47339946d4923897b3321419a8bd92229343e2f5920a99ab37b462f925319aa347c6b68d0f18be494c7aa8cd51ae23b146b28f07154a36a476d8f4b0c7612a47348e65247236d2687cd0f1ce548e600e92391cdd36d6665932f0ea6324a66acf5518be384c0e29253159e49c466a8acf1eaa317c9298db5268648246a08f551b6a4d0c9048c5f24a63d349ba81c51bda39247058da3252e32345ca8f6d197e4b9476288ab21c933566a288ab1b32207c5008cd51dd6394c9728edb1e963c847a9863b1a4e39a49b28e65200239ba6daca011156207c3bc8c5f24a62b3c9ba8c3b038a312c66a8f5d1aa22fec5f3907299ab34448dc8cd51dd61b147478cdc9e9b2b3c62f8f551e0e494c55287fb1656166474d8e7ca3b31e747454b95871a2e545528b8115863902750cba319653d560e28c5f24a6366440f88ab1eaa4b947758ace99b3154423c8cd896f74e6c84c4f1b9e0e2a947b68c931e364e8c997867706662dec2008dcf206a2b3a6fecbe717ca35b40a980d31bfa3a848104f758d9e194c66c4e7d97822e2473e8fa119263dd48ec4d419a82459262ccc590f3a14645d18d8711ae30845fc9235187e434a62ccba311ae308461f8c58984315e489f4c9b9d6e1e2471b8c5f193549fe1a18c5f262e1e2c75b8e3727361e2464dcc9b205a3a5c838cd87227d45ee5d190b30af2322461f90030af2361c6a98ba3191230fc3a882cf246a35ec3ef917b19d542ce3ef886d246943b66bd9023050a457a90ccbe717ca317c7dc9219000e167c0ee90ed21663b949a1907124fe067c6109020a4331b3c90c4fb39a0234fc7d9509b997e166484d4deb9b1e37aa7e4d1ef1b99407647a913e9c5b317c91d8191012e33647094cbd98be44fc964cc470736321484c878b1d6e38dc964800b066a44f48018cbd1c5a41ea86bc9c521ae4b661cd913ea593064404b907aa72b317c8cf8e131d8a2e1c6978bf5272a45242369198994f009465351e596962cdc7328acf1cd22c8c2a5867118722e1c6c98ec71e523924788848923ca4b248138f95277a36945c08bad1fd64b649ce889f1dba04fc80e83cf1c6e42bc25d8d951f9236dc7a6501d9f862fdc6ba8b2d1d8147965678b23170e150c8f28edd113e36647f55153959e2c8c67e9041172e34145c38feb1122412c5ee8bad170230e42b988051f3e36bc6d28db9167a317c7098f07252e3fcc9048c931b164e74199930922a6083c33d9054a2a7454c5a58be717ca35442a589c525923dc47949271203a36d48b05153a2a62c7c9d98bf6963f2cdc7b88f291c164b24724898b1e21454e3388be717ca454c80e512799fa40d45cb8b871a0a4034763877d248a11b487a90411fd63bac1f38891224e412a7f9d2971fe63b12590cacf23962c8458f854b1ee218ec8068e65087e3b6c729911304fe2c6c8f692e5263a4d4c7948f07170a34b4769917d20ea290470b8c92a3972b3c2a58f710c763b6c7299113138a09fc58d90272396152c567827f1ee218ec76d8e53181a40d45918b2925ca207c8e351cb9e52472c5918b2923da318e9728ed322f9472e5679113138a2c6c81a8d1319f233f48f691cb23313036567854b1ee218ec76d8e532226271458d8cf919fa47b46cc8c0ca63f34dc794931e97eb3b1481880211bb5307e60f8f0717ea45be10688f119252fd65c2925f25ca33cc5fa8d1319fa45bc8cc525fa22641f4769925f148245f25facb232069307e8cf935319e64b927eacf291dc63b1c65f8f711c4201dc2548f471d15352690192051e9546de5de8b891a0a46dc4ba8b1f1f320c8c825531b846633ba6f6ca01038a22ac8ff50e58c763ca476d8e5521ca39ca9b7cded26dd2fae5f5931b0a9635e45a68acf1d6e237c71b878b1aa235cc98a8d4925ca3f546cc8c1f16462fd49828c631b5e4e9a7c3cf231f0d43d687a8ccca48b4c1c66652bb9e464aea96ad2d5199939b67368ccc97232e446665031a63640c2722ce45248933d68128cf4a2df45bc5af5349a2de4d2286cd0d919992de67918b789e633cc46664d099a12388c5dc533d9c4639946db88d90f3a39bc745817d26794e8e72293a29e37391478d5205a2de48128b8cf2322e140467bc9010a4a74c6c929520b9e46482a984d16f261149069208ccca6d74dac66651b7a36e3332598cb3119994e9698d93a4a65f34249974f699eea3da2913d31b244d4d368b7934c9da3388c7684f6d9c8a3db2687cf231a1d472e8b78beb23953bae5f58eeaa4774c6c91d52fda5fa33329cdd31b27353e467228f90a6eb3c8c9ba5339a762) (ReplayFast.packedGroup 6 0x3d542fc93751bce39cc7ae92031db618ec7348cbf258a4abe9a98acf16862cf488991cf25ca4bf4922919f1d16091c9b1919ca58b37b494b8f5526ea39cc76d863b197e323488d92030bf238b49628c99179e40c46e384e5255d4b166f68e2d252e3d549ba8e731db618ec65f8c8d2236480c62f9235241241849298c3f1492230c9628a491312399c5fa8d8718422fe47a58d9922f14b166a492c51a3e34bc7628d87184231648fd52c5a4062e146cc91489eab446c62f8f5524063b6c31d8cbf258a3d74664911b1eaa480c9628f5d1db618ec65f8e69252e317c64c8dc1179e32649e3911b1eaa480c9628f5d18e2375c7568b3d16862b3c9a991cf25ca36647754dc1a4a645ec8188e2d17362cf45a18b9f26a630fc94b8c8d1396230c7009009239e37346e092e50c6e0c5c7764cc9a46a332491a8edb0c7632fc62f8acf1e5a494c8198d991dd540ce9a98b43167a473c9724cc9a41241847969252a0c32e145528ac31e5d31c64788e78a78f446c7aa9203258a3d7494b8edb0c7632fc5c28c5f1a3e344c6978d231a5a3b147a5917b24a62a9456193c7245a2b0c94b8d872236480c76d863b197e32347348b8506862b3c638917f246a418409787411b9a332448889831cce40ca638c343245a4a5c6c38c8d0b3e33247dc812f063231c491a84e5191e457c86a8e191d162cbc1e19034a78f467c7838f2f192623c40938d99228d3cbe1068bbf1f313d566f693751ce54b1669592c4a50330fc3c58e371bee4a046f2c3351bc948e63ce8c9aa0432f945f39020a32f339488953bd9a5a290470b4e13991a317c709923b1d663c4c8584ce599ca394a71fce491bd933966728eda9bdb37b471f4b458aa211e483d4db99b5e36e43248d4ca37f2ed47e04e3f9c7e46fc5a293bd232e48e4732843f1e0e3d547978f711e524f1c81392391cca10fc71f91bf168a37745678f3b26814f1e95e93c6a6834b949a0910f22a63a32813d1972472399421f8f07237e3d549de8f2f1ee23ca45678e3f168a33e48139035165212b49784f2fa472399421f91971e0e46fc5678e3f168a33e46ee8f2f1c7e46fc5a290f51b262dda797cb2d08ee34d47978d931e22145c9724d93959e33e48878b87214943d691c8e65087e317c8cb8e1324fa38fc8df8b45159e495c7838f551bba347c87a8d9316ed43d697290f523fe49148878f29252e3a2c7758cbf198a30847404f95a5b233ce6428c4517de38dc6fb833520ca40bc6c58c30a37f29dc4c591bea77b48e4732843f277a44fa8ffce3f1bba4b945678b4523fe33cc6058bad1f294ef679d92391cca10fc9de8b37169a4bc453b91fea77b38fc6ee92e5159e2c8c6cc8ba3232e3c1c7468f11169633f4820898b1b722d149de8cf3068e3e549ce8b8117ba4aba9dece3f168a2b3c9788b291746377497293bd170e33cc6d2939d1f3e2cb46d787570a323d0a8f2cbc1197d48e691c91e522164ee48068e3f17d62d149c38b76a77338fc6ee8acf24ae2d149dc910d066e4b929dccacf1de24bc2886d10d1999479671f91e5237e4ee45678f0d201a47948df8e691b2e495c8fc8f290a2e43d29dcc98b168947966058a77095a47fa786d23918023c346058a7723fd3c3671f91bf1e1a262c5a24f0da5e238fc6ee923918024b948cb8f0d1e0e10fc56792fd23c93c3671f8f0d1cd2365c9dc8d971ab648e471f8ddd159e30047aa91ff25ca302c8878cf325e2454c21f91e4a77340347aa8f291e7643d2786cb4514ee262c8df50f5959e495c67c8d971a0a38fc6ee92e523fe409c5919341221e49147758c0b0efa3a3482090f51f2a3c340fe4c01910230026add2391ab62dda722cb89158639126add10b159e38fc5c39387168a2fac8068ef11ebe3a325f5c8af13164c5c61c8e3f1bba3c445f591bea70f2b3c9a093871d1937968179002980319c46008de51ab609fc3388c3927723544585930527492fde3598bf69eab38fc5a28f551da63c4291cd239131638fc6ee8c05168a337c9728517247147e671f8b4518164bc45a68acf26722e148fc840b2531337e91c8c0b25e22b3c97e937319bd30166028acf2472302c9788e3f25c2262c91c52e1968a4b845bb4c059c7e377491c8c0b25e2442c5678c05168a4e1c28b92e49eab38fc5a28acf18164bc467e8b29169a34b48fc8b8520ea385c6494c05931648e671f8ddd159e3c4491c92e51b3249928f7c021192548e68df8337247149d65e09275192619dc8da4e2d98be384a66fcec719bd48e67888e3f168a48e466f8ed31d8d48e671f92bd1689446e66a8d0f1ada32f2687cacf1a1e2e8c89f4d0f9bda343c739911b1a26495466a9297190a48e468f8edb0c7639a47168cbf23de32fc66a92971c5a30147aa917aa3df3b146948f4b1a8a002c3bc8e2b23de37347688daf1e2948e668f8edb0c7639a466a8e2d188e36dc91c8ba3227d48e694b8d53190a48e47628c211b0e30146838fb91eaa437c7339003197e40bc3a890eca23737b46878e731db618ec734911b1ae23b1491c8ded1a1e39cc88d8d651e9635c47628d6f1eba106425480331f62343468d8d3b1906324c783919f1b323eda88dd11b174644fa88dcded1a1e39cc76d863b1cd233547168c4722363d2c6028ec5083248e42548fb11a1a3f246f68d0f1ce63b6c31d8e692236301476292391a11)) (q (ReplayFast.packedGroup 6 0x317c90a92531e8e3b6c31d909b19122d0c59e8e69230649547508acf18ae2cac2cc8dd516ea3d1c68792031a5e36648a451839d8a361c8c18cab00ee39b474552559b923a84567925718ae2cac2cc8dd5178633847ae919f252e3d1c76d863b213639a4732925523663ea46818e8b1b6e3e6c6c78dbf0832486c76287891ead3e6e7cd817d0c6e39bc6e6919d084a379c3d79216995730847708caaa42b37b47a38c571a1e480c7508aa517821fec90a8be11f4208346498f07168e2b3a62bd13f1e8e3b6c31d8e691d42317c5d18c571d8a446c6d787fb0436494c6e68bd925b231146428b25066a17e411d8e3720da37c490992031a5e2e447458e2720ce320491a869b13060a7c7b9511ba236315c7628ba30832335462292d91e8e3b6c31d8e691d42480c6978b911d162f6490e8e27036600846498f0721362b3a909cc45213133567a38ea118be335492990b324052f664e58a49246948766428c451bca48746a44e27990a363c03b8e27233537963c58e371bee419c6f250b397822e4c08d8fa098af3d1c76d863b1cd23a846d48c5f223635d4571920318ae31145718d7518be36a47508ba321662f649098c851b0e3d1c76d863b1cd2253c80189891cce3ee456791b30f3a3a2a62bd253154a2f043fd8c57172639047d08bb71b923a047458a171f353ea67d48bb11f4d2f666c38c5d1c6e2f646354f47959e3a8462f8f4724a639f48bb91651a36495273ecded1c7e3a8462f8f4724a62d1c7838aa5165616643fd8e7d1eaa495c9ba8ca51ce6446c89f8ae31f3a372464c8e812412083476391b31d153e7671f8d871d422d1c7168f031e0e2a9459585990ff639f45e0911b1c3a3e841bf8bb71726324c6eb8f9d1d8e49046db8e96a26f326c89b4e979d163a5c90d87889e8f3d5489f8ba3216637b462f8f5526ea39cc7509257194a3d1c7ca8c4525b236a48e08c6b8f163adc3c4907918d6361c88b8f93250201cc7dc4f9598ba44fa7a3d13f1bda3d549ba8e73188a4b647508ba31b0e42cc5ec8e3723813d566f68ec51eaa3cfc7394f559ca62b3c75092571966444c6d48f551c5a3d1c93d8f951ae641f479692e51de246645c38f5e9e8f3a8462f91a124a53cb62568fb38a2e46e27aacea124ae36a462f8b47233e494c6b992911f293a867508f54a67b2e24697811b228206c47cc4f559c7e36a4705911b252e3d5461c933d190a0e6c7d98ec508323cb46b382a7243a1e2c1e78e371bee3c1419a8f471c7e3d5494b933d07363cb490e8e37066a0f3c78282a71ace3ecc7628c851872446c87f8ccb252e3d5499e839b1e5a487471b90ff066a0f3c78282a71ace3ecc7628419190a2e146978cd11e364d247a28da1016e06c45ad90550c6e230c8f98ea699973b1c7328e8b19962d6c3a09351139648d2665cec509e610646658dc922213d1e8858cbf1cca3ca45c28d2f1e8e363c7d58b851872368486b93509f572d6c7d58335190a37248018c31205d3eae9a480b70362415431b8dcd0f6647ca7a3ce651b523e4c7458d8b18223d1c3a08b5aa1af37249a44b5b9b8a03347f1897b1cdd3cb671f8fb31d8a3d5494b933d0736446c7968e37066a2d6c87f90d71f56334478d50d79d1639a4763863b1c4248146e4911096b738fc7968e37066a37dc3c5911b1f663b147d58f55252e4cf41cd8c851872382c8858cbf0c763ca471084a9240a3d1c6e48e8b2006419c8174cd19b924442796ce3f22363ecc7628fab08324cf47aa8c391c163cb465f863b1e523b6c7108e53095245e4902840b00662fd466b8cd11c5a34345ad8b3d1f62435c23b91989e5b3d5494b933d073630e479689cb26cd3cb67aa9297267a0e6c6428da9246a292479685f920c2366471f8fb31d8a446c7058da9252e3eac7ea8cf51c7e3b147058fd5170a2fd48a44cf5a2f238b47108b9d173218ec67a8e68a0c3445c6af8f949f5738fc6978d291dc638827d9cf55252e4cf41cd8da9216635d4679533d9c7e3d5494b911b1c16317c9298aa5267a317c9298b891f663eac7aa8c5f24a63ecc8308be31cd218ec76d8e53187245dc94b8dc7245a35d47f98da51932482459e8b43159e49fc8e78c1e9f573b14697811b1b32452299ed10b197e3ca499e8b891a5e046c6cc9148a67b4cf47624c9995c635d46c38c8d1932323c8bf915d1d6e487298dcd75173a2e6460991c11b6e326a7f9d297191a3fca5f1cc5f24a64a5c6468aa51eaa30e47328be318be494c7d98b891a5e046c6cc914897c73b146c3922d1aea2b8c5f18e811b4a3a2c98d817d035a3eaa78dcd3f09e62eba7d9ce3f18be494c7aa911b1d8e3ecc7838f1b1d164dac71f911b1d8e3d5462f92531cca3ecc78d8e8b252e323461c8d87245a35d45718be31b4a4c6c552817d035a3eaa9b5cec526d613cc9978c92a63739bc46c8c9b1f7244d42cf81dd07ee253c8bf923512d24c6a5f1cae31aea361c7328cab222e2f8c3c5859f1cde44d47dd817d1b3637146504f1ba52e3c6c762922d1aea2b8c7404fb39c7e446c9018e5322263b1c62f9253154a3d5494b8b9d167a2e64567933d1d8a33d47d98e8b0b7a363c9b18e3f252e446c7638acf1eaa317c9298aa5267a3b1467c84771a6a36647db5363a33e4d8c98b82471aaa1e2a7d9c4f31f654cf65678c391aea2b8c8e0933d19353d566f692972236) (q (ReplayFast.packedGroup 6 0x44fc5d18d87190a3d9c71985190f3a434c7c992350bf24962719cded1b0e30849488fb91ae235d46b58e7324063d2c6cc9178970744fc79f8ec518424a445c192151746361c7b38e331a3e3df45678fb9201a3dfc8d991d8a473321471b8335152a2c925bad29716ea48e494b8b751b1e343490a8c5f1af64a5c62f839b24a62f046454d7b9af6494c6428c4516e619c46f28e2523962c846d292d7222e37342fc87b323e148e67628ae31aea48e48e14d7b9782322a5bacb75252e485462f8d7b1b7e2b8c012839b1d8a4034929811b1a5e3a2c5e08f991a7e46fa6bdcacf16562dd462f8d7b24a62f0491690b3245a317c6bd9253159e4a5c8bb8d0d242a2ea48068e8b001a490461c8c9926364822859cec50e36046c8598f9916022ed46e790349753361c5d4522d98be35ec9298bc1252e343490a8c39245a30e45e08acf165634340068eff1c5a3c1c93a92411cc248fc904522d9d1640348608eb70f12322c7628d871aea14647dc4c8b823646d291fcc8b247d490610692409dff2e645cf8efe9af72b3c94b8d531a1a48546428c451af6311494b8c85242a48b471b8bf7188a2b3c6869215001a472c75f919a97ef3a2c806816f17ed35ee3388b731d1600348e58e250f1638dc6fb833520062c943a8902f1af6362c8af90231f26308c265912a96e719c46428d0d242a316c8064b759c7e4a5c62f8b8924a634345ba8b7316fe456c1cd8e0b242a2e1479490c11ee1456e642839b1d6e38dc6fb833520062c948178d8b22b644546d28db8a45b4a5c6428d0d066a230c5924d0d9a1a48b466c528599b24a147ba8e2c9a1b2e8c89f4b1b96362b3a66cccd91cd2343471f8ded19b239a431d8edb242a403462f929124a63b1438d8dc91e0e32b46ed8ec4995b442c65692b899b3336471692711c7e3b1466c8ddb1c5a317c94892530e36485470590311e523b8c7b88cbf240638fc6f68f0718be4a44929871b1b9232b462f929124a637248da52b998be4a449298dc9236932b65c08bbf177a48246499297195a3cc479f86b31c424ae47394ddb98be4a449298dc9178246d2818d031267a2efc6ed4cd99c7e37b47328c5f2522494c762871b1b9248547058cd9171249ec62f929124a63b145c48cd91b92357472992031a5e36648a44d5d9bda48547628d0d1ee2336462f929124a64d4c6ae8c5f2522494c7628d2f171237246cc91489abb480c95d92e518024a94739527ba3ca2b3c93d8cbf1efe18ec7948d371a5e48149a4933d236e41347108da117024a5c7398391194e4d3461c8d5d1e4a1e2c15a8deb1f832d6c7458d3f1f81479638d8edb240618ec8f2933ca54b34cc82652bb9bda26945e48bcb19263b1462f92bb254a39cc09f8ca70a9630e43388e250f1638dc8378de709763d8c71c8db716823a2a93dcc5f2522494c6e48bc12369343671f8c5f2522494c5c48cd91d8a37247058f291a5e36648a44cd789523f046868cd6a573359c0128c39054e4ae47e15291a52249ec716521598be48549298da925222f0a6d4cda91e8e3b6c31d8e691d42375410d8dcd1b5e317c90a925318ae343c901900518423b1465991ef1a5e32148f885f91c562de46f390671eba40ac9578df0a00b3d1c76d863b1cd23a846ea821b1b9a36bc62f921524a6401462f921524a638ac8368c89190e37c4815506d9c5617e46d48c5f20ce40ac6f893791965401634d9004a6f3363c9bc4df19e8e3b6c31d8e691d42375410d8dcd1306317c90a9253105e08ec6f885f920da36bc640829f1ee536a67508c5f242a494c7a38edb0c7639a46d48e8b182633c45e191ef184238045e890b11b0a47cc2fc8e2b191e3e4c89f51f39e8e3b6c31d8e691d16304c62f921524a647bc6108ea119e2375410d8dcd1b5e47ca700cf471db618ec7348e8b182638b47818e0118be485492991ef18422f0c7508cf11e0e375410d8dcd1926375c73b882f20c938067a38edb0c7639a47458c131e8e3b6c31d8e691d163a849208dd51b5e317c90a925319e22f0c8f79209184238046478e2b187e33aa609cea11baa137c5ce8b99159e304c5958d0121b138068f78f471db618ec7348e8b1d4249049048d8518be48549298c2119e2375410d8dcd1b5238042fc8f93227d37566ea8bcf1e0e324c7368f4718ae343c9018b85024e36648a34bcf9baa47bc7a38edb0c7639a47368ea124823a2c6c48bcf2162317c90a925318422f0c62b8d0f1e6626247338bf91a9139b662f921524a637548f78c211d4233c47368bcf178a2f5c85891f71b0e3ccc2fc8e77222e369403b8d4d16562b3a799d1ef18be48549298c2117863a8467882cf20c939de7a38edb0c7639a474591ef179e42c462f921524a630845e18e651312399c73b8db7035a3ccc4b48e6e9cef3d1c76d863b179e36a473b8ace9cdb37548f7920918be48549298c21178647dc7368c3f26cd39b662f921524a637548f78c2124122f0c5d08f0719263a847a38c571a1e480c76d863b1cd23d9c5c28e6d1b0a1e747dc8d1f1b32385a736ce6d1d1547be7838f4718ae343c9018ec523de3a847628f4718ae343c9018d371cf22e149a48139258139e67838ec51e8e315c68792031a5e39e464951ef836647ba5e1ce2d18be485493d92529bab317c90a925325223a84567925718ae2cac2cc8dd5178633847ae919f252e) (ReplayFast.packedGroup 6 0x8947398eb30042480c6238c970bf2445c6af8e12a22339a431d8edb1ce634cc1128c3f22224d9c2fc9235222e34846af8fb11e262eec7948b8b1ea13ace7838d2b1d8a2e0c9048c931d6606cc9014d1f9bda2e0c6448d2b19b23b149068d1f1a5e34a46998e7324063d2c6238c97255a38ac334881f217134ae6f68e3f242a34ac705915d1e523dc45c18b53227e49342fc920d240639cc62f917b2652494a8aecb8318be45749298c89250a35c46108f131876312c89f8c5d1746354c6c3917b1af248d46c68e2b21762fec5e991fca2bb37b4906921522ba3dc431d8edb265239ca8aed15d16a64a145d09177252e361c6c6515d96a62e0c926913e9b1b1de46b88cbb1b1a4572956cc89188e230c9564d2b9f0e37b462f8d2b24a63084948920d170648547398edb222218ec2fc8f71249a44fa695cded241a2e0c90a8d2b1ce63b6c31d8f7116a62ea45d1913e97532ea494b5141a2de31c48a08c93194f06c47974d2b9a564132906ce3f241a382c90a8ca71ee23ca462f8c4524a62e4c69b8cd71d8a34bc08d8d99229134de71f867118722b3c9068e0b242a329c7b88f2918be31149298b931a6e18ec8068e6517064d2471f8c5f242a329c7b8863b241a382c7948b831aea470c75b8e3719361e245048c8f205a41c47108d9922f14d2676290311a5e1c6c08d9349267a38b490291b71b422e049a68e21252e2fbc3c583cf26f23c147e05071a0e22fe2622ce3f1706311496c929123360cd471b9215194e3dc431d8edb1ca648347058f29159e19c498b91c11c4a2c8497e9394994f30e465390c1194e317c3c58e37066a44d49298bbf1c7e300471b84bb0f1648345c18c5f177a300462f8e37066a44d49298c39241a399489b920d230e4d4c729854b1a9144de972854b226e4aec6a49202a5774aec5c14bbd9cd23b1c567863b1db6394c9a9936d17792efe7838bbf1e4a3b1438d93a31eda324a792cca71aea3c92818cec50e3640c25ded2e525fa467a6a4cc5f1c6e0cd489a925317120f3c7828c3917062694653920d226e3b1438d8d2f02364cf48a08d4917022ef46d082a71ace4a5c3598b5b1c5d30066008b82977f2e0c5df8bbd24124ed494b513597064a4495a520da41a35b46208d51226a4a146258c5f0f163adc0058bd31b1a41ec9a18d8519f633da89ad20d19ae31048e04cf797f642ec8394cd795c644fa906d20d174644fa906c81f1ada483494b8c411b7e317c1cd9253242a329c7b8863b19ae37bc455902099af38fc7628f6d250a32ec89e8e211b42067c694803319ae19dc649881f19ed48365c19297191a35b46209285189635449068d6d1882002c75b8beea41b44f490683f7033e48d489a8d8b0f1637dc85d8bfb2232407a5c1cded242a317c5c1925318e649cc65f8f711efe18ec5e08edb1ca639cc9768ded24e631cc90a8cbf1ee218ec76d8e731ada3dfc9428c3b18be378c5d1913e9bc745dc94b8d8715c6378c7728069000e3ee47dd88711dbe363400587791d6e2dea976cec50e364bb47838e4526a606946fe92e4997f2e849398cbf1d8a35c45a99285252e361c28c9218997f37b49398c7318be2e0c929871b197e329c9398c3b218249cc75b8ce2997f39cc7ae8edb0c7632fc5e092ed1e0e39149a981a5038a4b92939cded1c7e31cc62f8b8324a62e24705921524e62e045de8bc1252e3dfc8858cbf1cca18ec7948edb1ce630e465391e51bda31cc62f8b8324a649cc5e08cbf0c763b6c7398d75242a3dfc6538c391e4a43028f2cec50e36046c9a48d2f23ca40c49028da10f160f3c7168e211bd63c149a682a71f8147966f68c5f1706494c8f28f3f218239ca939ce3f1bda31cc705921524e637b46398c5f1706494c5c492151a1a32f431d8ee31cd23dc48da8ec516a62dd45d1913e96eb4a5c5ba8d871ce63d7428c8dcd167a2d0c5cc8b9f26a63da48e792e49b9b38b47838f0322de3e446a48dcd1ad63ee40ee93c31b42049c6eb8911025e260c67753c39b32451a939cf7f197e18ec7948edb236a39cc7628c39194e35d48608f258a32326a8dacc5f1706494c38d933c997b32f45d1913e997b37b465e8c731db639cc7298c5f1706494c8da8e3f252e30e46868c5f1c1648546ba8d8715c62dd47948f71159e3c949398789278546d6762871b02364bb47228f07034a2cf45a19187239e4b9265ecded1db631cc7398c3918be2e0c9299215197a3dc48da8ec50a9644da65ecedb1bda31cc65e8e72a5db317c5c192530e364e8c9768c92a26f329c6ba8519226d31ce62f8b832652494a772cd0d1dca38dc61c8cbd1ada31ca65ece3f1c163ca45ba8ba3227d4bb662f8b831eda494a5c1cded242a30fc5c18ec51e7e4bb47bf8cbf203a18ec76d8e73197a0cd471b90c0997b4bb489f92151efe40746428c3f25222a5467552ed9bda2e0c762913f1e7e3214948921525da32f47398edb0c763dc48818e2b19c5440e54a9102997b35b465e52ed9c7e37b45c18ec5227e3cfc61f92911c1648549768f2924063dc4739901d24724302976cb831d8a44fc79f8c3f25da37b45d18bf5190a4a4490a8e691ee2407454a8ceb0bf237ac7458d3f20162b3a5fac63b1db62dd473952ed9c5a2fd4976500b97322e74680800d201535e619a8ee50bf2361c6a98d791ae2351460e916697072e0c6108c3f2522)))) (q (q (ReplayFast.packedGroup 6 0x35cc8148c3917ce2f94860878b131641ca814d00d19e62f2276cd1971a563b1c76c8ccf25c93f368cb8d2b1d8e3b6471f92e4a0eb2f945f38dbf23861e2c8398eb70f120f3c7288e37159e37b431d8e9b20ea122419a867118723af495a8ec1198a3b1c7e6902922de3b349028f74a0eb403483a8f571e8a34041e18ccd165240d283acec7170a37b431d8edb232e43fc7298e3f1d824b947a9907d238e2ca483a93bd19252f265528e90a22737b431d8edb1ce54c566f6863b262a444c5e48bcb1bb246448c58edb17fa12247398dd3174648f2889cded0c76444c5d08ded0c7642e47b88ded0c762e746958543091237b431d8edb1d8e39cc5c28c390ce24c5c8f1924d0f160f3c75b8e37201a394463f93171d6e1e246bb8d8715c60d0c7dc4c7f9d8231fc108939b1852331263fc335170a122463f8c650172331476e916f110a1e8c70e4c7fa05231fc63e93011d9a400c74883872282348c7104b9d9ac2442a85ccacf1a5637b431d90b9159e34ac5ce8e9b159e37b431d8edb1d8e465c739924d201a38fc972907d19ca4ce45209178973b2cac88551139db6444c7394dd38ce235d46e98b9d17363b046c38ae323860f3c75b87891f763ee46e288711b6e40447388c371b2a369c0be90af0a96403298acded0c764c5477891bd17ca2f9c3c5851720e54c567308edb193a39cc98a936f174648f29b7cb2d1d822b3c6f6863b1db6394c9b78b2d1d8234ac7638b851bda18ec76d8e531cc238247488ac31e5e46246388d2d1f654dbe9b78c3d17ce2f9401290c10f16145c839536fa6de145c8dc5315987a08f498a4ef19bda18ec76d8e72a2272f945f39113262e1e2c4c59072a22732747309113174648f2889cded0c763b6c7299113159e34ac7638ed925ca3bc45c28671187237b431d8edb1ca6444c5678d2b1d36389471f4ef1999e442a92bd2571de2336a76ccb851bda18ec76d8e5322263d4c83e91c7277a2ca483a91889c4b2cb47608e610a961acc0128e250f1638dc9da84bb066a3b6466192b51dba3a4439a8f2e979b08345fe4d618a8635dc76d8e73138a4c5c75b88df0f1235845e68acf199a366492d4bcd9e8a05745e64d619aee1bf44ac8d60a17342e472a91ab244a3f1475b92e5187235d43388fc3199e38fa595cb2b1a0a37b4695931f1d8e465c5c28ccf25ca33947a9907d20ea34b49de8a4120be41748bc925b22ea447468e4ccf9656333c66d8d2d0c8e49ba71fd2fd164638fc66d50ff9b0e323487f91171e8a36946668d01165240d2926c6711aea30e45c2848912b23f0c3c583cf1c6e493472883351d824ad46628fcd205230a68a08ecd1a463dd61c38e209f9b30e43388d751f8638dc25d89590a960ca428c8fcc9a5737b431d8d2b1db646448c58bc917962ff47ba8c291ce640849054c2998824f246148eb716f61de28cbce65232d33967328ce5238d38fe73291271c7d33367328ccd1cd218ec76d8e5318164bc48e38e4925ca4b7c9838e86a6df39949b74ec59c7e3b64762820d1dad404690a90109f8b38fc7328fc49d8f39947638e3ea3db2c6c8f65175963645d27a2cb831e89442e732910a9bdb39947344e739ce637b28c8ce6523213b765c18edca01b39948064e219c4238fa64ecc9d194648da695cd2b20424262980cf0319464c046eb5021915640846f78e651c7e39a431d922719753d5e6c48f56997732ec8b85227807e489a84ccd2b1b7e30ec84c8ded1cca30ec6958dbf1cd218ec0cf8edb1ce635b45f78eb700163c72661c54b027e159466150999cca39a431d90b923563adc84c530b910e01ac7f14d2ba41639946f68e690c7634ac9858dfd1db639ca985ce6522164c2c7cc913ca793002c85c8c299ada31046144f999b92489c5e08ac317123e6289ece650ce235b461d8acf1cd218ec89e90b91caa3adc9728fc3170e40346cc93c8a61737b47328e690c763b6c7394d2b9a563a6c7328e690c764c2c2fd8f70a61739946d18e690c7622ac9858edb1ca544f673286711ada30ec5678e690c76067c2fd913d00163adc76d8fc31ca6403488992571662336a695ce651bda39a431d8dfd1db639ca964cd6d25913dc685c91ab1d6e4c5a985ce65170639a431d8e55261646e2732ce65170710fc90acded242a2e0c7b8863b1db634ac762920d1e7e39ca5c1cb8318be40749298d2b1d8a2e246998e2d01a6480c697811b1b324522716cc5f203a494c5678d331c5a2d0c5c18b4b241a4a947ae917d25ca29dc8cf92fd103e480a5c1cc5f203a494c9068b831a6638b459e8b43254a3d749039353184e190c3c08b0b002242a46f38e9902a6480c755823d23314d4e62f901d24a638b490692a51eba481c4c58c5f203a494c5678e2d1a664d4c903919f25ca4bf445592029d57317c80e92531a563b1408d8d331db618ec734871b17063aac71c8e8aa54b34ac9528ec49c5b34cc6958e2d2062480c7838ec50e3633645c1913f191a3db49048c930cee3cc47a58cbb22fe1de2699cded1a563b149068e731a66413280ed13f170640740b78c891a5633646758b830d66382c80e816f13123a647a14ceb987e33aa705ce3f1bda44fc5d18b830d6636dc80e8c891a563364762920d1c1644446f684330aa644fc5c186b31b6e40740b78c891a563b149068e651d1639bc69f8b41019a38b468f8baf1f62) (q (ReplayFast.packedGroup 5 0x18ec76d8ec7232e394c73993c91bfa19c475b918118ee4c5c8069315159e3bac95f91eca62b4c545c392e523da3d4c69a8fb6a62b2b3c69593151a2634d48f68cdb164649149118feb20824d7444892aaa62b2b3c6959315159e34145cb8cfd165240d482083c31f6e47b4911904aa62b471c66d90a5a5ca33e4852504b9fd64d74448904a9f6f11dc7db4d2b9a563e1c98a4d2b9a563b1a98ad31523c62f3476c88810ce209fc6958d751d8e32747308be717ca37246f6863b1d3648147108d67232a1e2c1e78de720e63c148568387083a3e4465a8fe31e6a42bc7489237240231ec8ac8d591aae4a6c6579079112e298c4f58fd71f25478e5f38be5262a37246958ded0c76478c8e08ec7240a38848ca878b0a2e41ca8e0cd2b2382398464e8ec7170a3c9c6df929b1d222b0c79791891b322cb2793d1c11bda18ec6e48d2b1d8e48147108d67170a3c9c3388c3917ce2f945f7878b079e41cc7828387083a3f8c6588dd7024e36648a351e39bda18ec76d8e729db319c46958d751d8e2b3c5f38be51b9237b431d92051db238846b989c5262e1c743c583cf1d6e41cc78290ad11be12241c391e3259e3f8c6588c7b23ad32d66588cb51fc535d67638d7504fe310c5f38be50ce222048de878b079e41cc7288ded0c7637249028e21070e10747668f9120f649f47484d759aea3b1a7c8cf911dba1fd4857813f234240326bacbe517ce35d48cb8fc30f1641cc75b88df079e3c143388dc91bda18ec66789c50a86497c9028e20999f2b3c6e48ccea4bf0e1c7f189a9259d333e6f6863b1db6394c8cb8ccf24bd41ee3ef886d20f53f0e3388c39159e4c5c7e1925720192f366f6863b1db639ca8e0cacf1b9237b4695863b1d8e47046df80a112b22b8c5e693011db6465c9cd8e530f164c5c6534bcd9d2248f46cc8bcca38337246958ded1d8e481461c910b17ce2f9431d91c10f1641cc2448c3923820f3c7288f051c6e1e2c6ba8671159e38841c3841d1d9a4c2c83c8ebd21fd329e71f925fa4be4b925e6cbcd170a2cb48a38ca717f92cb609388f1228d2f364788bcca62b2e8498a8dbf17ce2f946f6863b165a3b6c73993990f16145c8394b2da62a37b431d8b2d1a564c54889907522162f945f38dbf23861e2c83984891ba62b3c6f6863b1ac22caa596cedb1ce62cb47608e611b7e2b3c8148c39165a3b046a98e611b7e2b3c74d8c8d1792323461c8d2b1d8e39845f38be51bda18ec86086b30f160f3c71b9251222e41cc9da8f05066a357c6ac8c11256a01747488ec5240a388420e8f34979340345e48fcd138a4c5c75f8df7164a400c3a8902f1b1643b2814d10b1db2) (ReplayFast.packedGroup 4 0x3a44760929b19e635cc8cb9256a79336648a44c39959e3c0c6959309221630e49e48b851a5634bc08d8d9922914f269e48dc9004233fc5fe8e9119124c5c8cb900d1b4634ac71f92e51c2241f45208fb69913230c644878b1c6e0cd4592919b201231d483c53c9970a34ac6978d9922913c0e69593091e06316e6e4811b004233fc6498e9118b63b02781cb851a5634bc6cc9148a3032e848c04cff99fe3c0a8c0cec7230237b431d8edb232e39cc9e48c411aa2312c74d8dfd1f861e2c895930516894f268cb93c91d6e3f0a7dbccf91f6d316e1cd8c850ce2316a5e0cbc117121fec5348fa09f8735b47e151819d8e46046e48ded0c763b6c8cb8d991ca639cc9e48dfd1d6e31dc8068b291c224b945678b8719ba37f469592651d1e17ec8cc8d35238d46068c08d2b1bda18ec76d8ec7232e394c7398dfd1876403467e930108324b5461d900d1b322ca296ace1125ca4b5455d8e9099fb30ec8068dfd1a5633f461d900d1b322ca267ece1125ca33f49648ec1198a48ec73f52c9a59249c47484cfd94d24b52594cacf165233f45cb8d051a5641047db8d11248a2e1c7759223209534466fe92e51a2217ec83e4fb79a6a3eda61dcd6d18762f9c5f28c770f163adc839800b033e3c728c0cd992301471e8e390a5233146065678d2b1bda))) (q (ReplayFast.packedGroup 2 0x3b6c73953c9a792442c6218d2b26123a6c5c28dc90236008462d8cff17fa324c7488ec1253633cc64293991bca357c961510b9a564c248858b850236008467f8bfd1d22382491e4b85970a34ac6978d9922914f266958b851a5e4f246958f03201a30e46b9811b178135ce56793091b92008467f8bfd1926) (q (ReplayFast.packedGroup 1 0x2d2e5a58ec71bda18ec9128c6320fa46649cb92e498c73b1c5a592fd18c53b1e763881f17412d2e5a58ba197423cfc6954ba1974246049e48ded0c76) (ReplayFast.packedGroup 0 0xded095a2e826f6cded14ee2e826f6cacf1bda18ec5a58edb1ca5)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x200000000040080060000008000040480000000040400800400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x200000000040080060000008000040480000000040400800400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  exact peel_all [8,34,47,58,66,103,106,114,135,161,162,175,186,225] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b23,b29,b33,b51,b53,b57,b67,b80,b81,b87,b93,b112]) rfl
