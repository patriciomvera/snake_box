import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 57252663)) (leaf 69827243729007)) (.fork (.fork (leaf 109411004637315) (leaf 4424089)) (leaf 74225826193411))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 1188499817268455151218130681952)) (leaf 4555181)) (.fork (.fork (leaf 57105189) (leaf 732911281978543932467369508872)) (leaf 4522493)))) (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 4342021)) (leaf 4325759)) (.fork (.fork (leaf 851768033450251791294590943256) (leaf 1010224360840251973481320742936)) (leaf 4325657))) (.fork (.fork (.fork (leaf 435992208065) (leaf 66526963769429)) (leaf 114912858317001)) (.fork (leaf 56482521) (leaf 106115288703145))))) (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 4505987)) (leaf 940910596906454227163330347068)) (.fork (.fork (leaf 107211712913411) (leaf 46734412161093)) (leaf 4268551))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 466060649233)) (leaf 72022507970563)) (.fork (leaf 4456905) (leaf 42414448713)))) (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 4407683)) (leaf 1247920940039705215139034103928)) (.fork (.fork (leaf 575) (leaf 125909316690019)) (leaf 4538835))) (.fork (.fork (.fork (leaf 38790127635) (leaf 14844950634499)) (leaf 139105067163771)) (.fork (leaf 4424105) (leaf 4571551))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 24 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 96218744414351)) (leaf 123709622493385)) (.fork (.fork (leaf 4424109) (leaf 457335431929)) (leaf 136903762026697))) (.fork (.fork (.fork (leaf 460020114175) (leaf 43891023967)) (leaf 106114751766673)) (.fork (.fork (leaf 4489725) (leaf 585)) (leaf 4440451)))) (.fork (.fork (.fork (.fork (leaf 950815326183454880137596371008) (leaf 846815668756404478836625522758)) (leaf 827006209981051255601953816590)) (.fork (.fork (leaf 58203051) (leaf 140202699514015)) (leaf 52228882915351))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 53286355050)) (leaf 579)) (.fork (leaf 53959077) (leaf 466194883345))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 124808731320451)) (leaf 812149115899509316028228730888)) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 23641312026627)) (leaf 35737416605713))) (.fork (.fork (.fork (leaf 4563499) (leaf 50064736314)) (leaf 39035280089091)) (.fork (leaf 110511187435657) (leaf 56498907)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 100615985504407)) (leaf 911196408632676376074215096368)) (.fork (.fork (leaf 95115071037453) (leaf 66528305913909)) (leaf 66526963769417))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 42334217674757)) (leaf 467402990357)) (.fork (leaf 121506572230797) (leaf 732911281978507899821858521096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 48, 32, 128] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [8] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(incC true 23 47 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(incC true 24 49 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 1010224359954776731096469012504)) (leaf 970605443289509498214958530568)) (.fork (.fork (leaf 56122029) (leaf 58219437)) (leaf 31339772813337))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 140204578824415)) (leaf 639)) (.fork (.fork (leaf 45636067449) (leaf 136904835899561)) (leaf 66524279119913)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 679)) (leaf 70925010313305)) (.fork (.fork (leaf 461496689413) (leaf 58039191)) (leaf 136905641074869))) (.fork (.fork (.fork (leaf 4325659) (leaf 140204444672215)) (leaf 4210959)) (.fork (leaf 53332287348809) (leaf 4440565))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 4211027)) (leaf 434515632827)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 72018481422339)) (leaf 121510062301261))) (.fork (.fork (.fork (leaf 4424193) (leaf 58384753)) (leaf 87421443301511)) (.fork (leaf 123709085556881) (leaf 757673105447744466510940487698)))) (.fork (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 4309289)) (leaf 134705812644067)) (.fork (.fork (leaf 990414902064898750246514917392) (leaf 70927023824991)) (leaf 69825498701855))) (.fork (.fork (.fork (leaf 48453926946) (leaf 72019286745091)) (leaf 452368769771)) (.fork (leaf 4473315) (leaf 817101480593356630685620125706))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 19 4 (by decide)),(monoC true 30 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 64] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩,(incC true 2 4 3 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 0 (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 29140078338053)) (leaf 792339658304644129070137081888)) (.fork (.fork (leaf 140202833862871) (leaf 577)) (leaf 792339655980340863884071403552))) (.fork (.fork (.fork (leaf 4506029) (leaf 39058595863)) (leaf 45631544647683)) (.fork (.fork (leaf 128106594902153) (leaf 4506065)) (leaf 4506023)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 42951385169)) (leaf 4587977)) (.fork (.fork (leaf 53795217) (leaf 99509896421429)) (leaf 55024167))) (.fork (.fork (.fork (leaf 55941783) (leaf 123705863954585)) (leaf 42336097181701)) (.fork (leaf 56908557) (leaf 139105066262651))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 123709890863261)) (leaf 54303183)) (.fork (.fork (leaf 4571573) (leaf 112707257475149)) (leaf 113811198828687))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 109411541508227)) (leaf 4473241)) (.fork (leaf 4227417) (leaf 931005867666333557036501631032)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 136904298930391)) (leaf 45501833335)) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 4309321)) (leaf 681))) (.fork (.fork (.fork (leaf 4391269) (leaf 105014032031887)) (leaf 871577492225609516479488393296)) (.fork (leaf 101716973658265) (leaf 55417431))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 6 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩⟩,⟨⟨⟨(monoC true 18 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 4587991)) (leaf 455456154355)) (.fork (.fork (leaf 57056031) (leaf 4260159)) (leaf 69827243728959))) (.fork (.fork (.fork (leaf 123709890928797) (leaf 4456951)) (leaf 693292364427837485998026178568)) (.fork (.fork (leaf 4407767) (leaf 105015105872015)) (leaf 1005262323854377006304043515926)))) (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 85218258280459)) (leaf 4407703)) (.fork (.fork (leaf 4210971) (leaf 46173003905)) (leaf 55827081))) (.fork (.fork (.fork (leaf 4407727) (leaf 56154801)) (leaf 4399639)) (.fork (leaf 62127843385361) (leaf 4538847))))) (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 141300197744801)) (leaf 4522421)) (.fork (.fork (leaf 56548065) (leaf 137996964618331)) (leaf 41877512257))) (.fork (.fork (.fork (leaf 4325665) (leaf 990405230067978467210733617168)) (leaf 4358525)) (.fork (leaf 4522431) (leaf 66528306044981)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 4292929)) (leaf 95111849811981)) (.fork (.fork (leaf 464852542219) (leaf 836910939368709853920291733522)) (leaf 117110136316053))) (.fork (.fork (.fork (leaf 4440523) (leaf 4227369)) (leaf 4596271)) (.fork (leaf 140204713140347) (leaf 4276531))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩,(incC true 16 32 5 (by decide +kernel))⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 96 [95, 80, 128] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 22 44 9 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 54628696190)) (leaf 86322065793051)) (.fork (.fork (leaf 118208171532423) (leaf 827006209981051255601953849414)) (leaf 87421577486363))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 62129856716879)) (leaf 955748349207967563039883952259)) (.fork (.fork (leaf 1005271995260933923337441165334) (leaf 47832447000599)) (leaf 46732801155093)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 118210990497927)) (leaf 68725718556749)) (.fork (.fork (leaf 457201197817) (leaf 69827109511223)) (leaf 48185458718))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 66524279136309)) (leaf 62129856913457)) (.fork (leaf 101716972740661) (leaf 55530236715013))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 116008879808643)) (leaf 124801482793059)) (.fork (.fork (leaf 51407077454) (leaf 4505991)) (leaf 4506089))) (.fork (.fork (.fork (leaf 58384681) (leaf 53332690001999)) (leaf 4358529)) (.fork (leaf 4227405) (leaf 1188499817268455153417690808416)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 67627683438643)) (leaf 66526426865737)) (.fork (.fork (leaf 61029808365639) (leaf 99517815234611)) (leaf 1208304440598833875863278518376))) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 53221707)) (leaf 85218258313243)) (.fork (leaf 4432411) (leaf 95119232573485))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 107] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 17 35 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 24] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 62127843418185)) (leaf 4342093)) (.fork (.fork (leaf 35738356211743) (leaf 4342041)) (leaf 106113677910169))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 55974555)) (leaf 439079592649)) (.fork (.fork (leaf 136905775308983) (leaf 33538661785629)) (leaf 68725987057741)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 62127843434569)) (leaf 53778831)) (.fork (.fork (leaf 113811198697607) (leaf 66528037642313)) (leaf 38655893521))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 1257824460501553204927940493436)) (leaf 111610833232003)) (.fork (leaf 16079734143533146123) (leaf 134702322065461))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 4243797)) (leaf 141304358772929)) (.fork (.fork (leaf 4276601) (leaf 68727732084829)) (leaf 39033669476355))) (.fork (.fork (.fork (leaf 56679153) (leaf 119311441764563)) (leaf 436126442177)) (.fork (leaf 4588027) (leaf 62129856897103)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 1158785629216065251710269030484)) (leaf 139103322218701)) (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 633)) (leaf 4227441))) (.fork (.fork (.fork (leaf 450892194535) (leaf 114912724066501)) (leaf 18144022437905)) (.fork (leaf 593) (leaf 734096635537178628))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 22 5 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 123708011454621)) (leaf 4227449)) (.fork (.fork (leaf 88521357598865) (leaf 70926084202601)) (leaf 4301323))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 708149458509379421723259224078)) (leaf 4588001)) (.fork (.fork (leaf 88521223381137) (leaf 4473257)) (leaf 1158778375661147563935220793428)))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 123708011454623)) (leaf 54876693)) (.fork (.fork (leaf 136905641205941) (leaf 464584073995)) (leaf 58384727))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 4374835)) (leaf 4456953)) (.fork (leaf 46734143692805) (leaf 437737251523))))) (.fork (.fork (.fork (.fork (.fork (leaf 4391253) (leaf 911196409186092210184164016176)) (leaf 58186665)) (.fork (.fork (leaf 53330676293661) (leaf 4473303)) (leaf 96218610196615))) (.fork (.fork (.fork (leaf 55450203) (leaf 112705378295821)) (leaf 124802288115811)) (.fork (leaf 69826572574823) (leaf 140204578693311)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 4522393)) (leaf 1143928535060736335292688089166)) (.fork (.fork (leaf 53330676293663) (leaf 1105924)) (leaf 124805778268291))) (.fork (.fork (.fork (leaf 55220799) (leaf 62126769446957)) (leaf 1143928535577245169356555534414)) (.fork (leaf 141302345244833) (leaf 84122371432583))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(endC h 42 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(incC true 4 8 5 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 14 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 1064700371882249584611865968686)) (leaf 52883652708)) (.fork (.fork (leaf 4407791) (leaf 673482905652448238364382052364)) (leaf 846815668756404478836625424406))) (.fork (.fork (.fork (leaf 99516876496949) (leaf 931005867666333557035696324664)) (leaf 4587989)) (.fork (.fork (leaf 66526426865689) (leaf 127005338427527)) (leaf 693292364427729395758477246472)))) (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 136905775325399)) (leaf 62129453998121)) (.fork (.fork (leaf 62125695672361) (leaf 106115557138605)) (leaf 136904835915977))) (.fork (.fork (.fork (leaf 57285435) (leaf 70926621089889)) (leaf 62128917192777)) (.fork (leaf 1188499817268455153417153937504) (leaf 44025258081))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 1134023806189564056888371396682)) (leaf 55401045)) (.fork (.fork (leaf 130307497500845) (leaf 55040553)) (leaf 4506085))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 1109252612881106658073752371264)) (leaf 4522491)) (.fork (leaf 464449839883) (leaf 53401953)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 56695539)) (leaf 58384717)) (.fork (.fork (leaf 4530727) (leaf 737863646672391243276268879882)) (leaf 125907840344261))) (.fork (.fork (.fork (leaf 4571523) (leaf 46574649350)) (leaf 1153833264669796396540917596242)) (.fork (leaf 130) (leaf 97318524526737))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (missingC h 49 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩,(monoC true 15 4 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩,(endC h 37 true (by decide))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 4260121)) (leaf 1129071441495703231432567619656)) (.fork (.fork (leaf 69827243728991) (leaf 649)) (leaf 1129071441495734758279361364040))) (.fork (.fork (.fork (leaf 141302345490649) (leaf 441898509007)) (leaf 4456961)) (.fork (.fork (leaf 127007083520135) (leaf 112705378295877)) (leaf 4473289)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 945862961526514563876414799934)) (leaf 57645927)) (.fork (.fork (leaf 4276505) (leaf 53762445)) (leaf 1109271653573446052925511303232))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 55630449)) (leaf 4596271)) (.fork (leaf 99517816021045) (leaf 4456897))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 50467438656)) (leaf 1010224360840251973481320841240)) (.fork (.fork (leaf 4243837) (leaf 5021876)) (leaf 4243739))) (.fork (.fork (.fork (leaf 4260137) (leaf 85222151577731)) (leaf 141304224555201)) (.fork (leaf 121509793800269) (leaf 140200551833775)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 92919001391241)) (leaf 57088803)) (.fork (.fork (leaf 70926889607261) (leaf 57432909)) (leaf 698225385127853240133640929290))) (.fork (.fork (.fork (leaf 122) (leaf 767577834835439091427274276902)) (leaf 53332287332425)) (.fork (leaf 37934560485379) (leaf 1044890913106860332580175134758))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 128] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 5014111)) (leaf 713101822022495500225963294736)) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 53332287348821)) (leaf 970605442699177659059233914888))) (.fork (.fork (.fork (leaf 467537224469) (leaf 85214097530899)) (leaf 140202833862815)) (.fork (.fork (leaf 443643552467) (leaf 871577492225609516479219892256)) (leaf 53746059)))) (.fork (.fork (.fork (.fork (leaf 112706183602189) (leaf 54155709)) (leaf 1183547452611514839355532492894)) (.fork (.fork (leaf 106115691372719) (leaf 4555261)) (leaf 4522419))) (.fork (.fork (.fork (leaf 4456857) (leaf 76424849481731)) (leaf 653)) (.fork (leaf 70927023611969) (leaf 134702322573365))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 58384719)) (leaf 1064700371365736244199323451438)) (.fork (.fork (leaf 54663675) (leaf 97318389293101)) (leaf 122606218076311))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 841863304062557166928214507588)) (leaf 629)) (.fork (leaf 58384693) (leaf 80823165411331)))) (.fork (.fork (.fork (.fork (leaf 66528440279127) (leaf 72019286777859)) (leaf 55253571)) (.fork (.fork (leaf 137997233119323) (leaf 118207768879239)) (leaf 139103053717709))) (.fork (.fork (.fork (leaf 129207851573347) (leaf 4358445)) (leaf 123709890928845)) (.fork (leaf 55204413) (leaf 463107498759))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 32, 80] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 8 16 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(monoC true 6 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103, 127, 79, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(monoC true 14 3 (by decide)),(incC true 21 42 7 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 827006209981051255601953849358)) (leaf 54532587)) (.fork (.fork (leaf 53565813) (leaf 4563499)) (leaf 54680061))) (.fork (.fork (.fork (leaf 69827243663423) (leaf 4473305)) (leaf 46843117578)) (.fork (.fork (leaf 123709890896077) (leaf 841863304062557166928214392852)) (leaf 72022508003331)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 53614971)) (leaf 46732801122309)) (.fork (.fork (leaf 4587981) (leaf 18144022454287)) (leaf 1148880900271092483463989821520))) (.fork (.fork (.fork (leaf 70925010280529) (leaf 67626072694811)) (leaf 990414901474535384244131266576)) (.fork (leaf 4424129) (leaf 4456873))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 432904823479)) (leaf 53331750395977)) (.fork (.fork (leaf 92918464454791) (leaf 1064700371882249584611597336622)) (leaf 4506063))) (.fork (.fork (.fork (leaf 51809779796) (leaf 35736342749209)) (leaf 673482905652376172523805573128)) (.fork (leaf 76425118900227) (leaf 478410187567)))) (.fork (.fork (.fork (.fork (leaf 53332555800661) (leaf 4227401)) (leaf 87420906365063)) (.fork (.fork (leaf 139103322218653) (leaf 56515293)) (leaf 96217938927759))) (.fork (.fork (.fork (leaf 4506083) (leaf 106115691323567)) (leaf 69823350956087)) (.fork (leaf 665) (leaf 41743278143))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,(monoC true 10 6 (by decide))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 33, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(monoC true 5 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112, 120, 72, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [87, 88, 95, 96] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 812149115899473287231209766920)) (leaf 35737953558581)) (.fork (.fork (leaf 66526426882073) (leaf 53331750395921)) (leaf 455590388467))) (.fork (.fork (.fork (leaf 52828443) (leaf 478275953455)) (leaf 43432789811215)) (.fork (.fork (leaf 56187573) (leaf 70926889590881)) (leaf 106115691389111)))) (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 460154348287)) (leaf 668530540958600925356459376646)) (.fork (.fork (leaf 4473321) (leaf 140204310323383)) (leaf 85221614641283))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 1143928535577249675704961974350)) (leaf 85214231765019)) (.fork (leaf 100617059360903) (leaf 442032743119))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 54893079)) (leaf 767577834835439090877182820374)) (.fork (.fork (leaf 1104319288916514748262704726078) (leaf 1049843277800703140339202981928)) (leaf 435857973953))) (.fork (.fork (.fork (leaf 470893077275) (leaf 4473337)) (leaf 47833655336967)) (.fork (leaf 129207986053219) (leaf 4555183)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 88520417992841)) (leaf 124808194449539)) (.fork (.fork (leaf 54430859288579) (leaf 141304224768237)) (leaf 14844413698051))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 4325753)) (leaf 4555235)) (.fork (leaf 4555201) (leaf 89619526868995))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 1 1 (by decide)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 4473271)) (leaf 4309265)) (.fork (.fork (leaf 17043571204103) (leaf 123708011454617)) (leaf 125909315919971))) (.fork (.fork (.fork (leaf 4522401) (leaf 1030033819615609698665949691936)) (leaf 120407194820635)) (.fork (.fork (leaf 641) (leaf 4407779)) (leaf 4358465)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 455858856691)) (leaf 1168690358493065901385463300184)) (.fork (.fork (leaf 647) (leaf 57629541)) (leaf 127008828055651))) (.fork (.fork (.fork (leaf 4374809) (leaf 970595771292620742025836265480)) (leaf 30238650343447)) (.fork (leaf 70926084202545) (leaf 4424081))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456847) (leaf 134702322327605)) (leaf 787387293610801321311109234718)) (.fork (.fork (leaf 453979579121) (leaf 35736342732825)) (leaf 673482905652448238364382052360))) (.fork (.fork (.fork (leaf 4489723) (leaf 4374837)) (leaf 66527500640329)) (.fork (leaf 57416523) (leaf 54483429)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 1025081454921766890906921844766)) (leaf 56171187)) (.fork (.fork (leaf 99516339658901) (leaf 89619258433539)) (leaf 460288582399))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 130306155323469)) (leaf 56138415)) (.fork (leaf 85214231748619) (leaf 4227453))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100, 124, 76, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 64, 24] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23, 15, 63, 95] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 6 (by decide)),(monoC true 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,(incC true 19 38 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 125906229502117)) (leaf 106114751783085)) (.fork (.fork (leaf 44535523156041) (leaf 136904835915945)) (leaf 106114751766697))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 101717107974297)) (leaf 4530727)) (.fork (.fork (leaf 58022805) (leaf 473711993635)) (leaf 99513654485043)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 475188568873)) (leaf 4506061)) (.fork (.fork (leaf 44535388905489) (leaf 643)) (leaf 1168690358751333830316596461656))) (.fork (.fork (.fork (leaf 2832537685053138941085243776625896084418019386) (leaf 69827243663455)) (leaf 134705544077493)) (.fork (leaf 655) (leaf 91818415939715))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342089) (leaf 4473299)) (leaf 4538839)) (.fork (.fork (leaf 72022507954179) (leaf 65427854876743)) (leaf 851768033450220264447797690392))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 124807791796355)) (leaf 67627683438675)) (.fork (leaf 95117218521101) (leaf 138004481728683)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 56629748359175)) (leaf 52822711)) (.fork (.fork (leaf 44) (leaf 437468783299)) (leaf 467805692693))) (.fork (.fork (.fork (leaf 4342099) (leaf 4555237)) (leaf 112707257376845)) (.fork (leaf 138003407855771) (leaf 4456929))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 29 10 (by decide)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (leavePort h 60 (sub (by decide)) [62, 63, 57, 53, 45, 29, 126, 127, 121, 117, 109, 93] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 51, 3] (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 48930482233365) (leaf 38521659407)) (leaf 138004481663099)) (.fork (.fork (leaf 67626206978075) (leaf 56875785)) (leaf 4407803))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 140203773255855)) (leaf 114912724066449)) (.fork (leaf 136904298930329) (leaf 66528037642343)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 68725987057749)) (leaf 137997233119347)) (.fork (.fork (leaf 57662313) (leaf 47380054034)) (leaf 4325717))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 107212249784323)) (leaf 250)) (.fork (leaf 935920755438411884356153589818) (leaf 64328208916533))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 4538781)) (leaf 105015105904807)) (.fork (.fork (leaf 21441483431939) (leaf 812149115899509319876720754696)) (leaf 141304358985919))) (.fork (.fork (.fork (leaf 42145980485) (leaf 57072417)) (leaf 985462536780692576485103419406)) (.fork (leaf 138004481728715) (leaf 136904835899593)))) (.fork (.fork (.fork (.fork (leaf 57731273482311) (leaf 140200686117023)) (leaf 58006419)) (.fork (.fork (leaf 112707257344069) (leaf 4407695)) (leaf 4243715))) (.fork (.fork (.fork (leaf 40132468775) (leaf 16084304263614980227)) (leaf 4456865)) (.fork (leaf 1059748007188411278803332268172) (leaf 53328528777233))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 44] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 27 10 (by decide)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 54, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 12645390409731)) (leaf 66527500755017)) (.fork (.fork (leaf 112706183635021) (leaf 461630923525)) (leaf 4440493))) (.fork (.fork (.fork (leaf 452503003883) (leaf 123709085573325)) (leaf 4440573)) (.fork (.fork (leaf 4374789) (leaf 931005867666333557036501762104)) (leaf 4235779)))) (.fork (.fork (.fork (.fork (leaf 55384659) (leaf 48933972287513)) (leaf 4227353)) (.fork (.fork (leaf 141304224751841) (leaf 56302275)) (leaf 15976151900248694787))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 1163730740281207899548793618518)) (leaf 931005867666333555936184696888)) (.fork (leaf 53331750035473) (leaf 871577492225609515379708264480))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 17044242358287)) (leaf 4210967)) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 990414902064898750246649167888)) (leaf 56630151028807))) (.fork (.fork (.fork (leaf 42817151055) (leaf 47830836387863)) (leaf 130304007577645)) (.fork (leaf 4342091) (leaf 110512261177481)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 4309323)) (leaf 128104447402121)) (.fork (.fork (leaf 99509896388629) (leaf 54843921)) (leaf 18144022437911))) (.fork (.fork (.fork (leaf 99513654485029) (leaf 127008827564131)) (leaf 95115071070253)) (.fork (leaf 58384761) (leaf 470624609051))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 15 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(monoC true 20 4 (by decide))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 58, 90] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(incC true 26 52 8 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 141304358985967)) (leaf 80823433846787)) (.fork (.fork (leaf 4440533) (leaf 44535522664463)) (leaf 89620063739907))) (.fork (.fork (.fork (leaf 4227425) (leaf 95118293082253)) (leaf 53332555767885)) (.fork (.fork (leaf 693292364427837485998026178580) (leaf 109410601984131)) (leaf 18144022454295)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 4465183)) (leaf 123705863938193)) (.fork (.fork (leaf 141304358985951) (leaf 4456841)) (leaf 56859399))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 118209782145159)) (leaf 99513654485013)) (.fork (leaf 473577759523) (leaf 47830433718279))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 65428391780451)) (leaf 4424169)) (.fork (.fork (leaf 4292909) (leaf 4440501)) (leaf 119311441764553))) (.fork (.fork (.fork (leaf 54696447) (leaf 4588003)) (leaf 4456879)) (.fork (leaf 437334549187) (leaf 4227345)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 42280214599)) (leaf 4522397)) (.fork (.fork (leaf 4522451) (leaf 4292941)) (leaf 141304358969537))) (.fork (.fork (.fork (leaf 58384741) (leaf 625)) (leaf 4227333)) (.fork (leaf 57039645) (leaf 4260217))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 23 5 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 56335047)) (leaf 437603017411)) (.fork (.fork (leaf 136901614280873) (leaf 105015105904783)) (leaf 123710025162911))) (.fork (.fork (.fork (leaf 4489629) (leaf 70927023743041)) (leaf 35737953542169)) (.fork (.fork (leaf 113809185431687) (leaf 106115288703129)) (leaf 4424073)))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 96216999387271)) (leaf 645)) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 4268551)) (leaf 123705863905425))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 57990033)) (leaf 101717107974313)) (.fork (leaf 140204578824383) (leaf 57826173))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325721) (leaf 1247918824308831417896466317432)) (leaf 4309361)) (.fork (.fork (leaf 4489697) (leaf 97318390292525)) (leaf 4391281))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 26)) (leaf 454248047345)) (.fork (leaf 137997098901619) (leaf 136903762043081)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 137997233135739)) (leaf 98416693764227)) (.fork (.fork (leaf 4292907) (leaf 62129454243913)) (leaf 5021748))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 4440571)) (leaf 599)) (.fork (leaf 4506001) (leaf 139104127590573))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩,(incC true 4 8 4 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 66528440148023)) (leaf 4424161)) (.fork (.fork (leaf 970605443289473469417939566600) (leaf 99509359386645)) (leaf 4522465))) (.fork (.fork (.fork (leaf 4538837) (leaf 762606125262424593148619816980)) (leaf 4407743)) (.fork (.fork (leaf 439213826761) (leaf 140204577906811)) (leaf 58384695)))) (.fork (.fork (.fork (.fork (leaf 787387293610796814962434359326) (leaf 66524816023605)) (leaf 464718308107)) (.fork (.fork (leaf 55528894341157) (leaf 4465183)) (leaf 4309291))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 97318390276241)) (leaf 129207851311203)) (.fork (leaf 30238247673863) (leaf 4522489))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 4407687)) (leaf 4407759)) (.fork (.fork (leaf 623) (leaf 57219891)) (leaf 54335955))) (.fork (.fork (.fork (leaf 4325757) (leaf 52642485)) (leaf 461765157637)) (.fork (leaf 123709622509721) (leaf 62128917192721)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 4374811)) (leaf 69823350956063)) (.fork (.fork (leaf 53332689936415) (leaf 87421711769627)) (leaf 69823216672799))) (.fork (.fork (.fork (leaf 49796268086) (leaf 21442020302851)) (leaf 671)) (.fork (leaf 871577492225609516479488393248) (leaf 4555189))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 5 11 5 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(endC h 26 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(monoC true 25 5 (by decide))⟩,(monoC true 9 5 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 15, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30238650327047) (leaf 120406925860891)) (leaf 635)) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 445120127705)) (leaf 57731273269289))) (.fork (.fork (.fork (leaf 109412615250051) (leaf 127004935774343)) (leaf 62129454227497)) (.fork (.fork (leaf 68727060930605) (leaf 53332287348761)) (leaf 55777923)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 62129722662957)) (leaf 457066963705)) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 443777786579)) (leaf 43488321625))) (.fork (.fork (.fork (leaf 851768032564776548909739212824) (leaf 443375084243)) (leaf 70927023743073)) (.fork (leaf 4473335) (leaf 112711552966797))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 47782756376)) (leaf 615)) (.fork (.fork (leaf 4374801) (leaf 1247920940039705221737177874552)) (leaf 110510650499207))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 451026428647)) (leaf 51944013910)) (.fork (leaf 4325697) (leaf 470356140827)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 127008962797667)) (leaf 4440531)) (.fork (.fork (leaf 99515801968661) (leaf 58384705)) (leaf 452771472107))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 123709085556937)) (leaf 61029942616163)) (.fork (leaf 95111849844781) (leaf 136904298930389))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 3, 27] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(monoC true 17 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(incC true 26 52 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(incC true 14 28 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 55810695)) (leaf 56531679)) (.fork (.fork (leaf 55614063) (leaf 139104664461493)) (leaf 463241732871))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 1238016210762704572061983604852)) (leaf 136904835801289)) (.fork (.fork (leaf 55761537) (leaf 4489665)) (leaf 47245819920)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 48934106505287)) (leaf 99509627953173)) (.fork (.fork (leaf 4522423) (leaf 123705863938201)) (leaf 54431396159491))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 140202833862863)) (leaf 56892171)) (.fork (leaf 83022322917507) (leaf 1193447346517305449837751713954))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 452637237995)) (leaf 5014110)) (.fork (.fork (leaf 47834058006599) (leaf 53025075)) (leaf 56351433))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 40266702889)) (leaf 4342043)) (.fork (leaf 4407711) (leaf 131405532487823)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 53332555735117)) (leaf 123710025179351)) (.fork (.fork (leaf 50601672770) (leaf 119311441666201)) (leaf 1010224360840251973481186525208))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 53328528744465)) (leaf 119309428007063)) (.fork (leaf 70926889525345) (leaf 4243757))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩,(monoC true 21 7 (by decide))⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 17 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(monoC true 20 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 92, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 1242968575345848894931856703606)) (leaf 57449295)) (.fork (.fork (leaf 56628540137479) (leaf 15971647750865510403)) (leaf 470758843163))) (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 4260111)) (leaf 4342049)) (.fork (.fork (leaf 124805644050563) (leaf 53975463)) (leaf 4555265)))) (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 4571553)) (leaf 29140078370853)) (.fork (.fork (leaf 444985893593) (leaf 119311441272983)) (leaf 99513654550581))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 4522453)) (leaf 53942691)) (.fork (leaf 136901614297269) (leaf 4587993))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 140204578791547)) (leaf 35737416605737)) (.fork (.fork (leaf 58384665) (leaf 125908377215173)) (leaf 1064700371882249584611865968782))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 4358523)) (leaf 53330676293649)) (.fork (leaf 52212482138) (leaf 4276553)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 4391293)) (leaf 965653078595662189055595044870)) (.fork (.fork (leaf 58384725) (leaf 110512261243017)) (leaf 112705109794829))) (.fork (.fork (.fork (leaf 4374827) (leaf 43435608825863)) (leaf 911196409186092209084383756336)) (.fork (leaf 4276533) (leaf 792339658304644129070137147424))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩,(monoC true 26 8 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [27, 3, 51] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 9 19 4 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 11 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 4440499)) (leaf 72019286728707)) (.fork (.fork (leaf 57465681) (leaf 112706183602251)) (leaf 72018749874179))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 4506059)) (leaf 4276521)) (.fork (.fork (leaf 57613155) (leaf 58384767)) (leaf 70927023825007)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 57596769)) (leaf 4210987)) (.fork (.fork (leaf 106113677861009) (leaf 29139004465157)) (leaf 172))) (.fork (.fork (.fork (leaf 53926305) (leaf 119311307448473)) (leaf 1049843277800734667185996464168)) (.fork (leaf 55073325) (leaf 70925010083873))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 112706183602245)) (leaf 4301323)) (.fork (.fork (leaf 4358513) (leaf 86322064891931)) (leaf 476799378221))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 4440477)) (leaf 1188499817268446144018875940960)) (.fork (leaf 4260169) (leaf 70926889590897)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 673482904471784551806394269704)) (leaf 70926621139049)) (.fork (.fork (leaf 911196409186092210184164016208) (leaf 1188490447982663666200514658400)) (leaf 475322802985))) (.fork (.fork (.fork (leaf 134702591025205) (leaf 4292891)) (leaf 53331750412365)) (.fork (leaf 473846227747) (leaf 53188935))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 26 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 27 7 (by decide)),(endC h 62 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(monoC true 27 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 26941055115281)) (leaf 100615985488007)) (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 2163392811492445440261135065858036871672676356)) (leaf 4473301))) (.fork (.fork (.fork (leaf 601) (leaf 53331750363153)) (leaf 69827243532351)) (.fork (.fork (leaf 141304358969569) (leaf 7129)) (leaf 57731139051561)))) (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 70926084087873)) (leaf 54494462076)) (.fork (.fork (leaf 123709622509781) (leaf 4366867)) (leaf 4522391))) (.fork (.fork (.fork (leaf 39034206347267) (leaf 136904835670185)) (leaf 58383297)) (.fork (leaf 931005867408065628105368862776) (leaf 35738221977645))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 112705109844037)) (leaf 24740152582149)) (.fork (.fork (leaf 120407060602907) (leaf 4358443)) (leaf 55433817))) (.fork (.fork (.fork (leaf 53598585) (leaf 881482221023039860632889884708)) (leaf 1158785629363639204299945443412)) (.fork (leaf 29138736029701) (leaf 713101823203226734181224775696)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 4456895)) (leaf 98)) (.fork (.fork (leaf 34636696870935) (leaf 137997098901595)) (leaf 61029808365607))) (.fork (.fork (.fork (leaf 52228882915343) (leaf 4538849)) (leaf 4325755)) (.fork (leaf 4555177) (leaf 1267728283084220669928156954752))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 8, 32, 48, 80] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 1 (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 66527500509225)) (leaf 4391241)) (.fork (.fork (leaf 66527500754985) (leaf 85221748859011)) (leaf 139104127393965))) (.fork (.fork (.fork (leaf 54139323) (leaf 30239321546759)) (leaf 136904298930377)) (.fork (.fork (leaf 53823291506) (leaf 56924943)) (leaf 56711925)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 693292364427837482149534138376)) (leaf 4407731)) (.fork (.fork (leaf 4473239) (leaf 4440525)) (leaf 57731139264581))) (.fork (.fork (.fork (leaf 476933612333) (leaf 43431850270727)) (leaf 52231030431771)) (.fork (leaf 583) (leaf 4243813))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 128108474425541)) (leaf 139100905971885)) (.fork (.fork (leaf 62129856913511) (leaf 121510330736797)) (leaf 812149115899509319876720771140))) (.fork (.fork (.fork (leaf 4358521) (leaf 55237185)) (leaf 123709622509769)) (.fork (leaf 68727597867061) (leaf 133)))) (.fork (.fork (.fork (.fork (leaf 125909316427875) (leaf 53385567)) (leaf 4309253)) (.fork (.fork (leaf 117111747322053) (leaf 4276569)) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 4571561) (leaf 92919001325703)) (leaf 70926889394241)) (.fork (leaf 48934106505241) (leaf 58384657))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(monoC true 22 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [51, 52, 55, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 54319569)) (leaf 68727329169461)) (.fork (.fork (leaf 44964896879) (leaf 70927023808609)) (leaf 53582199))) (.fork (.fork (.fork (leaf 4276485) (leaf 16084238292916330507)) (leaf 114912455172233)) (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 657)) (leaf 106113677893785)))) (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 1143923699357457876775989264462)) (leaf 4505993)) (.fork (.fork (leaf 70927023349823) (leaf 693292363247137775041065943048)) (leaf 68725718491165))) (.fork (.fork (.fork (leaf 56367819) (leaf 4489645)) (leaf 4456927)) (.fork (leaf 85214097530891) (leaf 39192829977))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 226)) (leaf 66526426767385)) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 4587987)) (leaf 57269049))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 139105067032699)) (leaf 110512261111943)) (.fork (leaf 130303739076653) (leaf 18143888236557)))) (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 4555259)) (leaf 53332690001951)) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 455321920243)) (leaf 53002939))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 4292989)) (leaf 91819355463811)) (.fork (leaf 101716973494325) (leaf 4342033))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 5 (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(incC true 16 32 4 (by decide +kernel))⟩,(incC true 2 4 1 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72022508068867) (leaf 139104933028021)) (leaf 732911281978543928618877485064)) (.fork (.fork (leaf 4227361) (leaf 34636696870927)) (leaf 732911280207620468745741565960))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 78624276406403)) (leaf 4260161)) (.fork (.fork (leaf 69827109511271) (leaf 4555257)) (leaf 141304224768245)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 1138976170883411369896697168012)) (leaf 129208120270947)) (.fork (.fork (leaf 827006209980988204657079271438) (leaf 4506057)) (leaf 1247920940039705221737177612408))) (.fork (.fork (.fork (leaf 43756789853) (leaf 1267728283084220674327277469824)) (leaf 55056939)) (.fork (leaf 48856629288) (leaf 58384765))))) (.fork (.fork (.fork (.fork (.fork (leaf 95119232770093) (leaf 53328528793617)) (leaf 99517413531813)) (.fork (.fork (leaf 53205321) (leaf 53332287234073)) (leaf 62128917192781))) (.fork (.fork (.fork (leaf 4588005) (leaf 911196409186092210183895384112)) (leaf 140200686117039)) (.fork (leaf 18143888236565) (leaf 66526963769431)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 138004750229731)) (leaf 443509318355)) (.fork (.fork (leaf 53008689) (leaf 4260113)) (leaf 62128917192783))) (.fork (.fork (.fork (leaf 4538769) (leaf 851768033450251791294591041560)) (leaf 54122937)) (.fork (leaf 4555253) (leaf 767577834835439091427274178582))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [9, 33, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨⟨(monoC true 2 1 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 60, 12, 108] (by decide)) (by decide +kernel))⟩,(monoC true 8 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 4456937)) (leaf 123710025162959)) (.fork (.fork (leaf 70926889525313) (leaf 127005338443943)) (leaf 1084509830362490931463398277174))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 48934106603545)) (leaf 1084509830362490931464203714614)) (.fork (.fork (leaf 4325729) (leaf 85218258296859)) (leaf 43085619283)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 4292961)) (leaf 4456887)) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 124806046703747)) (leaf 827006209390692394298373619726))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 62127843434573)) (leaf 55958169)) (.fork (leaf 58399683) (leaf 56627600613383))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 4243755)) (leaf 139103053652125)) (.fork (.fork (leaf 7194383321030331514884) (leaf 58384737)) (leaf 35736342700049))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 1049828770395719859609753681960)) (leaf 131407277777123)) (.fork (leaf 4358441) (leaf 141303956119745)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 54712833)) (leaf 57731273482279)) (.fork (.fork (leaf 127008828317795) (leaf 1158785629363652716749034913876)) (leaf 4424117))) (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 58384671)) (leaf 4571537)) (.fork (leaf 55530505150469) (leaf 1129071441200555326253214793800))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 3, 51] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(endC h 14 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 43354087511)) (leaf 80814775779332)) (.fork (.fork (leaf 31339772813353) (leaf 4571571)) (leaf 46440415236))) (.fork (.fork (.fork (leaf 475054334761) (leaf 57809787)) (leaf 464315605771)) (.fork (.fork (leaf 31339638497305) (leaf 4456849)) (leaf 4374825)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 1084492905179650891422031331382)) (leaf 52229017165851)) (.fork (.fork (leaf 4571529) (leaf 53332555702301)) (leaf 990414902064898750246649135120))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 438945358537)) (leaf 1109271653573455062324326301760)) (.fork (leaf 88521223397517) (leaf 451160662759))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 69825498701903)) (leaf 96217938911367)) (.fork (.fork (leaf 42334217707533) (leaf 4260209)) (leaf 4211007))) (.fork (.fork (.fork (leaf 4374829) (leaf 139103322218709)) (leaf 138004616012003)) (.fork (leaf 4506031) (leaf 114912858316945)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 4489647)) (leaf 4260193)) (.fork (.fork (leaf 14844279480323) (leaf 1129071441495734758279226654792)) (leaf 4342113))) (.fork (.fork (.fork (leaf 4571585) (leaf 67627817787491)) (leaf 136901614280857)) (.fork (leaf 101715094462601) (leaf 4440549))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩,(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 29 59 8 (by decide +kernel)),(monoC true 28 8 (by decide))⟩,(incC true 22 44 5 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 92] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 476665144109)) (leaf 1267728283084202655529647472768)) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4538775)) (leaf 67626341195803))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 70925010280481)) (leaf 123705863954577)) (.fork (.fork (leaf 4235779) (leaf 103916265447477)) (leaf 136903761928345)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 4571565)) (leaf 66528440279095)) (.fork (.fork (leaf 100617059377319) (leaf 66524279119897)) (leaf 4538755))) (.fork (.fork (.fork (leaf 54352341) (leaf 66528037642341)) (leaf 473443525411)) (.fork (leaf 112711552868493) (leaf 121506840682651))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 688339999733882083300511727622)) (leaf 68726792233005)) (.fork (.fork (leaf 130303739125805) (leaf 117110136348821)) (leaf 141304224751809))) (.fork (.fork (.fork (leaf 4227393) (leaf 65427989127267)) (leaf 822024830477183337389646970892)) (.fork (leaf 631) (leaf 4571545)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 135805324288227)) (leaf 35736342749201)) (.fork (.fork (leaf 140204578660475) (leaf 713101823203226734181224775704)) (leaf 1064700371882245078263190896686))) (.fork (.fork (.fork (leaf 4424185) (leaf 454113813233)) (leaf 4424093)) (.fork (leaf 1223161534459014884902752075886) (leaf 4505999))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 64, 16] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(incC true 28 56 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 32, 48, 80] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129454243881) (leaf 99513654517813)) (leaf 4227373)) (.fork (.fork (leaf 123709622493337) (leaf 1109271653573455062323789299776)) (leaf 4309293))) (.fork (.fork (.fork (leaf 455724622579) (leaf 88521223397525)) (leaf 58384685)) (.fork (leaf 4432411) (leaf 100615582834823)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 123709622395033)) (leaf 48934106603603)) (.fork (.fork (leaf 4473267) (leaf 4374849)) (leaf 742796666782183246296282071052))) (.fork (.fork (.fork (leaf 123708011454609) (leaf 87421577420827)) (leaf 841863303177095435342177665044)) (.fork (leaf 4497955) (leaf 4391245))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 467671458581)) (leaf 141304358985975)) (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 1208304440598833875863278780520)) (leaf 70927023808625))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 4243717)) (leaf 445254361817)) (.fork (leaf 4538777) (leaf 55990941)))) (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 124801482776643)) (leaf 107211175518211)) (.fork (.fork (leaf 4571549) (leaf 54499815)) (leaf 66528440164439))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 53332287299657)) (leaf 473980461859)) (.fork (leaf 4424149) (leaf 4334095))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 33, 113] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 33, 65, 97] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x352e688897315f22e3c5c68067085e271429a8abd10ea104c4f484509a932e2c24c80331a81351e518869905a135165358d45167a2cfc4e28535011e13726a2cd1112e6043443a808f138a2d1429a4d439a76350c2cd8aa50c2e24946918add04ee023c63885349a8734ec4928b891a8331b43544d3b8e2a08d469fc8e704ee29ac69e8d3f167e2d1469d4d3f9a7e0bdc3fd88e706c609dc55e808f187214d269fc10d09ba25cc6888b3d138a30c46198535157a1b5c1b187fa9a7b2d045a38d3b95f234444e28d3990ea25ca69bcbb3158934d618e83fb094934ce12888649a632d0c5a487d903a134be24c83a1024e205c57f863501d2291408189609a5b2d0c5a48af91a222714033897310ea34ae22885349a5309e40344d2594ca3492693c6d31a4b20542354d239a462e1c6378abc9a4731b43544d21890e302c4144d1f981a304468ec48719da20a268dc327181a268467784869a332f841934d17952234565088d13960e0e3a688c7670c5d343e3bc85bc9a1b0e4c2de4d0b922216f2684c1a90b79341e33e85bc9a0b0a8c2de4d03904616f2680c47f0b7933fe01d85bc99fb2b342de4cfb8e6e16f267cc2610b7933de2de843d03c933d62de82df03c933ce2de885b03c933c62de895703c933be2de85c103c933b62de83c903c933ae31386ba99d3091435d4ce78fa61aea672c8570eba16f2671c85706fa16f2670c85711ee16f266fc8570ade16f266ec8df10ad336e2a7885699b3219c42b4cd789a2215a66ac0ff10ad334e3d5885699a3215c2d984c6999f215c0ea84c6999b215c35684c69997215c16784c69993215c25b84c6998f215c07384c6998b215c56084c69987215c1a684c69983215c46584c6997f16f40ff80f2997b16f41ee80f2997716f400c80f29973215c43083c4996f215c26683c4996b215c07d83c49967215c4ae83c499632a1435d4caf8a421aea656c9b30d7532ae30e86ba99531f1435d4ca7883a1aea652c0510d75328e1fe86ba99431aec01c82dc993f1aec1ab82dc993b1aec2a182dc99371aec0b582dc99331aec12f82dc992f1aec3f482dc992b1aec03b82dc99271aec52982dc99230f1405d8856991f0f145478856991b0f1437c885699170f1418d8856991327c40794c878caa03ca642c09701e5320e1f080f2990300740794c7f8f3e03ca63ec3af01e531ee49f80f298f303cc296895298ef03cc4df895298eb03cc314895298e703cc123895298e303cc214895298df03cc02f895298db03cc579895298d703cc43483c498d303cc26983c498cf03cc08083c498cb03cc4b283c498c71e2c35d4c61873e1aea62fc9230d7531761e2859901e5316e1e281b901e531661e28a2701e5315e1e2868d01e5315608583c498a725c41e24c518bae0f12627c2010789313600d83c498972c8c1e24c498f3a0f12623c3ab0789311649b83c498870f140ab800098830f144de8000987f0f143118000987b0f14120800098770f143e6800098730f142118000986f0f1402b8000986b0f14576800098670f143aa800098630f141ba8000985f141c0f24c2d826a0792615c99d03c930a630481e4984f08940f24c2588020792611cad103c9308639d81e4983f29640f24c1d85ca079260dc1e5166616f260cc1e50f6216f260bc3bd03c930560f28a490b79304e0f282d50b7930460f284bd0b79303e0f28ac70b7930360f283530b79302e0f288d30b7930260f288e9098d301e0f2855d098d30160f289ef098d300e22f82dc9803029416e4bff8dce0b725fec30b05b92fee44582dc97f329742634bf78d8e131a5fac2e9098d2fce43184c697e3133c2634bef81fa131a5f6c95f098d2fae2e584c697d31a9c2634be7898e270c42b4be5898e18b442b4be3898e23fc42b4be1898e15e442b4bdf898e11a442b4bdd83ca053c4a94bdb83ca26d44a94bd983ca187c4a94bd783ca08f44a94bd5898e1aac0004bd3898e0b340004bd196320b725e7c18d05b92f364fc82dc9797198416e4bc9850a0b725e3c80705b92f1622d82dc97870b7403d86ba97830b7452a86ba977f1afc16e4bbd85ba0b8435d4bbb85ba132435d4bb985ba170c35d4bb785ba07ac35d4bb585ba0f2c35d4bb385ba03ac35d4bb189360b725d7c5a712a52eb60e38952975728dc4a94ba98d42254a5d3c2c712a52e964218952974712bc4a94ba181be254a5cfcab512a52e76391895297371d5c4a94b9986ee254a5cbc953101603ca5cac953014603ca5c9c95314f603ca5c8c6e512a52e3e4a9888901e52e364a9811f01e52e2e4a985e901e52e264a983ed01e52e1e4a9802501e52e164a98b0f01e52e0e4a9839701e52e064a9891501e52dfe4a9858d01e52df64a9853100012dee4a9815b00012de64a989c100012dde16e835d0d752dd60bd82dc96e7278416e4b7184de0b725b7c44705b92db6000808512a52dae0008a6112a52da600086cd12a52d9e00082ef12a52d962b0800096c7061c0004b6193e600025afc65900012d7613e800096b7200c0004b5987ca00025abc00109fe0f125aac001132a0f125a9c0010c020f125a8c21f00012d3e000803707892d36000873507892d2e00088d507892d26000854107892d1e00089d107892d16000863b07892d0e000825d07892d06000843b07892cfe000807507892cf60008a510789) (ReplayFast.packedGroup 6 0x16943af4eef959e378439c4eed909a233a775caa50b3613dc5058ee980de25840b1886b0b6e12e2773c4b902c601ba772c3e903113b8e6788cf7090e34d64d08d131a6a186a747ce8f05353b866358cb9197a07b276fc11514793b765228edb902e03a431a8afe9db316ac55c4ed790fe16aa68dc23b029a346c2524ed587d20ed2769c6a91d8a2582768c22119453aee0408aef1d761fba767cce107bd3b3604183d51d971ac4764cac304aa1db42388e569d8f2be44e24ec59c8a13dc40b8aff0c6a03a452281030fe208ac306864709aa21ac1dd85b7109a12e44678163086a01bc0cf867315160c54019878d09322a940a386171a4627a46958abd15ba09dc73f8d4505d62d0c57c4ec382ea01fc501848b1d83262448c4ebf8b4a079a75ecd7d1c2e36945f8cb0117e218da75dc8a306813ae671185b10c86203275bcdcf03c13ad63f9816102653ace14a8eb192c207cc435894a9d5f3a8459e89c509ba350c27b881715fe18d40748a4502062582756cc1908813aae4bb8bb905f53aa66e88cc7198a0ed43d2833f156623043018dc118ae316c6514ea78b76312416c4ea596de382c1c48ea383322e7c1494ea19a2225cc0868d4309ee205c57f863501d2291408189609d3f34ec55e4e9d954a166c27b8e9b902e258457f8e99820618d452280e89d2f2cfc59e896102062914074863515fe205c27b8d431ac2137432689c51d2b1b5c749cc310a693a4614d8e8f95fe18d40748a451d1b040c4b04e639cc62ce2745ce2d05ce26ec6e581709d130f1c73e81d69d0f0f340b089c69d0b37cc4a74d2b969634ac69e4e839b620be444384309a471d142098617154a1e346914e818cf2253a73fcc37187a351273eca3503ed39ee6308ceb09b20d4445b4e79877e2ce273bc8a3154d39d6103897b15661f742bd4e738f5a39c61f484729cdf28d41e64e6d8b4a173a735c773052539a645182229ccf1f744e38ab3146a25ec1e682071bb61a92732c7251cc70efc0094e6187a614740064e5f967239761df8b2a9cb7310461e8abd169634f429a84511a4627a43c68e590e89353656e8abc97032dfc5c086a9157a1e346a64e59954a185a69dcadd04ed395e2fb8e57131606ec69d4e579ac2074413b8e55986a30ec6a24d578cae355a68dc9a119de33cc68d8e471052302c6088e529a371e4c27e82a10cf60c741fd8d1a9ca7121c1938d131ca30c741fd4e4f9c8e20a2726c2a1063a0fec252841b0c362ab44d08b1d19de392e27e867b090d392611580c9123226244098af5157216ac32b8d5f09ca0ec4259842b0cd613b43bf882b027e2f8c1754e47960e1dd2689cd13034d345668a80bc9c8b249469d4d3f935e34fa721c767140d39060588a889c7f1bc41884e3d912213c271dc5f3042d38e61fa802e9c6f2c5c3c24e35873a2482719c595036d38c6512868a9c5f0ab44174e2d8926033a715ca9d0e1d38a619688b09c4f14440a14e2588160112711cad90e8138861af88e29c3f15540be4e1d93c6192270dc2730fe93866225808a9c2f041c4b54e158ba607f2709c3d9002d384659087969c1f0e9c4984e0d8b420702705ca310d313826160883c9c0f16746924e05837a3492701ca2b1a4938063488d249bff0ae46924dfd906e34926fdcd2508ce1aea6fccd25015a1aea658ccb11a4937de2f78d249beb084c6924df387e234926f8c02b1a4937be5898d249bdb1e046924deb873634926f4c91d1a49379e2c98d249bcb06cc6924de385e234926f0cd2510da349a6efcd25020a349a6eecd2503f6349a6edcd2507ae349a6eccd25002a349a6ebcd25163e349a6eacd250f2a349a6e9cd25074a349a6e8cd25103a1aea6e7cd2508ee1aea6e6ca5f1a49372e3648d249b930bb46924dc78ece26b26e2c7670c29370e3b384109b831d9c29483c49b7f1ef46934dbd882e349a6ddc04b1a4d36e65708d269b6f1d246934db586ce349a6d9cd2700620b725e8cbd11a4d36c6693878705b936be54f8d269b5b1c446934dab865e349a6d4c8b31a4d369e2898d269b4b05146934da39352349a6d0c6111a4d367e1178d269b3b10346934d9b9a4a1e646934d999a4a0ea46934d979266349a6cacd270b4634926c9cd27038634926c8cd27146634926c7cd270d3634926c6cd27058634926c5cd27107e34926c4cd250956349a6c3cd2701b634926c2cd27156234926c1cd270e3a34926c0cd2715d234926bfcd2705660b726becd2710620b725d8cbb11a4d35ee69382cb1a4935e625a8d269aef2aec6934d758e52349a6b9c3471a4d35c63b3820a9adf1c2c2c785ed10260a444c48175123226ec245807e9adb34bc0a34d6b915a2f8c1754d698882121a6b3c0131acb0efc2b84d179a2e344c58380350bfe0c7419382a1034e1dd468f4d29910e349c5e88bcd1a51358669d859b124a2a9430b8add1a45358e66789a10e4e16ac6af861b094a358c6898b071a2e331415081a71a9e1dd41ad8d1f09660c9c1d885ff057a05340c28d609ac70c741fd8be1064d358636e8d549abf331432b8d569abb0ab44178cb51972260a6adccc7100204546aa4d598cae331c6abc87f1aab2f7c2024d5396862d245a68b4f0fb1353e6898b071826303c15081a70eea34726a8cb8d1aa22e2c6368c711a9e1aa26a8cc6f1579353e6a2878d04ee3536552861715b9)) (q (ReplayFast.packedGroup 6 0x2e247fa8127102e2bfc31a80e9148a040c4b05011808e15640c08d2b201f104c55e4d5f8cae13941d880e30492065c18680290d122694456882b05d61dfc6af900d89da16ac33587270855402e55c8e490b56277c6ac8eaf03a1402608684dd12e6271459e8d10a00f3934802cfb11c9d3cae6218cc71aa6355417583b1027e20ac3bf84ed0cd610ac39384b30b560d6c67b8d569eb73cac7ad50038ffe10b2800ce5715fe18d40748a45020625827ffc22b13be3abc0e88c431fbe0bac7fec60d04d93fee5f28e171afa2c040b28a9312fe1e9c6b88d95128d3fe627e8bd717b6303c6098d4f1a3a1bec16d80c51b7207a27fbc86b062a16dc773cee70ce5312e7118aef189618927facaa50f1a350274cc60d15fe1fc474c4bf19c2e2ec45f84e459c8a35027f9ce171762089c6d682569e87374436280809f4f3e9c7a18d5e9fe32ff41f581109fdf32c470e89449fdb1fac29f8a931a3a29bc10785da9fd732dc6598ceb0daa22da728cc151a9e39441934fe98456191a7f3cc371d5e07427f2cc431aa6356c1758a3d08120d1438587610b1e02ac2f64fe3996238740a58a3e9fc301c46c589049a4333d46788d138542344c7238d209dbb040c76e4fdf9d962582735cbcf10ee39aa7eec51d07a53f6e6478c8d186a31c4636880504fe1dac704857c9fb3019437a827e9faf398c4a74fd591ca3a127e9c4c11bba292a7e8ce1711ca0ce47e44fcb9c3a36c47e54fcf903213827e6c8a70d8604da7e5c9751b4e18c27e4cdcf129e398c6a34ed59daa11ca7e3cfbb1cca351a73ec3cd1cfa351a7e2ce11026d3c6e7168cb919663bbc57d8f1b04453f0e4ef88649f830a8437d4fbf835e242c5264fbd99621a940ae89449f7732cc65a82429edb272c7b64fb99bf6136467589989f6f0cfc5968cd29f6b067c5454fb39c3a32c44a283f90b5d3bfe1df894c9ad70d6c7848249032e0c340148689134a35ac4158d631dfd3ec66768cf31a6b121c69a83269f5f2d0c59f8f249f5b10b47d5c7ff06953ea61f4836a9f4f2f841934fa5994e066c7bf4fa389ee39143544eb59d6a378a7d0cd6516553e7e01386c515dd3d165ef8f449edb3874658856509b23db2771cf611816393279ec1af1e7933de67b89a10c363b8c2524f0b89723c2c1db4f9d87d2032a771ccf51dc53e6e6e589bb0dd53b8e7718c0b181a20a41938e471e2b0fec150831c9e7f231479f8a3c9dc73c547714f999b7a2cd27c8c5871f213e566188c3d1f293e5e6198c411f2b3d447574f9389fa11e47c8c67b121a34827c7c9b1117e2a027a9cbe117be3d4a7c6c81302413e2e11589df04da3abc3068c3705d53e2618f8009182d3e1e4be85aa9f0b2ecc32d4f839c3a28b44a24f7f99623dfa7c0cce119ca196a7bfce1d0c3225127beccb3196a1f3a7b0cf5b094a106c30d8aad13423d841934d1f8542344c7238d1e9ef71b147b34d55998e346c6aa4f799c5a2cd27bbcb1d0df603127bac5a503dd3dce2a988649e0b357c2d54ed98e7a3b6279dc7c31e7620042d581150e4e10142158cc50cd63c141754f719c7a206a7b7c66b111a09a2788cf1113413db62bd8e870d493dae4b0886b0b6d3da606284871a261bea68cc41b155a2c7468c4f679bfe1df475d4f658fe6378a76cc67f1d553cf619280589e7f33446ad89a11e7e302c6068f5b1e7a12941ad861b1db13d8e6ac85aa9e7f231451e8d5b0b0e2f8479f8e4d06b63b666ac8ed89e7b33d467b8829064e268448687c308f23cf27b0cb1d19e63d7e27e88291ebb243423c4f5b8b0e0a8418e83fb064d3d162728d1b0cae10146618f449eb3393432b84e507621c9c25985ab06b625f479f8800980f38b46034ecb8ba23b2a764c1d91d91345e68b801e9caf0a6c72b4f099e120b2268dcd1b0db934762c38d1c9e6f3cdc4c94f579e763d565568b1d064d3cee4be8d571002330c79d4f53998a333c20289a1064e045458e8801155a1f0a775c22b0c8e13541dd884d119e10d42bf8e8f1dd60c543f886170c1a0bac73f8d3b1cb53d461758f4f8c1a1fc27a6cdfb19d638144cc8e8b06423d2e1df86069e9323e47a3c51d0005308e71b8783184608527a2c32713423d0e1fd8f109e833cbc77a4f3f99e233dc2438327134219ec3e18f3d89fa2c745564f3b8f86268279cc91909153cde4148f35921a207a603cc05180e0012799c0e11e6305841e34f2f9c563b82747ce8f1cad3cb61df87249e2b30446788cf519ee121c4148f1513413cae2c384790cf6243468f4f2989fa347623c867b121a3472793c2c50e013aee6e88eba9e4b38943e84f23877e29e2726ce4d064d3c8672683269e3f0c543c64ee39dc60c9a78ec57309d93c6e45187dc9df31dfc77c4e919cae3a7469f8e9110953c6650583b69e2f0b1455b4f159c8e186c33d84a509fa1e4a789c7c310013c46252861a9d1b3a345224f0f9bf62662748ce851d220eda742cdcf1d093c361f483089e17058c0378a0a9a4f38646934d2595722bd2693c44d0fee349c0a98d249e132c9c68bc3011a37061468d8d1705793c1e28c884a9deb032448c8ef513113c1609f84ed1e071dfc4154f0189320e8418a8ee99dd219ca77fc77f08563bf633584ec9df7355c4a080409df30aa403f4ef787f634540624ef58cd6280c27681750efe3bbc15482e700fd3bce6f682d89de3) (q (ReplayFast.packedGroup 6 0x34da7cbc11117d6176a79dcf8b019224644c4881315ea231451e8cf313420c9c60d8f6117c625846ad8ca7194a32a45e08b8b171a2e3c80b8e4509fa3d4c7ab8b1d0b562ab43938ff7085619ac27681d11e761dfc27b86471056205c435901915fe16dc6188c3315f218d425c8535157a35f407481630dae291403781030ce6282c4ef8315076e21947fa8db10c2e2b74326872b16de3af44e48165063e2a4c25d87eb204b34dc5ff8bbe9f1725846ad822b0c8e21ac2db84b902c601bc33981d11e020c540a38d2313d23e2c5a68d2c9f172584115864710d616dc25c816300de19cc6ad81d1062a3b2c6538ca519522f0460d8f8b1dd6409443283b709fa34747cb8c3715f20bac30687f11d2e040c3958a4501d218d457f881709ee3a6476e8e449f2f3e5c7ca822b0c8e3c040a38d2313d234ac55e8eeb076e36946d88d4504ee404456e872b0c2e408c1078069119211ec29d8da5176200fc580502592c208ac323886b0b6e12e40b1806f0ce633d418a9025194e25847658f8b10ca329477583b71b4a3e5c7ca8ec519522f045a98c3715f20bac59f860d0fe23a5c081872b148a2dbc074863515fe205c27b8e991dba1aa42379001139214ec18f847b0b22018c47d8d2f052540967578d510fe20d6c021860d0e160bac2c785ed01561d841a28f53147934be511848ca0032f045f84edd9b4a36c46538bc11dba2be45b78da519522f045d588fb00c611ec29d8bf09dbb18c4464847b0a762fc274cc4df1c89403e80789e89ab7329c6528ca9178233d46798c1b1342356c61d8ca51d323b744b08103148a03a431a8aff102e400409383b71a4634bc4f48d2a9a5f30d461d8d4504ee30fc55e8add1dba34bc28c8ca702d240944328cf520520d6c6998cf31342354c6488c8d178225847ff810301922914764891901d2262431a881315fe2bd440b900b024e186c68c84a517e234546cc8dad1b3e36ac06281f310961d94095833d0a1e032c19f8a010bbe077c16b8de120422e04555901c9ab72f846ad8d4f064e0d6c79f8af51026262448c80c91aa630d47ef8fff088a21947f287c3155a2c7427e820f1a3940864d888e108c940966528bc120020edc6d28bf09dbb30d40b48edd0c8e329c6528bc119ea277c432896110d616dc25c816300de40946218d5305d61fc430680c9123226244098af5194e3b744ef8865157216ac80d820f1886354c17587f10c1a032448c898910262bd455c85ab20362ff46aa83b1096610ac335888d178232946538acb195230fc61d8c351a8a38dc74c90110e56408476e86471886354c17587f10c1a032448c898910262bd44b0886b0b6e12e40b1806f0ce622544ef88651b6233d424c8d49074200cc1ad81271eee282c1db8da500d2137c6a050219dba191c4b0886b0b6e12e40b1806f13be21946d887b712a205a46998277192232348108e3f205636945f8502b876e395c5058aff024e18d469180e913d2252c6958abd15ba185c28c9023086201a470d8d8b1b32369c6ce8ead109607cc719833d0256143c065833f0866077c7e98e390bb638a405b806b135609a2812c35b1aa2049c50583b71b4a2fc280dd01b1ab13a660a384990742049c76e8647194e32944b08d2f10d6277c2db88650972058c0378a0b076e36945e0816917e13dde76e8ab91a5e16ac4ef8d5910ca083c80dcbe11f6134ce76e8647186a30ec6a28c3f194e32946548bc11c820c1c6a78acb20421cac4b0901110d6051c2db84991a5e12e41d089df02c6049c432806f1b6219cc5058895076e00cc6d280691a662e8463686a89a9f310c6a982eb186a30ec6a28c3f1ab63cfc6a78cf51836406c6ac8be11ec1406e2d5835b1e7e406c57a88c9102611ec4c4853b123203246218d5305d618343f88c351ffe400443283b71b4a2fc26a7caf50e56204c8088989028e2464064860d0fe234ba6adcbe1064e310c6a982eb186a33cc81490170fe213f43068b1d01922ab448c8d5b131228f44098f19918a2bd2810cedd0c8e329c6528bc119ea05a456589510342258443585b70972058c0379021186a354481481271e3233cc6218d5305d61fc430680c9123226244098af5118a28f46ad8aad1a9e36945f84d4f90ca277c7958c151a9e2fc41938dad1eed40861ad901b0b562f846ac8fb117fa408280dcc431aa60bac80d8e989dbb310c6a982eb1e5604fc6078c1510563ec43bf8d5920193a6661a8c3b1a8a09dc61f8c431aa60bac74c8abd15ba185c67a89611dba310c6a982eb186a4092814cd5112c23b7676e8126a04b35441ad8ab915ea204c4c48919019218347ff87f110ca400481283b6a04f204c4c44d1f9762095a68acd150df60fec68f8326a04b36c46d280692047137c7fa502182222fac2ed4ef79dee0c9a80fc767046540766fc8dc918c621c4103501b8fe22ae43068af51d8303244098ec09d3333d45c38b8d1a5625841ad89e915721d1457a861710263fd44c481271232205c0648e989ab7356c3e189a0a03326940bc8d5112c20c543658673077601bc4268163119e12e421a85b7033e21ac54586471a9204fc0a382eb1686352a7fbc727085619ac276877f105633d45a48b5305d604fc0e886471d5e1fc430680c9123226244098af515720d6c6a88ff712c1405e6078c131a3940562848d890e093f5670b8fd4a027) (ReplayFast.packedGroup 6 0x2f2c71889ff1c52355c395807f0e863f1a7f6ce1d0d4934766218fe70fe2010c385858f0bda02ac3b08c731a960d6c1a28ccf1342344c18e8fa71282010451e8f5309fa347469ec58b1052391c33d83eb090d34766218fe70fe2010c385858f0bda02ac3b08c731a960d6c1a28ccf1342344c18e8fa7128201042d58ab915ea204c4c4891901920a4451e8f5309fa33e431e833f07fe177c68e90251a7a20a2812ce47204a19ec5fe84869d33390474c8e331a393a667208c431fce1fc4021870b0b1e17b4055876118e6352c1ad8345199e2684689831d1f4e16ac55c8af5052228f47a984fd08f23a647f68e99190231fc6678c7319f218f419f81511c821f1c4db8df118863f9c3f880430e16163c2f680ab0ec2352c1ad83451342344c18e8fa7128201042d58ab915ea204c4c48919019208ac323848b052228f47a984fd07fe28046368e7f04ee310461e8c0b090e258433d886b0b0e16dc52784b902c607440378f011d8a19cc0a386a9062a40443688e5b15ba146433b900b0be200b43958e310182212c7ab86eb02ea0d8480c4fed9052391c486867b0f6e121c6d98bfd1d5a36f453381749ad332e465981751b9a38042a34e999c82310c7f387f100861c2c2c785ed01561d846398d4b06b60d1466789a11a260c747d38941008216ac55c8af51026262448c80c9052228f47a984fd08f233e431e833f07fe177c65c8cb31a7a20a4723890d0cf61edc2438db318063a646b4502588f232e46598e47121a19ec3db84871b663ab474ccd9b1b7a05d46e685469a7b08ac3238f5309fa37e46368b931cfe09dc6218c41187a302c24389610cf621ac2c385b7149e12e433b816303a201bc7808ec50ce6051c354831520221b4472d900b0be200b456e872b0182384c28c8c5f040e3724425500b90ee28340164d1d98863f9c3f880430e16163c2f680ab0ec231cc6a5835b068a333c4d08d13063a3e9c4a080410b562ae457a881313122464064822b0c8e0a4451e8f5309fa33e431e833f07fe177c6fc8c6d172639fc65c8cb3188230f438c88eb0a46121c0ba867b1dde37342c38e471c62293c414896103a23c0476281470d5240443688b151c2621dc1038c5f0e5540662f2807e9a9731b46218c0f090e3f9c3f880430e16163c2f680ab0ec2304c4b088291a96391c51e867b09fa3d4a6a5cc7318e231bc462834515ea0d6c4098b8b03a22624354891901923b127fbce270bf13d5e7168cb91966055470088d89faf317c6398c7118de373c7058f211fae11f458489490f5a2cbc19f8ab3118218f43018dc11946333c67e8cf89faf385c6e78fc9129e3f5c3da8a131566180c4f68ca29e43224c33c8fd69e8b2f847a24fd79c2e373c7058fd71291406e36583ba9e0f2ef45dc816900e635f45f88d891ae1401e60a8c13181e401a691ce1913c93a46708828e9c932f946be8d8b1c912fb671f858317da1dc2775cc3715f22d0c175860d0fe2384461a81d11dd63a444f383b6a01b049c80683a10932051c69189e9186a30ec61f8d451a562af413b8add0e2e3c1a806c1d109ee166c5528d3f0e2e212a7d5cfab08a53cae6218d5305d63cac09f8c0f182620ac8068d59203620a47238be11e414036806877e9d93040c7644e459c7e36546c48b029dc338ac4ac8ee09f9f2b4c7e74d499b6630643bd8db51ad1405e4088ddb1501357e5f18d5e9aaf205c57f863501d22914081864713be21ac43285b71b4a3c2a7b0cbdd17ae2ffc2d8855e9e772b743264f4393963d0c3f788a30d8a0d046254f8b9ab6329c6528ca91782306c4b08f8b019224644c4881315ea231451e8be317c23cec7b08d5f03a205e436583bb109a233c21a819f1516355c5c58b8d171e405c6a48e4509fa051c27b8f531eae205c17585ab15fe1c9c7fb86350856352c5fd80e90cd6291427681030efe20ac09f90190c8e277c6188c3310d6219429a8abd0b6e1b5c25c816300de19cc5058315076e3fd42858da50c2e2b74326872b16de0f3c7fd4d579f16032448c898910262bd45f08f3b17ca306c7b08cf506b62ae46ab85aa9c93251c6c481f11ae216241814f3b92c2356c67a8c1b1ec23cec1ad8e490c8e21ac2db81d10972058c0378673062a35344b08c1b1ec233d479d835b1c92191c43585b70972058c0378f8b019224644c4881315ea2ae42d58f5709fa34746d985870542356c0e8865710fe101437d8ca7194a32a45e0900b03a23c040a38673062a348c5fe8db3194e32946548bc1041e34f45b88ca517823a645e08d7d034240943f58fed1526099c5378110a04b409425d831f0db23e5a74ccaf92012350c27b8a0b076e2ec46d28e99177e1fac549816517e134f6395818114d634f474a84f714160edc6d2803f1a6e36945cd8bf09a6f2ec469b887917ee095c4e48165063e2a4c25d87eb2049402e43289df20163a3c74e8ea102060edc69f8d7d1d2e3b243958b6f20022fc44e48165063e2a4c25d87eb2049353659f8b4b16aa2e2457c8ff51a8a185c13b8c6f1a9940066cc8dad1b3e36ac06281f310960c1c6ff833d02561d941c6873f05ae183c7ce81de9a6f2ec45378d3720472a4c3f58bbe9d2b350c6b090090c9a3a525cdc9c90a760c7c23d8289119209440348ba117362e427cac0931dbb18e429d4e99807e2f0469b81a10bb534de36c831f0976)))) (q (q (ReplayFast.packedGroup 6 0x742779ce19115d356670c850e9d03373c70b82751d01397672e894c9aab35541d88727096616ac1ad8cf71ab135365958ec5877e20b2780c283060e344a618c54b13121f544094f4f821e046409b4e9398de31c46a38fc71d8f1eb45a2cdc107d22302804c6d705ee13748048b45167e3b1a804ce9320113ed642688cf086a3ed2766c029061a34860cb8f4584923c2678480e307623d1418e8d2109ca3b3432b4ecb9d96258272dc3b1096535865ef8d6119860db404c8e5b0bc210126b0cd610e9626826b0ca731ac1350e3b08d3b815635ae2f68fdf8b1e1c2c7c8cf91088a3f7a6afc1791aa335446af90071ad53b36803835a9aa333dc6af4d6187c6396e3518e5b02b21d8405585ed0b1e1c2c6b08c351f2211140fc8a4501d218d457f8817024e354272dcc7306b605643b080ab0bda163c38580430fe2396c766832b03620844541852f07013b3656b8ecc9ac307447c8844503f22914074863515fe205c27b8d6104ee34ec4b08ecb081211127c8c0430fe2102472d4eaf9d5e1fc43068c411f220baa698cd311866350a757cd3118663aba698cc3f03a1396e72d8d3116862be47574e5b9fce0baa7adc7931eb613f269dce7f05d62d0c57c8d3b1a8930f661e8f4f1cb530f661e8d3b05d534e669c8c311a87402427b8d429cb734e46188eae9a7330ec0e84d119a723442808cb41168e019a68ecd2d028e12641d083151a6134b66968f9196862d245a6842e9a772d0c5a48066a0273d4c80986169ea73d4c69d8b55167e352a7a9cb4b201e2af26a5caf91a893f9e6218fe6a01f403c6a580f313fa0f126a5cd4b12a6245c0794d4b8002286c1e2500fa01e352c00086830789352e4a9839901e5403e0798193078934b65a68b4f201e34b2698cb4d169e34c27d3ce3f05ad34ae73f8277188230f43a28add13d234ac55e4d13999e2684689831d1f4e16ac6218fe70fe2010c385858f0bda02ac3b08e7f04ee31cc67c863d067e352c1ad8345147a3d4c27e86fb15722bd4409829113122464064848b0456191c7c88d1d2022258443585b70972058c037867303a20c5472d8add1e021464115864712c221ac2db84b902c601bc3398c4303a20c546368c3d18823b143548d4d1906282c40b8aff0c6a03a44a588390786096c1ff83b51bf23bcc7cb8ca71c822e1c70e825b197232cc7f68a3f1bb637746f68def0e1a37c470d83b7109607cc06285ad1a92093c6b988a71c620c1446c81749de7258464188391c3a0ed46fc8ef31be21d3c7f689f5039d3bce2ef83b50456191c43585b70972058c0378a0b102e2bfc31a80e912963e5c41c846307fe0f0438980c51de620e42ef8b9320393bce4258ef3197232cc7238db9060a030c2c14e4782ea04247778dcd0a8e38c42108d9b0b06209c03f4ef3876e373c6558ef318da310c6208c3d1c8e0c146ba88a7026e2e743548ec503a1391e6fc8b93197232cc61b817502123bbc6e68421040e317c6e24ef39de6332c6628cb9196638e453f8e9902ea04242108eeea02334746218fe70fe2010c385858f0bda02ac3b08c731a960d6c1a28a3d1ea613f47c887b707862b2c66789a11a260c747d385ab15722bd440989891232032411589df0c8e122c14886fb19f218f419f83ff0bbe28046368c372012350c73f8277188230f44328db12022310c7f3822b13be21947a984fd1c8e19ec2438db1197232cc1078bfd1a7a409460f84a902ea35a477780c51c6210846d48583153201fa808c82912c221ac2db84b902c6074403784f71e023b1433981470d520c5480884f31cb62b7428c8ed318863f9c4ef891310c93b4e7698d991aae369c6d4884b018a3724555833d0dd62f34472843109be1caa769c4f31b622e4c3ed89751096384c80e4d4997621ccc0b48927086e13ec6934c83986e40246a18c4309ee074274ccdb9060a160a7c1ce3914fd3e5e6fc8d991f2e1d3c0628dad1b4636bc1db81f3109632ac14a8f829f2f366441c8e1d1bf23fb44fa81ce9a7b38cc0848ead1b7a05d268ecc431fce1fc4021870b0b1e17b4055876118e6352c1ad8345147a3d4c27e8f910f6e2b2c66789a11a260c747d385ab15722bd440989891232032411589df128231b46208c3d008234747198d3d1f2e333c63989a118863f9c3f880430e16163c2f680ab0ec2352c1ad8345147a3d4c27e8d13063a3e9c2d58ab915ea204c4c48919019208ac7c886471cfe310461e8e992022051c78081d09d3337e46678c7319f218f419f83b51342310c7f387f100861c2c2c785ed01561d846a5835b068a28f47a984fd1a261bec18e8fa70b562ae457a881313122464064894100823a6468e8c7f1a7a320c6368c41187a2b2c52787b71a92121c33d8e47105207447698c372012350c27b8e33019208ac3238e7f04ee31045c38abd12c22b743688f011d2a146443b9019195e1caa74ace330cee00b27cbc8651b623e5c6218fe70456277c4328c41187a25845e681d11d8a1aa42798e829f2f20a4723867b090e25845fe8bcd03a23ab47628d8b0d520be40344f919f2211e26a4ce1d18fe38cc6fc8c0b1052391c33d8bfd1a9203146f88fed13ea073a805c2f9179610c45d7900aa0331b4480c8fed1bde37c442580c5021e02741f950198da2310c7f380c90456277c3f88043091621946d882f909e610c41f9802d0fb6) (ReplayFast.packedGroup 6 0x34ee1ad854b1a762ae40304d1786b6010468b84b29e8b0d6c2728e5a9a4b34941ad4d439a860d141ad4fdf82ea09a47ef8a03024135ae6b5829102e93c760ba8f451e39348669086ed04d13e361348f8d1fbd3b36175807f1d9a288409f4ecb85d621947fe8eca9e070bac781813ea3331aa4093878ca32f00cc3545195890e031433d889c9e6f3cdc2434f5d818a20a47ae889c9f833f040624f099e1218ac2a551938faa152a79cc07f1e723e42789cf13134146464d0804f0131463e02084e50f413dce020897d128135466a88f72977f1ffc31f8bbe9ae31ffc2738d70a31b1ffc461518b8ffe114a8c4c7ff0099461e3ff8af0a30b1ffc4684d978c720f6c6cb51838c72045c6b851818c7209628bfc63915cd45f631c875aa2f718e41524cf982c2235c67c4cd382c217346694f6582c23d92651c1610a02328a8bcc1610e3545de0b08b36a2eb05843a651738a3a07d466951718a3a04c46514b538a3a29a45a94dc18a3a21046e0516f8a3a19a28b6c51d166145ae28e893aa2d314741b751678a3a1cc28b2c51d0fbd458e28e8496a2c3147424e515f877e0f446694de3877e021c6f1515d877e03746e0515b877e0e2a8acc3bf0519455e1df8934a2ab0efc42e5153877e0a9a8a8c0e512da365a8a7c0e502de2efa5c8c0e511e62e428a6c0e5060635c28a5c0e5157d4526072872ea28f03940d6514581ca092a60bca8712b6305a8a1ca8713aa2efa756ca870a923ab28a0ca870ad144fe543827aa27b2a1c0b3513b950e1cb289cca87069d44de2e482711bc544d62e4889f1945421e2e487c1210d44ce2e481c51b8144c62e4889aa25f1724157512d87d218f467c512b87d20dac843512987d221cc5a9512787d20812892c3e901ed448e1f48532a2430fa4244511f87d22bf288ec70305122e4288dc7030cdd44663818442a22f1c0c2c851158e062142889c6410cca2e425a8c6410dfa2d42888c64104ca3ab2887c64112fe35c2886c64110b1442e42582b10665442642584990a3134fe4258aa51a7d3cee55e872b08260602804cabd0e563cec80451079146274c67c51059146004466951039146298c6f151019146180c65150ff91461c846e050fd9146132a87dc8a3039140062409000a1f32cec80050f791b63ab287ac9d71d5943ce0b98eaca1e31fb475650ef8f6e3ab2876c0f9182d43ae2e38c16a1d30d546cb50e784c62efa872c43f177d438e29f8bbe9a33273c68c50e193f62e4286fc191172143762b58b90a1b722046b850d98bc635c286bc0731ae143560b68cf8a1a70d6467c50d18a8a33e2867c96319a543363678de2a19711246f150c9932e328a863c69f1b8143164978aaca1872b9440050c1841228f285fc919019142f626a83baa177259c2db50b9824e0e82724c499028d395e57f8e569a2315646884eb593d234462288d109c5b38b475a81709f8f388c7e34ffb9c923fea7b6ce371ed9391e70b8e469e3738dc78d4f9f9c463e7a7c7ce111f1d3ae610e8eb89a9336e46a44f7b9c462f946748f7a9f9b38447e64e999c7e3a62751ce0b1d453e6e7088f9a9f3338b47cc50b79c5e228285ace2f0c0942ce7168004a16338c425650af9c6e01aa856ce370709389e7138316a157389c27c50a99c4e225a853ce27131942967088a96a147382c2da50a19c16290a84fce0b0d5d42767058948a13738e437450999c26105284bce1315bd42567098746a12738c432e50919c820282847ce3113ed42367188280a11738c40c550899c320502843cb9511d9421670588faa107386430750819c22229a83fce3f0b0541f67168546a0f737e410350799c7e214a83bce2d11b141d67168170a0e738dc3b450719c6e2402837ce1108c941b670880a8a0d738dc2bd50699c6e2bea833ce2f13054196717811aa0c7388c21250619c462bba82fce23048541767118058a0b7384437550599c4618925a9cb5309b5415e71f8b02a0ab324406c50539c7e1ada828ce3f01dd413e709892ca09b38c434e504b9c6e2c52824ce11026d411e7088322a08b38dc10a50439c6e17c2820ce3707e540fe71681e8a07b38fc1c3503b9c7e1dc281cce23014d40de7118460a06b388c53e50339c460a2a818cd9b125540be71384a0a05b390420f502b9c8226da6a0ce370f053dde71b802c9fcb38a435a4f3f9c160a4a6a7ce230ccd2e06711880ca0432f944a34d159c16281268ccb9512713ffe70585749a67382c3364d2f9c160662800cc1b11493a5e713868e9d43389c5144e9d9c4e0ada747ce27106934de6e88080a033388c3e74fa99c16075a7cbcdb11f2d3e965ca85511bde11bc0cd86191f4a23b47d483b49fdb32c47f64fe3995e3f8a74acbc717e13fe67168ff89a3f385c68f4f7f9bde3dfa7bece231ef93eee7118fba9f7b38747de4ed986f23b6275ecbc71d793a1670b8e849a5338746944eef9c5a3bba7e9ce3f1fa5355e70890169ae335f46b84ead9b663ab27f0ce3f1fc1405670890149da738b44aa8d950b7d3a965e78ea49fab32b47ea4d699bde3e927accbe11eb1307e807842ea04b38b45eb8bdb077235e42df4d3d996237bc7f64e47976236ac5804f2782ea280c4c44fb9983232dc6598e7b1f723c9c24e501d8a3a19d26a4ce2d148213a459a4f979c3a01a414b86309eaf372c7ab4ff59a56185c6218ff5062a)) (q (ReplayFast.packedGroup 6 0x34e676d8e57190634e46988df311ca3c847e48d47191a3b1a951cdb920754a86950921d1cb231b48cc52a198da3e8a94fc72717be346c76b8cf70cad4a76489820f20094a6e13a89e7221230e294ccf39204e31cc6924bd596de2c94751508d9ef242cc84684bf06e244545ea508d9ef242cc25f908ca52f35948eb52958baa272c173905f1dde22a47974ec398da3e8a7c8cf91001e16c47614d6f9ade3e42949cf491d214a467aa8f12a51f409c7c681391e714a366de925ca5173c9c79c50418da24102944cda720913e3e6d291b4990f26c445f8ca51be62b6c8d38ebf1e8e14e447c9069190e3e3a943d1f3012a408a942cc8d186a2a8c3da91a7197e0cc46e2528398c647a2940cbff21c549fe6018f88a433396426f9218a4fb329493dcdf51d4d49e66548df51d0149de5a08b4724eb2be48d24d4398e6350a939c99f23cd49c65658c030e32156c8778d8b237549be7468e56a4db2dcc6bc90d69aab1c9c6aa90071ec549ae05a90a0a4d33244646812b1ab1499e1f590ee9f27161c7c95265a4a6495c93090071a49498e6368e5924b63a348848edb021e4662930ccc724bf2f7c7fe525da1663e6425f8bd4a4b742e492cce8d1db5487661a8f53243a2d045a391a4a4af331c32b8e5b97be396a92accd1198e4922929cd53186a3c646a190272052494685f8ee8a4933c4c924524f9596161c8a58e4b1f82008c6da90f6a49b372463691d19d22474491b524b998e430c924cbdf1dbd419e4549066a48f3cac636922ea187483460a8c13181e430c789919b19de33cc79b520da41a30547aa5245a44a2e345c5924524864872922cb8b2475490e884924198da465a91fce0700fa175483a523d97ae2f6482287bb208548ee69f8c6d1e3d48e65ee8bd717fe157a90dcb8d1716486c636921d1f453ba61158f510c8e3ba490752379b92416a91acd2b243a4412919d2291ca548c63238ee8a45f48945c591971a7e442478f8d2b24433b9c7819220a45b304c607922b9f823da4914cced1c9d487661f921ca43f35447b58ee71716396490d8edb1d1a3f0c795900998da3c7a913c71718da34fc80d8b8d171631bc9138ee71ed6191c6a88f2b01ae3ed490f9008a44f31bc5c591991db63a3478f92071e56035c7e14c39a01230e43958745030130e66198c391a89489680d88951f6a3b9c911cf2b2443191c7b5521fa32e44227e8cdc9195a318c7428fd10f6a19448f4521d9d3e395290dce59171648666369198a42f37b48d3521598da465c8848dc91d22416c8e8ca9b23a1484e6f68ca5053e0a54908d1a71cbe3fba907cb8b1fe9390e5c78b8d183e1f641278e42a41b304c60785871e51482e9058b8b18da3c7a905cb8d1cb248266388c6f1d3e352a903c8951716465c7248b8d20123cec72c8e551e3d48166558caf1e1634e46988f3b1a9539d65c98df91ce934460338535138a2af439582b1116a1ee4688500b9c3a38dc8054ebb97ca388c75d4e679c3a32c47334e4395f2019c7214fad8c9e382c5e58fcb1f5a23ea7e4ccad1c2e3f227a1cce917ca3d0a7b3ce2317ca3d9a75ac0670a6a271455e84131d69480e0338535138a1cac0238d109fa332b46f98fd09f9f2ffc7e74f3d8aae388c79e520197661ffc3598ac4a3ff360431c87c90ea13c3e60c8161152a3c3a818c16107ee40c28fecd8101ca26e43a851fb976603940ed8ac4a3f32ecc5438a47158947de2e48a2f20a941ee5c985c905fe41ea8fac3e9094e41528f9cbb30e0612ec56250219afe19043d39020a3e32ecc320884f158947be60c88a30a063c3a8f6c8a30f2240c28f5c8a3107641528f4cb93114625ec83d51e79afe078c81051e597660b4c56251e398320c8478751e1983202fc78751df98321c0478751dd8d2a41528edcb930bbe41ea8eccb9310fa41ea8ebcb93022641ea8eacb9309c641ea80bc2391c221fe42a890169d3336bc74c4f6190322dcc7b04e89995a385c6fa8c611b9e382c3a1853d130e3a2416c4fbf9b9e385c2ab8fbe9e9b306436a8f4ca3a7319c7078328a3a3319c707813ca39f319c7078708a39b38f40d151cb9762385c21b51c99762385c3f051c79762385c5804e83979a38747414cbb9c6a32ec06851c596d238242464f2597ba3c928e1ce1b0165470670d846ca37f383c5bc885ea37b36c470e87daa37736c470e8068a37336c470e8430a36f2ec470b8b00a36b2ec470b8636a36736c470e8250a36336c470e8630997b323470a87e49c5738ac65e85c4a35f387465885aea35b38746588a3ea357386c1264ecf9c763b3a8d4ce351976125262cce0918b215f28d3cdcf1c2e253a75bce171d6d3a9e70b8dcf1d4d2df670b8dcf05b132fe70b8dcf0b75389665b8e25197e21125eacbd51c562df456451a580ce14d44e287451d693ebe5ee8fae9a6f2f940b089dd1a6d468e5f2851d0c8a34da8d0cbe511461fbc69b519f97ca05dc69b4d5f92c207cc6af86cb0f5d3b264b08ec903e5406e4b08d5f20353bb61db8eed086a15fa72bc3b71cae03a431a4f1f83a23c7c3544fa39f4607427dacfb503a146760e88315074135860e884f70b353cd61938487018a20a479a8d61025e167a6b0c8bb1ac13c5678a8326a3370c9c1d1833a9cb71014020887f1281346e202835b1a36396a7fec4050082346c3d04ed79dae101276fcedf0809) (q (ReplayFast.packedGroup 6 0x3cce7998b7ca61b4b4c924920d25f94c2e2c385e7072a3ca2984cccf1e223d6c3f38bcb1e7d4c1e8f785b920a14c069818ccf1e0a3c442798baf1eee1c649805305a606293c5658b89171636c48dd91b91b0e13cc5d78f77012a29c438c90e324022f848755303999e3c1478885e7072a4c065f090051e294bfe6218b1b20363ed297ecc73199e3d6c7888f6b1e0a191c760cd251d8208aa97dd2d3249234ac5c59225243e48348cb87e71c9239fc5e58b711e7d4b8697092f9988631b46958e591e3e3dac77352e1979634ac6218f6b1dce46748848da725e61d8c3eb913b1f2e46ec1078f88a5e72dc475152f798e6358c2158efd18da38c46958c43199e3c4480d8f5b1f6a1f9c5658b1b23c608ac85f92f723c608ac6678f111eb62b2c6398d63085638c46ae8ee7254a369c5e692f123754bde884910b233a465c73f8ee7254a2f2c97b8b89170e39fc6678f111eb61f9c6208c3722ee4bcc77c52f78c664bdc97a8ef8a5ef32d46598c3713964bdc15a80d3225e3cb497052f7979631cc6b1842b196e32cc45b8ceb16e2344c68a8bab0a1a46e47b78e41135642ba97acb89170e310461b92f39d4a3ad41168d32a5e32f8494e8f149cff310473f8c3724073cec5a08b471696480a6aec7e71dfa310c6208cb91cfe30dc8ce8ff51c922e1c5c48f3b16e246a477c917713363bd48e78eb5045a3ffa8e7c00f24d946a65b88b89170e1f9c7ff822d049e4b6e6b992cea2ef272c97151e39fce4bb632392ed1f853c3679385e51df143e66398fe71a56310c6928c9f204e42fc11586471f864bb472d811922124b9e8ce8f6b1dcd4bb66958c431882333c73f8f111ed63d6c77387e7159646747fa8e4922122e1c79d8bcb16e23f2c5d58d14a5bb31ec63f8c73188631046678e7f10721c5c06b92dd200e3c4497692e725d6349481390bf0456191c7b58ee7233a3fd47248b871e762dc487c90071a4a333c7888f5b0fce38c465c8cb307ce243c78650f99a7643e46f88c73200e4bb497392eb1a4a409c85f822b0c8e3dac7738ff5188646747248ccf1e223d6c3f38e7f18822e1c79d8ca716e238c465c8cb325de3bbc64f88832532478c6fe8d130dc64aac8bb800ca3c731b461b8e5d1a26197c6758f0f23c6477c50f845d0f123bfc97192db0b020c648d491cf1ab943e687c90071a4a333c7888f5b0fce38c465c8cb308ae0c1478650f997c23bda786d299193e3bbc4cd9177a5c616048bb52e7999e3c447ad87e718e6358c7188c43188232e46598e7f14ee2c2c04e8be11dee4b9c7778e0113363c348c99027217e3ce411592e30c8e3dac773919d1fea39245c38f3b0b022dc48bb52e7999e3c4404e8ef71be23c54585811914ee3d6c6398d63085638c47938d6b217e3ce48c9822b0c8e3dac7738ff5194e4b9c6678f111eb6366c6fe8e530e32300c93352e79cba344c727865f19d61b448f191df23de3c8c77f92e30f4a4b9c96d8581235e124471e8fdf1c36016c87c5177a2ee3e3272ecca71be226443718fa71cba4aaa977cca71be214147868f751bfa344c37192aaa26f44dc77752eda00e31cc6958c43221246747738f6b0c8e08ac85f90271a4a4bac5f08c431a5644248ce8ee71ed6191c11590bf204e406c7da8c6d232e2c6c8858ccf1e2231cc6b1842b1dfa38c465c8cb325d23c9c777899b25ca3be41c886e1232644dc77b52eb998a497a972ce7f18822e1c79d92e525c54ba66678f111e2a310c6959109233a3b9c7b58647045642fc8138e7f20363ed458d910b188231b48cb8b871e763d6c5278c731ac610ac77e8e310bca03d450a89811df2464c77b92e525c6027c3d992e71bfa344c729899120ca38d41f58f76a5cf333c7888f5b149e4b6c4c88e4f0da2162c7bb52e5a17e2dc496f52e39e2e458c65a8cb3186e4b867dd8dc7a0b20cc46e352df999e3c447ad87e70b0245dc7b752dd98e6358c2158efd18da34ac5ab8c431e0a396c5f092dd25a649247aa8c731ac610ac77e8c6d1c623f9c5ab8c43197232cc77792df1dd248bc85f8b0b013a409c916913723254b7e7188cb319723bbc6398d2b1886349481390bf0456191c7b58ee7233a3fd472491091616027469d91371cfe2e1c6208f3b25a649247aa8fc10b0e1f9c5b88e6aa5bb327c08c922f221234948ce90271dce3fa685f8fe91ed5327e6b1842b1fce2d5c6b58f2724a3494469251379c023c328bbc50d179e3452786c3ff1e1a04cc8bb8f4b0a0a37e46208df125b60c644c88d130cbe478c64f9136a5b737c48328fa71a0a4b6632f8d129cb7195c9698cc51cb54b5e5e484850bb54b566958c8318863b9c785919d179212147239108a5a73f9c5ab8f191a86409c92852d1997232cc702907ca59f16c486b5137a26e47d66c091f4a59b47a4597909ca597373c6fc8c6111ca0ce48f491d51fa22cbc8b88821213949266678cc524914b265ef8ed6a58f25d46d391bb258b4294961d17b11914b0614f8cbea57f33a403e91a2a0cb32e465a9064a57b36ac8e552bba44a2e345c5920918da465a95ccd7521014ade5f08fb10cad4ad68038656a5672f245e692a51e154ac638c85e721dd4abe6fa8cbea55b4424555907aa55715dc8d752a998e231bc6e05209a2124822953ca0f197d4a966a88f6a9d8f340c68590ac9a63343c68390aca0ab36041df82bf20a9) (ReplayFast.packedGroup 6 0x3d6c16d8be1197232dc65988191df24b8c897899b116e3bd46758d751f32394a99bcccf1e0a3c447ad8acb0fce2f8478a933116364cdc8858da71d814ce68138ccf1e0a3c447ad8acb04b633dc6b1842b17c23c549988b1b0a4e159c2108ef723263c9c6d49247179639fc724910b232e250c6ba9046a48f36a47cb91bb1c9e008c7d84ec1979a4cd299bce7f17962dc479f52dd9886467499b92dc9b8f34947b59341a04e191c85f822aa5bb392473f52ff9df208aa897ccb5196630dc897534398e63f9c69593431e0a4bfc9a192dd2682128c33b8e5aa5ff4bfc6e380d71f86487c760534398e64b747f39007268631cc96e8d2b18864d042518339248e08ac3238f6b1dce46748848da70cee4bc29a1d2ff1b8e128c06b8fc3045642fc8138d250cee4baa923d007217e409c692867725d54bfe6218e49233a3b9c7188ccf18e631b463f8c7b25fe406c9528fb510721c5c8cb910b17163dac323822b217e409c6928f0517c24bac78881191616027489b8ef69b8f4b740d08e7ea25f0ad489780d2a26f31cc6b1842b197232cc8138f27226e464a9a0cbe126822f346678c732662392463691971716310c8ce8ee71ed6191c11590bf204e34947828f111e2a4c3456592dd1b8e4bac0da80cd237246ec2ee84f31b1643bc8024dc7999e31cc9988e4918da465c5c58c43233a3b9c7b58647045642fc8138d251e0a3c4478a930d15962c6c555910b1b4e4a748dd512fa25e3cb46e3905ea68339fc96992491eaa3f9c5ab9341217e409c6398d6308563bf463f8e7f17964b4c92492dd1c5238c45ab8cb91966491c73f92dd1e0a4d0c6678f111eb642fc6398d6308563bf463f8c6d1cfe2f2c99892dd1c5238c46958cb919662aac99c8ccf1e223d6c5658f151796369c94e91baa67344248cb829d1df24b8c4cd8eef26723c9a9a1ca0d25d5491e9998d25241e48347738acb1ed6191c92390bf204e4ccc96e8aab141a396a923d2471b4e46ec72081b51cb60e2477c92e3133618cc77790af193e243c8c9840f02523dba9a0c22b1dd2191c9a092dd199e3c147888f6b1eb63b9c99b8aab141a4baa9a0d341199e3c447b58f5b1dce4cfc7fa53419ed63b9c621919d1fea31cc6928c7f1cfe4b747148e311a5632e4659829d141a04a499f92991cb63e342c38aab22124b8c4cd86331dde35ac182890f1f8234ec780840f215d4cfe56587e717962dc48428bab265a46c45ea933d9b12435a99dc9ab1a254ce63f38b71210a4cb45ea926ca66f2b2c3f38bcb1a56310c8ce8ff522123f2c5d58b7121094cd694e91baa667401c67b8d24a60b2f2c98253319886406c7da532fa17e3494813532d96d2310461b8b87045a3ad2995c58b07d626149154d339a662edc7ff5329a5a649246678f5b241a3c447b58f050c8e08ac85f90271a4a33c467a8f92a64f2ffc270532589524c8e6de90eea60335cc127531d99ea33c478a92e59e1a394a976cf691f823c366058e4ea6232f242ed4e8389e63a0a87cce4f1c954bee4438e83175e3dda96ecc7318fe4b7497d84a306724c7c77392a5261a293c87c8ee7179a4c8287ccf051cb643e485f90271a4a2f645eb88871eed43e611586471ed54bee96e8c731fce34ac66792fb155643e4621901b1f6a31b4639919d1dce4a948cb8b8b1ed64bf4323822b217e409c69292eb179a4c1287cce491cfe43e4969924917964c445b89308a6232f8472d8f5516e24c447fa931526161f9c79f50f99f864a9490f822b1dce42fc7fa90271a4a3c147888f5b0fce2f3c98b52fba5ba31b497d92dd18fa31fc6398fe7188643e497b8f0517c2349481390bf0456191c7e192e11cfe4b9c72450f9a5ba31cc6b1842b18fe31b47188fe7197232cc827812d0bfa39a477790f91e0a4bac786811914ee3bd411592ec9e1b310c80d8fb5163631cc6b1842b1dfa31b47188d2b2212442c8ce91971dce3dac323822b217e4b94786532198e6401c7b58647045642fc8138d2525d64c0c9868acb1886406c7da8c6d1a5646ec6d39109260a465a98fcfe71a56310c907919d1fea442498f920f1ac610ac77e8e311fce333c08c8a77013a4c8498e92991df23c141158f111f863d6c6d393031596293c98091bca6434b4c9248fe7190632e465993211fce333c7888f5b15964c8c6678f111eb605a46b1842b1dfa320c65a8cb9196642fc77c90271e4e3494777899b1e2e4c9428b874320b238e47238f0b260a4a92992c53d1f754c8e1158fc31b4e221c8dd53219e0a2f846928c9f25323d548138eef217e266c1158f170c8e3f0c7b58da726324c6c71c8e471e16261c7e088870b0e2b2c8dd531fa5d6349481390bf04563f0c6d392f1999e396c7888f5b15962f3497891baa63b358c2158fe7199e32e4659931d1e0a3c445f08ef7263e4c6c1a08e691dde3c9c85f822b179a3f0a98ed20f1fce320c65a8cb91966349464f90271dde42fc4cd822b1e2e191c7e18f6b178a3c2c29e931ca63f320c4c392b2a63b1d0c82f531b996a32cc831851720b14c660b48edd261623248dd531796e23a8a98acb8916e22f2c6d8931517122e1c5b88bcb1b622eac5d6822d2372093c0af834b227635f48f98bbf0dde4c4a98acd150ec61f5c57b9145227602bc805d1bb2016361c5389286a62729c47bb531197963b9c98687e71e7d4c3e5ec8bd71eed))))) (q (q (q (ReplayFast.packedGroup 6 0x3be46318871117e4b7c73a52f39e0a310c773919d1c924bcc73f535988b2159468953579bda3fb2979cee7188634ac72c8c6d1e3e333c7888f5b0fce2f3c0d092f299e33dac323822b217e409c6928cf119ea43e2977ce290ede412c4378f6ea6a3162c1f59004a66b369c99a4baf98e64942986d2b120094ce62c2904b1752405296ecb89170e4b7480a8d732671478e5c48b8704b64d249a6824ea63b4c746e3534397122e1c9a4824f1ae64a22970d19d22114c86990867725c14946393842b1fce2d5c7c68f6f24a14b8699092e118e64d0c8f18ee7261a293c9968d25204e42fc11586471ed5478e5f0932125c2478c06b935306724d0c4438d2b188646748848da71fea483c7358baf237646f48258bb909e62e9c09186ef111e3e248bd871926a23ab2735c15f22761bbc8258d410da24b0e38c8f88a67f2f3444391baa6434b848f180d726a60ce42518d2b1886396c9999027217e08ac3238f6b1dce46748848da725e14b868f184a325d619dc9704baf9a56310c8ce8ff522122ebc6d391bc9ce739cc855512f816a42a2970d1e301ae4b8478291e3094644bc9528bcd264144be8f184a325d64b846678f051e223d6c527825b17c23c549a18d2b18863b9c8ce8ff522124b8c897904517524052897cf0517c2333c7888f150e323ec42c58e4ea5c30ce48f152e3a096350436892e2a3c731b48f153098a463de28f1d1e31d8239fc98492e123c63b0473f9309141a2dc489793451cb64b4c9248be11eaa4ca412d87e717964d0c9988d2b18e62aac8d4919725f24424323822b217e409c6928b8d171e4214944901516b64c02897cbcb16e23b049a18d2b1886333c773919d1fea44bc773933f1fe944be7ad8f111cb62aac884912f1b4e2eac5d291b125864052897d0851f5a018c5d3917b20294b869a98a0d16e24d0c6958c43199e20e438b8e5b1e224ccc7ad902704b642fc11586471ed63b9c8ce8ff522122e1c5c49015039a093c6b98b2521ad46a663991a8a6134c2485f822b0c8e3dac969924923c63b0473f92e1261242fc5f08f5518e62d5c7f38ee9225e2dc49a18d2b18863b9c8ce8ff518fe31ec38b8b87171244246ae85871cd61d8c57b8063228a45ec0579015175207344a190452096093c69d87190a4635cc8878e4b1f12327c2d88a1725a24a647e0866325dd4c268f18ec11cfe4b84897934325a64924813935517c23b9c7aa9329149e4cb46398d24a65b2f645eb9044a25f44bc99988391cb544be81390bf0456191c89788391cb535763f3825b1ab944be9a18d2b1886333c7888f5b0fce096c7b58ee7233a3fd438b912ea5c3478c7608e7f16e24d0c96992491fce2d5c9a98bcb25c24cb4969924917c23d549aa8ee72652293c91e8c731a494cb681390bf1dd22f847aa932d1dce4ca43f38f3ea5c3478c7608e7f16e2478c7608e7f17964b4c92492e11dce2f847aa93290fce3cfa970d1e31d8239fc9078c731a4a409c85f822b0c8e4b849848e7ea5c32f8472d8aab25c14cb696992491eaa3fd4996930b26294cb65c48bcb1b622dc43f38a4f1a2a2eb49969315208a35f41ca85e714e243b48fd90e2a6ab483c6398d24a6a73f9c6958fc3243e08ac85f902718e634929a2d33326823daa760d331188639248ce8c7318da3b9c8cb91a99716371a96ecdab20913df62108f269cbf46bc72f92c0a3c731b48f192eb1efa283463d8c7f25ba4d0c9988b1b188639fc724919d232e3b9c952871722163c146218e7f1c9246747738f6b0c8e08ac67b8d6308563bf423a8ef91e0a2f846218e7f1c9246747738f6b0c8e08ac85f902717122e1c6678f111eb6096c67b8d6326622c6c6208c37202a07344a18d11232635cc5b9904921ae36bc0078ef70ea644da7becc7b18fe478c97592dd1e0a4d0c9988b1b18863df4724919d232e3b9c9528717221646a47828ee71ed6191c11590bf19ee358c2158efd199e3c447ad934f1df23b045c48b87199e3c147888f5b149e096c5f093311636310461b9015175207344a190451a22148c6b9913726893df673f8f05199e3c447ad87e716e22f3c79f4f339e663df26a6cd4d21054d466ca9046a68b4d148244ec1a04e333c7828f111eb6293c5f08f1519ee358c760534f97122e1c12d93311636310461b93491a224d366b9934b96e64b3a9a4c1cd20294d1e6758e52a68b36bc77b4ec19d821b4426b8e4f23263ec43a987191dee2c346a04ec1999e3c147888f5b149e33dc6b1842b17c23c54822904b0e32148c7d88f271c9e188450b8ef6a25f44246aecd33174a40528d4cccf1e223d6c3f38bcf262d478e96e91e3188620e49528ee7233a39240d08e7ea3c74b747828cf71ac610ac77e8ccf1e223d6c12d8be1268634ac6218c7f155620e48f192a504563b9c85f919d1fea409c72491091cfe46a46ae93371df14ce60e6824ea66f10842b385271e4e464c77b8d75128636bc82352dd98da4b7497593430cee4bac9818ccf1e0a3c447ad8a4f17c23c549988d4120964cdc73f8e49232e1b44971ce4f0e323ec299bd303199e3c147888f5b15962f8478a8bcb237230bc72792711f614b767828cf71ac610ac77e8ccf1e223d6c9a19331163631fc63e8aab25ba3b9c7b58647045642fc99b81a11cfe442c971933910323be2971c203164a38a47828cf71ac610ac77e8ccf1e22) (ReplayFast.packedGroup 6 0x3ce4115853d0c8e3f1c7b58361269d4d7685f8c5f1dfa38c49c68f270bca4d7429e8ef8a70b42fc7ad8cb91c621b844c08f271dea38cc36a8e5317fa4e129cacd65246d41966318cb91966299c9b785051ddd4ba69908c631c624e349ad8ccf1e0a3c447ad8a4f19ee358c2158be1204e3c9c07a8a1502324ba47bb91931b9238d48f49065089e264468953919a5629dc2f2939122114e4e5868a1720094e1e45e8f269fd738147f586d522c2477a7facdfd23dd308e9ad8be1199e3c147888f151eb6459c7d88e4f142e31b45278cf71ac610ac99093311a56308c7bb809d13021b447fa91971dce44247b58dc91a7a191c3d2822b1cd242fc9c38f26a7233d5c793538f9c66148c8f48dcd1e4d4e366e68a672712491a9c5cf0f23b14e2683d8504a6bb317c6958c43186e179408c8ef926ba44229c3d35b1e0a33dc6b1842b1dfa333c7888f5b149e2f8478a8cb919663d5c77b91671f62394c7278e0520ee38c44dd8c2308ea3be265ece6f23b14c0e9ad8ccf1e0a3c447ad8acb260646e28b3c71918062c349c25247997232cc6e68e0120ed4d6e5c9935aa6eb4dd478a53859b6a43ba98dcdb526354d3e77392e0a6eb0c1c14192e4a6b74d6c9758ccf1e0a3c447ad8acb17c23c549ba8f0126b23bdc9b092a526b23f9c7828be1199e3c4478a8f5b15963c0477b93611f8608ac85f887106a231b467b8d6308563bf412d93211a5639646218cb719663b9c8ce8f1f269e0ad473d8d131ca64e149be8e311e4e108411f8ef923c644229c2cf0519ee358c2158ccf1e223d6c5f08fb11a0a4df478d8f26a6eb4d6c62f8c6d25d63c1467b8d630856333c7888f5b17c24c846658cb7196630dc9ba8f6b0c8e08ac85f835110e24e1492392a5195e399c9b790ad056a001c2758e7b116e344c7298c991a623b1c68491ad001a1e945958fdd22ce45a48f491531d8a351c6ed8de11ba637346e491d31e4e42249be88051dee4e0465e5385a5d621c41a88bff1e0a2f847b58647045642fc62f8cf71ac610ac6678f111e2a3d6c65b8cb31cea41ac6f08dcd0c663ee479391611ca622dc6de84a9193a43bc97a929d25494e0e7c18cbea69f317c83d8d7b1b9a37247939109060a4d3a9c0c4c320a5491e5ff8f0519ee358c2158efd199e3c447ad8acb17c23c5494e8bcd248e3bdc2938ef926ff20649b2537d9b722ffc254931b8ef643ba99bca411f3144de73a906b1bc24dee1298eff1f4d4cd65209034a6eb4d6c62f8c6d25d6333c7828f111eb62b2c12d8be11e2a4c846958e591fce320c6218cb719663b9c8ce8f1f26ea442499a835110e232a49bd935b19524bac43883511a56310c773919d26ea44247828ccf18da396478f8c5f19ee358c2158efd1e223d6c12d8be1264242fc81391371df24cdc6218c5f199e3c147888f5b02d2320c61b92f520d63a4c31987431e2e3c2c959937926354dee1158fc326de399c97a82b50f36001c8568e311cf622dc27592dd1a2632647858d311d8e34246f691ad001a1e947ee916923d2351c4028de11b9a1d0c261905321614de671c8e46a6ef264483253759e0a333c5ff8c5f25d63c447ad895117c24c846418cb7196637241a888711cea47a483d833d165e1e9415a8ef71cf622dc7298c9d0ef636d46a38d3d21de23941018f0b25664dce06185daa6bf3424838535d86c23a4a9b8d0551bc54bd6733906aa26f33dc6b1842b199e3c447ad932123c638c44418f2725e737340848e74a6b74bac9ad92f3199e3c147888f5b15962f8478a913726b24cd495251379e0a4bcc6678f111eb61f9c89b8b71179e068479f535ba5d64bcc6678f051e223d6c5658be11e2a4d6c7808ef726b24d84952535b999e3c1478892eb25e63dac323822b26b63d6c3f392f526e22ffc6318be1199e3c147888cf71ac610ac7b58647045642fc9ae8c6d1eb62b2c78a932126622c6c724910b232e37248f491d520f61e948b0850526be3c1467b8d6308563bf46678f111eb6254480d8cb7196634f464e8cab116e3bb471489cb25ae3be29afd2a5179a491c8dd91b91dee362c2798f571c9e4d7c79353719cfe2dc45e781a11e7d4dae9b58f14a6df3dd483d8ddb1fd94db66538feca6d711642b292e4a69f36bc82452f796e20a7479f513798da38447828be11ed6191c11590bf204e33dc6b1842b1dfa333c7888f5b04b64c849988e7f1c92465c438913710e2318c9988c6d1cfe39248cb8e11217e3c1467b8d6308563bf46678f111eb638a44e58ef925ee4d3a89bd13710e2318c9988c6d1cfe39248cb8e11199e3c147888f5b269e206497b51379df24cdc8bbd1770c6641aa99acbcd26694bde89b92f6a66f38c499b5137a66231b473f8e49232e3c1467b8d630856333c7888f5b17c24d3c718888307ce115c7938ef71b9a042489b53698cfe4d9e3bd9004a6cb333c7828f111eb625440888beb0bb54d8e5ff8ccf1e0a3c447ad895102222fac2ed5361979a491a9afcfb1095243ba9aecf5b1c660bd40848e531e4e300c991535b9e0a4bac9798ccf1e223d6c3f3935b16e22f3c0d08f3ea6b739047828be1199e3c4478a932126622c6c73f910b1b924a749528c6310e247a43d28ca71a794b7e8b091d4a5eb31b485f8cf71ac610ac77e8ccf1e223d6c3f393211a563964621919d1e3e39248848e7f1b922dc45e781a125ea)) (q (ReplayFast.packedGroup 6 0x161c90692fd1bc237347738fb9193e467472591091b7a083c8888da70a6e4de29d0cbcd17fe4b4c9248f551a56310c9d093991a56310c97c816927324c846418edb1846396c9789333268a36746d2902720ca3c2c85f9392a5f34d0c97c53a1a41a4bf4773919d2742333c7ad8f111cb60d44438858718c62f345ff8c7327324c8465b8cb31b924e3c8ea8e751f82458411f8da9023a39ec64f91bb249e12a472553a1a212369c9bc815f069644bc8c5811117d6176a9cfd39926a62f345ff8ec118da36c496992491a5639646218e7f16e24c343f387630fae2bdc90692fd22763b9c78f8b89225e46ec8f98d87204533c6639939925a649249068d25204e42fc1158647188634ac97e8ee7233a4c846418edb26f236746d28da71d623c2c884829f261f23947e8539d8cee221c5e68bff25a649247aa93991596293c4a891bb237204446c58c2d25624e74773930f19e14e765ff8bcd110e2b2c8dd8d8b256219dc4a88111237230b46c38a4f1b6234ac72c8c43241e3c7c8768b8925f647ec04a90e2a62b19dc4438bff18da4b4c9248d2b1cb2310c5b892e9241a4bf477393151e3d4ba65e68db10fce2b2c4a88d15237646e40888b691b0e36745d58c2d21c6470c8f88a0896af4e646958c4325f14de62c38bcd23763e5c1078f28a5f3396c97893451b4e4d3a9a1cacb02d2096c6318bcd25a649247aa901b18da4e6499093311a5621c41a88ca926863b9c8d4919725f244243238da7045646ec7cb90bf041e04748138cf124564de45eb8bdb05b6131412d8c7327321c9c9908b571ec2390c97492f32736327a9bccfe70a4e3f1c8358e750e86094c6ed8de11dda3bfc9bc9050a737220c5208ed2a5d338c447890150f46464a9a1cbcd18da34ac72c8c43241e467478f91092686369c8dd8f97041e047491553478e863f1a971c35110e2318c65b8cb323d247543ee9161267742b473d933aa7273f44115864725df0a7c7584c239b9203c46318c7327324c845ab8cb7196621c41a891e923aa39d43ee91611c6222fc11f8373215a39ec7f38c9f1a2629044d59251206649b413589db1c8634ea897c20f12263e22986c1a116e23cfa9aed1a91e3d4e369c68c9e9fcf1c9c2158efd1fce2d5c77c8ee9253142367088c6318e64e647288d251eb60b6c9908d8b1b1236a48468ef7193e35bc9c651379e2a0e542f39232a68721c41a88c5f18e64e649908d2b199e4e3c8848da726864e3473a906b193e376c6f08d7b138e44dc8248fb919f226444878d3aa68738c49a1538f9b920cf473a501d978a36947cb5065990623947858bc51b4a2fc2981c87118c639d29adcddb23d14c1614a8feea733333c7828f1117c24e649828fdf1dee4d6c7ad89511e2a19dc8b38fb11db2393a7efcf150dc6197c97252d98dc64b62982d35b0cee4c149ad86771fbe3b9c98192a49fbf4e64720935b199e3c147888f5b12a2310c8ce8e491cfe28345ff8bcf02222fac2ed5399a6b619dc9cc8c6126b6333c7828f111eb6293c67b8d6308562f8478a9321196e32cc9828caf1fbe3b9c7b58647045642fc9a890651e0a2f849ad8ccf1e223c549a88fdf1dce3dac323822b217e4e649828caf18da31847ad8a4f19ee358c2159321266232d465b8df11fda00343d2901d271e35047bb935d1c6a465c986876f225d4c367b7938f2619419677b916720ca308c7d88e531c66393c675936f25de0ad445b4fdfa7324c146578c6d18c24d6c6678f051e223d6c5278cf71ac610ac5f08f15264234ac72c8c43196e32cc8ce8f1f1fbe4e649828caf26b6333c7828f111eb6293c67b8d6308562f8478a9321272641949714fdf9dee37c47f6800d0f4a3f748b0935117fe4b8c718938d263e428405a8fdf1c661c649a34fdfa6a2293c7bb86d105e6393c7ef92e91f614d1e9a388b6a5d336f4933530d85e63dda98fcc610ca214f48f48dc9221229dc08c928aa60b333c7828f111eb62b2c5f08f15260a3bdc98f8ee726c24a9298fcccf1e0a3c445f08f5b26b64c1477b91671ca6113c78a939318da318471b8a4f19ee358c21593211a5639647f38c431e3e4b8c98f93031b923f0c83d822b0a0a4e12982d3051dce4c0c952530598da4d6c6678f051e223d6c5278cf71ac610ac5f08f15264234ac72c8fe71886467478f935126064b8c7e1822b19524d729cccf05199e2f849ad8f111e2a3d6c4a89399260a318c7828be126b6333c7888f1526a23d6c5278cf71ac610ac9908df1261a3b9c7b58ca70c8e3fb411587a5165642fc9c78f2325d23502986cc6d1e0a333c7888f5b0fce34ac72c8c43233a3c7c7248e7f179e4c5a9cccef722ce3ec476c8e4ea60b31b47828ccf26062f849ad8f111e2a4d4467b8d6308563bf47ad8a4f1a5639646219305254a08ac77390bf233a3c7c9cc92e31dee0274370898122ce442477c8f271e9a394a981cbff1e0a2f849ad8ccf1e223c549a88f5b12a22b2c5e69303237604446c58c2d26194e666318c6d1e0a2f849ad8ccf1e223c549a88f5b149e1f9c67b8d6308564c846958e591886467478f8e4925c639fc7188b71179e4e3468a8f27175a148c7bb53978daa4b42982cc6d26b6333c7828f111eb634ac72c8fe71886191c7e18f6b1dce467478f8e49260a39fa76ad0ab1daa3fb2832cc5f1a56310c718809d0dc226048328f27217e) (q (ReplayFast.packedGroup 6 0x4649c68fbaa3c732dc659844f19d622da96fc11117d6176a9c5d39f26423fb48d68ddb1bba15dc689844f19d64e2a611cdab179212148db53b9a73231cc9cf93211a564ee45ff901b195e372469e92cb1c82308a9dcd10914ee4cb46929027217e08ac3238f6aa60b379498253a398be31cc9cc93211b920d848f48fe71c66299c9d19044a75f4e649d78d2aa5d3310c773919d18be31cc12d939f195e4e646958c83197232cc9748f0b27724b6496f910923c64b747f38e3102323eec64f899b14ce3bba9dccc73273e4e649908d2b1a7a46b4884857725ba344c08c8ceb1fd6327a96fd39f264232dc6598dc91bde3ef46898cfd19fe4b7c45b52e9a73e32bc6589399264234ac6218ded1fda3fbc7de8fd7275f23943a193aea72f310c773919d2726317c6398a4f273e32bc9cc93211a5619443b7853d175e3f9c17991e3221237246f791e920f61e942828d3d1f7a3904689904b272e4e8a9d7d10923c63f9a980d0151b420ecc9809048a3c729dc8f152519b5646d265dd06b197642b29d6cbc9018646da9dbc36111ca3f9c611d2d71dd94d569c9939926aa3b9c9a28e5b273e4d6499893992352465c62f8b9304b632bc9908d2b196e32cc61b835110e2308c97a936f1cce42b48848e31056a13ac73d8d131a6234248d687a5165647a48a98ec51bb635ec6e991d3209242268448da11abd4d569cc8d2b1cb2310c907919d1e3e4d5481390bf0456191c9cc91a917122e1c9c98c7304b64e7c9908d2b199e4edc00687a51eea3f747348539275a317c63980f1273e32bc9cc9321190637248f48a670ca2327c8508d47016a0d8447292511fce3c2c2428a41275e2e029d6d109275a3c4472d835126b221c483590ad1c6213ac97453b7a73e4e4c6579321199e4edc9cc91a912a205a412d8d2b19064ee49cf9393195e4c846418dc91bde34f47de8e4125b2344c77b8cfd19fe4b2c5ff93111e154ee688493b9273e4e4c6578cb127324c846418edb188637b47f78fed1f7a3acc7eb92d90b5a1d0c77b939d20294ee69da8f0aa76f3c4472d9359235a3fb42bb93b6a75b3f749cc91a92726317c0b4939f195e4c8464193ad1fce14f46a38743276a3c2a9dbcddd1f72344a9dacdab17922fc29d9c87125e94c460619310a7634bcc64f53af93b649b412753ad98e64e648f18e3108ae220c77b9247a48e327a9d3cdad104e46da9c9d39927264e9c7608a0d1cfd4e9e63693a6a74b40cc1358d3aa74f4e647608e7f27264b4c9248f551a56396462193a727323b049d28e7ea74f48349948ee71e3e2f3c5ff93a70ec61f5c89f93a90bb62fac08853aba3d21ed290ad21324294ea62c583eb1f114e9e5e79316a74b1f9c5b88bcf1e7d4e8e2f28c9e9a671b8450b904aa62b31cc98a5393a7264e6476081a11cfd3eee65a8ccb1966331478b916f20b23eec198909aa5fb1594883539398da4e4a927c4590aca3e4a9c9d3991d8239fc9c9924f27323b0473f92d324923d549cf8d2b1cb2310c97e93291dce3c7c9ac8d330fae2f3c5ff913f0bb62fac088524f9cb62dc46678f111eb61f9c5e78f3ea72731b49c94c59934e093a9c9d39327323b040d08e7ea11b47a41a05393a7323b0473f8d2b1cb2310c667939327323b0473f8e4125a649247aa8d2b1cb2310c97e920d26523b9c78f8d3315ee018c8bd908d18b14e4e72d8f11268a3d6c77387e71e3e2f3c98b50658ef6394a999c87118c62e4c720939f264232dc659936f25ea0ad429388b71f8233ac3bd8e4aa11b2dc44388c6318863b9c8ce939f2732272c7f38ca718e64e7c9908d2b26de141484691091b924be665e8d3ca5fb1f9c9cc8ec11cfe2f3c5b88f3e9a6731cc9cc8ec11cfe31649cc89031a6531664388c6317264e7c9908cb7196630dc653936f1cce0ad445b90ad193233ac689857713563b1c8d6800d22ca45a462c809a9a6749442868d32a11b4e6465c8cb3211a327c7778e31050e4ba69749014a11b2e245c38a411aea220c8879349049d4b8e6c38d8521c54d0e6de9110a6473d6c9918e52a74347e48a15361980643da5abc7431fcd4bc66d391b099e331e4678530d9b22450a678d20f1b8d398e73191a6a73b115c7f35315971a371a65dc4eb19754ba64a18d3a9e53161c10789131e514e7e9cc9353273e39049748be10cee2f345ff93991d8231b496992491eaa4c5473f939d19e20d2c8c5811117d6176a958cc0325614ba69cf939926a64c846418c43186e4ba462f8be1261a38a440c8fe725e24e649a9939f25d22f8498688191fce31cc4c792511c524c847808c5f188632d46658cb7196630dc6628ca9016a42843d680131ce23cb48ac90a9024a3a4c82c874321354bc672d92f116ae4d149b08da506c21c7c7858cad1d254c3696992491eaa2f345ff8e41261a33c41a5918b02222fac2ed530d979a2ffc720895102222fac2ed5361999e3c447ad8f151dee2b2c9b052e9a7324d4c9cf8bcd17fe390476092d32492333c73f8b7103424ba42c38f5b1e222f8472d8f551e023f049868da90fae44ec9bc539f97c24e647608c6d26a64b4c9248f5517fe2f349cf88870cee4c5473f939d19e20d2c8c5811117d6176a9cfd39926a62ffc96992491eaa31cc9908d2b18864e7c9d0898f1032080c592925126864c846678dc925c6396c978908d1e214d0e5ab934325c6) (ReplayFast.packedGroup 6 0x191c6e4822b217e3a4c7828be1188639fc724919d1dce3dac323822b217e318c6e48cf71ac610ac6678f111eb64d547098e3710e2475c83d8f4b056a4c7c79393851e0a310c73f8e49233a3b9c7b58647045642fc67b8d6308564cc48cb8dc918c64d54709887123ae3d2c98f8f27173e2e8c5c48b871c52272c4818f0519ee358c2158efd188639fc724919d1dce3dac323822b1df2290485f8f6f199e3c447ad885501e24cc458d8c41186e49b468889db205e2e042d48a3926c54e168f18e5326fa3bdc9ba938e9d274bac17c92a51bde2ffc9a88ca71d2638cc2278a6726463c9a749cbe11e0a333c7888f1526a219dc85f8c631eb6293c67b8d6308564d5470991e923ae1e947a58fed1f7a4b646898ef71d264e1482153b7a6aa34ac72c8c43233a3c7c72485d91cfd391e6d68ef6a0b3465c8d48ee6a5bb29042f290349d2738cc29192d11e4d4e2e60091e6a63f32e46598109047e3bba9aacbe118da4d5296ace6f23594c866f78d691f423e6a89eca7722794e668c0907ea73f23945be53939eea47829aad3550cee4e4c62f93551c524e7c65792d324923d549cc93211a5639646218ccf196e32cc96a939318be4d54714939f195e4e64990931f1dce4d1472d9359131e2ebc9c5800d1fba02d4850531f82d2096c9c98c5f26aa38a49cf8caf27324c846958e591906310c65a8cb3233a3c7c8d488191fce4c7c8848e93001a3f7478b8d470e863c2c96e8e3120b238e45e48e469d274e647f391a904b64e4c9cf8caf2642320c6218e931c624b747858ded276e3fb2749d39f272632bc9cc8fe7235205a462f93211906310c61b8e930e864ed478552d58b0e3d6c9948f111dce396c8ce8f1f26b24b5473e9109131e4ec45d78fed001a3dd443891610a724cea6e3cc73171e371a96ad39910323f9a98fcc5f273e32bc9908dc91bde0d8473e8d4726b24b6459781f723d239bc8bc931e9cfb32bc69e83611cf94d569cf9393195e4b4c9248f5527324c846958e591906310c9aa8587241a4ca4773919d1e3e317c96a930125aa4e4c96992491eaa4d549948ee7188634ac72c8f1f233a48349cc93a325aa4e4c96992491eaa4d549948ee7188634ac72c8f1f0a7a37249c98c5f27324c847f38d330f4a19448f453a3a2124e8c5c48b8714ee4ce29d1c53d1fcd4c06980910927462ffc612800d0f4a3f747348d470e863c2c5e4924725ba120c8a392e9275202bc8258d4118564b0a9d1cd2b18864b4c9248f5526523b9c8ce930122122e245c3920d27323f9c53b9338a48f38c49238fbaa5d3120c50c93a9227e0442612d39318be4e7c65792d324923d549908c83188630947e0809d27164edc7858bc901864b749748e46a76f32bc6588ded0e863fa67f78fbd1fad4ba68c286809e471c646da8b0d22214cce8c38680a60338dc9c98c5f273e32bc9cc9321188630dc6e48def17fe4c0496992491b924e4c62f8c731eaa4ca42c3939f195e4e649908c831a662b4c00687a51fba45848f48d471c6623947858bc923c6299c7258c9f07d636f499985daa6033f9c1b08e931a8e1c7c59781f723d239bc8bc8d3d263f3ef467f902aa667462c879524798e638c408c9246984b4e7c9908df125b23fb299ccad3227a23d4213917d2752451c4479338a27b40d481c85b111ba093a699d39f1bde161c9c98caf25a649247aa93211a7a3ef472092d91ebe3f043688d3315321b84377913d227e3f846128eaaa5ab4e4c96992491eaa4d549948ee718be2e4c6398c431a56396478f919d199e3d6c7888587273e32bc9cc93211906396c9ac92d506a24e4a96ad2d5273e333c7888e5b26b24e4c62f8caf2642372469e87a510e247a296ad10925aa4ec47f6800d1fba351c3a18f0b10e24ccc97a8e310a4e108496e8fc1193e2864061913d1d314b569699249273e3d549948ee726b248349cc8c731a4a409c85f822b0c8e310c6958e591e3e2e245c3939318be2e4c2c38caf264232dc6598c371fce4b547f6800d0f4a2cac7ba8fdd22c2458c8b491571dfe14e46a38dc310e239ec97a88b7215a47a4689931f193234246858de11a62414c2618804a6bf3eec9af8fa6a7634e7c9ac8c7327324c846418ded1be23c2c7e08bc90186391c89c8a1925ba38c418293b0a5ab34ac6218ee7233a44249cf8c831db637b46f88de525aa3f04758913908ae2864980531fa15a47a41188dcd21614ee63838ffaa5bf3c9c85f53979b66438a9aad01b2726317c9aa8951149e05a49cf8caf27324c849988d2b1cb2310c9cb91a9232e3c7c5ff92df27324e4c62f8c7312a2293c16d825b0e4e10ac9908d2b0ca214f44f68fe727721e948f48d7b1b9a372498f8c9f2212148c5208f791b16412296fd2df001a1e945958fdd22c23c8c8508d47016a2ebc8f18d1325d231cc52793991a5623943a191091fce29dc9968d25204e3fa2974ceed17924ba480d8c7327264b4c9248f5527324edc9d1932b17b238d44b48d3b00aa4dda974d1091b562fc296fcbff2036317c9cf8caf25be4e7c6578cb127324c846218ded1fda3fbc7de8fd71a261d0c67e8cff27723f9a96fceed17924e2c72092dea72f4e4c62f8c7326aa293c12d939f195e4e649908d2b1cb2320c6218c371dce467478f939725d200343d28fdd22c642846a380b5175e0bcc9d78f0b274644246e192dd1c62)))) (q (q (ReplayFast.packedGroup 6 0x106c7888e4d218a33bc6798c111e6d4fbe5888ea727db3afc8cf4ee38b0e3b8a9f0cca927c14fae43884a326b54f9e9f39216a7d3469c9f3c331197d4d6e6a38fc926b62cba9eec53d27b94f966318df9191633446478dcd14ce491c83d92e91f7a434a9f1d2f50e9e3f029f0c0d727b54f7e92a8be11eaa37e46488c8b191a469c7e487b518f6128c8819257023202746b58e011f814f766f687431f914f6e6488c8d186a0a546f293051656454c76293d99ab23bcc06391d2a52b108494a53d784ea37b479053d59b563a529e9d07512b241f29e8cda10b5a42929e7cc631b9a299c8f453cd92ea16b4962cda7258a46c29e5d05d115234ea9e4c169236d4f0e15d93c321392dfe5bf92c31d1a487476d91991cb14f1e63083510d26351a9e2cc6105764ef49e1cfdd1bde00347f753c19c96008c7e053bf970e4c029dec53d1a8d4eee67486c51a6d4e762f58c5320b94c468858d2d1ea24e3692c921d24b6442292cd2591a7d4ebe6ab8c5320bd4dde623906ea5872dfc11586471ed63b9c68e8f51242930ae6458cd1191e37bc6588dc918c61c5c9238fbd25d2434c83d804922694ba6631844f19d6451e65191d8a48f318c6458c8f196200343d29171009247a25a9c13905322d4a612c73f1ef94ab66bc92aca673329c6f782950e7e3fbc699cfa11d214e8e38b8c631b92329c6f78cb11b9e19e49da87b51cf23d1c80f91e91656113c7de90d0a0b308ac32390bd1c92496c7a88d531a3a3ed482c51eb9b0247aa9c2cc63155621c44e59384a25304e414c9128a6033a3476d9198a677396492cd2591ac14ec665289e70cf23a129dac9e71d093e167a38aab1b92318c43891d4a42b3a6c7d1526d9d1a395a9d2c3b921ad407e6728cdf22013ad657c8eb4a63f372c11f905aa55b0ee48874ed59dba018a5afc1ab1ebd316692a8cd11eb63c445f0925726163d527bec38d1de541860b490d7236e387c71c90609e0335e47805177a0e20cd48394b5b9eb60b6c6038f791b723bda9b1c32522512de666892571e223d6c0b4860b236d3c061dc910f02ca2fc273fd1b10f7646ca998c7f9195237cc7904d67a4ee3a7a80bc2390ff2405c6b3909c9d8349dc61c53b79d36486a921d2251716490a97ccdc918c64d54709887126b24be2749c44f23d14b4e9aa8e1325a649247498e11276e3b9c5f08f5526521f9c6398b9318c63b0474993b71dce2f847828f6b0c8e08ac85f8cf71ac610ac77e8ccf1e224b4c9248f5526521f9c70893551c264cc46318e7f1dce3c149aa8975173a043c9528f0125d539fe8cb8e491cfe27ac3278b7125d64a949b588711e022de45e781a126c634bc77c8b6916b6272c1279177239e3df2760d01b1d824d146e393151cfe27ac3278b711cb64d4c4389359179e06846978ca71cce4dbc15a8c5926aa2dc477392d324922f847aa93290fce2f3c0d08d2f0c9e4d4c9a289eb1cb603c40b48c2315a64b6c776824f1bda2d7c76a803d207131667f389cb22ee42b48f184211a26327c4d591cf18b22eba780cccf1dce2f84788936b10e2318c7b58647045642fc67b8d6308563bf496992491eaa4ca412d8f011c224d5470989cb22ee38c421085271e4e3bdc6ba8daf21013c0677c881926c73b9c5f08f6b0c8e08ac85f8cf71ac610ac80d92d324923d5499480f102d238449aa8e13186e388c6118eed1bda32ac7f6800d0f4a3d1c8b191e91b8a37345be8f271c724cd644193349d274d5470993311a5639646218e931d8239fc9b18e931d8239fc9988d2b1cb2310c7808e931d8239fc9aa84df26a62e2c5b88e131a56310c65b8cb3186e31cc8d48c6310e24d64773919d221237bc6e492ad23d20ad42828aa3032a1e9498f8fed193e2f0464e8cab116e38a44e589031fce407c5d78ea3148248dc0318e3106e645f49d24f01a32e3c7c8848ee725a649245f08f55265203c43f381a1179e2dc49aa8e1318e6371c98a8c6310e237248eb8f4b263e327c7808fe714822b4c697926d17022d7c1275363a6c62dc49aa8ccf10ee396c7888f5b0fce2f3c0d08ea2a6c7465c78f91091dce4d1472d83830ab64d4c6398c631b92406c5ff8bcf194e4d8c8f4844f14ce344c64f8b7126aa0e0c2ad935317fe329c5e78ee725a649245f08f55265203c43f38d2f1c12485456992dca42b3f9c6f793551c263ef45958d6522a600348b4901b1dce4b4c9248be11eaa4ca44a881690aee4854776803f236e472427092e31c2a38ec7c25365801e49b290acdef26aa384c9988d2b186e2b6c90a53638f4a1ed46f78ee725a649245f08f55265225449aa8e131a7a39042ed8e3915a600fc7f38eed15b62df276acee725a649245f08f55265225443f381a1179e2ffc5b893551c2632d465b8ad31a5e4b3c27085db1c12093c71d8e41134e2ebc65389031da93c069aa8e1310e2318c6e491d5139622fc9c28f011f753a4e9aa8ccf1e0a2f847888f151eb6254474993631d264cc46958e5918862ffc0d093651d263c1466781a1179e2dc47888f5b0fce3a8a9b2d1971e3e44247828be11dce2f3c6678f111e2a4d547098c6310e237248f487a526ca390494e92a5194e34f29b1d2eb07062ffc5e7935102222fac2ed53859c6e22fc6e48e749d273c1467b8d6308562f846678f111e2a4d549988b1b188639fc724910b233a465c7738ba31ed6) (q (ReplayFast.packedGroup 6 0x358463194291b92393416d8c3d1d5e39646b38d4b16e635f46a29013180e3a3476d8fa31c9a1f9c8038cf71a4a409c85f8c3d1d5e358472c8d671a962dcc5e381a11d45301e76087f9067250ac7658db1178a32a444992cd1c66299c6b5800f1af2301c7d88c031b7a497487191f903b950ae19c8dc9195e45d46024ee39bd23b8a602cdef1f7945d6631800d0f4a3f748f486511a8d4b2e636900719ee349481390bf0456191c7b58ee71a3a3d447468c3d1d5e3b6c6b08e591ace352c5b990131c9a2b2c3f38fa325962f046548ca7194a3b04765926d09be369479e52cba00e33dc6929027217e08ac3238f6b1dce34747a88e8d1db6358463194291b9237e47d18c3d1d5e39646b38d4b16e635f46a290131c9a1f9c9658c631b92401c67b8d25204e42fc61e8eaf1ace35146a58e4d22ea2dcc72681690fce50b486b8d891d2945d676087f911260ce49668a6726ca35aa965d26d1b9e19e49d18eeb1d961ed473c8db1203e441c675844f21924b2c5d98ec11796438c2ee8ea29e7b42145d591b09abb3134748539594ce4e5293bca6702aa4e52771c73f1d2139367268c0d1dc550a68038cf71a4a409c85f822b0c8e3abc61e942919e63dac7738d1d1ea23a3476d8d611cb234fc6b38d4b1e223d6c9a6929918da49daa17cc5114e949de12d9027217e30f47578d611cb2359c6a58d731a8a3d4480992771f46318ca17926d194a19e42ab8d5d1d82224c29e8fa91cc62cbc0098d991bda379c7968ecb1d923cf44ba85ad1c62411aa14d00719ee349481390bf0456191c7b58ee71a3a3d447468edb1ac234fca148c6d200e33dc6929027217e30f4757822b0c8e3dac7738d1d1ea23a3476d8d611cb2359c6a28d4b20263e8c8ba8acb269a4a64a17926d194a19e46ae8ec11126398c6f68de71d963b244ba8219179a4bc2a14d00719ee349481390bf187a3abc11586471ed63b9c68e8f511d1a3b6c6b08e591ace352c20d942919ca338466f8f55180a30246068e4d269a4a64636942aa51f2cbc73487ad224a3b8683e8ee120e935762ab934d04b61f9c6b98b730bb2435c9e88e1f164a3b246ae8fff1bce38c428691a71f1a4a3c75f85810962417aa17c25b0fce318c81390bf187a3abc6b38d4b1ae62dcc6a28f51202636ac9b290d71f9a35ac7188a671b9a50b47608ca91126192c29e8fa9259a004c06b8f2d1d962f14830542d978e2f528bacf9318323932874cee5078150ae81390bf187a3abc6b08e591ace35147a88fa31bf2318ca158c6302d21f9c81390bf187a3abc6b38d4b1ae62dcc6be8d451ea2404c6d590e926ca435c5da8db11ad62f548da8ecb14ce37347608e15194e035c8ec889322ea1152a15d26d1b9e329433c855722021ed42b188c727fa469c4028de7235550a63c98f10a12337b4753514186c232a475993c4a12f384c652924b12a249545f08f551e5633346468cc71c222b4c2ed8e41212e0474916833d2605425e7208e131826303c5c58b851f86425c7f6851b001a45047a3916f212232fc71f8f82a84f276c74b54259bf237246319146a6073724981542395b622fca05542190ee1ff4889541fa0363ed29eccd8d221d44868908f9d27b150766458c8f1bf6506e6759100a83337e46458c8f19d64ba48b88de123bd4ae644192b8a0d317546fc8dcd279e4bcc8ed92e90fba44b46829068a04b220c8125417987e31b490354159c163cac6688e130c9e27ac7e192651bda4a146e2800d25fb3fb47de92fc9b8b32347a393e71b8930966538def1d623acc9828dd396563594762906f1ba630927aecc151eba466a9fccd7927f1504e47c906ca8233c2ca07cdf3194a19e48d38f4711f248daa06ce31204e10ac1c885e523263c9c56a8dcb20d94ab6956816517e1502e63188712729502633c91a6a80f1c5c91b54058aa235a47d08d56a72b37249ca91d6a4831c9c2158efd244a31cc6924d679ace2d2c74f5225971648949058ee71ed6191c7818d2d248239228cacbdf1dbd3d762c38c13181e3d746769194a7af32a49eb540398e634945c58f6b28033b9c80453ff98e231bc6b38d44a7fb19e49f34f3d8aae3e7c79e9234997b35cc7f78cbd0f4a4fe4833d3cf1e4d3cd64838f3f208a451405753f9877240949fdd14d00f1421e85f902708563bf477c908708563bf477c90bf204e38c49fd919327f208343d291ad08b2159479a5087a1022ca48c9856727f708a430993faa013402472c53fb98ea22e49fd90870866295c404906920ce17547154f7d8aca4782780cdab18de4f3c9038f2716de3c027c0c46f194e3fbc5958ec5001a45a41da87a524363b6c85f90271e32430c7b993fb23264fe48408e0f16523ac47c08f7d19d6159426c8dd523dd4fee114861322554fe67188e6921fa42fc813842b23263cbc4878f270baa3bd27c0c46f080e0e348958f810a2a441a9fbcc63194e3fbc5958ec50f4a486c76d8c1519623c6486090c31ee621c44e591e91bbe374c80f919123364fdc71885672102464c7078b291efa3ac265ecc63204e3c6453b88831ee63c9c43888391f66373465e53f798c6304c607887110723db497a84591e6d4fd69db8c731a494fce53b9298a7e337ec67591709cc7318429e87431cc63ea26e2cc8d186a3d1c8b18dc5242d4f9e6f693e6a6c72c149b150c59cca417a726cf5b0b0e) (ReplayFast.packedGroup 6 0x3b9c78f8f7d1a7e37246318ca118c6191c7b5921b17163b9c78f8d3f1b9237e476d8b9716e635f48138f1902fe513478594071b9e19e46528fc31d0a36c45e587b5283650d45d9844f23d247b4a284ca19df2328414e8c631b9231bc6fc90271e32430c60a8c13181e2dcc8608bc727724e8476f94511e7e330c6e8919123363cdc2278e0323d2476483d91d70f4a14149ca8fc31b4a156c9568f73247e3c9a650cf0b1b9e37cc4f393a30cf232947e18e8517961ed47a3943511f2113c8f48e1315563dcca068f349ff7496485f902718e63492a0fd41f163548fe11f923ea72b37bc653930520aa3d928f6c7d717fe450aa26c17f18c637243238b73204e3c645e393a128a251348f6817f18c637246f793391d62367c9ea9394a3db3f0c8f68e29141a04a42ee8f731ede22fc438813923d20d0482f905d0d8a38e47fd8edea3db36945e390271e322dcca288f3f27aa156c7938f7327123774a2053d5a88a059474a53a1978e2dcc59f87630fae2bdc8f991392742443c6c48e94a74344e45b98d7d05fa4e848a1544fa7f23c9aa03d21b1e1619e465293b51e8e23e473c8b2b0f6a37cc6e7817f1b9231bc6fc8b8b172e1c5c9099407289e4f548f5871f23da432a9eacfed1a7a37b469f8f0b233151467098aab1e7e28347b9544d96e62c94a268e131e7d4e5679389bb272951368138f19001e0f3c7938edf1c0e4e22a27c17f1376503a7bed0bf204e3c64393842b1dfa2d0c78186471ed6430c90d8c151826303c5ee8bd717162e5c5b993f51ae6318c7be8c631ae62cfc85f90270e4e10ac77e8b431e06191ca0193ff1bf24fd478c944f1ae62dcc85f90271e322bdca269445221e2f045e38bcb1e4e387c1e78f0b1f863b7c9fe8e0719d25142a27d44f1ae62dcc8138f19178e445c70989eb1ee64f543278ca11f854f566b9910f02ca4f52a27cf0b28a632946e78d7327fa1ed41e0901f225a2f3c88b8e1313d6513c7b94f7d9df20a742d8910f230635c457b8ae30d7a157c8128bb91786300479391171dbe37345338e130c9e27ac6618e0720f6476c7e18f731efa44b2a29cfc30c9e2f2c88bcb73167a421479f8129164a471488b90d8a8a3009c9f6544f995637b467785651f7e00347f64ca1a04e3c6470f800f079e3c9c76f8dcd084204246618e0720ea1414099907b19f232842b28f0ea89b35cc5b990bf204e3c648608efd0fae2bdc89c9445221e3c9c70f85b1079e373477c8edf1986381ca2491911e16466c0138f37011a339c69b86c1026650caa25c5d91b622f2c75190850bba2eaca238fcaa89336ac5f85259987a3abca1b8d671a962cfc7609259286e30f47578d671a962d0c7a893b71a8a31cc6b7929928924e8c9368bc7289616c45b987d715ee44e48878d891d29512ea148fa31d1a3b6aa24d4431d954e866c28bf0982f009c86750db941a34527dfcf471f7e3a9c01391729d173fbc0068b2b1e8e3efc753802722bd510ea218bcb1b6216c414e93b716e635f459f8f3f0ec61f5c57b913b221e36248fc8f972286300c5f08f88a77316c45b98c01277135be61e8eaf286e359c6a58b431ea231cc9db8d2516e635bc6ee8def1d963a2c70990da9d174e246b5800f1af243649db8b41167e436c26f911c9adf30f475794371ace35146a58b431ea231cc6b78ecb2886436a9c4cc631b92299c9c48e8aa1b72f2c6d893b716e635f459f90db1b622dcc6be8b3f0ec61f5c57b913b23e6408c60182fd221e36247cb8be1182d436e79f9085164a1774a239215236236249d090daa42b2eac90a544782be0d2c8f98bbe9adf05fc71193b71a4a1c5c6b7944502ca1c5c0bf8dc927464ce49368ec91b3e3a526b7cc631add51165b9800f1af2443a8f6ccfb23d9510e26f8fa31d1a3b6aa20caab2881506e3da941b2869510645f940aa87f137c8d84d6f9ad635bc9ca543d8e2e37bc63185b1001e4a646b58d6f02fe4e52a1bd33b1ea241646965259967e2d0c7a8925928623b045a18f51286e3a3476d543b96e635f459f82fd17aa1f5c8fc9142a87316c46b8543796863d447758c3d1d5e50c46b38d45276e31cc7d1926d0bb219e465294371b9e318c6fc8d251ae62dcc57b8063221e45ec70f85b1001e4f4494c8d6b1d92155c5338dcd1bce469c3da90fd1cd2407c8838e05286550de5e792c4a86b1ed473c901f21a94b1665286790bb235cc5a18f5116e635f4a149317210a2f5494c85dd1c122eac5d290db1ae24b143408ecb27a242949fe8ec91b0a0f0414a91431dca2ecc13f5433a0ea41f43318f2e9dd74854965cbc71b5635cc5b985d9259636ac3eb91391d294b2e842942d174a35c434090a4a8632d0c7a8933a980f0bf48874c9784721544654806508de37cc99886791d02325c1e08ee52256342c32d51eda20e330c8f6542996e20a747514cf798da401c67b8d25204e42fc61e8eaf0456191c7b58ee71a3a3d447468edb1ac239646b38d45202650a46318c0724da50c48038cf71a4a409c85f822b0c8e4b2c7b58ee71a3a3d44603926d1d1a3b6c6b08fa31c9a2b2c3f38c3d1d5e39646b38d4b16e63514a148ca50cf24e8c7758ecb0782137c5e58ee524ba3e3414c893d14ea386c3b291b11b3a3b22a18cec106724cc292ec1290a1a3452603d00719ee349481390bf0456191c9658f6b1dce34747a88e8d1db6))) (q (ReplayFast.packedGroup 6 0x473c77c8f27279e1ed490a8f0b0aae329433c921728a548560b48bc72891449e5888a1d220951be5eb8bdb1c6226ec7698f26a17b409c85f8b43187a3abca188d671a8a1c9c2158efd1e06191c85e8fb5163631cca3793111b92449c62f87f9067232a4449909d259a1eb40098fdd089e3b948918d651dc648546e49456a42b46aca3090d0a24f409c85f8b431ea21c9c2158efd1e06191c85e8fb5163651bc9888dc91bf230f475794311ace35146398b3f24b23b046319127242a4edc6398b7302d250f49d1926d178e435c6c48bf0a42b3b2c90a926d1b9e329433c93b51d271ed47499434a42b05a475e512796863d446318df9187a3abca188d671a8a31cc5b98d7d24b22b2c3f38e130e2e3b2c6d88bcb224e49b46e78ca50cf24ed4a0d8bb321c60bf490a5459853a3cfa90acacb0fce421486b92151b1246c2893cda5210a48548d8546fa04e42fc5a18f51276e350c61e8eaf2862359c6a28c7316e62cfc92c825b19ee35cc9a6929928de3b0462f864b0a7a32a44498fa90f5a2cbc0098ee52246449c73c945901ae4f3c9b28d6aa8b33b2c6d39459204e42fc5a18ecb0a7a50c47a88ca9187a3abc6b38d450c96317c4498fa900263cb473c8b2f1bf2384c8ca926d0cf24c4c75b81af004e4412a2cd3cf28b235ac93686791dbe3adc9ad91ab035e009c4388a751df63b3c0c181192252383c82351959b4e35cc12d8bc5251238c4830546f9ae6409c85f8c3d1d5e50c46b38d4516863d445b987e7239e35ac86b946f1dd62c949e7926d0f6a32949fe8ecb0c9e2f2c79f546f9ae62dcc86b8e1f16863d446e68df9187a3abca188d671a8a31cc3f38e1318fe31f47758b2524da3cfc6e78ca517963b2c816d3fd0f6a50d487e8e691c0a3b8292cd2592482409c85f8c3d1d5e50dca2dcd671a9539867308feea42332a413a86791bda484292cc72708563bf45a18f030c8e2cfc92c945b217e409c78c940321824fd49ff902d17c23184a378b8b181e304c8ca8f6b23223b9c8cd8f1f1952224c79b844f28e2304c60790bf204e3c648ca90c12322466c79b844f19d6224c6548df9243631845b98d7d1ae645e41a890a1165e004c73693cf23d239e47938ddb1bbe37840078e81220247847858bb30aca3f0c8c18db1178a2ffc87351799ae6304c60790bf204e3c648ca90c12322466c79b844f21863bf47b991791ae6224c654921b18c242fc5b98efd27ae3c2ca31844f18c2192c9de92cd03ee376c6e68e6f1fda3c9c720865f288a3d745378bff179219dc9b954639df216c423a914d0f7e48e28bccfc31b4e060ca3291791df250e453b9462a8e334fc3fc8dc9259951bea2d90bf204e31cc69252d797fe206496b532d97fe2f2424292d71f2a46da650d10f194140b692c8339167e516c85f90270e4e10ac77e8b431e06191ca0193ff27ea49648168e13217e409c78c86471686430c06b922f1ed631fc2518fc31ee651948bc8ef914ee11d4a1c830f265940b66398d24a2f3304c6078c15232a43048c8919b1e6e33ac8618f73112632a490d8c610c963ea43d68b2f002607dc7368e7922f251b47858e891d02377481691e0a8db369c6b990c123222d045e2946720924294718809d1c1e3d749b18f7b246951ae6b38d44a81b3d24a0654699f52305e0098e6d1cf23adc0d78c16a87335cc5b99438a8cf36ac50c913917e146568618cc3232951966b98b731c5214f477c85b114ee4534057932ca8c71a04824545ba4b230f475794371ace3514a2d83390ff231846398dc91952224c966909d089e1eb40098ee5224635947719457235644b4a30cce519c2026aa2bcee51bde3a44628912d28bf33946708454a8b71c9c2158efd16863c0c32390bd1f6a2c6c9889259187a3abca1b8d671a8a3d44639945b28be31849eb926d19522f24a2b545f9d96516c92c8c3d1d5e50dc6b38d4516863d444498ca91bf23184639945924da09d49898f21213a376c3d692cd089e44b2a2ec825251151665e29456977f35cc7a7944510494ee66f091e8a8af36ac6b993b716e63a3476d8fa327964a642d8910f02ca2fc2a2dd259187a3abca1b8d671a8a2d0c7a88893195237e463093b71a8633dc70980d709463b2c6d3945b272a4c4c9368bc528ae2f846d88d7327722efaa2dcb4324b23d4406b8ecb0946384c9db8be128b6369c5e69458a8b73e8c7468edaa62733846728dcf0cf2407c2b18454a8af36c45b98d7d167e515a9f9ce290a7a4fcc73554599a8636c45b98d7d167e516498988872376057c93f9446a8b336c45b98d7d167e4a447af8f9717fe511a989cdb116e635f459f8f970da20e5489d94470dde177498954579806179ca2b4bbf96e635f459f8f8921da43ac86c91fb05fa2efaa2bd44723754a469488f72a7732f146d393b9203951565ff867702214a5e6e48f7d10e24a5a745cded1d1548fe73c8013255b224c7d4539599863bea76fc1a51bce4fa29e5c64b1b56317c6b98d250a7a4ef45978013279e3cb46b5944502ca20948db8fcd1c7238c448793caa7730d2c8c28bf0a4b32e4c92c54518b624bdca03d18300c53fde09c8ff6994305945f84f7d82fe22fc6ab4ffb98a2313413f5259a4b242fc813924124b242fc81393f51e321c9c2158efd167e2d0c5b98f030c8e500c7608ffb172e2f645c58bd72436430c7b58df927fe) (q (ReplayFast.packedGroup 6 0x3f34824909508ea182c96e4d49a6221fe46e4833928564b347658a67178a36946b5944502ca2fc297bd26d25ee409c62f90bf187a3abca188d671a8a2d0c7a88893195209d433c94691e7231547658587276e350c6b994390d020d2c35e91cb1e4242746ed8df5165e47a49e78e3310e235ac6a488831f824a4494452f7a62242f619c9330a523060c94851cb9b4e384c251928914ee4de49484c5598be035c9eb53cb8aee035c654889318be373453393cf259a158c3d28c4914ea340c8d65407a4b2409c85f924128622cfc7758ec1168632a461e8eaf1ace35144498c5f283e33cc325853d1f522cbc00981f71cda3594796940724b2409c85f924128622cfc7758ec116863d446548c3d1d5e359c6a2864b1126317c29e8fa9276e2dcc67a8d731b564f2c654864b1126317c29e8fa903ee39bc0098f2d0f5a3b9459780d70aee3ef49e791ad1bb635ac68191e9288a29d41b281651c2a315485e91caa7973b2c5e28e8d1db63e8c9e58c7b18fe4bdc4ba8db10f5a3e740099027217e50c45a18f51187a3abc6b38d4516e635f459f8cf31c3e003c17e8d6b288e4a3c9788ddd1baa381c70d821922be3b245828a8d1ab14bde887816517e1501e9888dc9067250ac8f493891d960d946b58bc51b4a51140b291b71c72406462983251d22433c6ee93ba9dd7490492c9027217e2d0c7a8941f1dd64c44a038f39187a3abca188d671a8a4bdca218ecaa5ef0a745b98cf50e2e4e8c653926d180a2f1c3d293cf1ad635e4a228af728523ae46974eeba482409ca038f390b6242fc61e8eaf24b250c46b38d4516863d445b98b41167e4b0c6b99439221e2bdc775926d25ee19e4340829d276e15dc6538ded21be4edc67a85d927a23ffc7648e090a1a2e947c69015127a0f9c53a8d3b11de02e44d18ec521054bde7658bcb0c9e4bda7d0c717194e37bc7cd8fa11809501e81390bf2586507ca038d6f2621501e81390bf24822d0c7a894071d1a3b6aa03cfa3248235cc81390bf187a3abc92c94311ace35145a18f51276e2dcc965926d280e329433c85d90aee4ff46f6935b078239e47048c4d05323e745958f8d235e340409490831ffe3b24031917b27a1501e7658db1179650eca0392c4a6b7329433c857727fa37b41e08e791dca2cac53a8d03235d496663692589a672dcc8a687bf247151b68e2920d02d22fc28cacb73232a51b27bfc19b1efe37bc69950878fae44e45f84f81853a16c48a687bf0abd485670191a0980f2dcc6be8b3f180d50166d88b731afa2cfc6b99405180f1d8c3eb8af723e6301c8a14ebda38a48340b48ebca7f728342ad8f3ea7ab36949d090bf204e3c645b98b951dfa445c709855b28ae3df477c829d1d7234ba7bec55102fe3df447c81951e2e43f4734929527aa3c9aa02cd730c9e445a75cc5b116e6443c3058eb8a64335a45958d651bde18642a88b7302fe4c84a028e911e4e38c46bd800f27f532866b98c79217e409c6928f1916e62e54393842b1dfa4e846d59467222e384c4f59457194236ac6b98c79217e409c692872708563bf45a18f030c8e48547c04ca19df216c46504f819396388c653819b08de486c76d8c151826303c63c8f811be237948438eb0a8af4714906816917e14e5620c913917e14fee9fd8ed2a5234e5494852118336052c90851c5a72a3c4c7b9529197c24a4275ccb3d06f6246c75c91c4a07b035481e54379ae6435aa28cb7328a12fbe5f79032a4b34964920d241204e42fc61e8eaf1a9650dc6b3545996e651629e2ccaf27893a2e6558e8aa17b38e480c4e61995e37947308d46a4b31c9c2158efd16863c0c3238b3f24b242f49fa94031ea2515c9ad8ec118e6318459f940327fe1fe485f8b7305b61c9c2158efd1a4a2f6c5eb83391b9232a4449909d259a004c328836514ce35947968f27001e35e476992cf1c624ebc77c535ba8ae2d0c85e93f51ea22cfc393842b1dfa3c0c323940327fe49649ad931318e6279c6e78df91b92318c33c8ca51d263a12989cb3f28064ffc3939313217e2dcc262842b1dfa2f5c5ee921b1ed63c2c9b28f2727123be414e85b11e0e157a989cc731a494e269e7819502fe4e246ee8f9aa6b7191ca01935b18e637cc59f93ff13ce373c70993f516e635f43f38df918c61c5c7e18679194a36c45e591a728362ecc87185dd1e7d4d6e9fa935b0c8e05a490d8f6b0e2e3c2c75e8fc2a6b731cc6925457a17a1c9c2158efd16863c0c32393f51ea24964a2b943d24b21c9c2158efd16863c0c85e93f51ea2515c59f864728064ffc816935b04ea32b46308b43168248bc6fc934d1df2224c33c853d26263ea459780131cf23adc0d7802724694d6e6398d24a87b2cfca0193ff0e4e10aca1e8c61217e2d0c77e922f269a3be4654864b277a4d948338b2ea87b31cc69254698a7a51a2816cb3f0c8e500c9ff93f50e4e10ac77e902d1c2631843238b731686486c91780d71ed64d347e18f0b1df232a4449864b0a7a3ea47329194a05b31cc6925457967e191ca0193ff27ea1c9c2158ec128ae191ca018b3f1d8231cc70990bf167e191ca0193ff27ea2d0c3f3872708563bf46928b8b243648bc7b58df918f6318c63f8d73269a473c77c8f27222e0b9c5e08bc717963c2c7e18dcf2059515ea298c731a49514e85f864716861f9c77e8b8b243648bc7b58d73269a) (ReplayFast.packedGroup 6 0x44e42fd86ef247950e6393842b1dfa496467a92411a4a48945a18f0327ea49b43239403171e4714760814b1f863dac7738239248a147c709921b195231849ff84f51ea23c646798cf728723be4325853d1f521eb459780131e5a46549618f0aa32b369c5e2919528ad50e66b98b7325b650e486186811ee53216630853d2145471692c926d19ea4904692872708563bf49128b431e06191c7b5921b00ca2e3ca018ee727fe11bc9fa8f5117163c6467b91c5190a471492c926d19ea4904692872708563bf49128b431e06191c7b5921b00ca2e3ca018ee727fe11bc9fa8f51217e2dcc5eb8b8b17b6329c8608f0b178e4e8465092450aa232f47d29321001a342c77c9169053a29d46978c491d7235ec7bf4c859f862f2ca0292450aa232145e58db1217e2dcc6be8efd27424f549fd8b59204a36947be8ebca04b3be414e9024990b3c2c33c8ca5276a0f04772912b1a1629d28e2d25924da33d49208d250e4e10ac77e922516863c0c3238f6b1dce2dcc78c8b8b27ea33dc70991c524b233d49208d25171e1c9c2158efd244a2d0c781864728063dac77393ff24da486c23793f51ea22dcc5ee8bd70e2e49146b98ca11e164d6c6428ef917723e028e2cfc31796501492289b1238943a68748a749943496467a92411a4a1c9c2158efd244a2d0c781864724da2e3ca0193ff27ea3d4467b8bc719414306936925919ea49046928b8f0e4e10ac77e922516863c0c32394031ed63b9c9ff93f51ea242fc5b98cf31e3243048c888fd1d1637b46558ef91f7a0a7400687a516563d1c6b28ea71c72449c7ae92450aa2279c7488d571b9638c4a274f5d8b622dcc6b992db221e3d741bd8457206947165eb8bd903423cfc3f39145241a02bc8e288871eed32169368c851c261c9c2158efd24b233d49208d25244a2d0c78186471ed63b9c5c7940327fe4fd47a88b7317ae2f6478c8cf319ee1c5c6f688b9195649146b994511df23efc00681a1235e501c79f5025971e2ffc91c8369083247cc8a1522f995a224c33c8c17213949b6920872708563bf492c8cf51a4a48945a18f030c8e2e3ca018f6b27fe4fd47a890bf243649b44498ca9245e49b492c8cf524823494393842b1dfa48945a18f030c8e3dac90d8ca9171e500c9ff889318be4fd47a890bf19e64094393842b1dfa496467a92411a4a48946b9926d16863c0c3238f6b243632a45c7940327fe224c62f93f51ea22dcc6798f192182464467b80d71f86472c9fa872708563bf406b8fc31b4e191c2518c7f18f6384c6b98e1119522e3ca0193ff1126317c85f8f191c2e2f14a339457205a4a24a32945d013a29dc7938f5d1df20b9c700864b251e3ea28e5cf0b04ea19e4a348ef925b650e4340834b239540968128d731c2233d4692864719522e3ca0193ff1126317c85f93f50e4e10ac77e943d1a6635cc5b98cf31e3243048c88bd717b610ac9e58f27001e35c435e8ed3216638c448783051b36464c72e8f5c9a673f0c5e2940f1e4e373453393cf259a2cbc32590a11df238a42d88d32a04b3c2c13a8679213a51a45978ef9279e50e479386bd204948be91787f91b9250ac85e8d491f863c2c5338bc51b4a3c9ca22816517e1503ea228165289151766b9944502325172936d2410e4e10ac77e925919ea34949128b431e06191c5c794031ed64ffc9fa8f51217e2dcc90d8f1919ee3b04936922f281e191c7b5921b16e63b6c0bf944d16e635f45c78e130e2e3f0c6d88bcb03423cfc3b191f323d951369c48f27001e35e49b28d7121861af4a26946f2821503e77c940f24362dcc5eb8bd91c261c5c5558fc3179651643f393a1241a3c2c8e289e71be6329433c940d1e69503ea07829d16e62e2c5e393a11a5e3ae46c493951ec1503e78589e7194a19e4a0793b51c621ed49fc9066997b329c602540da81a4ed2936d24124b21c9c2158efd19ea34949128b431e06191ca018b8f1d822e2c9fa926d24b233d49208d250e4e10ac77e922516863c0c3238f6b243635cca018b8f1d824ffc9fa8f51217e2dcc5ee8bd71e3233dc2bb8ca7197a191c7b58ca70aee318c6b98e111dce42fc5c58b851e3210ac77e8bc7274236aca3391171c2627aca29945708b221c48d687a51e0247a477c8ddb27ed32f67858ded197a37b4653857717ae2f64679935b1d163efc7048e13107200340d092ab280e3ffa65ecef9053a16c496d918321862b8c65e855f1c262ee4a28526d9f862f2ca0254079c821f9c8a2920d015e3ddc8e2524198da490297bc11d0bb53dce709851f251229dc7b9542f8296329c032846f0f5a07dc7728e6f1fc63414681942f2255507e7468e56a17b317c85e4d4da60a37946a64f678e3e3d9a775cd651dc54a36254928ca483490492c9027217e2d0c7a89431167e3bac7608c5f187a3abc6b38d45276e2dcca0f8cf325ee4d946b58dcd14ce224c6548d4926224b6c94c864b280e49b4961c67928d1352662f87f906724b3297bd24124b2409c85f8b431ea250c459f8eeb1d82317c61e8eaf1ace3514a0f8cf319ee4bdc92c9027217e4904a188b3f1dd63b045a18ca9187a3abc6b38d451126317ca0f8d492482409ca038f390b62496485f9431167e3bac7608b43187a3abc6b38d4525862dcc6b994391b56443c340814902ca0dec84a8bc517e142566d59027217e3b2c9e58d6b1106)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28640e690a4a2ab373453393e505ce475c6ee91551e963b82a28ccf71e56191c393842b28a23dac7739417250a4e8490d8f2b0c8e3dac6478c8d186a40a46a98ee9172e494c9258169243a2f645ee90bf10aa35a490f900716e21f9c5e593fb24ae3a3c7858df313623bf45ff81a11a5e3cfca1184c5217e3bf49b28f611e4e3be42ea89cb190d508e72189a71ede240ca1190971df14e869428f2b0c8e3dac773941716e22e5c929924b0fce487492293a11e56191c7b58ee7248a505c5cb92532496293c61a90291aa63ba485f902724362f5c5ec819b194e496c5e38f0b1bda3714a0a800d1f6646bc9328e41141a3dda92dcf2b0c8e3dac7739245282e2dc45cb9253249605a43f38c352052354c77490bf204e486c97e8f0b1bda3714a0a800d1e7e3ecc92d545198da5142747cbcb1b4a2fc26b4cd690336329c006916904fe201470486711c763dbc0948e8ea50b3cac3238f6b1dce505c5b88b9724a6492c3f3921b200e48746458cd1191e10ac6fc8c63250a372488f8dc91bf230545cb925324aa3d546098c0f1916323c6f78717194e491c9748fbd21f1447e90f8bcb27f6495c555887120f6476c29c911f1dca50945e58b9724a6492c0b48da5007e46daa12cf0b194a4ba4a128fdb21a627b469852859e56191c7b58ee7282e2dc45cb925324961f9c90e924527423cac3238f6b1dce491490d941716e22e5c929924b02d21f9c61a90291aa63ba485f90271db64a146538c631bf22dc40b48c8b191a323c77e92db1df24bf478593e70782506c88f8ee524b14a167219285194e3cac3238bc724a2301c5ae8eb1210a384c9ed52859e162f3c94253a1a43e2f2c32781a11e7d4bf65e39448a50b2dc46558dc51bda4a14a0a800d1e7e4bf492dca0d24c93eb66d48f972376008c7c4505981e221545c088471d39301e6cf8c0698772e1c5c487d8a8a3514467b921d1cb230ec61a8d451aa630fc6398d25204e42fc7a8905920264efc90187d916e23eb43f3925b274231cca0253a19d964e847468edaa4b73eb456587e719ee30ec61a8d45187e3ffc7738895163631cc6929027217e41649018b711aa63d4490e8e592622496c7658da71e7a4c029d0cbcb1cb2466490c93a09f5b33dc61d8c351a8a30fc6398d25204e42fc82c920316e251446a98f512026487472c93bf0fb2350c92a8be11d1a3d5476d9199045a3eb48058c732809402e7658bcb243242143b187d715ee451489d80af20163e146528f8b24de40747af4f859556318c6e4887123d21f742b1806d1bf2322c64792e9284a3e4c4f68d311fb5402e5e58db11c9a495c62c900a9f5b33dc61d8c351a8a30fc7ff8ee7112a2c6c6398d25204e42fc82c920328a2354c7a89013243a39649df87d91d1a3b6c8cc822d17c22dc4988925b0bb207347658db11b4e2f2c7d68f8509e61d8c3eb80631f1247cc8bd8c03261a42927ffccf71e56191c7b5525ba8a233dc6a1921d1cb2354c6398d25204e42fc7a89013277e496c3ec92091ffe2f3c3f38b71243a39647c291991d1a3b6a7ffcc6318e62dc490e8e590b0e39347468edb233217641168fff0fae44e493f8cab1bda4a146e2925517c23d546398cb11922322c6478c6319ea4404a0e8c7b10722f0c72590cb24ae0fac38c8d9b1d5949fe9378bc728913ffe8428fff178e28349379257107233d2603c92723693e162ec93a1845a4212a25cdcd1c02432a97ecc7319a220e497e5451a8a242fc8138c731a4951466368cf728a230ec61a8d45187e512c67b8d531ea242ec773889516364c446398cf71aa63d4490e8e59280a3b2c9d0943b23323a3476d53a19796487472c8b731a8632347268be11d1a3b6c8cc9219274249bc6f98ca51f0a36c45b98d7d167e1d8c3eb8c0723e644ec6c491431f2e49fa7c2d3fb2852495c94c8f8527d150ee56587e7179636c45b9943b267a3cf65e584df1e794e865e58db116e635f459f8da527423a8c84285dd1756511c8d85405994e30aaa28d451217e409c6398d24a8a331b467b8c3b186a351461f944b19ee354ca2894051d9633dc6a98f5118e6384490e8e5918c633d493792cb260133d66688ded19564a14a0e8dc521a200347de54519ae633dc61d8c351a8a30fc709945119ea42fc8138c731a4933d66368cf71aa630ec61a8d45187e33d46588cf71aa63d446398e131c2230ec61a8d45187e322c64690592406318c843926f1bda32ac9f49285283a0f04a1a911f1dca496267acecb280a512aa28d29928a233dc6a98d6d1ea242fc8138c731a4951469018bcf28a1512e82c9202a80b36c46b98b731afa2cfc5e58c072896501292cc5771fb5421e6b98bc71b564b2c843911699ef1c9c2158efd19ee496467a92411e324fd46928b8f243648945a18f031ea2191c85f94031ed63b9c9ff926d238a3b0427a8c6100ca32a4a1c8c970e4e10ac77e925919ea490469292251ae62d0c9fa8f5116e6405c393842b1dfa496467a92411a4a4894a1c8b431e06191ca018b8f238a3b046308f6b24364ffc93684f527ea3d4485f8f1919e633dc325853d190a48bc3d68b2f002650bc78591251cd23cb47e18bc51b4a503c793929528ae060c8ca50179df216c48c18ae31ec1325e92285510ff2325c80b93c3213a3c2c7188fc30f5a3b9489585151542342c7b78a751c2a36945e28f8f28da) (ReplayFast.packedGroup 6 0x39648d28c391d3e48446a253b797122e1c6b08e59187231549ff4d43987a3abc6a28be31ace3d4499d4f13a6aa384c6218cab1bda32c463692d30e86317c6a381f71cde3ef47f68fd71fdd3e1e6558ded23d21e947de52498836195c5ef8f19249233dc7c38cc31dad3e1e78c924919ee3c4c7c34fb59636488e44a8ee72446406c7da4f199e32409c85f8d431dd32f8c77493b6a34b2d1c5a08af916964692770cf6319a23c427b1cc431ec633daa2dcc3d1d5e516aa28d1a10b7141765a68b89244348848044d1d9aa23a347b58fc31dce34747815063a0c6276482e50bba1762f8c7a84cf78e4e10ac67b94511dc2487460a921f24aa3cac3238f6b172e494c9258169243632349878b5f1e15495679586471ed63b9c922921b1e56191c7b58efd1bf2317c90e8c15243e49547858cad172e494c92582db10aa2b2c61a90291aa63ba485f902717ba2f5c5ed8bd91916323c99f8ef9269a390c9cd8f271b9a299ca138b9724a6492c5278c352052354c77490bf204e2f5c5ec8e130946499444384751eed509e9e791d9165e328c4f690a11c1202d440c94271edd4f764d590aca67f369c646853d0e864fac9328183267d49565cb9253249605a45e29448982b32bc06b8df9182a2e5c92992551eaa304c6078c8b191e4f746e4924725d2301487c53dd995e3bf46a980d71e56191c7b58ee7172e494c92582db186a40a477490bf24362f5c5ed8c8d248a4f7479586471ed63b9c9228dab172e494c925816917922fc29eecf0b27ba37b477c93e527363c9a6bbcb751aee4b3a94ccff50fba41aa770ccf71dc2354c7a890bf204e31cc692532598064c925afcda5178a2fc29e0c58727823f046768b5e9dc33b8494c8cf71ffe51449fa9027217e31cc6a18d53191a30ac765930f22aa2f146d2933302d22fc2999d25517c23d546d28fe2a61f0ce49874ee1a8a23ffc1b083391b9233dc6458c8f1952317c6fc93bd165e47a40249100985732bc615532f9f8236e472593c109524d829efcdbd26c14f7662f80d727b93ffe6368ffe96c711d453b901516c640e27ffcfff1dce225458d93df262231cc9974ef59c62046477a53dfa7be51447708cf71aa631cc6fc8d25204e42fc7a89333243a39649df901318e6349462f825b195a323406b8ded27ba4a649a687d91ad636849f08ec89ad74f949f08d6b1d920ecc95c53339d96369c90e8e59277e404c565825b195a3a3476d919912ea4ccc94c934d0fb2073495c90a51ad635ec7e58c91191633346468c35198e386c10c8ec91bce44841e08463219a32fc7008f829f972f347e55333a43a39647468edb23324ccc5e68fcaa66732446468c351c3608647648de722420f049f453dfa8a23b8467b8d5318e6349481390bf1ea24f7c90e8e591d1a3b6c8cc8c731a4a317c6568c8d01ae37b49ee929927ca4f846b58ec91aea220c520881915a636847e6933320694f7e7658bcd243a39646398d2520264efc7468edb23324f7c94c89751b4e317c6568e6b12ea369c6a18e4d17c20d4462c925727e646ea735ce6b094641a49448d4324aa2f847aa8a1922764de2944d289269235cc3ec4e6b92ea369c6a18e4d17c2316492b91bb08ea29dc73550699c6e31cc6458cd1191e38c444190691ad54f7e6a18e4d0b0e32343a1853d27d631645e68d43191a4fac92b93df243a39647468edb233225d46d38db120262f848dd92c702be14dc7358d9123e625e42ee9022a58f25d46d391bb258e23245d3917b19f94f7e92a8be11eaa317c65693df013a37d47e053eb98be32b49f54cfd9b4e317c65693cd1f9a3b246f393de98f31bd46548c611962066c63c827f13da3b947684ee198da3b827f1c8191e524cb263cc6f50336052c6578cb118f242843d68b2f03ee3b948808e6f0cb63f8c6818cfd220d3b868aa8ee125323ffc77388951636514467b8d5318e6349481390bf1ea24c446d59319243a39649df901316f205a49a687d927c23b24493860b25792de690e8e59277e161c7268e8d1db646649f08ec9179216b462f901301ae32bc6a18be124aa3d546d58b93243a30d45bc8bf12272498c92b93e31ad64f3c5978aa316fd44e689c8a1918e6354c5a88d6b202a4f9422b8df11f814c667658bc5263205a45f85319a43a39646a18ca9178a36ac9df901318be31cc92a8d5319163344647858717c23a347aa8b791db646644ba93191c6e128c01f91b713923b745a888c91ad63eb483487cb1f81455667b8d5324de31cc9978f5096ff370c6a34b799b56350c714835116f2308c99693a913913b8677090bf204e31cc6924ee19ffe3b9c44a8b1b1a86514467b8d5318e63d449888d2524de3b84a288cf71aa63d4462f921d1cb24efc8098c7301ae32bc5bf816922aa4f6c6b593650fb23b245e48c0696ff51446578cf71aa63d4406b8dab18be487472c93bf20262dfc63992550b0e39345f08e8d1eaa3b6c8cc853d22aa4f6c6b58ec927c6495c9318bbf16a230ec5e48c069dc33b2c654926f178a36ac770816917e13b8629e8bc51b56317c90e8e59277e404c6a98c8b19a2323c7468edb233225d498c8e37094600fc8db8b511ad6108483453199a8649547268be11eaa2f1492b931917e14f8e2d68d751b5621c49f190811432209489c944518762f2460353e39c620c149f14b519aea059489c944516a2)) (q (ReplayFast.packedGroup 6 0x3bec78c4fb59f6a4c4295acce9253d327e6398c9e9a2f31cc3938d17256a463a68dcc731a3549269069248a2173ed48854d119f6a34428cbd223232d3bb680d8eec99f331cc67c50d198e6434286acc7321a9434e63990d2a25b31cc896510798e6441a69dcc731a753eee6398f449eab3d549244d2598e634926b1cc731ac53f3e5e4860b02d247244a88bf71f9d4a8e6958c43170e40226e1cd2b18862e2480452cf96e64b3a7cac95102d220645e4848517fe13845fb91c8986f36945e291b6a74f31cc9d38c371c823fac1b08d6308563bf464192b31f2a31cc6958c43267639344a88acb1c82358c2158efd26aa4b5c77c822b0c8e3f0c7b58da523663b9c5d090089f2b3c2c9ae8f6b0c8e08ac9bf8ef8a5b30be4804537f97fe4dfa9d3d249186e3fac1b08be11e0a3d549ae93531fce36945e2860b236e05a47f14c379fd60d8461b920f274e31cc7f583611c82358c2158efd1906333c7268f1112a20f0c96c8f0b26ba2f847b5936b1fbe191c9758ef704563be42c28a990dc23aac5f98fe0a74f3c149ae8fe71f9739047e58c0b17fa4e9c4a892d6a74f492478c8bc90c162f847aa8e41198a161c7af84590dc63bec7e08585274e3e542ed4fcba4922f245f08f551c823f2c60d8dc324922f847aa8e410cbe3e4c4a892d69b874b5c4a880930b0e3b749d38fc09f9749246398f55199e3e244e493a724561b8c32f819ca75b36b49d652d9999e3c445f091639fbe391a61bd01b199e3bb45f08c371e223f7c7234c379e0a3f9c80d92491dce2f847aa932912a23bb472092d69fd749247f58caf186e3ee49ae91631dce2f847aa932902d24b647e55163a4923ee49ae8feb1a56310c667919d221236ac8099163181a2f847ef51639e222f846b58e5b1eaa05a49274c37a49231cc9aa8e131a56310c61b92b91fda00348b18dc325462f840b48e6f138e00348b087a51f76454c5e48bf118e634ac6d59243263a31cc6218d2b1b5644248ce8ee71b16358c21593551c26333c7828f111ed6191c11590bf270e4d54709852710e241aa9c3d2eb18c2478c7298bfd24ce4f3c9c3531d9a4a409c85f822b0c8e4d3a8a9d01b04b639bc4e38b2b1dfe454c762800d26aa384c6418d2b188630dc7858eed26ba46748848f6b2026191c975822b0a4e42fc838931d26be14546878d0904622e746ea91d321112e76639902726aa384c29390711ac610ac6958e5918864d7c28a82311c023c7c8c98f27173a243c6ba9080a63b31cc00691610f4a333c65b8cb31cf6441a7ddcc73203605a412d8fdd1ac610ac9aa8e131a5639646418c43199e3eec7188fcb1e163bb49ae919d1e0a44247888f6b20263bdc32392eb1b5e08ac21090bf1e4e31846ba90a11f9a1bd478f52a38b0e39349068be11e0a3d549ae9329007e3b9c8ce91091b56404c6b58e5b139246144e692a30a4e10847e08c9f1d3219fc98e52a3a49239345f08f5526523b9c8098e5b26aa384c7f68e6f138e21c48354fb9a0363fac6958c43199e2f847828e4d1e2205a49b58fdf25d63f2c77692e09fd7406c6418d2b18863fac9248d2b18862f247dc9109233a3b9c5f08f55265205a49528da517e13fae7858eed233a442467892a4a89349245f08f55265205a49a993451b4a35aa7dccbc91f7205a4a244fb9a49239345f08f051eaa4d4c9948ee719e14c763bd8f88a5c3404c970534f9a56442462192e69f9749247aa8d2b1886333c7238f111ad63f2c6d5934e9c8f391c6064fcb98e63c146b58dad245a349481390bf0456191c7b552b9a03649246958c43199e36646f892b9249231cc6f88d991bba4d547098c83199e3f2c9248de51be236646ee8ccf17c23d5499481691ad63c447b58ef70c8e08ac85f8c611abe4c747d88c7317fa1dec6da90ef1c6637746ed8d6308564d547098cb919664dbc282907d26fa3c9a98ecc7324922f847aa93290786358c21593551ca24c7478a8ef71ed6393c33f864718162aa41158e53217e31847dc8ceb25d63fac06092a31e4d3f2e7738f0b241e404c5e48c0d1e222f847828d6b007e396c7aa8d2502d2059476e91850b0e024c4e68fc11f961dec5fe8db51d3241fc2ed88792222327c718820d125238cc78d8d3b081e3e327e5d2491eaa3ee472552b9a21246747738eed17c230347aa8f11265205a46b553e197fe21e2606c7931eb605a49d68ef7181a30449154d6b9e0a4d7401f924aa0274d546958c43021e4022678d3551a56310c4ba9008a80334ac62193550306043c9529400a6bb406c6958e591906310c7858eed19e24d729dfcbcb16de1f9ca1b8b251e7d4cce5168b4aa2ab1b148d052bf9c0e4afa9f7cdf51bfe4fba615cb6f07123cfa98dcbfd26354fd614a91aea67b05a499e8e94a8a351448284fffa3922fdc7e753e59ae6435a602c1bf1fd94ba633f9247866e3f828f3c13b23cd49965699254a84f148c78e4dbf879e35e42918dbf1ef14e6e6f98b7ca61335e40078db913024c2299fcbc9007e21e2814c67f1c9d2d7e8508c451a8d492e5e491b6a4a7074c9c54b97995209d433c8eb6a4e72fec6db9272a4ab1bdc60ac7591d552d2e6f8874f1fd948467958647243a36746d38eb122123b6c85c4e9f9bfe1f2c95f87b320a14aae65392aa9d833d4c7604c399cb2347476d8d6098eb3d14788865698ef3e8c6b08c7718ea) (q (ReplayFast.packedGroup 6 0x3be49f08cad26aa384c7f5937f24ca3ec49698b8318be4f846568dc31dce2f846678dc71e0a3c4478a93551c2639049a8929d25d64ecc952537fa6fe2f349528ded016a428459781f71cee39bc8f18fbd1a253fae6b1842b1b863b9c7b58647045642fc7b787591b863b9c9698c5f1f6249949a38d6308563dac323822b217e3dbc77e8feb1df149969698dc31dce371c29e83510ede49949755347a7c232b49aa8e13268d3ec696993e11ac610ac77e8dc31dce2f846e38f051ed6191c1158fb11df21d0c6678f111e663bdc62f8cad217e3d5499493551c2614f49de8b2f1cee4f3c8f18f2726fa394a9b3cd471ccb399480c4fb19b863b9c6e38f0517c2333c7888f331dee3c547d884031c623d5499483c325d24d9a7d8cdc31dce2f847aa9329078638c46e384031fc23c147b58647045642fc8138ccf1e223c546b1842b01aa0cdc8c98e4f1f62459c99292eb050e3c9a799d2d318be4f8465693551c2632d465b8f330ede02d485087ad165e39c473b90a92156478c6858d129e674b4c7998d630856370c7738be11b8e3dac323822b217e3dbc77e8ef9043a38c48138f55265221540788b6d16d2499497587cb11e23c9c8c98a4104d63a745f58d4ea4cb358c2158dc31dce2f846e38f051ed6191c11590bf1ede3bf477c8ccf1e223c547aa932912a24d449324f33a7c237d46568743130e14f47994feb9b863b9c5f08f55265221545b68b691132190c74e5341a45a3dac6929340a7c34f847f5535d8342176a7f5cc6d25a54e9e5f08ccf1e0a3c4478a929d26fd4f869f08be1199e3c147888f15274e0d4497593510a7a3fac3b78e4d12a238a46b1842b19062ffc2ed8bc91e163dac323822b217e49547b753e1a7c24e9c714935d2892362c6d68dab1cb639340b48951179214f47f591c917fe2fdc2704e5b9cb6182c29e8fe69cb74d4c72d8e2922c5396e72d8be11eaa32bc9aa8e131a56310c2c3924926523f04773919d221214f47f38fcb1a7a1e947348f57193e2ffc4f6865125ba148c7fa88f500ba392c9d48eac9cb70d4472d5449a74e51249ae8e2316ce3b9c5e493c896cf4d749d3860b16ce483c6b589c917922f84714932d06a24ea466554498a7a3f9a5b3ce4d02d2492a9f0d3a727c24b646418b671e162f146d28ccb06a24e9a5b3d2d916ce0d4497553e1a74e3b9c77693e1178a369429e93c899e334ac621919d19e244229e4cfe717c23d5430593c92651332e72d8e4d02d22fc29d3d3a7199651246958c43241e4d745e28da526aa40245d0803f236e272476e88c917c244bc8d94b67a41e349481390bf0456191c7b55449a74e332c9ae8e1d28923b9a665d3a7199e3c145e68be11e223c5494e93e119063c2c7b586470456358c2158efd26fe3be46548ccaa7c33c145f08ccf1e223c5494e8bcd1c9a25440b48da5007e347c9f08fb117fa2fdc43c53e1979a3934565929d236625447278c2d27c12dae5b58b6721c53f3e9aa8e1303ee317c6a353a7a74e4d547098c831f9e3c2c9ae92a5195e3f1c0fb8fdd1cde45647dc92b91fd945667378caf26aa384c6678d3d197a33e462f8dc919fe47527e3d3551c26317c6a34fcf99523f3c665d3a726aa384c65a8ccb1966331463093bd1f8e004c7969159203214ac84d4fcf9fd63f3c5f08bff179239340b491c912a23ce440c8bf709c13f3e7828fe726a63f3c40c91629f9f32bc9d393551c2649247e58fcf25723fb40068fdd18be351a7e7cf5b1e0a3f3a8b1cbc902d247244a88bff17ee138279ccbc91c9a05a48db8dab1a56310c99d8ccf1e22358c2158efd1fce3be479c822b0c8e3f0c7b591631dce46748848e47207a4baa9d3cca9274d3fae6b1842b1dfa320c5698ef90456191c7b5803f1e154e9e9d38feb06c2358c2158efd26aa384c6418c43199e3e547858eed26ba2f848ce8f051c9a3c447b580f10c8e08ac85f8ef9204e40dc9c88f051c9a03c4370840308ea31d29c8cef71bee4b649528d3d0f4a2cac1da8e691dfe4e447ab8f2708ea29049b292dd20664a8c71c854d232601547e9905113224be281bcf9517c24d747828ccf1e2240dc7ca935d25d63fac9d3833d1fc540de77b935d25d6320c7858f051ed6191c11590bf204e358c2158efd1fd60d8477c8e4d01e23bb49d38fe31c6208fc1b98f27232629049b292a30a9a100c81b52f99bfa44b296ec47525b94b669aa8d2b18864b627cad3a71fd60d846678f9517c23c1478892f91e72391c975903d044e3bdc19e8fe2a07b39341e18ccf1e2240f49aa8e132605391e7828be1199e3c4478a8e4d12a200fc5e4867717fe4d442ed52f98c163c1472692f912a203c49aa8e4708ea31d448f92d69c8f3c146678f1117c24bac7f1833d1c8d31d681c903511ba16c49514fe3a6aa384c981503da04e358c2158e31067a08fc1b98ef71e4e464c6d68db920794be67828ee71ed6191c11590bf1c9a03c40b48d6308564d547098c37254a34f43d293cf25f23c9c975858525b94a8e6e192a3049d3e567f583611fce4e9c7e78f5b06c23e547f34fcf999e3c445f08f551f9e161c30593551c263314630881917fe3f8c9a98d3d001a1e948b08dc9279e4be48f191e9193e3bec7258e3325ba0fac6de911106f53f8e6d28fe29e8b31cc7a28c75256e4e5c7ad4f1998e631d2a0dcc73283550d663994349df7) (ReplayFast.packedGroup 6 0x489a90bccab242d3f5e7eb91a4a4eb3d4c93a4e4d9ea64ffa9d3d3a71c913d8e7b18e4d07862fb2633cc6718d23bca941cdc9089e4a0a69acbe11f764a7c32b8cc31a6932d62c392491eb133de9f08cf6a6ab0be40c18f05a74e44227ebd109170e4e9e6369196a58332946f392c0a66f12a499b53e197c24f82969d13f09c14f869f08c6d25a632b49d38fd71e0a4d547098cb5196633149e38efb0cee4ca471c8ad31fce14f43a18e6527794ca67eb8f05198a4f1c77d8c6d25a63d549f093291fae3c1466293c71df631b496993e112a232e42278c811a264dc407893e118da4b4c65693551c2650046f68fbd1e0a404c773931527c231b49698cad1b864d547099175227a2d5a9b8d37111ca50ac5ff9353179a221c2ed4cb9878625440788fd71e0a32e464f8cc5278e3bec9f08c6d25a632b49d38f551b864d547098d2b25b237b46208de11b924b8477393152352465c8848cb719d63e1c720865f1d324d0265bcd131f7a00348b08cb7227a27b47898fe6996f31b496993a71e0a370c65b8cb3116e44f429e8fe6a5b34d4c5e6888717fe176a994d3291dce4b8496c8dc911ca4d4c620844f2856344a9b8cc6d1a564b848848ee72352465a7c3d36f23c131069f08ded18da4b4c65693a71bf2373c9aa8e13188247648eb8f871cde344c9ab8fef19f60a549b84cb9998a3f5c9e38efb274e3c147aa93551c2632e46598a671b9a4b4483d93530a0a4b644438eef20fa3b9c7188d9b1c024ca49a083c31b5241fa9e3cc6d25a64e9c7eb8f051eaa4f849aa8e13197232cc4388351278e389c3a18fe715a64a7463692d306a24f8465693a726aa384c8508fd71e0a31b496993e11c4e1d0c7f38ad3278e0d444388cad274e3d549aa8e131a562cbc0fb8e77279e47a473791e3193e376c40c8d131f7a4d4c67893471dcd42868508fd71e0a389c3a18fe715a64f1c4388f551a56373464f8c43056a4d9c9f08c6d25a632b49d393551c264d649b75367a6a633c47739329235203c48cb910911064d9c05a8bae98873f5c7828dcd193e35ec63692d327c2389c3a18fe715a64f1c1a893a71eaa34ac62191e3103229046898c1b1ac63b9c8ce920f22124cd447a837b222a3e24886928ca53b475483d91610a0a478c5ff88191a263e1c9a98bcd19e23b9c9948d6312a2327c2ed8eef023a1f2c9a053679132190c81c4d6398da34ac9a3d329235203c48cb93352211389e9e38c6d25a60d4443893e1195a4e9c7eb8f051eaa4d547098d470f5a2cbc00981f71fba39c473b91e91cf239bc31991e31bb62df45ff8d131c723ef476393531c4e2f346788baf1dce263c99489510eb213829e3c87127c231b49698cad274e4d547098dc9278d3f5e9f093551c2632947eb934718da4e9c4388dc925a64f1e8f488e5165e4f1a667c8190bb54d1e9a38ee71ed6191c11590bf1fae31b4969835117fe4f846528ccf1e223c5472689511ac610ac9b3929d268e3b9c8038fd718da4b4c1a88c6127c232949aa8e13279e4b4459792a51a8e2f343a192fea53b3c9c94e936b1fd14a769528bcd253a21e4992837920094d1e7eb8c6d25a60d4463093e1194a34ac621933b1c9a0f0c6678f111ac610ac9aa8e13197232cc8ce8cf1221221c49a38e4126ea4d6477b8fc31b5e08ac85f93671d323c9c6e6907b0a0a3bbc83e8e311b3641fa9a3cd2b188646748848cf118da3f5c969835118c24f846528ccf1e223c5499d8e4d0786358c2158efd1fd23f0c11590bf26ce4d1c813887106a2318471b80f11ac610ac9aa8e1310324d3495193351e4e4f3c97987dd215a38c427590390a9a464a9a3cef9268e149c2108ef71e4e4da474c4fe990e22e4c1a88c6127c232949aa8e13196e32cc6f68fe925a24dbc9ab8e671e264bd415a879b000e00343d290ad1cf622dc8b491e909d6344c64c8de1216234c47638d0927022012803cfd718da4b4c1a88c6127c2329472680f1199e3c4480393551c264d147738cf1172621c49a9936b25a2399c78992f5193e42b47f38e3126ca13ac40c8a41206634ec9514fd79a56310c99d8e4d01e24f8463692d31fae31b49698ccf1e223c548038d6308563bf485f90271a4a4bac9a88e730ede14f47b78ef915a64992739c677217e31b496993a727c2329472689511ac610ac9aa8e13196a32dc9b38eab1c7649947b780b51ce649aa7ebc22b0c8e3dac7738fd725d6320c3a188e51fce4d3c678881915a64d4c9689335193d320e9aa8d2b18863dac7739009174231b49698ccf1e223c547268acb27c2384c6418edb1fd24d4c5e6929d19e246cc7e88d9d25dd4b469d393e126aa384c5338dcd20f63e1c28292d11a253fa663692d3274e37e49f08ca51b9e4d547098ded1fd200347378fdd1e8e3f3c84e91a713da20848b84fe9a7c237b463692d31bf232949aa8e1318863fa49ab4fd798da4b4c6fc93e1194a4d547098c4325c24b646f988e51b923f0ca15917526ae3f5c7f752659c9a254492a536798da4b4c9d393e11ac610ac77e93551c2632d46598e3915a63be43a19366a5c334ac62192e09f6336a48d94d3b8a9a34ea838c33d20e14e6e56d939aa74f31b462f92d2a5ff358c2158efd1ed64a9432393a725fd389e65a8cb71356389a6e3c9ab1c9d370e6368d6308563bf46e18ee71b8e3dac323822b25a6317c7d89265268e)))) (q (q (ReplayFast.packedGroup 6 0x30842c589131a22497c7eb80ed19393f5e9f08cef25922ef42158efd1eb625445ff8d1d1cae2f242708e2919d613647fa87dd094641aa92fd25f19ed34469f0877d19de4b245de842b1dfa3d6c4a889871c7234445f18f031ca93446342877d0a5637f46888cf727c233bc32889ed1396477c9309172977b39445ef8d1a9a2333dc5ef8c9d1ff92d269f08ec11e563c0c82e8b4316922d3c6884c9d85ea20e46fe906b0a721f747ba91ef193a2d2a72ad3e117fe34747e18e571ada2f2427081a11d8230e461fcc35187e480c72a4b47a7c22f8c7a8933b28b54b269648cf69823304460d8cb59f263d525c8d1b927c230b42798c0b1b622e44565834b1eb631745f18cb523163b842158bff02223bf44bc8f03288e191c6be8f6b1dce47925c8cc2d0bea13cc6d8901d1f2e36646c38da71b522e445c993e112a2304c5a38bbd12f204425a3cbff28aa21e48718b6b1c7247e486e8b41168e38347eb8af900ce4de48f290c71dce3bb479892c11abd2e469f08d871816304c62e8be3196a10ac5ff8efd1e06191c7b58ee717262dec5c890df21ba194c900811112f2450a910cb41167e304c17c827921b9319e9f087b5078244047ce8c5b18ce43fa6b3d0091c994de667b8c1118163b849308e531dee13649ba833d19d637f49834bbb9822302c6778e52a3cb2be48048e4ca1cf47948734c739b6205a40b28edd11922f847aa8c5d18e647945dd8bcd1e522ffc9bc91b91b0e13cc8118b751acd2eee5dd8e391dba05a46398be11eaa024c5e68f2917fe0de443c4bbba7c233dc0b4912f1eb63c445dd918f24423b7462e91e517c23d546398c1b1f26492478c842b1dfa2f8c78186471ed62f4c7709185139a23242c381651b624c2c9e08fc11b524ca45ba8bcd17fe46cc8118c291b261cf482b532999ee4f840b485871eb62f847aa8ee117a649248978f1908563bf45f18f030c8e3dac6398c1b1f2648847888bbb231e4c2c7e08da927823b744648d6717422f348d94bbb85f209e46b3530b998a37f4675828309b23fd43da89090b72414c828833d11e234fc6b08f0b254e4b047b85377a7c237249549377246d4cbe6b091a59cb23b026b3d3e102d23d6c924912f1e3210ac77e8be31e06191c7b58ee718ba27245bd911c98e731cc0b48be1249227247c48f551b0246144e68edd0126161c8a48d67234a4f047e0932f1b5236d498593611c66080c5dd93290ada415c5f98eaaa65333dc0b48f5b249244bc78c842b217e3c9c7888bbb26523bf48c289cd00a63be484582e71c5e1bfc82b8e39133e3b5c6748e071a6e1b040998f40977746144e68beca65346144e68e3117d946969f081691eb63b845e98c7317c249248978f1908563bf45f18f030c8e3dac66289c91f12300c7738c5d1eaa452470e91a51cb235847858f29265202545bd8bbaa34b05a45f0924913923e246018c5d1eaa452470e91a51df602547948bbb97763f9e6c590f6a65333dc6b390bf02d23d6c5f0924913923e246018edd18ba47947aa8f5f225e3c4478c842b229205946d88bcd1e52408c9ef8d931afe3c9c9858ed7231e2c441838e9e9df705a45f0924913923e246018edd18ba47940b28db1179a408c6be93c795f23932662cdf71bea34fc7858d609acf4f840b48f5b17c249244e48f8918063b7462e91e518e62f4c7708db1187a3abc5f18f5126764e34a0f945b1ace35f45b98d4521ce2f2c85e8ec098e748840b48edd1192369c5f093791ea92dee7ad8ee116f548869f0816918ba3d6c924912f1e3210ac77e8ee1230a25d453690df169e48848d24b7b970e2dea985cc0302d22f847aa914926161c6487b4bd382d22f4c62ed3e11eb649248978f1908563bf4770905d1ea52f4e0b48bd3225f2f847aa8cef19e63e4a5e9d3e117c62f1476e91e502ca36c45d88bff204636940b48f5b17c23b8492489c91c3a3c642158efd1e06191c7b58ee717a640245c3912f17752f4e0b48bc51dba47940b28db117622ffc8118be1249236944e48e1d234a44bc5dd4b7ba0124692964cf11259136066768f5f1ea9302660791671eb63c625eecbd717ba157a73bcc0f182643e2956c64b255943ee87d8e77171f389445b543393360b8ca194cc197b22f5c821522d9dee48b478c4cc999ee33246608ed71a3639447884b9b8d8a468a5ddcbbb176e2e6a97ac83917264bd271bc5d921494e3e5558e37271d353665382951a995066631844f28313d3e7088d751e9d3c8613a8ca91e4149c65e585e724e1344660f8af91a214e7e6f98cad273d3ad660f8eb4a7ff2e3c9ff51fd981247f28fbcd8123ed47766c091dca3ff2dec8ff4f2597a63c92715cc6b27c238aa8f5cc6923d5415663490549c4b338c62e8e249e233c4432b5059843a416273ace371ce94e761f7939ca59b317c9664d39995234e297dc2f925f5399e5c98e66a4d732a493553eb86a24faa6a4cdc91a914a5e5558c63252d502e555940a9cc732b4731525d96e249729e1ccaf27854e8e63993a2a79b08649e653bd98c24ef273ec2bb1cf930166578c04a5d31cf49744cb3890a492a615cbcf18554efe32793bea78b0d849e253fd994a4ff2953cca5254d3bce6d58bf0a4cf2ff493352699bd649a2740ccad1d014f7e25493dea6af32ac9ab53e799564f9aa1bcb6f286d4c166539304a4133f5c90452279c3a) (q (ReplayFast.packedGroup 6 0x3fe427483051d9a48c491d50779dfa10ac5ef8bbd19862f846b1932912a2303c78c936b17fa1dec98d873d0406176c60a8bc11a42240c97a4c6b98d6319483b52f590e2318c97a528d945a34f473789c722ed358e77e842b1fae4ca4718837311e20a1c78e8ff917be2ef45f08cc31e323bdc9be8f1d1dfa10ac7188fd71ff2330c7dd92b71ac544566d4802317d9483e5ef8bbc9ac72f7c99483c31e1a2f8460c8fd71ff23c647ac8ef725d2393a7fccff91af235d495d4baf97c24ca478c8d3526fa3bda9acce0309b247ba9b3cbdf1779310e59e8d611cb24f1a7ffcbc90c1625440b48ffea34b358425191a4a68f0a0c1838f0ca1f33eec7ac92b71c9d346e2c2858b1d553c365de8fd719862f8473b8f191a6a3c3478a4bbd97c22ef468d8f552592303c6098cef19e643e29b0c77d177a2f847aa92c919de33cc5ef8e771a3550fe6ce8219287d4ed6631887127693ab64388c6315f22d0c77e8f03186a2aac8f491d5032a3ab485f8f27047e4ddc6f98def1f86507a756caf916863b2c7a893a3283d43c67ad8ee11e8e3a9c95450f58e32300c6d98d731afa2dec62e924921ea43c4756936122f62e648238b930b5a4372678cf5b17c64ca42158efd1e06191c7b58ee10aae192c99751e3880640d2850cdb518062dec38c8b0d013a43c45cc8d40a53b35cc5b985b1221d444e03e8e649e47300c7914cf7942e2dec62e92491c4e027421c91811732223c5c98cf7222623ac8204e27942e491a777d07920f737fc964534389524d0a968c00d1e8e37fc6f88cb118d232ac7538ea89e272f8c994842b283e3d449e792dea683380c7544f919b6a4442837d3351e4d34466cc932908563bf47ad8ee117c6367c6d58d111df23d445a3908b1d963b249c688390e7e0cf4837837f1cde4c12837cb731b123664994842b20de372c7c8910e9a2337f47208be3265210ac77e8f031eb63b84688852720a21ecc0038ef126823f0c620938ca683001c7ba8839194e3fb28d4d32908563bf45f191a8a517149c3e5928a996f043c53b904aa353370c6348ef91cae3d44746509397463ddc26b8ba9214a424a5d1cd411746410a970ccaf1fd941e68288d0120f1310655593769f574aa464fc2f523bd2dee5f1932908563bf478186471ed63b9c5bd4faf99523eba8a8cf5b1dc22f8c994842b1dfa3c0c3238f6b1dce46749bc4c7398e6369401f91c6a3fb0c4c9664f9397c23d5418382831f254d869b091fd22a14cbe785932e9f5f1fe44498c5f230f0ce484e52a79bea4a9a8c4cdf125554636201858717c23d546958d811c96300c2d8918d2312461c5b98faf0b62100c8c591871702161c5f08f551a5636047258c1d08062fd47554faf8abe3ebc3218b80982b1dec60a4d2b9a564ba440c89cd23163b62695c8190cfe100c19b8ed90126194c8c08e451a562be45b985b1229934ae40c8ed90126460476e8c5d0db247cc3298a6f06f244bc7ad8f110dc2463c33f8bff1822100c5f1932908563bf478186471ed63b9c7709249193a422c85f8d2b1e62327c77d8db11b522f345ab8fab229e13cc5ba911ca5b32f8c994842b1dfa3c0c7ad8ee11f8630e49c68ec11be61a4c6308f209a57100c5e48dad238d3bee994842b1dfa347477d4c9fa49e3d6c994842b225e3c442748f271c0a25bc64f8ed719ce47bc3d2883926ad327e6db81d320414d4e7a3921696af364c19b905699ef3d6c770904b0da23b0a5cccc5d2492043c5cc53e1a65210ac77e8df11bea347472b4b99812244726e1d12f1eb6370a615d14516e631749249429185644745cc914ca01b38448064c17a7c2305aa34d3e128d141769f0905c9a874f846a150bba7c242ea61cd3e1187134769f08d1ca24f4f848935431a7c250c27dfd3e11f7d48969f092249f6b4f847da52a9a7c24aa27fecffd19ed45769f0915c968b4f845a2518fa31e33da930d26119ed3c0e9f08f02a19f4f848674fb7a7c23eda882d3e1220945ce9f0917299a74f8466950c7a7c2431a76bced719ed37069f08dc09d9b4f8476650ffa7c243fa7a8d3e11ea13b2e9f08ecaa27b372c95f807d133641d277dcedb1df545d667591eea49f2f849278f54a59b373408492cca3d747ac8814dc38efa4b22a05c52702fe37dca054fab97c23d547948da90e7a46cc7d58878a62b260481d539997fa1cf49cc90f4a757396476088931cb234fc6a48ec0a76b37249da8aab2755404e2ab8eb6a803296c8d0521599d61b1490a53718a4e3d0a689ccf7194e32c48978f5b1e222f847aa85871b3636d46dd8fc11dae32046748ea92555491e04e92469d5337447544cb9997221e2640cbe11eaa1b8c32f8f92a2ab33a46ff915498d344bc7ad8b1125913aa63d28ea918ca31a48814cb9a302024a8e8cc6d0e2e37bc6e4930523a139966748e07233d44ce9f091329df73d6c7708d611cb239327a0d12f1eb634de01392c89c5f480c6a2508ba7c23d6c7708c3d1d5e2d1ca18946aa26731c46379132986f31cc61b4c2995f21f9ca1b8bcf17a94ca68978f5b24923c629e0c00d1fba2d7a96ac83918c621c496a5185939205945e9d1f320454b5696a91d89e633c2c6b08e591c9948268ce9208a6f344247264c9d970e359a7ebcbe11ea940a66768cef17c24b2478a90291ded34467208e3919da33bc4c3852b0efa4b245f08f151c9e) (ReplayFast.packedGroup 6 0x3b6c68e8bcd1722060c17c8f04a8972f8480a92611dc2331c8578dfd19d6113c8ef86771fbe39046458c911bf6432c6e482e3289638ac78a8ced1c9e266c7ad8a4f15963554215921d1cb2354c85c902722121b440878cb720823bd47418ecaa15f512c5f0901524c23b84729871919a2434400682ab1eb635542159269215e41d485f8f271b7a499a83acbe11dc2487472c8d531ea23b2c7468ec9226e3b6c6ce907505f2409a99bc7191dc23d6c6de9266a02b2f84606800d198e3b849ba90151be24db280acc6d202938de6fe8ceb09b2477a80acbe1198e3b849ba8c0d18c621c48ea8de1202a33ac8ef501597c23b8480a8d550856318c606887123aa373485f8f271b9235ec66393750c660aac7ad82db04b63bf490e8e591e56334472990d1264a484c68e8fc31db635b49c6919924d23b242d68da11c6e30fc1a89336a02b318c606887123aa372490e8e591aa63d447658fb51d1a369c76d92b123314cde8358e310a4e4cdc77c52b19dc23d6c5658bcd24264a32a25cdf9198e3244645944aa4272f847708f15041e244c9194c0d97c2384c0068ee11eb61f9c90e8e59181a484c6768e53215e4ac493092311db642e42518e49187e2dc45e781a11d46409a918cee11eb62b2c6aa842b1dfa3cac3238eb11a3a36741079230a5632f847708c0d001a484c85792b11aa63b2c85f899b202a33b47298cc71aaa10ac7ad8c91191637e463d90cb1b36380479388bd24cd4ac65f08ee119da394c7098f5b226e41d46c592b0a5ab2f847708d5508563bf479586471d6234746ce913720e942be5f08cc71dc23f7c8c450759dc23d6c5658bcd237540565f08ee11c263d6c5658d99202a44dc5e691baa02b331c6fb8df11b3237746ed8e131dc23d6c12d8d5508563bf490e8e591e56354c68e8ecb1f863b6c85f8ec9217244248138c7f0b5a3d3c80a8f271c6229dc8579074a4272f8466392131be23b847098c0d1e2a393c6cc8df519a243446fb92d524c240741a4812d18da31f48d5904f1952331c6fb8df11aaa10ac77e8ee11eb6487472c8f2b191a323c68e8fc31db64e3476490270da21bcc2d68d191c1250742b1827ea03b3b847ad8acb1e56191c80e92291d62395a96accc71bfa0a0c63f8ceb23bd484e6638cd121a237f46fd8c91191631ec8654f838cbe329c8d7522997c23b847ad8acb226e17d48de4c0d8556331c6488c8b19a237ac93490d11bf637f463d90caa4d3331c3b29268999b37949fa53159b724c52814cda9179646ea820c6d1208223ac825506588ae41fa9c1ce3120d5331e5f08ee11dee331c9c1902920c94e0e5f08ee11dee4e0c5f0873d1dc23d6c4a88f1517fe176c43c820319994e0e5f08ee11dee3cac3238f6b17822f3c5e49383181a42fc914926126d63e0c5f08ee126d63d6c6aa842b037e5064729921317c23b8478a8c0b1c9e329c5f08ee126d6376c2bb92d4a4274df49098f27279e1e927c1cc3f1c9242e47858ded1f06003441c936ca7072f3c5e68f2b1f8635b461f8c611aaa10ac77e8d1d1db642e45e48e571aa63b2c90e8c8d245249841a884a31a7244249f5873d1dc23d6c1e180f11aaa10ac77e87431df2115c40c903917f23f82914cbe11dc23d6c4a88f1522ce19dc7298ed92451484e5f08ee126d63012666d31b1ca633b41bc8e4e981b3b846a98f511d1a3b6c70e8c0d17c23b8477b8dad1b4636bc6cc921d1aa633346468cc71ea23b2c746926f1d92329c76d90b9221240349829213001a2b6c7a3916f270530366068be1194e32c47708ef7191633346688c8d191e331c6f68f83001a4bcc8688ceb18c6440465f4c0d981a395a65fc7b5101e32fa979cbe1194e3b8467685771ca64bcc6da8f62a5e742e490e8fb31fde4984806809d22113e0e6f68ccd191a331c7a3916f197f32fc9f38f82a5472fcc755502798da4662802d2a51dce40247958fc31d193fa650491c2a193373c65590c8a5ff192c65793bca76f3d545b98d7d167e2b2c2c38e4b1806511a76fcca51dbd3d565f08f54996b2f8465a4c77a76e31da86dcb7121b551ae5b88a0d1e7d3abe53391d4987b30f4757943128d541f603e907c9e933d2491b500780fa4682946d28d237531966fb815520a148c65e691baa51b2e848d9536f9e76351265dc44f22e941ce449909ca5c3035c9704fd7978e283498b4fa79ac2396472653f5994e4fd272fc2951cbd4dee66a8ea8a30f2dc443b90da9ba71cfc14a8dd326094a4e39f89e7034a4a4c90b4d5d8ff2372462f8caf1fda00345958fdd1aca35748c34eff9f763d6495b8ed91c9d42be1738ef89ac73bf42158bdf1ac642bc9168839194e3bfa8bbc23113224dec8bb4eff9be24d1c5de8dff1fda1e945958eff1f4e41444c88cd51e1a0bd47fa522d97be2ef46618be1245a3f5a857cefd08562f7c6b190af1e1a08c422c8871107241cc29c8f75235b15dc65391aca15f41dc6b190af1dfa10ac5ef8bbd20ee15946738e030c26103c26c91ef0fba272c5ef8bbd19ce159470191ef0b2e33b441c8cbaa15f13642b28efd08562f7c5de8ce71c0647bc3ee89cb215d41de77e842b17be2ef483b8e0319ce159417a91e1194e20e4631936ea0ef20e483b8bdf1ac63bf42158f0d1a6a08c422c8ca7251a042483985390aee3dd48d6528d9dfa10ac78e928d171638fc7eb8be31aaa))) (q (ReplayFast.packedGroup 6 0x38ba9cecf4727cd3f1677085d91d853dd67ba8fed1c263f12a1fcbcb287d4e966bc8b6f27493f5e7eb8ec0a11b05fc6318dc928824a5c438908d273932366f78c8c9adb42fc765535d979e2ffc9ae4c8d8e2e48da6a9caab18c6475a61ecee11879352e57c8c6f240631c46a54d559a3a3b6a795cee119be339c8b94c9f801a40546ee8839235a43446738c9e998f3b846538ded1f7e4056006883926d948ce6778cf31c9e392a61fd18f1ffa330c78853f186ca45d2909cf030c8d31e66768e529dc33b847ad895102d231e45ff9213179a4fc401f8da510f22fdc68f53f1a7e230fc63c8bcd24262ffc91990151e8e331c79586471dc23dac7ad89511aaa10ac77e8d53191a39246b690b91ea23c2c6fa92af27d238e46678ef8987f30fc63c8bcd24262ffc919901522d23d1c6638f2b0c8e3b847b58f5b12a21f9c90e8c8d191e2dc40d085db022238e471d92af08aa3c2c70492191a2931e69f88ee118f23cac7e18d6d187e2dc46aa842b1dfa3474919901522d23d1c6638f5b12a21f9c6468c8f17fe2f3c0d08d2f27e23b8463c8f2b1f8635b461f81a1179e2dc46aa842b1dfa347476d9233202a45a47ad8951243a39646468c8f1c2e00fc6068e55233238ec22a8c89100934be72b92af1c7213846978e3b1c121152919d3f118f23b847ad89511aaa10ac77e92e51e562f049198bc11e56191c7708f6b1eb6254456592e51ab632947858bff242600fc6d288790bb646cc33b8c2d1921356e6d88bc127e23b847ad8acb0fce487485c8e49187e2dc490c8d5b1b0e36745ff81a124264b8c5b58d15172246e48f88bab1fd1356e90e93f12172392461f921917823b847ad8acb25ca46ec7cb91371c9e356c93052339a3a3f0c6b68ca5187e2ffc72b81a1007e13842ed8c21246632469308d5b1c9d4fc66fc8ee125ca318465493f11ca6302c7278c79202a331c6aa842b1dfa3d6c6a98c911916323c8b88fd91db63a3468e8c031ea2484c6f59269217e4c947ce8f271c0237348664fd9991e31846458ca9202a45c402489ed1fb23b8497293f11ca6302c7278c7922d23d1c663921d1cb23cac64690b923324ac43b28d0d180648c422a9211234e3b6c85c8ca918f240547a38cc71dc23d6c0788d5508563bf490e8e591e5632446458c8d204e48c485f92111f863b249358d39221245949378df5255e4fa471c8ef910324cd47938e011b9a3d928d3d0bf1f863b24935916524de37d48d388cd1e2a37348ec4f1597c201244f68ee11e2a302c7278c79198e3d6c12d8d55085648747958f27266e4c949308e4124264e3c7e191091d9235d46d08fcd1c62243c73a8c311bb637848bb52b1a17201244f68ee125ca318465493f11ca6302c727901522d2331c7ad921d191a323c13f88051a064ac46c58ff91b3202d477092e518c232a49f88e531816393c63c90151e8e331c7ad80f11aaa10ac77e8f2b1aa632346d38da11b563b2c7e18ec924de42fc93492af27d2469c7b7848f1c723be4466898f279e41ba7fcd109271e3fe493052b1991e32a480a9169191a201471d827f016a382490e8e591fb2466485c89ed18c231e47a38cc71aaa10ac77e8ee11eb63cac6a992b11a3a3b2c7e18d39217e44247b7916524de37d495793e91c723be49a6905913b630ea7fcc71924cd43b65f08acb1b622ffc5e68f972376438c10791fb21d93d567fc8f549cef39dc7aa4d8197c2360289bcbe1226d4c8e5f09322a5db4bb47aa4f299e523d529bacbe126e94cae9958f549fbf2f847ef536b97c24daa729cbe11ca53da67b48f549c97392c7aa52e597c23c527afcf5f1ea947fe5f091fea1d72f84875525997c243b27c4cbe11f1148ae9158f549f833f047aa4ef797c23bda7eccbe11dc23c546308ca927e2394c6058e4f202a45a46468c8f1fb145967708f5b02d2459269ccee11eb605a419c8d3922cb00fc925526ba02a3d1c90e8c8d1b42367c8848fd524dd484690e8e591db6409c95892111b4a0ce469c523198f2354c7a88ecb1d9236749584c0397c227b47708c6119524fc47298c0318f240548b48fdd1eb625445658d5508563bf479586471aa632346478e8d1a3a48c47588f5124262f347098d9d217e49ac8d98f6f1c36263c4028e3b02214fc680a8c8b191e4fc263ccbe118f232c480a916922ca3b8478a8c8b191e31f406b8ca722e2496467592e4a4672f847708f150b160fac9194c7997c231e47708cc71fbe37c48578caf1fda1e9462f8c8f191632c480a9171009239bc4e38351202a45a46688c8d191e50648838ec71a62201263ccbe11dc2331c7ef8df1215e32bc7f687a518f2317c6478c8b196240548b8804923d237346e48d7b17863d6c527825b1aaa10ac90e8e591aa6498433b94191ca61c641f592672646362c79390bf1ea23ed474692631db642947bb8ba9233131e68578c8b19a232346478c78a15f2f846638ee11fbe37c480a916922ca33449b68ca70f4a506492c9106a20737248814c0d9dc23d6c3f38ea2a02b40549308c0d198e3b847ad825b1aaa10ac90e8e59215e376c6cc8df11bee37ac7a78d5508563bf490e8d1d26aa4b527a7cedb2172442463191d5204e299c7a792df20e942be5f0901524c2331c7708f5b159635542158efd1e2a48746488c8b215e37ec6768dfd19d6432c727844f1b92477c7208fdf2896) (q (ReplayFast.packedGroup 6 0x36cc9a190f315f22d1c7988efb217e32ac6f68cb11e4e344c955911110f6408476b8ce91c0e3aa2811cee1012645f476e8c5d0db247cc537881915a62ffc5f1932908563bf478186471ed63b9c8ce8e4916f62ec49d48eb5238e36148e4902316ca1b6c5c04b99a3160c3c36c8b7b18ba492453b8b931732410486f53079bfa1b448208f771c6238cc98350f397fe35f45b9902297c33b847ad881915a62ffc5f1932908563bf478186471ed644bc78892490b0e38746d88bcd0bb61b64537865323162f848a58bd321e62ffc5698819179a176c329914b0126460436c911b249234ac6d48fb11f124a348e18db5093e415a879cfc118d243cc8a58c5d23e62f346d88bff16f649247c58bff16ea1a5c8a78d9322213e2e86f928d1b16361c94350f39c9643ac6768b9121e63b845f1932908563bf478186471ed63b9c94e897523c943ce8bd930b231d4a1e94391109a0f3d6c40c8ad317fe44bc7888b7b18ba49242c38e411a0e463c7c98fc11a56360472590f3179a36a42ed8a6f0ca6462c7c8914b0d2e4a3486f50f38b0e44bc7ad8f111a0e463c7c98fc11a5636047258db51b66493c720881917fe317477d8af91afa46348798f8b0db229bc5f09287253a2f4c5e792d89f173b84994842b17c644bc7ad8f111a0e463c9278ecb217e161c7c98fc11a5636047258e4117fe36d440c8efb15f2463487984a91e4e3bf468e8edb1ebe3e2c61c8db315a64b5c9ae8bd3234a3b0444982752599341e7708e4110322b4c5ff932908563bf45f185871a0e34ac7e08c8122f64b5c2ed935d1d562ed45e08bcd00b62f4c7658c391df631a485f8ec124f63dbc63082750ede48fa683ce410b0e3d7c6c08d031a0e392c6d98719254632048748ad317fe2f2496b8a6f0126444476e8d8b236d43a65e98c69194a4a8c38c8db31eb620645ff8be3265210ac77e8f03225e3c4462e90e90db229bc329918b23e64d0c888914b061e362c6c98dbb1dae35b45bd8c5d249234a497d911c9adb33a47e18ee117fe4ca42158be326763a34a0f8edb1f4e4f1c9f78b7300fa408c7938bcd1ad943a6770881915a62ffc5f1932908563bf478185db26ba2f347e18c391df64f84a0f8ec10cf23a9c44990e8a2f73b8440c8be3265210ac77e8f0316f6317492486d90ca6462c8a2914b061e2f848bd8aaf223a1b4465b910f179a0be45c8510f9f8630e477d941f271a2be485e8ea51d8145ee7708be3265210ac77e8f0322f62ed45e78bcd17a63f0c7658c391df64c3c760517b9dc2462c1878653229620645f1932908563bf478186471ed63b9c8bd8ee118ba1b648f9865314de2ffc5f1932908563bf47818b7b1afa2dcc2d89023185636c47e18d1d1d9630e477d8e57261e3b028bdcaf91df64bec6b34be197924ea457c8c731df54ea60498edd0ca62dcc2d88cb31b1245325e9cee110322b4c5ff8be3265210ac77e8f030c8e3dac62e8f311cae2be468e8d7d16e62f342ed86d917a629ba951c81915a6161c7e086e11e461f8c53792a31fc12fbe2d8929d14ee0dec5f79034a88b318495653d98bba2c945b98d7d18ba05949ec9184a02719e48095003979e2ffc506887716e635f462e92491d461d8c3eb8af700c6400c8f9944517c24ea2a22d13f288a45ec8bf830f2046176c6c68d850e7a2b4c887887b21254c3e7708679194a318c57c932908563bf48978893261e09d49c694691df216c423a929d14ee0dec5699034a1cb2dcc6be8b7b18ba492488e90df2402439264ccee1194e3dac2c38c991fba456c95492ff2772336c770912f1eb63c44927918f15f23604994842b0e7a19fc8868bc91b0219fc39e8bff225e3d6c788924f231e19dc2ed80931dba4eb2886cf0b1ac23964760935d14de443467b93091a7e4e247934cdb99023f0264cc44f18c631b45c98ca71b024ca4215912f1eb63c445bd8c5d2492161c00691d5260a3b449b68dc91b9a3f04720924f1e4e1cf48c789810a4619dc64c8edb1d622aa46d193150872460488e888f174532667708d611f4634fc5d18cf709dd4ee62278c631fda3e1c9dc87a4a2b73d04675912f1eb64b247018b9a9f0f33ac631844f1f0d45b66088ceb001a45b48978f5b1e22493c8c786771db145b69b68ddd089e477a768cdf10cbe3fb2667cee12552035c00693049f4f3b847d34d439dc23bf46a190bf1df23c9c77082e7199d311e7888eab12a23d6a622ca6718c631146238ed122e619e46558ded1b9e00343d283b522d245b49e7883922b63b842bb827f14ea326466d893d1f6e3f9466c90faa2b73b843d293cf1656456c7628e69076a299c6e68df9220e38148ba91eb1092420c66e91cd1f6e33649e94ed19da23b946798cef0cf232ac6fc8dcf228e31f4a1a9217188a517a8a3ccab1b9e451a768ccdf19ca32ac6fc8dcf18c63b428a3ccdf19ca37346fc8c6314ce451a8b9ccab1bda373c8b98ee10cf232ac77293f5195637b46fc8dcf0f6a3d1c006921d1f06441c631901ea7eb485c93d8c4516222874a2f8fb6a2e70f0493d8b11143a45cc6fc8ce519be318c76851739dc20ed490e8c6f1bf2433c96491731fbe43449b693f51bfa31ec8fb90cc991f2f7c5de4f839e8e00346fc865f1f0631ec9b6521d8dc64aaa7c1cf47001a1ed46fe8f83052a47aa667d2a914ce3734a1952af989e417a717cc6f18e2) (ReplayFast.packedGroup 6 0x2f346788ec11a3a318429e80d7277a15dc7308b2f278a3ac47898d3f1b4612a41829398a76f3b845f1932908563bf478186471ed6161c6c08e4b250e3cc457c8b731afa3c2c6b08e571b66408c39e8bff18ba439c8c093b71b4636a46d78eb11a3a34fc1c6873f201a35346128e3d1c623f829dbcee10b0e36047258db317fe2f8c994842b1dfa3c0c3238f6b250e3cc457c8b7318ba35f487393b717c2395c7468f511df242fc7858d611ebe408c6cb8d791ae63b0c7938d3f251a05fc7d08d1c9b2f4604811873d1b6a415c6be8db31b2e127c8ff52879b6a408c9d68bc9176236cc5ff8c5d13924a1c0b250238b0e408a5f0c58717c24f045f1932908563bf478186471ed6310c8708e3f278e44bc7ad8f1117c22ed48c78d0722fa44bc7ad92c919d24b428bec83926ad38fe5b98e3f17923c2a71fd0e10b6235f471f8be1176a20645698bff18ba49248be809321ce4c9c6c68db318423e2486c53c19f82408e33f877b2045438677090e1278e37c48978f5b1e222f845da918f1a0e2f8c994842b1dfa3c0c3238f6b1dce46747248d4b180a3b840068af9255143867708be3265210ac77e8f030c8e3dac71f88191dce2dc45e790e1278238fc870917f1dc22f3c5b88be110322b4c5ff8be3265210ac77e8f030c8e3dac77385871b6647947258ea31b021f5c61092d2a2ff3d6c5e78b7117c64ca42158efd1e06191c7b58c43278e37c45f08d0710322b4c5ff912f1e2231743b187d723e644fc8a19327176235fc6108f0b1dae3d7c67492d125554f0675191e4a1c32f3c5bd8b7117c22ed440c8ad317fe31749248d7d0b624382621cee1278e37c471f8be1176a20645698bff17c64ca42158efd1e06191c7b58ee7233a39245bd8c5d2492310c75a8d7d16e616c49e08bcf21c14f067708d611cb23e9c9e3912f1eb63c445f08bb5231e341c76091a518c232bc1a893c1180943868be806321ce3a945e890e0a2fb45f48bf9183206a2e046bc8d731156423a9e3cee1225e3d6c7888be1176a463c7948d0717fe4ca42158efd18ba161c68e8c391df63b6c9e38d7d16e649e47708be11e524ca42158efd1a3a3b6c61c93c70b622dcc7568d8d23063b0c0318ea49d5b3b847ad8bcf17c23ca4994842b1dfa347476d8c39278e16c45b98d7d1ac23bec8978f11176a463c5698bff18ba439c8c291831af636246bc8d73236e3ab469f5279a34a3b046308ca906a22d7c0098fdd24f22f8440c92490cfe1dec8c690eaa4f339e47e09279275238dc72b8d991c962f246598db323094ea67708f5b17c23ca4994842b1dfa347476d8c39278e2dcc6be8efb225e3c445da918f1a0e20645698bff18ba161c7608c61195246941a88f2116be395c7ee8bc9275238dc9938e4b17ee36cc8c291c8976b161c2c583eb204736047254be19dc2341c994842b1dfa161c5f09023176a2f045e78bc9261e30446958ceb1f824f845e98d0720462f049878c110b0e34ac7e08be117924f845e792a318d243c42c3930f1a563f046838c111bfa33ac22791de97a730e477d8bd31d82318413a8e81247e1ed43288ff4a0cb31a46fe927b19761ed2951cee119d62f8c994842b1dfa3c0c3238f6b1e623c2c6b08e591d82318406b936d001a1e947ee8ff50ca22d7a987cee120462f245f0881915a62f8c994842b1dfa3c0c3238f6b0b0e3604725930f1b324f847e08db5254637bc6f68f311e162be46b0918d1a7e273483252a39dc244bc7ad8f110b0e36047258be120462f2498793e12546463c7e08bcf176a2064994842b1dfa30e477d8bd3278e4b642d8929ca61f3b847ad902317922f3c5da8be117c64ca42158efd1e0644bc788930f1dc23d7c7ad902317922f3c5e08d0710322f8c994842b1dfa3c0c3238f6b225e3c44955800d1fba2fbc6838f5f2556408c0068f4726863b845e78bc110322f8c994842b1dfa3c0c3238f6b1dce46745bd858715f24244a0485b118d24a6c94e8fc0a6873b849544bef9e623c2c57c8d611cb23b04630889301ae2d7c84e83510ff2463c5f78d3ea61f3f0c68e8ecb18723bec5e98edb1d82318479091a5261e463a8f1cee11ac23e9c8d28e5916be3b0294ed29d08ae0dec8f150239dc22f846838f5b10322b4c5ff8be3265210ac77e8f030c8e3dac8978f1118ba49242ed86d914de47cc81193431dc23d6c5ff8ad31032176c8118a6f17c2341c5f1932908563bf478186471ed644bc7888587182234ac7e093e126164a745cc8af9231e3cc477d8e37195631a4878530b9dc22f842c38d2b1f823d6c5ff8ad31032176c81193e1182233ac60d8d0717c64ca42158efd1e06191c7b5912f1e224c2c77085871a563f045ff8ad31032176c8bd8df10db2194c6838be3265210ac77e8f030c8e3dac5bd918b18d23cc47858af91ac216c46158e591a7e3b048068d5ca317161c6958fc117fe2b4c40c85db22f637c46088ceb23160c3c62e86d91a0e2dec92493070b0e34ac7e08f5b17fe2b4c40c85db22f637c46088dfd19d6317436c91f3231629bc683912f1e222dec9248e13284248142d890f31b1e2f4481090df1dae1b445d08379200238f482987b30b724fc48d152059dc237f45f1932908563bf478186471ed63b9c8ce8e4916f648147c35307a60e2e4c88e530ba31e13649858ff518d21e9472b8d1d10724db29a1cf5f1f12))))) (q (q (q (ReplayFast.packedGroup 6 0x36ac6cf8efb228245428c1d183164a4c9a6c3cbc918e546a67708587250e3f045f08f5b17c64ca42158efd1e06191c7b5912f1e2246a47988e5715f23a347a890bf1df2361c9f08db11e5243d4a238ced1c964f7c79386211c023fc48c78f4325914f86770932908563bf45f08be31cae3a347a88ef9217e3c0c3238f6b1e163cc457c8587250e3f048d48f5b225e3c449f08d1d1902329c64c8587250e3f048978f5b243a1e948aa92c8993332d464c92a31d86400c41c918e9fe3194c5ff86771fe22fac2ed54479afa2dcc7ad8bff18ba36c4a238f290b0e4a1c7e0912f1e223d7c65a8b9119d6384c94c8b731afa31746d8922123f2450a94cd18f1f2613644e585272531361e770932908563bf45f08be31cae3a347a88ef91e06191c7b58f0b1ac239647988587250e3f045e68d871dc24ca42158efd17c22f8c72b8e8d1ea23be485f8f030c8e3dac7858d611cb2161c9438fc1179e2f3476093e11a3a035c64c4d879b0e4f8468e8cb503ee39bc90e4d8797822f3c6c351818b0e4a1c7e08f931c6d361e5bb8ec0a50f3b845f08be3265210ac77e8f030c8e3dac9438d8717822f3c5e68bc9230245b47ad8d87179a4a1c6088be117c64ca42158efd225e452c63b8edb1d1a34747a88ef927fa3d043da9215259145b67988f0b1cae35847468d1d1cb23d447608ef901ae2ddc7ee916c96ef14f4a22514b9eb6361c5e68bcf17824a1c6088be1265210ac77e912f1e22422c77d8e2f1df237b43a18f4116fa1ed490a914b1dad46067708f5b1b0e2f245e79287182233ac5f08be3265210ac77e8f030c8e3dac8978f11012646048a58ed725d2380c7188b771dc2024c8c090231eb61cf4943914b066e389c04991811eb64a1c8a592e91c62408c39e83371c8a44bc7888ed71b0e2edc6cc8da31b5e2d5c65c924723f6387c8c151fb9dc232e46d78d9923f5491e7708bc9179a2f3c5f1932908563bf478186471ed63c2c72b8d611a3a3ac472c8d3f1ba60aec7604b579dc236bc6cc8d87179a2f3c9438c1117c22f8c994842b1dfa3c0c3238f6b1dce46747248af9168e352c9048b571df5389e82b8db9182244bc7888ed71c06361c5e48bcf17822f845f1932908563bf478186471ed6389c6ed9247179a4ca42158efd1bda355463b52479e16395c6b08e8d1cb23d4476090bf1df214f4a228f270d8a1b549474e27812646047ad928725d238c46c38bcd20461cf45f08be3265210ac77e912f1e22389c923918f1eda31dc76d8e8d1a3a3d449278cc71df13db67708d8717922f345e78bc1250e30445f08be3265210ac77e8f030c8e3dac7858e57234a3a3468e8f511eda3be2713cee115f2024c8c090231eb61cf4943914b066e39148978f111dae361c5e48bcd176e30445f08be3265210ac77e8f030c8e3dac8c18e1f1c4e3b848fd4e279e16395c6b08e8d1a3a34fc7a8900d217e326477c4b77a11638bc7988ef90a7a1d0c3628f411d7547ee9438c111c06361c5e78bc119d62f845f1932908563bf478186471ed63b9c8ce8b7b18ee4a6c76d94091d1a1ed47a891a1004e3be265ccdaf1b32361c5e68bcf250e30445f08be3265210ac77e8f030c8e422c77d8e2f22a22d5e85f8ef9057632628a5cf5b225e2f949644d87a50e408c39e8d872296363c6c28b570126460419b905696af4a1c811873d17fe0de443c4d87a50e408c39e8bff0ca60de443c514b9dc2452c94390230e7a2ffc6c38b5706f232e28a5d287182233ac6fd90230e7a2f845ff8be3265210ac77e8f030c8e3dac773919d1c9231748a4914b23f643d48a78af9168e2ddc5b889791f4e42fc77c8d4b23ca176c76d8ca9012646047138d991b5a368c6d48f0b1d623bec6e78f4125820a7c14a8c669c4f2f8c994842b1dfa3c0c3238f6b1f4e4a1c60890231eb61cf48978f11238e4a347858efb1bda32640df82bb231e389c8a85287a0461cf45ff8c5d0b0e3d7c6c08e4b1b6636d494393c526b647ec7c88ee117c64ca42158efd1e06191c7b58db321ea2be46528be1168e3be47a090bf18ba47ec8a58f5b17fe3b9c8978f11012a1c64254914f231e47947938d7f1b0e4a3476b8efb257e37b42bb800d1f653e467c887e314de176c43c897917e6453c6c39056a6b74f142c38d811c9636d4811873d17fe194c87b82030bb543d65b98d7d17fe31748fd914ea78b3b849438f5f17c22f8c994842b1dfa3c0c3238f6b1dce46745bd8bc1179e2f349e28c7721ea3b6c6cc8da31b5e3a3468e86790aee3ac494d8f51242e3be41e08f4126b63e7472f8c4d1a02420a87acee11eb62f345e78bc1250e161c6c08e4b1b6a3d7c8118be117c64ca42158efd1e06191c7b58ee7233a44bc7888af918ee3b6c7468d1d0aee3d446f68ef926b63efc449800d1d823ecc9d1918f2212027487a53c59eb62f345e78bc1250e161c6c08e4b1ebe2f84994842b1dfa44bc788908b1df63be46f68f410aee38bc9e2874322a22df47a3800d1f66463c33b8f2309de4282717cee117c64ca42158efd1e06191c7b58ee7233a39247174c779dc22f345e78bc117c22f8c994842b1dfa44bc6b08e591d82318413a8c771d963be433c8c170a7a4ab263bcee118ed4a1e77085871b02392c9438db51ebe408c5f08be3265210ac77e8f030c8e3dac72b8f0b1e623a346b08f511cb23be49db8bc1179e) (ReplayFast.packedGroup 6 0x387c1e7800f1c2608dc5de9119223637448e093d7259231747188e1117922f0482a867719f633fc7208af9167a197c6f7922d0e7a1ddc75591bf17ee2fcc6938dd31bde37ec61989e7186a3bf478e8f091b9638b49e9929323ea0ffa61acedb15f22d0c781864719de30d47b58e8d1dce3c2c7a890090cf23be47608c1718c241ca6e9cf0b1ba6357a9ebd21f22b64aca921cf5b1dc22f345e48bc120aa19dc6768cef1c82490c33b8c1918264f5c7ad8ee1179a2f245e090550cee33bc720865f254a3b9c8ce94690da23ddc709810f198a442469f8ec11ac2318c77753d7996a48b2921ce4f25ca3c645ec8b8b19823ddca348e130182490c91d8ec11dda31849eb5469a6523b849528ee715f22f8c761923b20123b6c785934d1d823a3433c889304ea31847e194691d993bbe7908f0aa2b742f476050559c82283482a4cb5a5923bfa7dbd2c91832197c77f922c9bc731a42ad9028a0ab4b245ff8bcf26ba2fac08851dda5921cf49ae50cb9be6279c6e78dc918de37e447c90cb20da1cfc8ee51d79e8e4ec27accee11eb23b0c6b08e5906723b047d38af916e643da7accee12592372490d945f089e318c60c8f591c9e358472c8fa723aa47a48eb91db1fba065482a8df7245a3ebc76081a11db141567708ec31f4e2be45b98d611cb241543fc90f71d814156770945f19f637246fd8cef1f4e3b8c82a8de31ba22f9c7db545f97be3c32a15cee11f4e1fe4a1587171bde35747058d611b9238446538faf11264eac3d680131fba33fc7728d6521a23a44628945ea85b2f849948b731d8250b499e507d9c0e41f287accf31e2143de5f08bcf03423a8a757cc631b9a3aba794c9431e112d6e6bc8b5a9aef35dc9944db39bfe1df49dd4c9394ea324c36f528b98f24b9287cd2c91a2e346c1f590f898f331e4727518199d2330c3da91a11c062eba997cee1179e2f2499751e79dc231c463790fe97bb3e4c5ee4bfba6522fec3d491e698ef37f4141905097372be47d38f6b1e1541ee1e19328a59325449944f5b949e4ca2897c6b92651422e16d9328968f21549944f93898a4ca2924c0f1265131a6565932898bb1ccc9944fc182d24ca2943c25b26512f863f393298b0e2f8c994842b1dfa2ffc5f092871f8231746fa8c6924923e4c5a3908b225e3d6c96492490b0e4a1c7e0852720f631746348b9aa1173be48458f511d1a3b6c93e8c771e8e460483d90151c964a2c7658db31b7a12a479490f521ed2d1e7708587250e3f049248c5d18d237d45f0932908563bf48978f5b168e3be42938cb51dc24ca42158efd17c22d1c77c924918ba456c8c04cb5996a3bbc770932908563bf45f08b471df2161c9438fc118ba31a48978f5b17364b22777c7b31ddd41ee2c392871f8249247c98c5d18d237d48978f5b0f6641ec8284b9b99d237fc5cd52499dc231745f08f5b17fe2f8c994842b1dfa3c0c3238f6b1dce4674724912f1e2249248c78677176a41946a59065225e3d6c788918f17fe506c5e790031fe243945e890f49fe344bc7ad8f11231e2ed433b8bff2492194c7f8925906f20442a0dcc5d17c24ca42158efd2836422c71787431df1352e57c8b471df21d0c56d8d4b22a22dc45e789eb1e7e1f5c8a2913f1fe249641bc8110a8373b8462e8be1265210ac77e855704ea3be4a188ec0a0cb44bc7ad8f11231e2ed433b8bff0b0e4194a0d8e4b1b0232ec7708587250e3f048978f5b1e22463ca0d8e4b1bfa33ac7448b7320ca19dc62e8c691bea2ffc994842b1dfa451487a8d8d1b622f448a690e51c3e0f3c7518ed71902468477d8c390f6a3a047604cbb8ca60de4088541b9d1241945da8db321ea3fc2744cee118ba4ca42158efd225e3d6c5f08b471df2161c9438fc118d237d46528b7d0f6a45549644c818b0e4a1c7e08c5d22e6161c9438fc118ba37d46558c8118d22df47a3800d235e32c46e78be1265210ac77e908b1c5e3be46308e892312284ca0d50658b0e4a1c7e08c5d18d237d45e0906516fa32043da8f47001a4aac65a8dfd197541965e68c5d265210ac77e8d1d1df63b6c63b50e5a1ca36c47708587250e3f0462e8bff17c64ca42158efd1e06191c7b58ee721ca359c7618db31db6392c68e8ca51902419262ecf5b17fe44bc7888c5d23522f2401f91f323523acc8d4803f17922ec45ff8c5d0b0e2dcc7f391851b02308401f8bc9249636046108b731b0e00fc5e48bb10b0e4a1c7e08be117fe31746c28d891a22439c5379182a497492c76e93d901264c9a8c2ce4b1b66461487a90e70ca646dc8e48d8917ee460a7f3c587235200fc7f38db31b0a392c6c08b7b2292492a5bdc03f17922ffc329837910f13f9e5b991a9007e2f245d88bff18ba49248c290f50ca6176c43c820306f22fdc92c8fe71a3d3ace7708d8715f23bec994842b1dfa2f845a38ef91f4e3b6c5f18f030c8e3dac7598587250e3f047c98ca71be23b9c8ce8e4918ba2dec75a8bc91696161c9438fc11b863d6c89787a522aa4b225a5cb4b180a384c6a58b7103423cfc76a8c069d67161c9438fc11b8637c46538be3265210ac77e8f030c8e44bc7ad8eb31f661e948aa92c8a3e7463c33b8bb50bb61b64049865323e63b748a78d852495453e7708be117fe2f8c994842b1dfa3c0c3238bb1179200fc87a914f15f22d1c5b88fa71df2471c6398e2f1db6)) (q (ReplayFast.packedGroup 6 0x48ea6e0caf9233a279c5a090d71b1235cc94d8f3d2475307e57c8067183e37027bac20f12263c42943d2871ee950fe634943ea74b4e949944fd797c23f5a9aed2c926b94eb67e093aca64f4b249934ba39eb62e8a814cc69205143b68769328a51b31a49464fab9dc23eaa83dd07b2629469677091a49f6331a47d84c419dc2310286dcbe121b530569648c149fff3ffc9944d1ba592346aa35cbe128d53bfe9648efe986330c485f53779dc24dda899cee122653cc67708f30993b3b8464e531ba6364ca26b3cee11acd3e4e7708ec2a3cb3b848f24cc59dc233125c8cc69172133067ad8cc09b7f30a499452099dc24822992d32526514f969f29328a6fb4df4994508ba11636fa984d08b26114e2e9c59328a4e749cc9945455a5925152924cfc12759305e7708c16a5d341ec974533fa5924cfa603cfc1180d4b9e77092e6a4ab4b2492a533da67a4ca2659cfc11965494e92993289e7b31a45f08f3ca5fb3f0497e4b63a50e49245b153bfa77e4ca2a1dd43b2651449e7709126a59f4b3c9944fbf9dc23efa912cee1244949765f0925ca8532f84a145437a86e4ca2804cee1201151665f09458a0c3418499453d1a50e4f42611cfc118454d2e9a59328a69b4d349944bd597c22f5298bcbe1262d459e8b39328a8634df499452a99dc24aa295ecfc125793bce7e08ef2a39f473c994515d9dc245725a2cee11689435e86b9328a6cb4d949945271a4e24ca2933d26726513c9e79390be9f2f31a47cb520b9dc2482a7d1cee11f45433e77090cea20b3b848824cd39dc2334a863cee1218d37067708dc09edf3dbc85f4ef99df250c287fcee121fd3c7e7708f1e9ac33b846b0519d9dc2467291dcee1247548e67c992389d3341ec74c4fcda50e3f32877d0ef2651438e87193289d472f847514bf19f822fc274acfc11d292fb683d8bec9c8b41ec7224ff39f823fca68fcfc11a3d3d867c98f609db34b2476c4f99a1163e62693cc5d1a4d44be89790b6a16b44bc85a51c99f8247228e3cfc1238d46f663491bca37731a48dd51b998d246e28dbcfc1236d46d67e091b4a1034a1c840507fa0f641fa8d8cc6923612d1e7c9855e9a4731746914fe1a0f63f8282bd07b20ad3de68458f78a0973d6c8255049a50e4122823d287208d41167ad9044a0873d6c821503fa11640fa769d08b1da540ee83d903aa073492481c5035a49240d2817cb47205d30f69648110a1774b242ed4d419eb635027bbcf5b1eed3cfe5f08f3e9a9f49246a74b81a4922e02755d2c91d553b2e9648878a1eb4b242704e97968e3a5a750cb471d413a965f08ea4a1071cfc8414ce799ce4d0283ecf2127fd4d065ef8bbc9e57003479593409e5f3cbc83e4c21a592176c61084e09b17422c6c58d891ef14cee7e1941ea30f2f848c350bfa17e50c290bcdf313ce06543da8e9118a2485aa18d43118c24cec63490f51c3650c476590bb187a2d0c7a8945b1c262f348d8533ba67631a4a1890f51c363b2c85d8c3d16863d44a2d92811c3242ec5a18f51187a3b2ca18928b04ea507c5e28e9b27994a2e634943118c242ec87a8e1b1d9630f45a18f5128b6224c70e8ca9213a1eb4891928b172a4a847468edaa51746ac60d928b271a4cc46a4941f10e22f148d98e7f231e083c7885281979a46c287acecb217635f4a188c3d16863d44a2d90f517662dcc6d8d3291b622f34940533b9f8242eca188ecb187a2d0c7a8933b1d92224c654909d002639e477490bb187a3baca184ee9a71a3ba4a0f8bc51de53ba66f38e80a5173b844ba8ec31d1a3b6a87ad0f5286242ec61e8b431ea23b2c774928a9e2348cc788528b979a4a2c7e08e150cf2507c01f8d1ea5174ca45e688931afa2cfc654827f16e6318477287ad1d1a43b476d8e13279a4272788d28b1e214f363fc938d254235cc9e650f5a65250c485d8c3d11262d0c7a88d7d167e3b2c6548ee91d920e3413f8b7318c23b943d6933b213a384c876533b9f8209d43fc941f271a2f147794eeb8ff23ebc6e48eeb0025516e6d38da5271a42f4a0f4e7f98d239fa765d0bb1686516c76553c38ff24f0aa2dd0bb16863d44a188c3d18aa507ca2d938d1f8236ac5e48bf0a1a300349b691ad1bba3e1c868545ba8563a3476d522b98d246c48dc8da91f6e463c1ca85e7245550c677090bb168650c47a88ec116de3a3476d945b1dc242ec5a18f511d1a3b6c5ca8ec2a8b743dc7d150bba1763b9ca2d8ee1233a4cec7248d2d1ea13ede77b8fb71dee306487a92ec9f6f3da46778f10a8d349242d88d4e9e433b845c59008a22b41ec6da91149f533b847618edb1d1a191c7e18f6b21b94bde83d8fe120ae38c46cd8ebaa1bb3b849948f93259236c47618af916e635f45a08b3f1dce3c2c8048ec118c243745f2920ea1bb2ef46748bff179a438c5d991f921ba4bdc13a88931b9e38a433b8fa91a2e2cbc25191011bae3c8297bd2391c3e4fbc916873d25ed40167708ec31db6323c95290051e163b04656915b28d1323e6618c8e97bb2f3433b8bdd1f6e4a945ee92431782415433b8cff22323d6c720915b0da22e8c7bb8e311c263d2288cd32f112635227dbcc131f6d3d264f38df31e9250228adcee11dce40248ad4bdd9f263d6c9218e11179a415433b8bff19da33bc57c8b731c82393c9728f1917b22e145c5921b19822f747b08f772132) (q (ReplayFast.packedGroup 6 0x37e48268a9b1d2237646cc91011766438a6c7d2cb217239247d38faf165e38446548e0b1ac24eac19c80131aca01246968f0326c63be43fc8c5f1b9237e482d8dd91b3244045d990e39f4e2be45b98d7d1b6232cc6abcd1d1cad4d8e19c8fa70ff2382c7088d6119523ebc9d5936300260d947188d651aae314c86253639f4e0ce49c487f918be382c7088df91866358465488931f5e4eac77587ad165e07dc719844f00920d948fa8ee5224651848839363220e3e9c57c8b731afa486c6e8910117662ffc6d88fc3283e2f247a290e30856363c6c68f791e4d4d8e8828b05064a4d8c0e590c508aa1c7c2f58c952062440a8d5c8871eea463a7bcc00f1ef14b2e7d18d611f4e2be46be8b3f243634fc9658e571a3a369c4ba8b7321d9518667991ab28c14b2e85c8e491a5a3c0c9658fa715f2358469f8d731f4636ac7e68fa715f24d3477c8fa70c9614f457c8b731c6236ac6b98ca9288a004c7968bc920c14b2e6b08d3f1f4639647d38af91d824b2ca1d933aa18b32a4325853d218a2dda7b8cdad1b524cea845cd1721163c72829c9090b72414482988851ee14fc69f891a0971b3d445c68d991bda3a1c9e68b8d1be248b46f28fbb15a6388c5f18f6b1abe191c24f8f031dfa41dc60f4e8799663c2a83bc0210dc23c2483b8d16983f3f84974877b1e212e366538b8d191e4f3478c92e51f76307c5698819256a3a1c9a685b11aee3b048f79253279a206474392b51836302ca2f8cb5245a37f49b688392516345a929cf111c9e494c9558bbd23f22f248cb8cb10f4a00347a38c8f1c32449c776919d22121c5c9bb5197a45a1dec7558bf5170147be60f93cd171a20646bb8ec1269a3a1c95a8ca723de306c605945f196a48b46fe91af0336465c94591092666345a8f7cb8d15a620642d891ef191e2b4c9e68b8d103216c47dd8f111e324b94727925323f22f2474392ab001a3d1c3d28bbd183e35dc7608e59269a4ad46538cb1075a1dec87c922d1c32449c776919d1e3e442428a8fa4a3df3aac5fa8b809bfb37f456987a523de136468b83791a3547e65b98bff1afa2cfc647932721763d143ac8c1d23f22d1c1a18f249aef2dcc40c8bff1afa2d0459f8c8f1e324b945698bcf1d4a35dc61090df1c9e48047a253779b92318c00687a516564a0c8f48d651a6a38cc43893771a2e38c41f58ba29f5746747248b4126de3a946b34b8d95f2323c9e68f1925ca2e345ef8bbd194e2be464793cd1e324b945698cb11fbe37fc6748ea92312517c72783791a363eac68b4b8da45a20647438ed91c9e4aac954800ca6df31c4637936ea79b4f3441c8b8d1bde37b47b0920b2576308c7764b8da79a2e347b08af8a38f482c8e38eec971b42449b692a9001942462b284591ced4f369e68d16a24f449c84853cd97b22f5c9e68c1f1ec22be474d8df117164e9c5c692a9001a31c46378d451e762f3ca358e1326d9307e60f8bd917ae2e545f19275183e3c847738f6b0c8e3c0c5eb8bdb17b241ac721912f1d364e4a5cacd17279a2e54006906b15f24aa29e6d3cd2459307e7dd8c8f15a620648358c1f1b3237c49168eff1b6a1dec6249056983f307c0068e8725c131265f98c46983f2be46248c1ea4eb41ac57c927518922f645ed8bd7244a44bc74d8af924ea31246578e0b15a632c46f893931a2e489c90e9340a44f3fb47098b63244d4e361f58f10a79b16149e64b959d3637c45eb8bd9195e382c7f68c051c26489c68b8a770b0a411274dc6e30cbe39da897cefd103248b446e93cd1a2e358c784802101aa44ba9e6c6e12656410a90ecce91c314e4e6f88af9195e32c4602934119d23862624d2b51d0e31246f89393189237c495a8caf15a632c460c925328be2ef470c921ca72734d46fe93931f763c4456983791a354e4e68b84d927263012624c81915a648b477f88dd263621ec5c04e87991e3c6440c936b1fbe345c91691671dfd41ae6478f611e3241ac7ef90b7245941ae6478ad310323d8483580d71be23d8463092b5195e32c47f6800d0f4a3f747438df1195e3fb400691691fba323c56988191ec23eec63092b519623064a2f9253177a38645af88930aee0d4484e8d1718920fac6498e3b188d3a1e69a8ff50ca22d7c9a58e191b2a2fec5de506ba45a32d46048db50ef64c6c68b8eab1c6606fc1a88bf31fc2415c7188d9920d63a1c602528b9f762b4c78883791a35494e6dd92529c3337fc7545281857637bc9168fdf1ab93d46647921b1f4e358478c8af91cb24d3469f8def201a3d449168fdf28b63574760545b9f4e2be47528f929ea320647d38af9080635849a68d3f1cb23d443bd935d28563b027a8d21b1dfd353e20186e122ce353c7888bf9142e3f8285bcc8f1e324dac68b867722ce32d28b8ccaf176637c46588fbd001a31848b84c5d9f8a068479f51e39ac239647608c6123c542fe5e48ef2a62b3b343234f999af23e627adc6471ed63b9a7ccc4a91f31440e6fc910298ef3d1c3d98ebf191e31da869c33d191e4ec43da8f471d7e449c3d98c7798ee434c83c8dff26813b465b789eb1e7d499e38c9266a25b3ef4768912ca6a71cf475554019c0e50029c5c3cf2715483e013920ea02b19e46f6936b26a640527e0cbbd27de48b2964cf971e2131a62ab8af916863b343238f6b1dce279c8ce8b4116e6435c6b9929b21ee) (ReplayFast.packedGroup 6 0x4b2c77e842b2146345c3bb8f091f4e2be49848f1d1b96486c94f8c8f181234d47018ce71f764adc36a807d27a604cc7ac8f0ea27b372c70186d5257e44f4171899b031e3cba851d1cf21723924696945b1d9a486c9658efd08563eec6b08e5921463b049938d991be637dc7db8e951aad4c9e6b08e5921463b045e793271ac239648518ec125963bf4215921b1f762f3c7d18fa717fe06849ae8c211e221dec8698fb6a64f3e8c6b08e5921463b040d093269aaf507c7e18bcb1aae40a47cb91f49f474b2c77e842b191e486c78c8fbb1ac239648518ec11f463bc49a04fa39c824dd47db873d26b9428e90d92cb1dfa10ac7dd8c8f1e323e9c3fc84a321464dd47db873d1f46263c63082031a424c6c7d78d3525062cba851d2cb1dfa10ac90d8fbb17be2ef42518fa70ff23bc41a88fa3131e348418990a3165e3f743198fbb19d2080c9ac8d3528be4c6c4d590711f6d3e8e8e790b91c9234b4a2d8ecd1f464cee9938bcd17924cea993cbff239e42e47248d2d28b63b349658efd0856486c7dd9327217630845fb8f11041e3f0c8e4941e9de338e439e8fb71bee37fc19e90510f66001c7788c40a8b7486c9658efd08563eec6b08e591f4e2be42d8945b1d821fe46a792cb1ac23964a2d8ec11f4e2be49678fa70ff231846fb9276a59f3c746bc92ce9a9f3edc6a78d17234a3bf4215921b1f763e9c57c85b11f6e353c68b8403191e3c6497288191db23bfc727937d182a47e478e8d21178247f26a7c4751a9d49de19c9276a39f4b2c77e842b239e4d026a9c8711aa530066008dbb0e3243ba845cefd085638c429386212115473e96591cf24ba3bf421584a31a2e3e9c3258e1324363eec57c8d610a7a3e4c63f8c7b067234fc6b994331e3a003c984852302323edc6c58f7b208e1d4c79454339f7650cc95f877d1f6e19dc04e8c48a4bb3e4c9658efd0856473c3628ce91c26358472c8ec124ba486c7dd8c8f1f4e2be49948f671b7e3e9a7b3cd3f1ece2aac7db8d1720aa30249848d351e9a3c7292ec5811a422f3c92e8f92a39f4b2c77e842b1ac239647c991cf0a7a3b042c089cb1a42345c2868bcf230d416e6e48df70e3e416a625cc5f2559473e90d92cb1dfa10ac7dd8c8f1e323e9c57c8d6119d21b1499491cf18962c941018b5b18c61b14674921b1dfa10ac7dd8c8f1e32358472c8fa715f250dc7608c4f1d863c746e68a671c0e3abc947916122d63ebc5c74b5b9a7e4e247b38f1d1f6e2d6c9848e311a2e417c629929698971b147c9921b1dfa10ac7dd8c8f1e323e9c57c8d61189638c462490191c4204e44548d211e1202248178bf3216a250c5d28d3f1d2e4e2438f8a3b108e2d6c78e502f811238c48178ea1174a2e7c51d90b5208a035468b85271f6d312e362921b1dfa10ac7dd8fa71ef6312a627c6c50efa36cc80c81f7189e428a761cfb7060a2d6a8e7cfa715f20d049e791cf1e394ca66b08e591f4e192c0bf8ec11a7e3b849948ec318523e9a624cfbb191e38e43be8fb71dfe307c3bd8c4899374c6c77f4c4b9896417c7db8e390272348460a8efea147428c64d909ea717148c82254339c0e296ca194db79b6e4e2a7d1d0bd1f4d398e4498e62a5974b2c7d38af91ac23e8c85e88931cc634fc9a68ef89f473e9c6368fa315f22dcc6b08e5921ee3b0260bc877179649c48c38f1117560e548dc4e638cf231847318dd716ef09d433c8ca516ee373c597901f182d355e26f8f92a543358469f897525414b2e63692caa22b463c68b8e31137605540c78ef91f6e30c488a840301aa3c440d58fe09c2319dc9958bff21754b2e96590b91c923e9c7d18d611cb238447608d5728523be40bf93631a5a3c0c3238fd7217239246b08e591c223b046ab8fa715f23e8c6968f031ee23e9c7d18d611cb238447608af91aae2f545b7933d259642e47248fa31ac239647088ec11f4e355ca148ef90e3e37dc0bf93631b9234b478186471cae347426f943f24ba3ac439f838d1e2d3dc67db8f7122463f0ca16941e9faf3f5c72b8d1d09be50fc92e8eb11bd21cfc1c6944124553f5e7d38af91ac239647608b6f1fae3a8c8c78e291556423278bd06d11f206541bf8f1716a645548318f6f064a10ac6478cd2a4574b2c7d38fa31ac239647088ec11aae50a477c817f1b92486c7dd918f085648ac7b7871f16a6504a9b1cd611cb238447608d571f464d8c96590b91c92358472c8fa31c223b046ab8e391f4e518472b8d2d1e06191c68e943f1d6237a40bf91b71ac239647088ec125963e8c7d3877d2816497c7eb88771cae34745e588871dd6461a8dbd4412456463c8db8fb6a6c750a477c54619f4e2be46b08e592859355e5e58bc71aad46de7b88d611cb23b048db912389be40a47cb91f580463c42915cd611cb238447608fa31fae21dc72b8d1d179648ac5d591869dd72eac8dc53ab8e7e1c7c83651b79f8646dca0f4ca39ba233a46514faf8ede0c4c85152af991e3c62642c53d0ff2416c47c8fdd1e2e4abc6424e11a5960ce47d387f91c1637247088c331ac232a44498faf27563bac3d68b2f0026113c8fa8ee522463594a30910726c637dc7488c51192a440c6ff8be7220931466288ffb1a1a11529b1d0b91c923e9c9658d2d1e064d8c6548e111c1635849d5887114ce01247d7801322ae2cbc19c8d8f1aca3be43fc8c5f1b92)))) (q (q (ReplayFast.packedGroup 6 0x33166b08edb1ec23eec659934d1ffe33147858b8d26822c44a348e41271a345c71b8e9f1a6a083c68e93651e3951a676d8dff1ec24abc9728fbb15a620645ff8b8d1d5642ec1bc8bf5179a3c4472794691a3a4c9471890799e3a41e495f87b2996735849168cb31f264d349168ee7206a345c9b3907d17f237cc5c68fab10321a4c4728eff18c20d443bd8fc91b6a0a7ca154cb39e1636b46594bf9a33a4de29b3cedb245a3b9c9b38f9317f200842748f61269a2d04201919d171a2ffc40c8c9b1dfe35dc7198c1d194a4a6c85d8db5179a366468e94091dfa3c743da8f091c0e01f46e68e6927a52fe67b08fbb0806206460f8bf928d140d62d8922d08061b8423a903497132e248f24f939dce482c91684031032326c77f887b183a3aac5fa8b80a8573b6c6d48da31aa23ac271bcb111bea37fc6748ced1c6e4d648298f4725813e9e6fa8bdb17ae41f4769927b1c6231da5f6cdb909d22fb26ebc4d91a2d4dee59290f499af335c9bd513597c63c0c3238f6b1dce467262dcc8f241e4eec6694c5798ae316c6e78ebf226a375c9f44edb9db635827ccc00f1f31396678e8ef89ac3358472c8fa715f250ac7608bcf1f2634fc8518ca7217e10ac77e8fa715f2358472c942b1d823e4c7528ef9201a05fc99c8b6f1836302c5fe8e41183a34f45958d65191a416c45f93c297fb2ff46e48c63271247a47938e331b7a43ba60dcb6f2672403460d90bf08563bf47d38af91ac23964a158ec11f263a9477c817f214637bca204c1ba31e3c4460d9283198534fe69f8bd5286d330e8838cc324bd2dbe7c98d611cb250ac7608bcf1f4e2be45b787731d454ce68518fa7217e10ac77e8af91ac23964a158ec11f263a9477c817f201a372499c8def032a1e942929217191a3e6c82d936d197a38c457588bf1e4e39048158c311832412c85c8e491a5a42fc2158efd1e06191c9d68db91cae40ec758504b98ba1dcc43b84d7209540ee6d18833207531767db8f690aca463a806cd611cb250ac7608bcf1f4e2be45b790a3201a317469f542ba146035c7d38d61285634fc85f842b1dfa32bc3258ef91f4e4d3457c4caf9f26317c6b0942b1a7e428c65790bf085632c47d3909d0f5a2cbc0fb8fdd1cde376c7d38c5f213a07dc73787ad1ce22cbc7c98d61285634fc44990a3195e42fc2158cb11c663f147d38c5f213a07dc7ee8893214632bc8d68fa718be42743d68e71112642fc2158cc321a2338c6708e291dfa161437b8ef91ede04e485550d190e2497a8d6d1ad21a238a471987ad1ce207dc85f842b1dfa428c7d38cff19f2306c6828d030dc64f0c37b8f6f214e161409c8ef89f8b3f146618ce119c6407c6ec92e11c82377c77e810f17463ddc53b8e3505e63be47fb8f6e9bbf21c492f4fc59c663f740fb8f931ac250ac69f90bf0856428c8d68fc51c8233fc67c8c1b0dc64f0c5d181191d5e3c9a6edd1d51bb6377c6e692e11f7a407c7938e41220e44b42b2921b021e148c08c86771a81486e8c78fb70e7a3a627e2cfdd214632bc86853c3a31e3edc98d8f10a35b39bc17a8cf908b246b2a15d42b214542fe8518d61217e34fc80693c31ac239647608bcf1f4e2be45b78fc503423cfa85fcd611cb23e9c57c90bf2436428c7688d17195e382c1a891e303ee39bc6028d991f4e2be46b98fc5209238c497a50bf9d822dbc5e78c5c9da3358472c8fa715f23b4476090a301ae42fa768cbcf0ee63b4290dcfa715f235cc7e2921b1f76323c78c90a31fbe4dac7db8d171b5e027482453c398c23e9c44990a30ff24f0c84e8577165e4a0ca2f4fc59ac239647e28ec11f4e2be45b990f71f253f166b08fc51a7e3e9c8518c8f24363c649408def1c2642dc6ae4f51964a21ec64d4fc59c26358472c8fc51d8242fe7d38af91ae62dcc86b8fa715f20f3c85f8bbd1c3e428c6578f5124363eec6478f1918c22c9443d8ce919363f047db8df11fbe37fc7f6800d0f4a3f748d18b5f173619448ba4b9b9be234d4a2f93611c722f8c77c8ecd0c8e3dac5cd8f311e164a7c5e0932f1f7a31840068fdd16be1dbc1a88d211a2e0fac92a529f9afa323c69a8bfd28be4a7c6e88cd516e63d145b98d611cb231748b88ec0a14735847d38af9214634fc6b98b732596435a9c6c58b271936d639e8cb51d5636d48e7cbf320ad4b2e7d38af924364b2c77e842b1c3e0f3c592887b177a33a48e78ca519363f028e7d0b91c923e9c57c8d61239e34b48518d3f269a3b345b9921b1afa2cfca0f8fc32542369c876541f9ac2428c69f90bf283d428e9658efd0856428c68b90b91c92358472c91cf1a5a516c7668fa715f2486c7dd929f26123edc6ff8ce90cee461c9658efd0856428c68b921b1f7619dc9848fb7253e473c85c8e491a5a516c7668e3916224cea8c3d18717fe3bf4215921b253e33a46ff8fbb191e3c647d38339227a31948cf8e4100fa3c742918dcb26462f74788837928a9319619c8efd0856486c94f8ce91bfe3e9c89e8007233e31941b28f1d23c2372c69a51879d822f3c7c9918710ee305ca168bad1f86507c65293ef23ae01f48658f1d1c624e2a89ecc610ff239b484ec893195242726e5c3eb26494c269658efd0856486c94f90a31a2e323c7d38af918124c2469a8f1d1b9638e489e4dcba5963bf421590a31a2e486c7dd8c8f18123c4419b8a171fc2) (q (ReplayFast.packedGroup 6 0x4e6c8098bf8a26344c47368c6d2266312c82750dd9c06477a714d3ef1fc2345c7228bbd21fe38a49168df528a239146598be31d9a191c7b58ee720fa3eec86e8e4519662f8c76686471ed63b9c83e8ef927de3f8468b8bbd199243fc93e8e3728014376916873d21b951466ff8ce90d8a149ca284e2997fe2f8c6d48e290e7a04747d88ecb1f762fcc83e90571dce36e47b58f1d2425437608e8fb0a8033c74a008d34a4fb37d45de93ef1fc2345c87f8e9e9fc32ffc7f04e45977a391493e8e4527de38a46d48e17177a32cc5f18e39004e3b34323811d1ed64d749468ca51f6243745c28fbaa4fb48b4588900724f93f8633b888728aa2fac85d5007977a3afc8894e299b522ef487f8bff0e7a04745fa8ecb23764fb47148bf31c26345c67490071fc217543ee93829c8b4fbc5de8cb31c8a38e45888027245a3be408e8da91e3a2ffc7658db9239d391657c8b7327de2ffc72293ef177a2f5c85b8af9177a332487f8cb317c64dc477c8ecd1e3a191c00794011ed63b9c6528e371f4e34d2722d22d0e7a04745fa8ecb164a2fcc72290d697af37d457c8b7319662f8c443820f1226345c78893711f763be47668bd71e3a191c0078c771ed648e47538ee7034232b47908ec0a6e337fc9b84c779bfe33a487f87b518ee4fc47188d3517b63b4aa00c20f26494fbe76d8bc11c2e2ef47468cb3191e2f8c5e68bcf1a3a3f0c6a892a519d23b348f28ee7004e467472493ef183e1ed4a0092151e3a2ebc5c5900520f9307e76d8bbd23ca467472493ef245a1cf4362802719d24b048098eb120fa4dbc24f8fbb0e8614f460f8b7d1c62377475d53ef8d8a009c6748df522aa4fbc3da9010a1ff3b6c6b08e8d19662f8c5ec8e9b21fe4d1c5de8bc1179a2f3c9598fc31aa24a945888df519d23b348f28ee722aa1b148ce87b527de3924808534797b239049a390b6a0232df43a1936e9d372f647ef8e9b255d43fe5f29340a62b3a3476d4b4f96823bf42158cb3169e4c548f24b41a3ca191c5a78f02a3cb2e1c7b58ee6970f2e1c5a091e49c1b38345a08af9202243fa5a6cb890c8e2d347a98efd085632cc766500fa01e2cfc57c8b5521fd2e265c48f6b1dcd3d4e7a98ee120b92e2659f8b88a16f345c9f68beb28a92f666b08e4119662f8c916873d17b23c0c77c86471ed63b9c85b907d1e422ffc9ae8ec11cc63c2c6d68bc91a3e2fdc99f50b79db63eec5ec922d0e7a39047d890b71a392f66916873d1c8232cc5f18bd91f762ffc9b58ecd216e30246b08edb1c821cf47dd8fb1254a3b9c8ce8e491aa24d74959920f196a19e414f9341193a50ac7588ce90d8a4dbc24f853d0e864bda65acd612566483c5e08e410e7a3eec7a89273177a33a43628cb504064c6c69a8f1119f6485497483372346467c9dd8de70f6a38c44cd8c5728563adc80990c720ae1d0c6358db91dc23c745e78bcd18723b0265ad273177a390465a8db5286250ac78e8e071bcd302685d8ecb04064c6c1bc8f10a6d73b6c720873d1f763ec49578e8d26d6323c604867719694dae7e1936b1a2d3ec65ff8bcd1f622fd47658203185a4c6c7884bd9a45a2f6468b8edb21222e2c5c2873d1c8232cc7468be317fe4d74862873d1c824d748488b8b1396348470b903f179a487c80293fea07f3484907873d1c824d745ff8b8b21763b2c5929273177a2fcc67486c5207e1b14674920f1c2e40142ab8da925ed40fe83e8ee7254a36a48dd90571c26366c6dc91a31d5e3c72862cecd0c8e3f0c7b58bcd1dce3b2c83e8f211d8232a45fb8ff321b934866b0873d1c824d745ff92b321763b2c592898f24e634845de8bf317ee1b147f08ff31c623bb483e8f21027243147604bd997ae2f64916873d1c8232cc5f1903f1e3a4d7433b93ed17ea410c7bb8bb7179238c404e8e132472456c70f8f6b254a191c7668dcd17ae39045ec86772086027439e93ed17924d748ad8b8b17ea304c5c28f77213208dc88d91c1254a3aac6d7903f1e3a37b45ef925517ee2ef46908e071b06357a6e6ceed20fa3c849228dcd1d8237bc6424d83893e415c6c18d22a7db2ffc33b90ba9bcf379c0138ca5053e4fb49f44daf9c821cf481f8f1d1b3236a46d78da31b5a4c145f29340a60b2ef492a8e071a424d746afcbd717b239045ff86771eee3aac85d8e131c762f048ad92a51abe32c46749305052a0034754916905320e34649515b9ac22e2c7738f0b20fa456c922503f97ae2f6c6dc8981207e362483f507b8a46260483d8c27208530be76d922d1d1a191c7e18f6b1b52378c5e391bd09e630bc7bb8aaf1f52359a5e3c2f904f243746b3546b978e51aa87ad2a51e15401e70390069967358465990f5171a4a945698bff10324acc61090bb041e3c447dd8f61238e482c6d28eeca1eb4d0440c90f5245a100c6598b8d254a2fd65ff8bcd023a42ea87acbe319663dac3238f03171a37d458892a515a62ffc40c8bcd21ea42ec5fa8e41110e345c74f8f1d14822e02662d3f11e1932ce6598e31198a3b9c8ce8e4915f232745c48eb511ba2b4c40c90389967358476d8cc51dce46747248af9193a2e2475a920b1f7623746598c8f268237fc95792e5256a2e347ff8f0b1bea2c445698bff10322fec7208c4721760de45e68f111c9e3474992907897f72c446fa8dff28a2387c5c04cc5998a33245fd8d952695) (ReplayFast.packedGroup 6 0x2747769244a40f4fbc916873d1b6a4cac708935d17923bb49035385a566384468b89cb10e24e145c58ca9255a128c5978fdd26b243ec31993dd1e192e2e6b08db525664fbc9168b8b24923bb25c5cd61171636d491d92071de64efc87a52af9ac22be49f7922d0e7a36dc5de86c517fe36d49578fbb22ce4b947888d171f62272c64792b3254a3b2c7858bf71fe5323e4388ce918c64fbc5ec922d191e329c41c8e67193e4bd4856916122d638c445b92e91b8e3892788d3ef245a1dec33f8f10a2cf4fbc8b3922ca7df4fbc9a092a51d1a4e3468b534199662f8c9a08ecd0c8e3dac7468d17271b35846da8f0b179200fc77393ed271a3eec8e4920aa6834d049b08e9b17be33245de8dff20a54d069b091552681414e3d28df1199a46248294e8d9ac24fbc6da8cb317c63a347858f6b254a191c74d8df11d9a4d84a2893409d1b3a3401f91c997922fc48e48d8917ee2dcc5ff937b21ad3a3676d93ef1d1a32cc5f18d5115f232cc5f18e9b1be22d346f88e9b26c251449a04b4d969a2d3c77c8ecd0c8e3dac74f8af9171247947b58ee7233a392475a8cb123ca2e247b58ee7233a392475a8df11d3639646598d75194e36ac48790811dfa358c78450819df24d84a2893409b5736ac6f88e9b21024a1c5b08007257a38e48284cb197f22f7c6584e9f9dce3c748ce8e491d6a2f7c5de8cb11d3e1e3c5fc8e39257935467e192a51aa23b347738b8923ca46749058e49255e3ad49ba8bdf26c22ef4a28878f1b322f248da4cb1977a33a43c78cb1178200fc8e44cb19be232c470c93329cb335846da8cb317c638c419e88f10a4e39645a68b4f1df23b3477e86471e123dac7738f0b233a39249048cb326ca3962904d2091d6a36ac6ba87a3210139663e585271cb14fbe6b08db519662f8c9f78e3926c23b343238f6b186e3c2a9f7ccb317c64fbc3238ecd1c522f7c5de8ce90d8a37fc9b89133233d38a66b08e1d1b6a4acc7f08d16a7df35846da8f6b1e1600fc61b4db59db63a346598be31b6a4fbc7668fc31c523b6c6da8e8d19662f8c9f78ecd1f86191c7b58ee71c8a41f47dd8f751c723b647d8922c9c532f7c7144e459db636d47468cb317c64fbc7668fc31c8a2f949a053efa7de43fc916920f1b6a1cf47148bf5164a49ca9f7cdb5254a3b9c652920f27de3afc809907d26822f946a890ff245a1cf460f81a126ba1dec77f53ef9db64d043628ce91b6a329468e93ef21fe4b044e5920f0962467c7328f9f1bba3c7471888bf16fa3d548c053ef8e86155c6da934117ca4fbc72f92a51dce312a72fcbe5241e36d471450ffa1fe4b049078df528a24d02960cedb1a2e36d47468cb317c64b0471c920f1db2397a960d0ff1a2e36d45f192c10f6a3d1c3d98de3201e3c0c70b92a51dce5154995938d1bea45548288fbb177a422c90554559b6a345c33b945527de2f949a0545597fe51545f590ba9c2f36d47148be52681403e76d92c11a2e19dc3da900f1b6a3a343238fc31ed6385c7148bcd1dce38349f68d7f18022dc42ad8be91b622e4491c920121d5378e76d8d171b6a3a346598be31d9a3f0c70b8e0d0ab63b6c6598be31d9a191c7b58ee71b6a3a347e18ef91a2e4b0433b8f470f6643fc7068bcb1bc6436c8dc91bb245a2eac6cc8da720a248ec7188155284e350270bc8871a2d383676d8e0d1db6191c7b58ee71b6a3a347e18d17194a19dc70b8e0b178e221c7148bcd1b764fb45c88be91e2248e47dd4e0d8c8e3dac773919d1c9236d47468fc31a2e329496086770f6a383487f8e171d824dbc7908e45255e3eec6008e531e22113c6738ff5185d4b0676d8ca51a2e36d470b8e8d19662f8c96092711c162e5c9cf8ecd0c8e3f0c7b58eb11dce2f1c6ce907d255e359c89b91bca4e349c47738db5254a4d045f28e28a4e33b6c9608ca51a2e36d47468cb317c649c48ce8e49170e329468b8db5202639b49b78b7113d628345ef93ef1e7d49c676686471f863ac46ce927115f219e47228b731d6e0f3c6e05271a33a39245c3936f20fa2f2c2ad927125923eea8dec21923794e7e9cf8c61194a36d43a1853d16fa3adc6ee8a0f18b64d040fb8ce90d8a351c898919ea47348e45b9920a9cbf3b34916867717ea3f0a828d0511bfe4d026ddcdbb24cd312e5c3919d1c92312a6dacdb51db237b46558e9b1962373c72f92a71d36323c3da8f47001a46247c19106a54f4a9c93d934117ca37fc6748e19231233148294ed996224d026dacdb517ca4d026dacbbd1bda32ac74d8cb3191e2f8c6da86471e063b3490786c51db239dc9fe8fbf0f6a003490a92ab220d3b665de922d1d36323c95792e51db233b49558baf001a4afc78e4ed9977a33a47868e4f1c063b648d191df0cee375a6dad22d1b6a2ef49168cb31ea23dac7738f2118aa3b045c58af916e648b46f68cab1d3632cc6478bcf0342477491c932b001e2d6468b8be1198e327c7098ef91e8e4d5c78e8ea7188a50225f0cbe1222d3d469578f5118d240548b38d169b6b3dac773907d233a39248f28bbd199237b46558e9b196236d4101867703424c6c68b936f1a6a3cac6024db59db63dac773907d255e4b945de8ded19563a6c6588eff1db21dec7278db52556368c66b8e5f1d6139de6748ded255200349558e77089e43728b3c67722ce3bfa625d36f03422dc47518d669cdb))) (q (ReplayFast.packedGroup 6 0x351c8ed8f270e8635ec7e688831df137ce8f387b5255223e43438df31faa0ce4472829f249937e66fc91c915f22d0c78186471ed63b9c13a867918be3f845bb93eb1df24d3491d8bcd239246ac57c8b730cf235f44498ca91b323a041e08ee517fd36668e48d991bea4e749464fe1a39209d433c93eb187e2f347f05109a2123bb463891c917c63c0c3238ca51a8a44d45a48f6b26f22f2c7738da71ace4c5c4bc8f3c97f3442c5fc4ca598de31c465291e70f6a431c6e48bbb16e24e6c0d7802719a52dc677c8c71239235145a48b71053a4e9c8e48bcb1d454e9e9d38d2d1e762d026e4cc7118de47245f18f030c8e37cc6e48ca523ce1ed48ae8d45226a3dac7248ee72406359c5e5943f1d620a7c9f48ef9262e241c6a98c3e9eb74e9c6968f031eb6359a79dcf031eb52d266378b491e76191c9738e48a21347248848af916863c0c3238f6b1e16329433c93b11be64ed41e08f471f3a4e948e48bcd23922be45a18f030c8e3dac9f691091e164ec47a388f90cf232949da89e71be63b9c6e48dc11d8240248d5928d1b52367477b8eb10e7e3b8c8368e131c6205545c88f271f3231e29d2cef9274a2f345c991c92356394447c8af916e635f486f91c925ca2be45a18f030c8e4a348d88da91b3a386c2798ef71d62393c0959082a1bf437c7a98db0a74b472461f8bcd1fc14fb68e48bcd22123c2c33c8ca5276a30fc8d58ad327d937068e48f0b27623d1c47c8df315f216c45b98ee71b824e94a2c8f271e7e384c98f92371dfa44528d8d1c902fe372457c8b431e06191c8d8539da73a3bda79fd1c9120e156c79f51aba35647228d8d1b11b52367477b93ab1d6146c68e4928d23624e74709905b1ded44268e48af916863c0c32392e71ed63b9c7859109239238746368af916863c0c3238f6b1dce4d9479393bf269a35cc7608ef92012155c4ba93d11d623b7c3da8f471d7e43f473493cf025a12c494a904ea213442491d943b1d81387670e91c9a39230e497e8def1b921c5c954800d11f21a1c98a91d1197a37c49b68e4118c63abc99291d51e4e0d842278ef925da36b45f6532598de31c48e492a9001a30e497e87171bde4db47208df1197a37248ae931518c63abc8ea8f27089e21c499290d525da394c9198dad187e41ec89a8a0d1c924dba97ed2fd226a392297ed1c918724bf466793e51a5a3ad47818647262a3ac45e48c069be34724954800d18724c546f88fdf26d94bf66388c6f2392351498a8be31e06191c9738e4926f24bf490153e598e231bc8e48c391a8a4aa498a8b431e06191c9738e4926f24f949a693651e4e32cc7578e071c26035c41c8ffd28d6480a8e4d1c926293f7e5e48e411fbe1d3c01f93ed187d472657c803f239130e661c8e4c9ddb3bb462e919d1c914c565f18f030c8e4b9c72493151db645cc62a8ef8a62b4c5462e8fc317c63c0c3238f6b1dce359c8998ef91bda32ac954800d17c63c0c32392e71c922b4c40c92e11bda4aa447c8687269a3eac5fc8ccf01ae239492652e19d6a4b845b890f6a5c34dbc66780d725c23ac47f78e410436002c70d8eab17e6349a899cc7118de44cc5f390c722ba328c67290cf1bda32ac8f387b5255200345f18f030c8e4b9c72493e7004e36cc23e911327364eec8d78f2717f233ec72093251ed21cf474c4ca39bf2318c6558ca32192337c8674c5595f22f8c781864725ce3dac7738f0b18aa4d349d1923b22123a9476051739bf2318c8b98be31e06191c5f38f6b1db63c2c6538dcf27fa1ed47a38ebf203e441400684b10d8a009c9ab90191c823dbc3ac898f26a54d5e6fc8dcf1bda4d5c66692ab18f647ac7019106a2e7318c5f18f030c8e2f9c7b58edb1e1632ac6f693fd22e649ec7df87b51dee44146778d3719d21b1490a91a11ed2366c9334cef99de3bdc61f8fb7193d49ee6fc8dcf19de407c4c387b524f54e7601181ab18f331e49724ccd999a0a7c9ce800ca377369c5f291ba97ff2f345ff8db110322ecc61e8e3b08a93e5e5e692e51f2e497c8dd4be592ea359a92fc20f18f130fe61f8be524bd2d065e5829d1d46359a9f2cb73079e4f9289acefd22694dbe5a0936e996732cc6a14b499dfa2d2261ccefd1dc230e276dcefd1a3a3b6a7a9cf5324013c9e6598f269e772d0479d4f039dfa3c0a785cf0b1ac13dbe6598f6e9df33bf477c4eb59ea62d0475a4eb19d623b6a86fcf531682437a62ecefd1ac234b478186471ed63c2a7dbcfb718ba463c60c845925d933be6778cf325d92fe677e8d2d1e06191c5fc8f6b1dcd2eee9728cf31776393a80cc5570272160480c4b419dfa2d027a9cf531dfb3bf4659c42b1ac232cc5f192af1d9a191c7b58db51e164fbc924922ca55f4fbc9168db5255e2f6483e92491dd92f666b092af27de48b439e8bd91b6a2f8c7dd8f1126ba3ec46db8f0b1dda3dac5c3919d0c8e392463192a91e064dbc29e80d71cfa3abc5fc8e991e393ec66b093ef245a1cf47888fb117fe36d495992a51d963c2c6d68bf71a3d36de5ff93ef245a1cf46d68bc91a3e2fdc76552af9ac24abc57c93ef245a1cf46db8bbd0d8a33a46318c6d18662f646da9385255e318c6368c3327de48b439e8bd91b6a345c65392af181e2be49f7922d0e7a36dc5de86c517b2272c41c8c8f1c96380c7c34d179a2e4cac33b8e11240e33045e4853d1cfa) (q (ReplayFast.packedGroup 2 0x47226d2d1091b4a4722884d1091dda442457c8b431e06191c6fc8af9221242f45a18f030c8e3dac7854df99bf23dac7854eed9dda47246f98bf91b4e3d6c4ba8f9718e231bc8e48ca925522d148f38b2f1be62fe47ad8c5f17c63c0c3238f6b1dce30fc4438bcd2375317e8e48da718be0d4425188711d5e) (ReplayFast.packedGroup 0 0x1b4a44245f89109178a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x5000000002000040080002000000000020480000020000400400400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x5000000002000040080002000000000020480000020000400400400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have b56 : plus l z d 56 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 56 = true ↔ _s 55 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 55 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j12.mpr trivial)
  have b78 : plus l z d 78 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 78 = true ↔ _s 13 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 13 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j13.mpr trivial)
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
    exact Bool.eq_false_iff.mpr (fun a => (j9.mp) (eq.mp a))
  have b102 : plus l z d 102 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 102 = true ↔ _s 37 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j5.mpr trivial)
  have b120 : plus l z d 120 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 120 = true ↔ _s 55 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 55 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j11.mp) (eq.mp a))
  have b121 : plus l z d 121 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 121 = true ↔ _s 56 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 56 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j6.mp) (eq.mp a))
  exact peel_all [8,34,46,58,77,103,106,113,157,175,186,205,240,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b23,b29,b38,b51,b53,b56,b78,b87,b93,b102,b120,b121]) rfl
