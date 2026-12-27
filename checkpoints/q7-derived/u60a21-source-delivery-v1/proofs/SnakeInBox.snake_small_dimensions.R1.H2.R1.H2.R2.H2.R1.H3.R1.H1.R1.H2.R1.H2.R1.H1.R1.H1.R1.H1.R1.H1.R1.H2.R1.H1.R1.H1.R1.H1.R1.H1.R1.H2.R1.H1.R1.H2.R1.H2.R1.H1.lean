import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 66524816023605)) (leaf 4522421)) (.fork (.fork (leaf 135805190037703) (leaf 437468783299)) (leaf 4342019))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 4243741)) (leaf 469282267927)) (.fork (leaf 128106594902153) (leaf 4243813)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 88521223397525)) (leaf 121509793849421)) (.fork (leaf 1183538385630951721292142985310) (leaf 106113677893785))) (.fork (.fork (.fork (leaf 54352341) (leaf 1049843277800703140339202981928)) (leaf 53331750412365)) (.fork (leaf 4227429) (leaf 139104933028021))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 70926620958809)) (leaf 29140078370853)) (.fork (.fork (leaf 42334217707533) (leaf 1030033818471898054197563752480)) (leaf 452771472107))) (.fork (.fork (.fork (leaf 4227393) (leaf 2163392811492445440261135065858036871672676356)) (leaf 30238650343447)) (.fork (leaf 68727597867061) (leaf 4440469)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 70926621089889)) (leaf 439079592649)) (.fork (leaf 1079557465668652625655670014100) (leaf 138004481728683))) (.fork (.fork (.fork (leaf 4571561) (leaf 643)) (leaf 54680061)) (.fork (leaf 4424149) (leaf 69825498701903))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 79, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)) (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 747768376060085868192602603558) (leaf 54712833)) (leaf 5014110)) (.fork (.fork (leaf 56548065) (leaf 1105924)) (leaf 38655893521))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 43435608825863)) (leaf 70927023743073)) (.fork (leaf 129207986053219) (leaf 1129071441200555326253214793800)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 50064736314)) (leaf 4555181)) (.fork (leaf 48051224604) (leaf 4440517))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 62125695688749)) (leaf 106113677910169)) (.fork (leaf 91818818592899) (leaf 133606166782051))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 85214097530899)) (leaf 132505178546321)) (.fork (.fork (leaf 461496689413) (leaf 140204577906811)) (leaf 681))) (.fork (.fork (.fork (leaf 42145980485) (leaf 123708011454617)) (leaf 452368769771)) (.fork (leaf 70927023611969) (leaf 812149115899473287231209766920)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 127007486189767)) (leaf 58384685)) (.fork (leaf 113809185431687) (leaf 106115288703145))) (.fork (.fork (.fork (leaf 57056031) (leaf 4571583)) (leaf 39033669476355)) (.fork (leaf 1129071441495703231432567619656) (leaf 679))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 24 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309349) (leaf 4407683)) (leaf 4309361)) (.fork (.fork (leaf 57465681) (leaf 99517815234611)) (leaf 85221614641283))) (.fork (.fork (.fork (leaf 69827243663423) (leaf 123709085556937)) (leaf 445254361817)) (.fork (leaf 136904298930329) (leaf 58384765)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 1049828770395719859609753681960)) (leaf 45501833335)) (.fork (leaf 575) (leaf 4358465))) (.fork (.fork (.fork (leaf 4571543) (leaf 5021876)) (leaf 135805190037671)) (.fork (leaf 130) (leaf 17044242358287))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 985452865374135659451705769998)) (leaf 99509627953173)) (.fork (.fork (leaf 469013799703) (leaf 56924943)) (leaf 66526963769417))) (.fork (.fork (.fork (leaf 4374829) (leaf 15971647750865510403)) (leaf 1054795642494563965795006758954)) (.fork (leaf 138004481728715) (leaf 4334095)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 4489633)) (leaf 4292939)) (.fork (leaf 66526426865689) (leaf 931005867666333557036501631032))) (.fork (.fork (.fork (leaf 4506083) (leaf 57629541)) (leaf 55433817)) (.fork (leaf 121509793341517) (leaf 26941189365801))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 26 9 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 5 (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 25 50 7 (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(monoC true 15 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 135805324288227)) (leaf 4325759)) (.fork (.fork (leaf 1044890912811712427400822308902) (leaf 70926889590881)) (leaf 1247920940039705221737177612408))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 141304224686305)) (leaf 53332689952847)) (.fork (leaf 70927023825015) (leaf 4505999)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 52642485)) (leaf 62129454227497)) (.fork (leaf 44) (leaf 66528306044981))) (.fork (.fork (.fork (leaf 129207851573347) (leaf 69823216607263)) (leaf 87421577486363)) (.fork (leaf 101716973658265) (leaf 4243797))))) (.fork (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 30239321546759)) (leaf 124808194449539)) (.fork (leaf 58203051) (leaf 1005262323854377006304043515926))) (.fork (.fork (.fork (leaf 851768032564776548909739212824) (leaf 4522395)) (leaf 53332287332425)) (.fork (leaf 473577759523) (leaf 4260121)))) (.fork (.fork (.fork (.fork (leaf 4506095) (leaf 970595771292620742025836265480)) (leaf 454248047345)) (.fork (leaf 693292364427837485998026178580) (leaf 57826173))) (.fork (.fork (.fork (leaf 35738356211743) (leaf 4571559)) (leaf 56351433)) (.fork (leaf 792339658304644129070137081888) (leaf 945862961526514563876414799934))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 87, 67, 115, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 5 (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 4555249)) (leaf 139103053652125)) (.fork (.fork (leaf 140202833862871) (leaf 1228113899115955198962762645616)) (leaf 136904835915977))) (.fork (.fork (.fork (leaf 4522401) (leaf 1104300550529394713165380698174)) (leaf 138004616012003)) (.fork (leaf 57613155) (leaf 95110776053773)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 55531042054213)) (leaf 70926620958785)) (.fork (leaf 4587981) (leaf 4473289))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 97318389293101)) (leaf 74225826193411)) (.fork (leaf 935920755438411884356153589818) (leaf 51132995575837))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 138004750229731)) (leaf 123705863938193)) (.fork (.fork (leaf 92918464454791) (leaf 585)) (leaf 139103053717709))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 58219437)) (leaf 4391251)) (.fork (leaf 141303956250817) (leaf 41743278143)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 35738356146207)) (leaf 53332555767885)) (.fork (leaf 53330676293663) (leaf 133))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 4440525)) (leaf 72018749874179)) (.fork (leaf 635) (leaf 911196409186092210184164016176))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 87, 79, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 72019286777859)) (leaf 135805189939383)) (.fork (.fork (leaf 4489697) (leaf 931005867666333557036501762104)) (leaf 57731139264581))) (.fork (.fork (.fork (leaf 53598585) (leaf 53328528744465)) (leaf 101717107974313)) (.fork (leaf 137997098901619) (leaf 4342033)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 53332690001999)) (leaf 4587989)) (.fork (leaf 4243795) (leaf 42414448713))) (.fork (.fork (.fork (leaf 4538779) (leaf 812149115899509319876720754696)) (leaf 136903762026697)) (.fork (leaf 4432411) (leaf 1247918824308831417896466317432))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 70925010280481)) (leaf 58384717)) (.fork (leaf 444985893593) (leaf 4235779))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 4563499)) (leaf 18144022437905)) (.fork (leaf 136901614297269) (leaf 4456911)))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 55630449)) (leaf 4358525)) (.fork (leaf 58022805) (leaf 112711552966797))) (.fork (.fork (.fork (leaf 136905372803241) (leaf 737863646672391243276268879882)) (leaf 4260225)) (.fork (leaf 56531679) (leaf 136905775440055))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [115, 107, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 64, 16] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 29139004497941)) (leaf 35737416605737)) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 132507057823917)) (leaf 123705863905425))) (.fork (.fork (.fork (leaf 807196751205662006868865245250) (leaf 4440571)) (leaf 127005875314855)) (.fork (leaf 120406926319643) (leaf 1228113899115955198964373520496)))) (.fork (.fork (.fork (.fork (leaf 787387293610796814962434359326) (leaf 841863304062557166928214507588)) (leaf 53331750412361)) (.fork (leaf 464852542219) (leaf 141304224768245))) (.fork (.fork (.fork (leaf 4407775) (leaf 112707257475149)) (leaf 31339772813337)) (.fork (leaf 101716973494325) (leaf 4407707))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 127004935774343)) (leaf 464718308107)) (.fork (.fork (leaf 62125695672361) (leaf 49259331630)) (leaf 698225385127853240133640929290))) (.fork (.fork (.fork (leaf 51809779796) (leaf 4571575)) (leaf 47832446984199)) (.fork (leaf 62127843385361) (leaf 26941055115281)))) (.fork (.fork (.fork (.fork (leaf 53332555800661) (leaf 1257824460501553204927940493436)) (leaf 4260161)) (.fork (leaf 68727060930605) (leaf 140204578693311))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 4506057)) (leaf 35736342700049)) (.fork (leaf 57449295) (leaf 62129722662957))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 43, 51, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (missingC h 22 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [3, 27, 43] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 53385567)) (leaf 457066963705)) (.fork (.fork (leaf 4243837) (leaf 871577492225609516479219892256)) (leaf 4325717))) (.fork (.fork (.fork (leaf 4292893) (leaf 53332287299657)) (leaf 4596271)) (.fork (leaf 631) (leaf 58384657)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 57072417)) (leaf 639)) (.fork (leaf 70926889607261) (leaf 757673105447744466510940487698))) (.fork (.fork (.fork (leaf 4424185) (leaf 4555261)) (leaf 46440415236)) (.fork (leaf 4391247) (leaf 50467438656))))) (.fork (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 39058595863)) (leaf 134702322458677)) (.fork (leaf 132506789404841) (leaf 53746059))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 133606435217507)) (leaf 56138415)) (.fork (leaf 1223161534422098876556561989742) (leaf 43354087511)))) (.fork (.fork (.fork (.fork (leaf 85218258280467) (leaf 97318390276241)) (leaf 436126442177)) (.fork (leaf 1005271995260933923337441165334) (leaf 121506840682651))) (.fork (.fork (.fork (leaf 139105067245789) (leaf 135805726941411)) (leaf 54335955)) (.fork (leaf 1044890913106887354177939357734) (leaf 455858856691))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 5 (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 53614971)) (leaf 615)) (.fork (.fork (leaf 17043571204103) (leaf 66528305913909)) (leaf 4325657))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 87421577420827)) (leaf 141304224555201)) (.fork (leaf 4588017) (leaf 4424081)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 47830836387863)) (leaf 57088803)) (.fork (leaf 53795217) (leaf 136903761928345))) (.fork (.fork (.fork (leaf 4587983) (leaf 4342101)) (leaf 4456865)) (.fork (leaf 123709085196433) (leaf 472235418401))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 136904298930391)) (leaf 827006209981051255601953816590)) (.fork (.fork (leaf 866625127531762202371785605150) (leaf 103916265447477)) (leaf 69825498701855))) (.fork (.fork (.fork (leaf 54696447) (leaf 445120127705)) (leaf 55056939)) (.fork (leaf 4210951) (leaf 24740957921293)))) (.fork (.fork (.fork (.fork (leaf 132507192058063) (leaf 56154801)) (leaf 123705863954577)) (.fork (leaf 139103322218653) (leaf 56498907))) (.fork (.fork (.fork (leaf 139105067229307) (leaf 4456841)) (leaf 4301323)) (.fork (leaf 131407143526567) (leaf 53328528793617))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(monoC true 5 5 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(monoC true 6 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39, 63, 15, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(incC true 9 19 5 (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 132506252353741)) (leaf 4407759)) (.fork (.fork (leaf 7194383321030331514884) (leaf 54499815)) (leaf 52228882915351))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 625)) (leaf 136905372803301)) (.fork (leaf 4358441) (leaf 817101480593356630685620125706)))) (.fork (.fork (.fork (.fork (leaf 4588007) (leaf 85222151577731)) (leaf 4440573)) (.fork (leaf 4292907) (leaf 128108608643239))) (.fork (.fork (.fork (leaf 4571523) (leaf 86322064891931)) (leaf 106114751766697)) (.fork (leaf 70926084153425) (leaf 132506252353681))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 55974555)) (leaf 48934106603603)) (.fork (.fork (leaf 124802288099427) (leaf 4555257)) (leaf 66528440164439))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 577)) (leaf 4358453)) (.fork (leaf 16079734143533146123) (leaf 5014111)))) (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 53286355050)) (leaf 4522491)) (.fork (leaf 1143928535577249675705230868558) (leaf 44025258081))) (.fork (.fork (.fork (leaf 4456959) (leaf 4374849)) (leaf 35737416605713)) (.fork (leaf 132507057627309) (leaf 54155709))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [52, 64, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(monoC true 18 6 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 4424137)) (leaf 66526426767385)) (.fork (.fork (leaf 4325683) (leaf 51129505521691)) (leaf 827006209390692394298373619726))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 72019286745091)) (leaf 931005867666333555936184696888)) (.fork (leaf 4374813) (leaf 70925010083873)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 26)) (leaf 443509318355)) (.fork (leaf 34636696870935) (leaf 132505178579089))) (.fork (.fork (.fork (leaf 70925010280529) (leaf 35736342732825)) (leaf 25839664226311)) (.fork (leaf 140204713140347) (leaf 112705109844037))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 931005867666333557035696324664)) (leaf 4587977)) (.fork (.fork (leaf 851768033450251791294590943256) (leaf 4489665)) (leaf 26941189365777))) (.fork (.fork (.fork (leaf 4325757) (leaf 457335431929)) (leaf 139105067163771)) (.fork (leaf 132505178595533) (leaf 12645390409731)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 76424849481731)) (leaf 45631544647683)) (.fork (leaf 35737416622125) (leaf 478410187567))) (.fork (.fork (.fork (leaf 134702591025205) (leaf 99509896421429)) (leaf 110510650499207)) (.fork (leaf 4342093) (leaf 70926084087873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1030024147065341137164166103072) (leaf 42280214599)) (leaf 54494462076)) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 136904835899561)) (leaf 172))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 136903762043093)) (leaf 861672762837928402911926845468)) (.fork (leaf 52212482138) (leaf 132506252353743)))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 911196409186092210183895384112)) (leaf 43432789811215)) (.fork (leaf 140204578660475) (leaf 1228113899115955196763739390064))) (.fork (.fork (.fork (leaf 450892194535) (leaf 58039191)) (leaf 14844816416771)) (.fork (leaf 665) (leaf 4473299))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 1030033819615609698665949691936)) (leaf 98416693764227)) (.fork (leaf 4391295) (leaf 43085619283))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 4325653)) (leaf 85218258313243)) (.fork (leaf 101716972740661) (leaf 132506789404873)))) (.fork (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 4489713)) (leaf 4210999)) (.fork (leaf 66527500738601) (leaf 134702322065461))) (.fork (.fork (.fork (leaf 4424097) (leaf 1158785629363652716749034913876)) (leaf 106115691372703)) (.fork (leaf 54532587) (leaf 66527500738633))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 96, 16] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30238650327047) (leaf 132504104607917)) (leaf 35736342732817)) (.fork (.fork (leaf 4424177) (leaf 4276569)) (leaf 55827081))) (.fork (.fork (.fork (leaf 4424189) (leaf 4538849)) (leaf 673482905652376172523805573128)) (.fork (leaf 53332555767837) (leaf 4522489)))) (.fork (.fork (.fork (.fork (leaf 141303956250857) (leaf 451026428647)) (leaf 56171187)) (.fork (leaf 106113677861009) (leaf 46732801155093))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 117110136348821)) (leaf 4473301)) (.fork (leaf 4424105) (leaf 99513654517813))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 673482904471784551806394269704)) (leaf 4407731)) (.fork (.fork (leaf 53330676293661) (leaf 109410601984131)) (leaf 4227441))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 140204578889967)) (leaf 1049843277800734667185996464168)) (.fork (leaf 18143888236565) (leaf 53188935)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 62127843434573)) (leaf 955748349207967563039883952259)) (.fork (leaf 911196409186092210184164016208) (leaf 54483429))) (.fork (.fork (.fork (leaf 4391269) (leaf 138005287166179)) (leaf 4309293)) (.fork (leaf 123710025162959) (leaf 48933972287513))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 3, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 1158785629216065251710269030484)) (leaf 58186665)) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 53332287348761)) (leaf 55024167))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 67627817787491)) (leaf 111610833232003)) (.fork (leaf 4588027) (leaf 792339658304644129070137147424)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 139103322218709)) (leaf 693292364427837485998026178568)) (.fork (leaf 1049843277800734667185862017064) (leaf 53401953))) (.fork (.fork (.fork (leaf 48453926946) (leaf 4366867)) (leaf 1129071441495734758279361364040)) (.fork (leaf 85214231748619) (leaf 226))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 95118293082253)) (leaf 140204578857083)) (.fork (leaf 70926621024345) (leaf 57731139051561))) (.fork (.fork (.fork (leaf 57285435) (leaf 4407755)) (leaf 112707257376845)) (.fork (leaf 112711552868493) (leaf 125906229502117)))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 66524279136309)) (leaf 47833655336967)) (.fork (leaf 4489725) (leaf 4440565))) (.fork (.fork (.fork (leaf 871577491081897872010833952800) (leaf 137997098901595)) (leaf 812149115899509319876720771140)) (.fork (leaf 1104319288879598739917588643902) (leaf 4571565))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [64, 52, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 4292929)) (leaf 68726792233005)) (.fork (.fork (leaf 130307497500845) (leaf 56515293)) (leaf 4522419))) (.fork (.fork (.fork (leaf 455724622579) (leaf 4292989)) (leaf 66526426882133)) (.fork (leaf 4522431) (leaf 4276531)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 4358523)) (leaf 4538785)) (.fork (leaf 141300197695649) (leaf 70927023825007))) (.fork (.fork (.fork (leaf 53926305) (leaf 53332287234073)) (leaf 53582199)) (.fork (leaf 4276533) (leaf 141300197744801))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 48934106603545)) (leaf 54876693)) (.fork (.fork (leaf 4210971) (leaf 4407779)) (leaf 460288582399))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 85221748859011)) (leaf 4555235)) (.fork (leaf 53332287348809) (leaf 950815326183454880137596502112)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 4522453)) (leaf 4276521)) (.fork (leaf 4325729) (leaf 136904835899593))) (.fork (.fork (.fork (leaf 112706183635021) (leaf 120406926254107)) (leaf 4391281)) (.fork (leaf 123709622493385) (leaf 460154348287))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 96 [92, 80, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 96 [95, 80, 128] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(incC true 19 38 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 53332555735117)) (leaf 4505993)) (.fork (.fork (leaf 47834058006599) (leaf 33538661785629)) (leaf 18144022437911))) (.fork (.fork (.fork (leaf 4243787) (leaf 673482905652448238364382052364)) (leaf 4571547)) (.fork (leaf 437334549187) (leaf 4227453)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 4260143)) (leaf 140202833862815)) (.fork (leaf 50601672770) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 58384741) (leaf 693292363247137775041065943048)) (leaf 4522465)) (.fork (leaf 473846227747) (leaf 452637237995))))) (.fork (.fork (.fork (.fork (.fork (leaf 112706183602189) (leaf 708149458509379421723259224078)) (leaf 139103322218701)) (.fork (leaf 4522423) (leaf 69827109511255))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 137996964618331)) (leaf 871577492225609516479488393296)) (.fork (leaf 56908557) (leaf 440556167885)))) (.fork (.fork (.fork (.fork (leaf 4227425) (leaf 119311307448473)) (leaf 67627683438675)) (.fork (leaf 641) (leaf 47830433718279))) (.fork (.fork (.fork (leaf 69827243728991) (leaf 633)) (leaf 62128917192781)) (.fork (leaf 138004481663099) (leaf 1084492905179650891422031331382))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(incC true 6 13 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 119310501748873)) (leaf 69825364418591)) (.fork (.fork (leaf 55614063) (leaf 112713163448397)) (leaf 70927023808625))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 4211019)) (leaf 39035280089091)) (.fork (leaf 439213826761) (leaf 1193447346517305449837751713954)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 466060649233)) (leaf 911196408632676376074215096368)) (.fork (leaf 4571529) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 57728185999399) (leaf 58384737)) (leaf 140204444672231)) (.fork (leaf 48856629288) (leaf 123708011454621))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 141303956250849)) (leaf 4506061)) (.fork (.fork (leaf 4571573) (leaf 473711993635)) (leaf 14844413698051))) (.fork (.fork (.fork (leaf 4563499) (leaf 985462537371051437238592258062)) (leaf 1109271653573455062324326301760)) (.fork (leaf 1228113899115946189564484649072) (leaf 55417431)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 136904835670185)) (leaf 4530727)) (.fork (leaf 53332689936415) (leaf 4571545))) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 66524279119897)) (leaf 732911280207620468745741565960)) (.fork (leaf 69827243729007) (leaf 432904823479))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 100, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 63, 15] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 20 [19, 28, 52] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 4309289)) (leaf 54303183)) (.fork (.fork (leaf 4374801) (leaf 4407695)) (leaf 4538755))) (.fork (.fork (.fork (leaf 42817151055) (leaf 454113813233)) (leaf 85214231765019)) (.fork (leaf 448207512287) (leaf 62129856700463)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 4588003)) (leaf 846815667870933741150711365654)) (.fork (leaf 127008828317795) (leaf 47834057990151))) (.fork (.fork (.fork (leaf 123708011454609) (leaf 4473303)) (leaf 470758843163)) (.fork (leaf 4342047) (leaf 54893079))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456847) (leaf 16084238292916330507)) (leaf 137997233119347)) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 841863304062557166928214392852)) (leaf 475322802985))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 4571571)) (leaf 599)) (.fork (leaf 85214097530891) (leaf 56335047)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 66528037642341)) (leaf 130304007577645)) (.fork (leaf 443643552467) (leaf 871577492225609515379708264480))) (.fork (.fork (.fork (leaf 66526426882073) (leaf 47380054034)) (leaf 141304224751809)) (.fork (leaf 69826572574767) (leaf 34638307647519))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(incC true 11 22 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 3] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 4 (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 4342045)) (leaf 122606352326811)) (.fork (.fork (leaf 67626206978075) (leaf 119311441666201)) (leaf 440690401997))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 4325753)) (leaf 114912858317001)) (.fork (leaf 4432411) (leaf 437737251523)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 58384753)) (leaf 69823350956063)) (.fork (leaf 4530727) (leaf 4374825))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 53025075)) (leaf 455590388467)) (.fork (leaf 4555177) (leaf 1134023806189564056888371396682))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342089) (leaf 123709085573325)) (leaf 52229017165851)) (.fork (.fork (leaf 21441483431939) (leaf 47832447000599)) (leaf 141304358969537))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 136904835915945)) (leaf 841863303177095435342177665044)) (.fork (leaf 35738356228129) (leaf 57252663)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 57990033)) (leaf 120407194820635)) (.fork (leaf 141304358969569) (leaf 62128917192721))) (.fork (.fork (.fork (leaf 4538769) (leaf 53332555702301)) (leaf 41877512257)) (.fork (leaf 68727329169461) (leaf 136905775325399))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(incC true 4 8 5 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 16] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(monoC true 29 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 100617327796375)) (leaf 62129453998121)) (.fork (.fork (leaf 58384665) (leaf 85218258296859)) (leaf 58384727))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 62126769446957)) (leaf 1030033819615609697566438064160)) (.fork (leaf 4424133) (leaf 732911281978507899821858521096)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 35736342749209)) (leaf 4407783)) (.fork (leaf 4555179) (leaf 4243789))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 443777786579)) (leaf 463241732871)) (.fork (leaf 871577492225609516479488393248) (leaf 140204578791547))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 1238016210762704572061983604852)) (leaf 44535388905541)) (.fork (leaf 141304358985951) (leaf 55777923))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 56875785)) (leaf 70926889394241)) (.fork (leaf 583) (leaf 54628696190)))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 438945358537)) (leaf 629)) (.fork (leaf 127007083520135) (leaf 39192829977))) (.fork (.fork (.fork (leaf 44535523156041) (leaf 58384705)) (leaf 673482905652448238364382052360)) (.fork (leaf 4424161) (leaf 693292364427837482149534138376))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 75] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 11 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(endC h 42 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 123708011454623)) (leaf 434515632827)) (.fork (.fork (leaf 53565813) (leaf 57432909)) (leaf 4522391))) (.fork (.fork (.fork (leaf 4506029) (leaf 46574649350)) (leaf 461765157637)) (.fork (leaf 132503030833297) (leaf 139105066262651)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 133605898084451)) (leaf 57730333810761)) (.fork (leaf 136905641205941) (leaf 56711925))) (.fork (.fork (.fork (leaf 476933612333) (leaf 48934106112023)) (leaf 4440493)) (.fork (leaf 4497955) (leaf 38521659407))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 4522393)) (leaf 57645927)) (.fork (.fork (leaf 53205321) (leaf 138003542139035)) (leaf 18143888220177))) (.fork (.fork (.fork (leaf 58384681) (leaf 53332287348821)) (leaf 4456953)) (.fork (leaf 76425118900227) (leaf 767577834835439091427274178582)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 443375084243)) (leaf 136904298930377)) (.fork (leaf 112713566101581) (leaf 70922862583841))) (.fork (.fork (.fork (leaf 4571585) (leaf 69827109511223)) (leaf 4407803)) (.fork (leaf 35737953558581) (leaf 112706183602245))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩,(incC true 2 4 3 (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(monoC true 26 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 4555259)) (leaf 99517413531813)) (.fork (.fork (leaf 54663675) (leaf 7129)) (leaf 48185458718))) (.fork (.fork (.fork (leaf 4506097) (leaf 130306155323469)) (leaf 653)) (.fork (leaf 130303739076653) (leaf 1104319288916514748262167855166)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 40266702889)) (leaf 69827243532351)) (.fork (leaf 1247920940039705221736103870584) (leaf 110512261177481))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 106115557138605)) (leaf 4227357)) (.fork (leaf 70926889525345) (leaf 58384719))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 43891023967)) (leaf 98)) (.fork (leaf 4489679) (leaf 693292364427729395758477246472))) (.fork (.fork (.fork (leaf 114912723574861) (leaf 34636696870927)) (leaf 911196409186092209084383756336)) (.fork (leaf 655) (leaf 62127843418185)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 1084509830141125496230477217846)) (leaf 51944013910)) (.fork (leaf 4235779) (leaf 442032743119))) (.fork (.fork (.fork (leaf 136901614280873) (leaf 132506252353737)) (leaf 4243739)) (.fork (leaf 4309265) (leaf 4571553))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(limitC h true)⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87, 79, 127, 31] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 4456895)) (leaf 4538839)) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 87421711769627)) (leaf 472369652513))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 4358445)) (leaf 58383297)) (.fork (leaf 464449839883) (leaf 470624609051)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 139105067032699)) (leaf 136905775440087)) (.fork (leaf 99515801968661) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 88521357615247)) (leaf 970605442699177659059233914888)) (.fork (leaf 593) (leaf 683387635040034771392100712452))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 478275953455)) (leaf 129208120270947)) (.fork (.fork (leaf 123709622509781) (leaf 55531042086981)) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 55450203) (leaf 649)) (leaf 4596271)) (.fork (leaf 58399683) (leaf 4587991)))) (.fork (.fork (.fork (.fork (leaf 95115071037477) (leaf 61027123585067)) (leaf 448073278175)) (.fork (leaf 56187573) (leaf 70926889590897))) (.fork (.fork (.fork (leaf 109411004637315) (leaf 140203907735783)) (leaf 121510062301261)) (.fork (leaf 4243763) (leaf 119307817394313))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide)) (by decide +kernel))⟩,(incC true 11 22 5 (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [80, 68, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 67627683438643)) (leaf 645)) (.fork (.fork (leaf 51407077454) (leaf 657)) (leaf 742796666782183246296282071052))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 461630923525)) (leaf 52231030431771)) (.fork (leaf 110511187435657) (leaf 4243757)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 66526963769429)) (leaf 35737953542169)) (.fork (leaf 117111747322053) (leaf 136903762043081))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 61027123585063)) (leaf 792339655980340863884071403552)) (.fork (leaf 141302345244833) (leaf 116008879808643))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 762606125262424593148619816980)) (leaf 53332690001951)) (.fork (leaf 457201197817) (leaf 4424141))) (.fork (.fork (.fork (leaf 56367819) (leaf 55040553)) (leaf 136901614280857)) (.fork (leaf 88521223397517) (leaf 1183547452611514839356069363806)))) (.fork (.fork (.fork (.fork (leaf 460020114175) (leaf 67626072694811)) (leaf 53330676293649)) (.fork (leaf 25840603750407) (leaf 466194883345))) (.fork (.fork (.fork (leaf 4440533) (leaf 135802505322663)) (leaf 4506063)) (.fork (leaf 58384647) (leaf 43433863553039))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 55] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(monoC true 13 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [95, 83, 123] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(endC h 2 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 1138976170883411369896697168012)) (leaf 767577834835439090877182820374)) (.fork (.fork (leaf 31339772813353) (leaf 4292941)) (leaf 15976151900248694787))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 14844950634499)) (leaf 4342043)) (.fork (leaf 88521223381137) (leaf 451160662759)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 881482221023039860632889884708)) (leaf 66526426865737)) (.fork (leaf 55528894341157) (leaf 4440451))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 138005018534011)) (leaf 473980461859)) (.fork (leaf 55073325) (leaf 4440499))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 4374811)) (leaf 138005018599603)) (.fork (.fork (leaf 623) (leaf 4243805)) (leaf 5021748))) (.fork (.fork (.fork (leaf 4260137) (leaf 53331750395921)) (leaf 95111044505643)) (.fork (leaf 4227417) (leaf 69825364353055)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 45099130993)) (leaf 106114751766673)) (.fork (leaf 53008689) (leaf 4227345))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 53762445)) (leaf 58384669)) (.fork (leaf 4391263) (leaf 130305886871629))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(endC h 13 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 118, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 137997233135739)) (leaf 53331750395977)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 732911281978543932467369508872)) (leaf 4489627))) (.fork (.fork (.fork (leaf 88520954880137) (leaf 53221707)) (leaf 55958169)) (.fork (leaf 123709085556881) (leaf 463107498759)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 134702859460661)) (leaf 61026049810447)) (.fork (leaf 137997233119323) (leaf 100615582834823))) (.fork (.fork (.fork (leaf 4440523) (leaf 68726792429613)) (leaf 67626341195803)) (.fork (leaf 48934106505241) (leaf 4211027))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 101717107974297)) (leaf 1247920940039705215139034103928)) (.fork (.fork (leaf 70927023349823) (leaf 4473257)) (leaf 4522493))) (.fork (.fork (.fork (leaf 435992208065) (leaf 99509359386645)) (leaf 123709890928845)) (.fork (leaf 132506789388457) (leaf 54319569)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 127008828350631)) (leaf 1158785629363639204299945443412)) (.fork (leaf 136905775308983) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 70926889525313) (leaf 54843921)) (leaf 119311441764553)) (.fork (leaf 86322065793051) (leaf 1143923699357457876775989264462))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 56695539)) (leaf 141304358772929)) (.fork (.fork (leaf 107211712913411) (leaf 1129071441495734758279226654792)) (leaf 136905641074869))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 103915728511021)) (leaf 62128917192777)) (.fork (leaf 4456905) (leaf 64328208916533)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 4407723)) (leaf 1143928535060736335292688089166)) (.fork (leaf 4440475) (leaf 58384695))) (.fork (.fork (.fork (leaf 43756789853) (leaf 4260209)) (leaf 1084509830362490931463398277174)) (.fork (leaf 4243835) (leaf 140203907735759))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 53331750363153)) (leaf 1015176725534081272640691126410)) (.fork (.fork (leaf 141304224751841) (leaf 4276581)) (leaf 4456919))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 44535522664463)) (leaf 95115071070253)) (.fork (leaf 931005867408065628105368862776) (leaf 141304224751857)))) (.fork (.fork (.fork (.fork (leaf 4440491) (leaf 4489645)) (leaf 46843117578)) (.fork (leaf 4407767) (leaf 66526963769431))) (.fork (.fork (.fork (leaf 40132468775) (leaf 18144022454287)) (leaf 435857973953)) (.fork (leaf 1228113899115955198964373258352) (leaf 85218258280459))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 92919001391241)) (leaf 136905372803303)) (.fork (.fork (leaf 4292909) (leaf 106115288703129)) (leaf 4571563))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 16084304263614980227)) (leaf 99513654485013)) (.fork (leaf 95117218521101) (leaf 4260217)))) (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 112705378295821)) (leaf 1084509830362490931464203714614)) (.fork (leaf 95115071037453) (leaf 141303956119745))) (.fork (.fork (.fork (leaf 4374827) (leaf 4268551)) (leaf 125909315919971)) (.fork (leaf 35738356211759) (leaf 124808731320451))))) (.fork (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 57809787)) (leaf 55253571)) (.fork (leaf 4276505) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 4325659) (leaf 46734412161093)) (leaf 132506789159081)) (.fork (leaf 4210975) (leaf 55810695)))) (.fork (.fork (.fork (.fork (leaf 70926621089857) (leaf 123705863954585)) (leaf 110512261111943)) (.fork (leaf 53823291506) (leaf 91818415939715))) (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 70927023824991)) (leaf 4211007)) (.fork (leaf 732911281978543928618877485064) (leaf 53689057392))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(monoC true 28 8 (by decide))⟩,(monoC true 14 6 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 123709622395033)) (leaf 114912724033613)) (.fork (.fork (leaf 88521357598865) (leaf 141303419248833)) (leaf 43488321625))) (.fork (.fork (.fork (leaf 4538837) (leaf 4227369)) (leaf 4358463)) (.fork (leaf 99509359501333) (leaf 4456873)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 4473337)) (leaf 4260193)) (.fork (leaf 57662313) (leaf 47245819920))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 4440501)) (leaf 69827243728959)) (.fork (leaf 58384761) (leaf 4505987))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 140200686117023)) (leaf 68725718556749)) (.fork (.fork (leaf 4358513) (leaf 112705378295877)) (leaf 88521357615255))) (.fork (.fork (.fork (leaf 4489723) (leaf 70927023808609)) (leaf 250)) (.fork (leaf 4260169) (leaf 53328528777233)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 140204444672215)) (leaf 136904835801289)) (.fork (leaf 57105189) (leaf 114912858316945))) (.fork (.fork (.fork (leaf 49796268086) (leaf 123705863938201)) (leaf 4268551)) (.fork (leaf 437603017411) (leaf 141304358969585))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 4391293)) (leaf 141304358985975)) (.fork (.fork (leaf 4276601) (leaf 1262776220732490710621275799678)) (leaf 4309291))) (.fork (.fork (.fork (leaf 470893077275) (leaf 469148033815)) (leaf 53942691)) (.fork (leaf 1158785629363652716749034520660) (leaf 4456929)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 109411541508227)) (leaf 127008023060679)) (.fork (leaf 58384725) (leaf 130305886822477))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 46173003905)) (leaf 139104127393965)) (.fork (leaf 136905372803273) (leaf 4506027))))) (.fork (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 441898509007)) (leaf 70926889607285)) (.fork (leaf 44535388905489) (leaf 4211015))) (.fork (.fork (.fork (leaf 39034206347267) (leaf 70926084202601)) (leaf 4456943)) (.fork (leaf 53959077) (leaf 476665144109)))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 140202833862863)) (leaf 131407277777123)) (.fork (leaf 4211071) (leaf 1030033819615609698666218192928))) (.fork (.fork (.fork (leaf 44964896879) (leaf 836910939368709853920291733522)) (leaf 123709622067353)) (.fork (leaf 80814775779332) (leaf 4465183))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(incC true 30 61 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 127008962797667)) (leaf 139100905971885)) (.fork (.fork (leaf 120407060602907) (leaf 4260113)) (leaf 68725718491165))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 114912724066501)) (leaf 140204578889919)) (.fork (leaf 4325697) (leaf 136904298930389)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 124807791796355)) (leaf 58006419)) (.fork (leaf 64328477483107) (leaf 48932092846103))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 141304358904033)) (leaf 4456945)) (.fork (leaf 138003407855771) (leaf 47782756376))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 70927023743041)) (leaf 4210987)) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 4456849)) (leaf 4342113))) (.fork (.fork (.fork (leaf 105015642841239) (leaf 30239724216359)) (leaf 4571537)) (.fork (leaf 140204578824383) (leaf 120406925860891)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 69827243663455)) (leaf 114912724066449)) (.fork (leaf 45636067449) (leaf 55990941))) (.fork (.fork (.fork (leaf 4407791) (leaf 464584073995)) (leaf 57269049)) (.fork (leaf 80823433846787) (leaf 4292961))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [11, 28, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 648721082183211673325238550535)) (leaf 53778831)) (.fork (.fork (leaf 453979579121) (leaf 53975463)) (leaf 117110136316053))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 140200686117047)) (leaf 56892171)) (.fork (leaf 121509793800269) (leaf 1119166712108022117865006071876)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 1163730740281207899548793618518)) (leaf 114912455172233)) (.fork (leaf 99516339658901) (leaf 4276553))) (.fork (.fork (.fork (leaf 122) (leaf 43433863536647)) (leaf 4571535)) (.fork (leaf 1059748007188411278803332268172) (leaf 134702322327605))))) (.fork (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 51132727140421)) (leaf 35736342749201)) (.fork (leaf 647) (leaf 138005152948451))) (.fork (.fork (.fork (leaf 141302345441441) (leaf 1247920940039705221737177874552)) (leaf 671)) (.fork (leaf 30238247673863) (leaf 66528440148023)))) (.fork (.fork (.fork (.fork (leaf 673) (leaf 107212249784323)) (leaf 822024830477183337389646970892)) (.fork (leaf 31339638497305) (leaf 4456897))) (.fork (.fork (.fork (leaf 53017886822) (leaf 110512261243017)) (leaf 476799378221)) (.fork (leaf 940910596906454227163330347068) (leaf 42951385169))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [108, 128, 80] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ab462584d698b72ef4472868b0a7e314c5df85a30896316c60a8a2b18322efc5dc82710316314436a8335183e116417b837d0b0e1214147812f18b1316e17483bd15ee0bda62cc50103fd314e45c8bb918a5315e13f877917462e9c45f4c5584a207fa629c92f03fd314660a8a2b16322c54138818b0daa3072627c9c7189b16745004c4b924e102a624cc3906de02c43be86eb0b3a18ac5008b7104963112623c5df0b46112c57b8037077a0a3c17b812f176e14040ff4c459326304c45880eb0f8601dc4858a6909ad30b660a8a2b04e2062c36a8c22988730fc61c8c430a5e271c2ce886f01623094500824b00ee30b426b8a9316d60a82616c6790a5e271c2ce80b110de30b2621cc39187e21bc29780b1152e2a74620c2a116ce18aa61fc6791873082c61ec8390496264c61d8c3d14d230e261ecc3d058e1d3441c833d0496278c03b8b3f09ad30f607588b1182530ee5358c399442304c4858c378f8622c261ac2e9077a112a619c43f16e62db451f80330c2630c63158a93054130be20584d6985b18ac6128b711402135c12580769857093402f4c279322309a614c647184f1d942104c25984a2a4c54d82a116d2278a612c62b16ce2dbc1508a9513c5308e5f88bf7184310d45888772983f2c4c58b8c1d886a2fbc3b94c1b98362eec4724c1b85ee2c4c4728bf3086930664da8c1792923056515835a98271b242dc4c118db2153a607c35f0a9d303628f854e981725342a74c0984e6153a603c42f0a9d30160fc854e98071a642a74c01846a153a5ffc54f07fa06fa5fec54f130e06fa5fdc54f056a06fa5fcc54f0f6606fa5fbc54f08da06fa5fac54f113606fa5f9c54f0aaa06fa5f8c54f038a06fa5f7c54f072a06fa5f6c54f088e1eb25f5c54f016a1eb25f4c54f139a1eb25f3c54f0cfe1eb25f2c5af0c692f8e10e863497c30f9431a4bdf80aa18d25eeca190c692f6e3d686c10a9d2f663d683510a9d2f5e3d688490a9d2f563d685090a9d2f4e47387ac97a316443d64bcf84021eb25e6c3c50f592f2e01e87ac979327e43d64bc78d4a1eb25e2c8310f592f0e27787ac97831c0c3d64bbf8f5a222c2354bbd8f5a06c42354bbb8f5a25e42354bb98f5a0a8c2354bb78f5a1e842354bb58f5a116c2354bb38f5a0c842354bb18f5a207c2354baf8a9e076406a4bad8a9e0e7c06a4bab8a9e006c06a4ba98a9e292c06a4ba78f5a1edc1c84ba58f5a11c41c84ba38f5a037c1c84ba18f5a227c1c84b9f935618d25cec30b0c692e6e40686349733131c31a4b97826218d25cac8f90c692e4e2d2863497230efc31a4b8f8c6a0cac1584b8d8c6a138c1584b8b8c6a05341584b898c6a245c1584b87882603525c2c07f01a92e0e4cd80d49703193c06a4b7f8df203525bec37b01a92dee44080d496f3115c06a4b7781aa277444a4b7581aa0c6444a4b7381aa134c44a4b7181aa241444a4b6f81aa16c444a4b6d81aa087c44a4b6b81aa0f9c44a4b6981aa015c44a4b6781aa286c44a4b6581aa1eec1c84b6381aa11d41c84b6181aa03841c84b5f81aa22941c84b5d8dd218d25adc36d0c692d66436863496af0e4429680d496ab0e440cd80d496a70e444ae80d496a30e4430880d4969f03a41c84b4d915e0e425a5c1db07212d261d08390968f29341c84b458dee0e425a1c39111fe00025a0c391042e000259fc39107be000259ec391009a000259dc3910d7a000259cc3910696000259bc4ab037d2cd608881be9667237c0df4b318b1e06fa597c1fd037d2cb61e181be965727dc0df4b298d3a06fa593c331037d2c9615c81be964711bc0df4b21837e29842a74b1f837e1c2c2a74b1d871206fa58dc1bf12fa153a58cc1bf054e153a58bc1bf08c6153a58ac1bf13da153a589c1bf0652153a588c1bf104e153a587c1bf107611aa586c1bf09fa11aa585c1bf125a11aa584c41d05612c1e04482b0960b269c1584b038cb60ac2580c2d905612bfe3ec82b095fb18a42354afb853e11aa57cc46b0b6e1eb257bc46b04ca1eb257ac1bf02662252579c1bf11f62252578c1bf0b4e2252577c1bf04262252576ca3d05612bae0ba82b095d324cc1584ae78bca0ac2572c25905612b8e3ac82b095c310641584adf93420ac256ec65505612b6e16a82b095b31f441584ad7856201ac31a4ad58562262431a4ad38c760ac2568c2b1056e18d2567c2b101b618d2566c2b10aae18d2565c2b1038e18d2564c2b1001218d2563c2b10e1218d2562c2b10a8e18d2561c2b1019e18d2560c44105612afe29d8894957b25ac44a4abb8c4a225255cc29511292ade3c88894956b114c44a4ab381822252558c9d711292abe50a8894955b0d3444a4aab912a1d7c06a4aa9912a021c06a4aa7912a269406a4aa58cb22252551c8950fae0352550c89501f2035254fc8950aea035254ec895075a035254dc895004a035254cc8951466035254bc89506c6035254ac89510c20352549c8950a460352548c89509aa0002547c895027e0002546c895120e0002545c8950b6a0002544c2b1066e18d2543c15d05612a1612082b095071d141584a81800201c444a4a7f8002190c44a4a7d8a06000253dc16f000129e62f0800094ef094c0004a758eaa0002539c00111aa0e42538c0010b120e42537c1f7000129b60008829072129ae0008915072129a600085c90721) (ReplayFast.packedGroup 6 0x12141be868b08b214fc19a88b91b9a1d4a585cd05161535d62b08d749ae706d46b94c2d985a007260ccc190c3530fe1348c3e9b3b367414c4c1b983614026f4c2f70fee0ef43c24de78d120e2c1144c1d8a3630726e3cdc711a537964e88a4305ed378e00184c30e19378615e8ddf8b261d0a6eecbe717d60cba6edccd717ca338446c8d5105da37661c5858c9baf212c6eac4c30005363e36f84cb1b1d374e68786e3165607b26e8c8e1009d373e1de8daa9b9b2fd45fe8bff086a0bdc47285ff0e36127c52189d09b370fa46cd4dcb90ca10e26e4c50b0fb9371e3b9885b0edd2c2e5858b0d000937160618dc382860e4a6becd031af937061c586889b632c5c5fa8bfb17fe10d43b98db111c9307e28d842d0bfe216c60f4dbf893e307621685ff10b630726d7ccfd0e4935c61c589a29a4b349417b8bf11ae2168c6d784349b7b1e143fb4dbb85c61baa6bfcbfd1afe0bda6dcc50b091936de3f7872e9b6b1b7c6c74db3852627626d8cd210b4636be2ff844b093e1bc26d6c71b0ea536ae22585a29aa7354c4bd4da999ae23626d3c3a905ad369617181451b4701942fc4da1828a367e0328944985333c46144c2793be2872614c4070e9630a409a8c269b3b2944616c2cf02da306e60d828f183300dc60c8c2d05d1362e05388651b1623126cdc5f1023a12346ccc6df0eed365e21f836f05c6360e6c185f89b2b1b7c1f48d938be212326c8cd670d11363e13d806c982f0ef460b80a29b1b25a44044d8b8be224ec24681590dbe361c13d82bb00d9362629c86c29b0f27d465e869a9b0b1e8c4104d8380ca22840a287bd0a8a11726c0c45d028a01926bfcbf517fe10d461ac8e5182a30d42d14d7d96ca2e9c5d68beb039135ee4bd8d798ece03342e08a24983708440978c1b089535de68a84829aeb18b46b9c9e704561b342118c3e9ae32eec4724d6f9a3e12543b38a250b8203344bd80e30e86080c2c985d108ee1ef41c385450f461174410814507ea01940c085f913660b8c01986eb087e271c094859d184a249c61789e31402092c6a482bc9adb23144324d6b8a7207026b4c7ef062d359e1c588f49acb130c0954d4b96b6352a6b1ccaf0375358645081cf0f7a22326afcb1f07fd357645a8acd05992d162a68b4505592ac60be8ab104c5356e60988b101d6310c24a8767144a1704066897b01c622826accd2d13c5355e3b388a1144a038c2e0897b019935562ce877d0541354e07188a09a6734cc5334d519a0a0aec47e8ca902a5351e1c98d470365353e6a188f4987702ac1d4838c985f29b46178c3a9a9b324416487d507e130961b786ad079e16744e3877d0dd630926a5c6950365352659e8b411889351e4b481d29a8b2d6c5f2847d064e201a6a1c38b14cd35063f789c89a7f0ea42124d3d8a72157a69dc6d304c534e634a88069a6f0c5c69ac7ef03f534ce1c5801498932d0c5a089e314da2a6c61d84d71892102c61289270dd634c43564c4f95262a5431589e30dd6313a698c9c70b3934be61c852f092a06b2696ca01049530fe0d688cb033a30fa60dc8e517762fcc5fc8c1b1a421dcc5888b171a55306e378849f04e217fc17483bd183534ae21a82f7182a34a617483bc9a4f34843b94d2584e20ba41de844b07b2168c4e888e514862fcc691c49f0bfe10d2690ca2b0da9305660a818a982f305c04e4d1f90de30fa61cc0b1187130f64798c3c9a3b1b244a04d1b812e26ba68cc66105bd345e3f084909a2b03fc4634d138afe07ba688c3b5005d343e51d86e49a1b0dac4354d0b8a56065a684c95b0c1d341e13f87789a0b10ec0574d03938219d2680c2fd0ffd33fe25c812299fb0f240204cfb93fa1aa267cc339106933de279816099eb24942e94cf3848e1d22678c40500e933be07388aa99db158c0eb4ceb8736005a674ca490de5339e1b9887899cb25943104ce385221e2a670c1a1184d337e30b8c2699bb0a2c6134cdb8f02309a66cc6c90e7d335e613841f0c69335661380930c692e7e5cf8c2699a715ec6134cd183d6309a667c3b1184d33360158c26999728dc6134cc98dc2309a663c369184d33164338c26998714a46134cc18326309a65fc2c1184d32f661387bf185132ee6138479185132e661388a7185132de61381d5185132d66138399185132ce6138a45185132c6613876d0c6932be613842b0c6932b6364806e995726346134ca98c7e309a653c2bf184d329636488f099471b242cd4ca18d9213341c84c9f8e2e30a264ec3d31851326e0228c28993328146144c978d6230a264ac3411851324e614803105612bb65768c28992330a437382b0991f270c6144c8d8cee30a2645c2ff185132264008c28990f12ec6144c85824a30a2641c8ed185132062cc8c2898ff081c6144c7d879630a263dcc270dea30a263ccc2706ea30a263bc87b185131d66148537184d31ce6148967184d31c6614878d184d31be6138451185131b661480bd184d31ae61489d5184d31a6614830f184d319e6148a11184d3196614828705612b065608c2898c730a414d8c2698c303246144c5f8d1a30a262ec8191851316633985270af21d8c13088c502b2219447e843900d9312e3fc82bc9833306460a8a2b006e161c17482f704e2062c36a8c1e98571f546148aed15d230aa624c36f16862d0459e8c490efa278c2ce8a6d1876)) (q (ReplayFast.packedGroup 6 0xcd418d89731c1a127c70789f3177a239460a82e91c3e14fc4ef8a1d0ec6231443280a7040617445b38e55188635241258b43168222843de854508ba05140d68065092a365c6b785f9025218ac1718e571892280426085d111421ef42a2845d0ece289426d8c4f1246373c3dc4d219caa310c24a81ac9b9f273c224879f0d1e2b9c6e78a5898ab2dfc62a4e0f9c1e10b2739c2c915ce0fc455f8e7498ab31546278743007e19cc293857901221b145b68e71066a0c6c5de88e5182a0ba470f8883007614fc4ef8a1d0ec6231443280a70406248c2e8826112e63834331849f177e30042e58313078235241258b43168239cc627820312461744706849f085a2d9c6a4824b16862d04690885b0bfe08cc4c184350d0615cc51888a10f72028c3de8cab0a8a117467580b70d0205140d680651b2e35bc2fc81290c560b8c72b8c490d1e28044a384c10f3e03cc62f81ed157619aa739c7731622253c1b084351142028c3dc85ff0f7a32ac28d85450992260c22e8ceb016e1a040a281ad00ca365c2fc812905c6395c624868f1402251c2608dd301e61e7a62acc4f0e8600fc33985270af202443628b6d1ce20cd418d8bbd11ca30541748e1f110600ec29f89df143a1d8c4628865014e09844b98e0d093e2efc60085cb06260f0433d8c551ce639e410185d11c1a127c5b38d4916862d045888435114217fc28d8983035a365c6b781290c56395c3228e750d1e2d6469c4e798ee6348473c85ff161210d262acc4f0e8600fc33985270af202443628b6d1ce20cd418d8bbd11ca30541748e1f110600ec29f89df143a1d8c4628865014e09844b98e0d093e2ee462a871b177e30042e58313078239cc6f48e770ee534e65d28ba11a7137a65df8d211cf217fc21a8b13160237a2655cba7174205646558cdf09cd39e62168ba71742348442d85ff0e2210d46498d5f18f632740ac8cab09cd39de706849f177a23945dc8c550e362d9c5df8b4316822c4458b843505ee22842ff83bd0a361e144c187f70bfa06b46b7862b0c8a33ac0164e758f8a251c0164e73989e1d0c01f86730a4e15e404886c516da39c419a831b177a239460a82e91c3e220c01d853f13be28743b188c510ca029c13089731c1a127c5df8c010b960c4c1e08b67174e2e845a18b410d0620f4264843502b217fc6c3851b1a4234244c18773114206b46b7862b0c8a33ac51c4e7196ce2c5421a8c4f0e8600fc33985270af202443628b1911421dcc7388d2112e617fc24f8e0c9ce32db45b58b69102e0c6c50e83350ec62a7c0d688c50c5621940538d6e988f34145d38ba1026e337c4164e2b890a38ac62388e49cdf19041c34d2596362c6458a8d249863346c3ae4c3998720a8268fcc9102022b6c1134e419c8206b424a852f1a3e271c3158c3d15261e7c34082a09a5f06b45b98b6d092a34bc68f8c309cdb0f8c2414e2195b6324442f83e30f92089c71084109ae7038c6b94e6b9a3231d46378a289cd32a9c10c4e6797522ebc4034e659402175a731c9b70e762b4a730c5c509b9397e40b8a1c9cbb1d8c4624e5b958208b260bcc1705ed35b605387631ad939662568c6f0cd534e65f08d389caf010c27c8167185e0f3c4f14c538bbe12141be80c7044205ec16d80290c1a23a43fc8777057a1b7c629848d0a7e17c434583e89cab03ac4588c129ca72bdc692cd25184730d46934c1f983e308a728c75107d5393e2c9823e983b28943b34c51893e2bbc5798b151632314460e8663055e028c64c81c29c9b15146c0cd810bf12d1e67d8a17168e16b26e7c8c91c7131061b789c70efa1bac6204e1f9c3e373c6294e4b96020eac0774e49974a2e845f28649100d391e2e88203014e21944628763143a277c19a8d299636314469482f6989b080c2e84c4f9ab606b2612cb7716ea2dcc5b6836f184a313c49382a1185e1df462689e29c8b01a4638885498432fec5fa8c1584e230546908c209c87339408f87c5109935ee0718d7a9a772bac3e28d3a9c8330e42978495035938fe541864b109938f62338cb712fd38e667a8c911c7138ee3f9863d022538e64598c870b7538de67481129b6f36dc0fd4e3599da0fe2719cce515ba16540be4e3192461ee2717c2710cc538b60c78859130138ae2428c1b176a07fa714cba11746086a713c31314ba2f02712c181136536561c5888e98970cd46ce822102f60b6c014860d11d2312c3bb8c5b1b2930d65f78bf717f210d461a82f69c470fac710c751063d359e6b3888e9c3f2efc57b82f69c3b117426d4e1b9aca003a70cc4951a3e18aa6e8c18f1ba137be0c78dee9b632ffc4728bfd0b4636c42254da188ba36841c14e17875202aa6d8cbfb1b622c445898e158ee60bdc6908d7f877a09c41744db19b6235fa709cc9d14c5315662a81e09c1f146c7074d699ad22722708c49f085a383e2ff885b184138365de88e5177e2ee40f08af705ee290c0ff89d11c171c6c1284e098ec603ea703c2eb00162c72702c8b90a7d380e66f8d509c032e845d187209bff34145314dfd8a72072a6fdc4f10f7137e6629853e9b37366c15e4df78be21f7411d4dab9b5623926fac8a10f7a15126f9c0a3086a30543314df1877601826f7c2f3009d37b62c6838b016537ae24f877310b610b2611c51b04e20ba437883bd093e0bdc21685ff10b6308a6e6cd250bbe) (ReplayFast.packedGroup 6 0xe7463b4fe58b8a08ba7f1c5c514193f862e286be9fbf171413b4c01828620ac6004bc1828615745e04b91828612845c84fdd828629927edc4c303a22f027ecc4c302162e42650c4c30f1e32827ebc4c301e13f5626180389fa7130c3984fd1898610f27e7c4c3088532fe1c58073197d3f361c580bf19413f2e1c587b49f93032c0a88ad2954b032c4238aa49cd3032c18a8e689f8f032c4f24fc581961a4a7e1c0cb04452c764d6889d16393f064d6856518ed3efe4d6891b15a5357e4d684e91abd3ef64d6824e9f7726b43484fb9935a0c927dbc55b048632fa7dac55b0fda2e425bcc55b0a7a2de27d9c55b034a32827d8c55b13c13ebe2ad89f09f5b156c3f54fab8ab606427d4c55b0b7d3e9e2ad82829f4b156c4ac4e8d8752007c7464fa3875212cc08d4fa187521e645bc4f9f8752077a7cec3a903313e6e1d4896c9f330ea45114e978cd20bbc74b4e9f8cd20ddc74f4f978cd209745524a718cd20d145384f958cd2240a7c9c6690cdd3e4633485f69f1f19a43d34f8d8cd213d27c5c5cf072e2c727c4c5cf003231da7c3c5cf0bd62a927c2c5cf0472357a7c1c5cf120239a27c0c5cf148d3dfe2e787b09efb173c1544f7b8b9e1aca7bcc5cf02793dde3cf828506053dd63cf843f09813dce3cf89c7187939564f1868f079e059a732c9e30d1e399472a4f718fde24646004f6f8fde004c5e04f6d8fde263c65f4f6b8fde162c5c84f698fde0a5c5bc4f678fde1a1c6504f658fde069a7b1c7ef0d413d8613a8e969ebf10c474b4f5d905e357a7adc91d1abd3d660aa8d5e9eaf1cf46af4f558e22357a7a9c0dd16393d4611b8ad29e9f13845694f4d87463a7a7a5c1391cd13d264098e689e8f16ac7344f458b8e39a27a1c17715493d062838aa49e7f0fec5384f3d83ca3a3279dc14f18013ce61968c009e6f13946004f35814a046a799c8a317813cc62008cbe9e5f235c5c84f2d83522de2795c62716f13ca64b88b789e4f188c6504f2590ee2742791ca0b0ea53c860f089729e3f21940534f1d88ee0e1a78dc43f02513c663d18322987f289461f4c3789f230da709c927186f102c61b4e4d99de393273acd0f1ce9374667d8dd09c7733a471d4e3f99ca38fa558cce51561392e68a8e4a9be3343c6f84d059a0a384a683cd0709453c5e68280049e2b34545044f139a2a1c62788cd150d693c3e68a83d69e1b343c0304cff99fe0b92785ccff092d3c2667f87e69e0f33a44de4f0599d61bba781cc630f353c0668482549dff34240b84cf199e2048277ecce510993bee67585329df333ac01a4ef799e223aa77accf10b2d3bce67487f29de3346428a4eef9a0a139a776cd190f513bae682882c9dd334141974ee799d2023a772cd0701e93b8e67d83e09dc333ec50b4edf99f6086a76eccfb009d3b6e67d85ac9db334645144ed799e2058a76acd190c613b4e68c80d09da333ac5204ecf99d621d2766cd0f14713b2e67481129d9333a41784ec79a1e07b2762cd0f0af93b0e68783b29d8334641ab4ebf9a321b4275eccfb01153aee67d89a89d7333ec12f4eb798f621ca75accff08893ace68a80ee9d6334542b54eaf9a1e1b8a756cd0f00593aae67282629d5333ec2f64ea799f61d82752cd150f913a8e57c88869d43339449e4a7194e220fa74fcaa910f93a76672850c9d3733942f94e9999ca05f274bcb210fe13a5667f86149d2733ec3904e919a2a011a747cce503653a365908a2e986732446194e8b96a6338c4284e89975634343bd4d1f99ea347a734caed1cd131466828c509cb733bc72d4e0199f63802714ccfb1c5137766828ddc985733d46154d879a0a361a71ecd191c7932b65af8cac9abf324c6af4e459a32391272ccce91cb13a1e682889918ea154a6aecd151ab9373657b8dcc982b30541f74e8599f6109c0d789a89d0734541a14e4d9582322c5134da582b224ec4624c25898617ea619ccf500be099c2dd4c479952311a620cc2f0b3a310417181ac9bbf33c43fe4e0d99e212da73cce79070e1e8c41083f5030206b44d98c2f0b3a2dcc5b68a97153a0a84706862a9af735ec3a188a10406164c2e88ddf18661ef412581290a8a309422e8da5035930ce4508c330f7a39343f24e8191922b6c71c4e7f84ae0b4c62a4e7d89d6231439387629cf732841d488109cef1c1452f83a90fde225c2c58b9116aa2b0c2a84de999fe040a5accb550aa139561638e549c4b1e8c41083f51c4935be01482db184305ec715c2211b3b3674063837d1c560ba461084851ade177a73ccc530c8222826bacd75114132ae1be84589af722846bd8d2e9b9f1b14624c0911caf15e4625c5270ce6304a629c15b14e729cc6298d25189535be692833494e736c46294c13807e1d0c6274d5b9ab61d0c2c98b430579310e62181ac9ab7356c0d64c1f8de2307c24f4ddf9a920af2696cd2d1bbe304a696cb410579310e72a84951885304e6ad81ac986f30dc6094d979b2e34b45398e1e9b2f29b460a89e29c3f28846224c15982a387c06a89370721387e70f889510c6035270fc00112a20e4260acc151c3e000430383909c3f22541b280d4982b03540bc83909c1f2b646778ac112be31fc2e14e0d80661df2738cd19055530be6a4824b16862d043568a01124e30bc4f14c5598aa1e0c62a8c4f0e8600fc33985270af202443628b6d1ce2))) (q (q (ReplayFast.packedGroup 6 0x2ba48678da0a1c70cfc2078f0ca15f336c3248935207e42ba870c14b0cda40d46389020a1bf288402e8c151f65437634185731ea9436e6688e1ca1b32f546d58be51a55435e5b58b69194141867ba9061187943565db8c1aa1a72a6454f8dbb187143461db900aa19f29cc6fa50cd97ea3ca2865ced31ace3a0a864cff31c323dcc5b389951871431e42f81e7184543166e58e5d0d16309c1f48d7b2187364c6da4f019bfe3c5c7808465068e3e3c6814f019bfe3c5c2328f00a18336ec61c4c139fe638645b38c3898b3316460950879fea421a85fcde51b59423664e908ca17b36946e550bb8c8a3b0a85ccc871d9542de642900ca16b067c8064e63a08a01f473150b39fea3552858cb031e9d42be2a58e70a15b11fc20690ab9fe23552852cff5214942a66688b44a14f38647f98a931871429661e909d1ee5428e78d8a3f1fe22a4c62550a194d6427e5108f18a13b2a4c6dd4dcf9cbe373c72e8f1f1af5426e4719034a13327cc584868309f63d546389012a12f187c6af5095993e40d2849c3ab1ea9384628d8e10a123348c58b8d26a11f306c7f5508d9e2e34142328d029e4b354c6bc4dc79e3e420a6e4c9f30a363f1c6918e2f004632547ae4f239b3230bc8388a3f153235d45b3907a9637419458d8b19162a3c8c6d68dc917e62fe46e35065a0ca2c6c58c8b151e4a37945f88bf71b8d422e7ba8d7516ce3fc2844caef15e23b1c38a8ec4a10f3dcc61e8b671b75421654f8e1915322d9c7f98c38a107080c6f085d12103360c834507f9b7a35fc836d06d1a5541f654c8c3920e22a7c7f88d55185e36646dd85d11b0541ee8388a9f1fe23dcc7ba8dbb185e41be6c08d9920dd41e658c8b1520ef38bc6f9906d97de349a732c4890faa305c6de507594e637d46c08a9f153234c4833d0671b7541ce8388aa1153e2a64839907515422a645b78b67041e16847328a731cee355283ac681051a3fc46aa8b3ea0e741c454f8a9920e641c451f8aa115322dbc5b3812d1aea3992839d0731ee639bc5508a9f16d241d46c08df514e602dc712906d1cc941d654f8dba967f399459f868f0d5a059a59fcb3b167e3112839cff1187941c67378e24a0df17446fa506d9fe23dd273bcd831fe92ece5d98be31ced41ae6648ffaa0d32a7c54c8c40a0cf3fd45b38d549a3b2a8c5508c15044a3472832cb19162a146c6df5063a0c62a8454f8a991fea36ec5b88b6f16ce387c6aa8d58a0c72a8454c8d31187241865b58b691ab2387a82fcb931b42310a61bc05d09ae242c4f1868f050a20143898c369ce733d46878e729a3b288402e8d1ca0bb17646728ae71c72388c4264e1380ba135c48589e3079e384a82dc05d09ae242c3478043186d41666488cf5076e16ea6f7c4f719f637ba751cc650ea20044751505795861d4431789e8a0ab31942e28a571d45414e63385c50e3a1ae26d4cb1f028626e46d4505197b6130c3d78b58a09f2b0c06581b713d141365f6855b12c602e2825cbed0752113405c504997b60ea444b8b58a08f319c33480490d714116561866908be27a2821cc650b9e1c04751504198ce173c1ed86b8a07f2c7c3f784a51b513ade5f387ef0dda3ada81ecbed0fde1e1c05c503b97b61fbc06b8b58a07331940e68ea2a06f31941c08ea2a06b31940de8ea2a067319c10a86b8a0632b0c15289e89e072a2c4ba8f02a05f2c7c0868da8a05b2c7c1768da8a0572c7c04f8da8a0532c7c3338da8a04f2fb430e80b89a8f2e546778cd116b632bc67286ab09be230c6a382ac9c5b32bc67784f71c59376e58f86491bb540965b08ce705f1408e5b08ce70ce140865608cef07ed407e5608cef0e6540765608cef144d35365748cf51a99406e67c81189b5f2bd46d7501995de342c29a501799e6026280acc9119ea1cb2809cc9119ea017a808cc9119ea0fc2807cac119de289a806cac119de170a805cc9119ea089a804cc9119ea16ea803cced0461401667a8b9f0a85400e67983eca00333cc3954fff9a262f5c1bc4ffd9a1a2eac1404ce399c62d4c4a14ffb995e33bc4484d6399de358a7fcccaf19de26025a2ccef195e2d127fbccef195e0ab270eccef195e15326a5cb9d19ca352a67ecba519fa2ebc3c94d039a062a444f74f1980ba135c48586ad1c2532b663187ef0e8232b266cccf717423362629c8a1039e314c32087069ae722846b981ce9cdf22846298e6e9b3f29641c18f191b3d368e52c8f191b45307652c8e1d183936161c18d8507ea144261fc383187e03342e04dbb835a36ec3154e199c3206b2712ce2503593fd60d682e306dd3fce0d684950a5d35d6150879f0c26130261ec2a10f3e1df461e4c4b8542184c0944d7f9afe0bda6e4c2f706e20c22624c33509d631244ef8058985b0cd401d8c2d08b132ae19a84851955309e61383349b9f373c18d83349c57056411d8e2b1b91395e72b826102b136e60ac8e2b1b713086610865d0475382611d8e09189535be15e806d1ade255408e4e4f857a1ee47278d749b330af46cc811c9fe300cc3154dc79b8e10d2717ce2f014536766ce85b309d53fbe39384ea9b9701b46e58c129c17239470581fe983323943fb8c190b4536b66d688e49fdb24bc0ff4c1b983607fa7f5c03b090a1bea6fdc03b1172220a539ca731bf52b4e3a885cd15a53fa63a884109fcf1d444114c778b8a) (ReplayFast.packedGroup 6 0x34442bb8da115c23932729cbbd1bf636ac60f89f315d230cc80981e71ca545265de8dab183e27cc6438c271cba3c7c10185d10de234246908d79174e2e8420a87cd074e371c6248d8711ba043c7e78fdd1a7230645748e391866404c0f88d1b03ce358483b8cc705ce337c738514798b60fa46278bbf177a2e9c5d28ba1228e37e46d58af7182e45348a283171a8234d46c38da51e3e080c7188ae91832137c8a45147a0d2313c6908ba3174e2e846138dc71cba361c78f88dd040636cc2e88e311bea2b846d084df228d45366908bbd11860ebc8728c18a2972e945d0914997c2201a8a3c6ab1dbd45165d18ba11dc612fc76d514397462e8435588c31dc545060a58e61226a2074809513f96061c8c6bb4d379a6e3b7a89eca851561398e6908add183939ce54e8a8515ce32447398a9d153608141124e739d421b1c3948a1f1f863eec04a90131ce631b44cc8e62a2772b9c6c091370e723aaa89ccdc51fed44de87d8f2120ca4482898cbbf21f63c846f28ae7154e3104898811f119244d4808831f1ca23a6a89ac51b0ae60d846df5133977a36ac60f873915ce3aaa898c73915ce047c74d512f9a56305c3ab8cdb03d244b681f854b1da544ae8938df909262afc75686831ca544a68938df9130627cc8088493157e3ab43418e52a24f37e42b983611ca5449651f8e6f1c49448e5b38e811fe239bc712512196da2ef460f8dab1bea37e42e8911f984e35b66b68202a23b43ec7908c2f153e41c483a90651fe21ce478d911315ce2a147555103a206446288dcd811fe944665b38c2f1a6236ec6fa8d80a2072b9c6178d211bea36047fa8f7522061ca47dd8e811839440e5428ab0a22f2d9c6178bbd1b5639bc60f8e250e7228fc88b910304063c7c5de8dab183e27cc5b68c5b07d22a9c6848ba7174244446c090cf190e35a43e68da51b0e23747e7911518322ba4619901303ce394a88bcf751eee3fd47f891131b02433c5738a9d15362d0c59e8e13040a3a6a88acba517422f8441288069ad3321c78f8e5d1cde2ef46d58b6d18b60fa46c98d0917462e9c5d28ba11b6a244488788dd1b160b4442e8fef18aa2ba45708c191b0a2f842bb88071ad23b6a889cb431a922cf482dce5514d629b482d4c558b7a307c4f986f11866404c68d8f0d041231546938be51c5e336c81451118e722d0c6a48b3d1fea310478d8a9b153a39545428e13040a3a72887c9112215440e6278c098ba23024718504b9b4a15c46da510196da313c6178c271b8e397478f82030ba238c46048dfb01e63dd4886cff51bea3602604caa7185e2d0c5de8d491b5637d460f8d810e7227cc7fa8c411e363dd454d8e5515ce2a1471c8abd1d41441e5be8b7b16fe1e0c34080b7220e34845b68d25181244345dc8c271cba3c7c10185d11bea2a9c6c08c411fea3c6c5de8dab183e1ce46a48b43153639548808c1ca21b2ef46d58c1f0e722db462d8aa71a122efc5a18ba7174235244ce8a2d01022bdc60b910d1b0e337c46e904b1fde397478f8dcb0406442c2e88df51b023fd46208f1b153639542898149150a440a886cbbd1b5603cc60f873916da316c1f48aa71a422d0c6a48da51e3e080c2e88df51b023fd46208f1b153639548808c1ca207440c7045105a20a361a604cd2516da30bc7ba8ff51b0237d42e882031e3e39746138bb915ee30bc7ba8ff51b0237d42e882031e3e39747378e2516ce3fc451f8f77177a36ac5b68c5b07d2364c6848bbf174e2e846048da51b0e23748848db506ba19447f79105182d2ee65dc908ea21335245a18a9b1caa44248854c09977e2ef46d58d7f185e3dd47fa8d811bea17441018f1f1cba35247378e25147e3ddc5a18b671fe22a6c72a8c1f13062db462d83e91b2634242b880d9129622ec6da8fef182e442488580850e1a302466d8c551a56233c32990f31c7a34341d78ead07563062604cccd177a36ac60f89831812233c62a8d270bc619147698ead075e148460c51099e3e2a14884510b9b663f445d18ba1167a38a469dcedb06023292884cbbd1b56307c39c8513029237dc881d1031831441e5b68c5b07d2364c5b38c2f1bf237ec57b9107177e43ec7908de516da316c1f48d9316ce34246278ba71742361c884908320f63c7c51680811cba41e48828feea21334245d08ba71b0e23745538b6d185e309c72e8f1f040617446fa8d811fea310478d8f75133a28b40408dcb189244146a48a9b168639547e78bbf21f63c846f28ba51742305c717851b0e722a1488490fb1e422a145f08d3b1b7944264038513029238248818dbca20f371c079907b1eea309c7fa8e5d189b360478f8c4d1be9371e62d83e9189e395c6d28dc7184d441666f904aa20712d45758ea0a2032b7408f8e9aa1ff2b745c7c11f1d41412e1e08da7021e3f746ec84a919aa2d0c6668c0905ce233c62a85e3205a2e3c8254c09999a43cc7388c090bc631526fdd0fb17723fb46fd50fd95ca10cc75850fb989e397c6e78e5d1b8d43e67da90f795862f6c2ad863716b13bbe5d38ba119c23bba825cfb718ce412a705c8b3190e317c7654f219e422ee45de8e0aa1eb3f7c40e50f3974e2e8c77250f18ace214c78650ef96e22dbc7b350eda0e228fc5508a9f153241847f88b7116de2d9c70f8d751ab143ae62f8ef2a1d32bdc61a85dea1cf34942ef50e595ca)) (q (ReplayFast.packedGroup 6 0xd8483b4e4d97462e8426f8edea287146c7178df5228638546d0831f15c23f9c726516fa0fa42046138d811cba3c7c10185d11be945b66fd83850c32068c262907d210236048b18e6f219e38946048df5190e17441018f1f1cba309c5d58bf517f6456c70889f322ce349c691916b2026346c0118f0d1c5e16f43978db31a6a361c6d287cd218a45141d7915ea2d72e9c5d08acd22ca02cc6a08dd90e5e361c7868da51a3645a62278c9d1ea9459e6438d0921f63c845d38ba1162230cc57491651b7a02cc6a08dd90e5e361c7868da510860b446f95165a1f63c845748dbd16b6452a8afcbbf21f63c848af8de4a2c713148408d810d160fa46c9907d1752309c72e8f1f040617446fa516198ba2a1c7a2515fa02630cc6938d7f1a46079c6de515d96123d527d5cc8b02962b64806819f044944a66378f449c2b45146908ba71742337c8a183af1dd632d481190fb1e422efc68d87d506c239c46de88cf1c29408e8098ae11bea36828a4cdb322630ebc8a251579bf21a2c1f48d931a122e9c5d0915704063c7c72e913116e62e041078b87184e3c8c0798a2d1b8e45247f75131a2ae080c78f8e5d1bf21a2c1f48d93177e43ec7908af71bca441c83e8c2717ea2fec708915704063c7c72e8df9220e1a2c1f48d9320fa309c7378e2517f62fd45d59155177e43ec7908af71bca34246178ba717422cf48988d551fe2408c8ab82031e3e39746fc91070d160fa46c9907d184e39bc7128c2f226235547f889f3177e2bdc8ad8bfb17ea42046c090fb1e4237946848ba717422c44879828d219e44a424980d91a9a36945ad8dbd1b0e37b469c50239a4e348c8118a73051a30240798a2d010236947f78fab1c5d408e5fd8bf50d0644a2879ce5d1bf21a2c1f48d9320fa309c7378e2517ea2eac5df90fb1e422bdc6f28d09185e2e9c5d08b3d181203cc51680811b4a3fbc6f98fab9b0e12a41e08fab1b4e43cc62b82e7204544c68ab82031e3e39746fc91070d160fa46c9907d184e39bc7129155177e43ec7908af71bca30bc8988a73051a302462e9116a26327cc5fd8bf5224244c28adcbfb17ea45668848d7ea2af37e488385d122aa397478f85d11e3a38946fc91071a1230bc5a18ba716822e846bd9157025a0a3460480f31b8e361c5bc84a8a2af17446fc8c2f22ae2e041078b87220239da8abcd7b1bf2313c8418d0f220e34245d18b43174e2d045d08f291f4236cc0fa83c11e0a361c0938dc70ae2431426f8edea21344246955081985e454c6985155a2aa2dcc8408c26a2ab30bc6988df51b02454e6dd8a93216545466f98e2f22132c446934c09947e35d47ba8a931fe1412e56c8e4ca22f2a1c4e98f44a26344c48089015159631bc4e98f44a26344844c189f3150e274c7a28ead18ea31bc59b90131a4e2b3486e8d22a27702ec7a28ad11ea944ae56d88c9202144a6890898313e63ab43228abf1a4e404480a8d23159a31c47aa51218ae60d848a7cd271a4538a65818eb09cef39dc7ba5101989e420c6bd8d09174e2e840798a2d1b8e31248a4cd87223b315c6d383c0a20f43ec7908bbf16da2a9c5b38b7f16fa441c88e8449060e45246c090cf226e260c8808d811cde2db462d83e9177a34946d58df50ba2080c78f8e5d184e2ee457b8e6515c236147298ae9016638a2880cdf915ee37ec6f2910118b60fa46c98d0921f63c845df8ba3174e2e8478f8e5d184e2bc45778d2920f63ab4079899d01021f546e38db520f236f46c38461075e453c46e5101840617446fa511da20e2db45bf8aa71a12313c6178bbd223a273c8808e6f1c4a2d9c5b68bbf177a3fd46c090cf1fe22a7c6fa91210ba227cc4c182031e3e39746138df9177236ac8939129159a2ba45708c191b0a2f84667912b202a31c464490dd15ee44ba880cf1b2226440455390fb1e422efc573913b150a44ca89dcaf71bf63794542913b188244c473991350e723aaa880ce31219e41d41018d811e3e310472e8c271bf236ac60f87391cc644f288ed10716ce44748838b7d16fe2db46279101222e37e46138e5d1e3e080c2e88e312206444c8868f1aa203441c5b68c5b07d22dfc5b38d09189e2e9c5d08ecf0212161469a8d87220237e45dc904b01e626746c582031811412e7378e25147e2db462d83e91b262d9c6848c2f1eea3ddc7fa8ff11b0237d42e882031e3e4424825514f9b663b6a714cd391831394e78f8d931a122efc5d38ba11b8237646c38da50ae222ec6da9143182d39965b68d251bea17441018f1f1cba309c5dc9127226e27cc7378e2516ce30bc8098c871eea44a47f851499a12313c6178d21177a41a47fa8c411eea45248348c5b07d2364c6848c4f177a03cc4ce80811cca451c8628db51bf2080c6d58e31183e321c89389f3130644ac80a4e65a1f63c846278d21177e2e9c5d08e651a42313c5de8dab183e27cc7298bbd1b56307c0a58c5b07d2364c6908ba3174e2e8478f8db51cba36946138d8711ba36cc71484bf0d563b6c6888e4d1b4244a48674e2989be38a2729c2030ba238c46fa8e81183939966fc8af7184e371c8628de51cba361c78f88dd040636cc2e88e311bea321c8a091451a2239346d088c30aee38bc732851b13e6404a8a4cdfb177236ac6138c1f1cba052c78f82030ba238c46fa8c872292431426f8e531832452c0598dc1228a) (ReplayFast.packedGroup 6 0x29fc5a18b3d153608147094f2b9cde389451f8c5b07d230bc5df8b43168226742b886511aea369460b85a1188e3764795514d9d3639bc712880b1fe2047c6d14e77a20e39bc7128a3f1e36312c5498ff10b42202c7bb8bb918ba445a8b9c5210756230483b512f9b0244ec39c82051d35369e5d18ba122723b8a74ec7231d653a6e74d8acb1d3944ee87d8f21177a307c8328dab1bea37e42e882031e3e39746138bf517f63842880cbbf21f63c84883916d15ee37946848c4f185e2ef48348ff52166420478d8b73170a2e045c3911315064404883908116e6316c1f4916d1fea3c6c8898b87170230bc859906915ee34246278d21177e2ef45d38ba10e72450c5668ae315d644ec88b89d318ea318c6308c5d1eea16848678a731c6236841018f1f1cba36948aa8df91b56369c6238d87182e19244208f551a55440628d8c1f1b5637e46138e5d1e3e080c71885a110163dd46fd8c5d145a02048808c491c5e342c62b8ccd1f061d6c50f8dfd22862b545759005069236f26d3cf1f1cba333c1f48d931a1212a41e08d891b4e3b9c62b89ff225d44ee5b98c5b07d2313c6178bbf177a2e9c5d0913b1bf22ee46d58c19101623dc5f08e311eea080c8b090231e3e342c3c48d2b1b4a33844989172a2772dcc6278c2f177e2ef45d38ba1184e397478f82031c6216844058f751bf645848118dab1832342c3c48d2b17c2371c670817322e7361c6ec902ca2872a0c755516d95ee45b45de8dab1cde38946d88c5b07d234948838c2f177e35fc8a18c351a56349c8b98d811bea17441018f1f1cba309c89d916d1a4a36c45de8dab220e2efc8a18d7f186a349c8b98d811bea17441018f1f1cba309c7378e25185e351473b916d1a4a36c45de8dab220e2efc8a18d2b1afe30d469391731b0237d42e882031e3e3974613912719ea316c1f48d93183e260c4f98d0917ca39246d2857101b222ec6da8ead182e137c59b8cdb20224054574914d18f2306456a8757219544ee867812d051a068c6048bb901e639246d24e53960635da724cb5b1e3e397462d83e91b2634245a18ba716822e843248d8711ba12a41e08fcf16f2369c7248b81170e137c62b912f9b6a0d747f74d459a4a36c45de8dab177e34ac6bf8c351a4e45cc6c08df50ba2080c78f8e5d184e39bc60f89f318b60fa46848c8718662ba45708c191b0a2f946a28bb901e602046d28c170c9233448974d4596862d045d28ba1098a35147e78f28a2e72ef46d58c1f13e636c46848c2f174e2e84859908122ae3174262812d22e6321c6198acb15d23d1460c8d0b0f122d6c4e9869522962ee40598dc71bb2361a8b9cc5d189e29cc71882031e3e39748aa91171771450e5df8bbd22da36ac6bf8c1f1b6234948838b111a4e45c48a18c1f185e44c46c090b32046455a8a1cc1922862c046c08c4f185e42cc84084c5025a29cc71882031e3e39748aa8bb90176326c84951439cde389462d83e91a1230bc5df8b43168237d486785d1025a0a340d182031e5a302478f8fdd1cba309c5dc80f3145a02046d28fef182e337c4678ccd0ca639c270acc571fdd44c67378e2518b60fa46c98d09185e2efc5a18b411bea433c2e8812d051a068c1018f2918123c7c6d98e5d184e2ee44ce80811b6a44c460b5171977a36ac60f8db11a4a34246179171159a2b5456d8ae915c2306434a8be11c2a408c72690b29c2b39bc7128c1f185e2efc8ab8d811b0a37d42e882031e3e39746138e1521ba39da8b8cbbd1b56307c4f991711a16450c8098c7116123d528b8cbbd1b56307c4f98db11a4a30bc8b8838522e639bc7128a3f183e27cc62d83e9185e2d0c5a08f1f1cba309c5dc8573202631c46378c85190e455c6c28e531e56083c89d8d74a2e7080c2e88df51b0242cc8ab8c5d190e404c5928a871e8945c65df8bbd1b5635fc5888d271cde389460f89f31b62316c1f48d09185e2d0c5d38b41174245c48b98e6f1c4a28fc62d83e9183e27cc6178b43168215cc8098c6f190a321c8ab8d811b0a37d42e882031ca63cac10791171ae945ce5dc8619098a42047d08c091b020f041f98c871bea361c80985d11a36080c7868f1f041239746d2885d1fdd45c65de8dab183e27cc6d88d25185e309c72e8f1f040617446fa8d811fea42cc840820f1eea321c62e9013164a2a1c7a250238c3e4582726ce6f1b4538566bf8b111a4e31ec64a8c170f9e33440f490caa2872ef46d58e6f1c4a307c6d88d25185e15cc8a18e6f1c4a27cc6178e151b0237d42e882031e3e39746138bb9098a45846aa8ff11d02368a70acc2f216631745438f44a287455c6c08df50ba2080c78f8e5d184e39de5dc916f8c3213146045157985e3fd4840820f1ee945b68838d0921f63c846178bbf174e2e846fc8af70d1637941f48d9322da37e434583e91b26441c8ab8ba922de455c6858ba9220e313c6178b81041e2e1c0968e771bf21a2c1f48d93177e43ec7908af71bca34246279155184e17445398af11a52420c7919065133a28b404089831b6a3fbc83c8ead18ae1f5404291491b7939de72e8f1f040617447188e771e3e080c2e88c4f21062efc87d8f2115ee37946fc8d091a42321c079899d145a02046e390c51892315c0428657083636cc69a8fdd228a34448a18f1f040617445df90fb1e42379469089f31c2a393435590230ae6)))) (q (q (q (ReplayFast.packedGroup 6 0x251c6fd5183840617446fa8d8098ab3c7c72e868b07d2364c680880b12c20eec83e8c2717522eac78685bd221609bc8624e7f985e452c8598d811a4a36c46fa90cf0ba2080c78f8e5d184e45fc4a38bb8a2ff316c1f48d931a0234245a18b4110162584794910b04de36d28a5d14b15ee2dfc5b68c4f185e45fc5de8dab1a4a2db478f8e5d184e3c7c72e8b6d18b60fa46c98b7f1a0234246178bbf174e2e841378947020a36d45dc8df7139e1e0c88590cf11ba16f46c08d871fea36947ba82d110ba305c73f8feea2ff080c2e88e311bea1e0c3408d811fea35a47ba514b989e452c6fc8b6d185e3c7c72e8c2720ea1e0c4a38dfaa297080c7188783128e37ea69dc2891a7602ca863cdc11db544165b68c5b07d22e9c5d08e5d1b4a44147f74d69977a36ac6928d011a122efc5d18ba71742061c137894718322ee48bb90c5221623743868d871cae0b4442e8c17189233341a483af1db638f47698317119e336c7b84c2b95ee440451f8c2b18963c6c7fa8e6f1ad22b6c6d14d69977e2ef45b691011e362d9c7f88a9f1fea36046fa85d104063c7c72e8c271bf236ac6bf913713e6441c6b48bb9032a02b480890130ada124c6388f55184530ae6178c2b216636048638bbf21f63c846f28c2f185642cc6c0913b1aaa444c8a5917f1a12441c73c9112a297440470a8ff0a18f080c2e88df49ad32efc5de8b6d22023c6c5b38ff1153e3fd46c08df50ba2080c78f8e5d184e37e46d58d7f226e27cc62d8b7d16fe28fc8838d011a12273c7bb8c87202635a486383a7082a30647f7914b1f9e31528c0c1e7229d39e65c18b871e3e37e434583e91b2634045d18ba517422cf41378947020a36d473c8dfaa2ff2efc87d8f211bca30bc61590b31b0244ec6aa91131e4636c46928c2f216636046fa85d104063c7c72e8c2718b60fa48838d0922fb2e0c5c38f1f1b2634045d18ba517422cf41378947020a36d45dc8e799bee369e47b8f09030a09ac69dcfa71b8234ec76f4f23a226440470a8ff09857444c5df90fb1e4237946278c2b1e3e39745b68c5b07d2364c5bf911315ce43ec79091071a0234245d38ba11e46444c8838df91b4e2ef46d58c1f16fa2dfc5b3911315ce44048838c2f139e45b473c826f1ad139e67ba8e791fe1369e4a38bb89e4745dc613906920ca36044f98df50ba23c8c78f8e5d22ee441c4e789471bf53c8e7918c872026346c0ca8dfb04de36d488588dd0b7a361c7868dc710ba3fbc1e681051bed30ae10190830ba230ac8838bbd1bf236ac6fa8c1f1b0245b44e78947177130ae6158bbd1b5637d460f8d811c2a3102615cdf51b023fd46208b6d184e2dfc88991071a0234246178ba7174209bc4a381051c2a43146fd8e090a36273c7ba910b11ba16f46c38e5705a221747178e7f1891443e6d0911d990a403a73fce7f079a3c3270ac73915ce2a148ba8efca2f32ef48a58c189cf31ce454291751df945b64f9873915ce30bc7fa8c411eea38e455e8a851df9441e883916d1cf245e458e8e6f22f22a4c8808f1b1fea3fc46c08b731bea316c2e883e90406364c78f8e5d1c2a2ef457b910122f22a4c78d8ff116e62a6478f8e5d184e37e46d58c5b07d22e1c5c08a3f1a122efc88e8f1f1cba2bdc880917915263c6c7f88b7318b60fa45df90fb1e4237947fa8d8122762e1c5c08a3f1a122e9c5d088f71eee1f341d38da51fde315c32b8d35155544765dc899d0ae20d743288f771b4a3fbc60b911d188d38566da8e15177e45b457b910122f22a4c78d8ff116e643ec7908de51fea360489d823318b62e1c5c08a3f1cf2342447b8f7718ba321c783898b1fde315c88780849c2b441c8b68af7220245e45498f1b1fe22dcc54c8c271bf2316c5c38b811fea28fc73c8cf51a122ee4893917b1df63ddc4688a2d1ae2385258ecbbf21f63c8457b8de5185e2ef48898ae71506450c39c8729143e307c89d8fbb1b5636047fa9081163a3dd447b8dfb226a404c63789d31f052c767dd8a9918ba321c7c1901318662c9458e517b977a2efc87d8f211bca360489d89f322f630ac8098c1915aa2b846c28ccf13fe369a8bdcbbf21f63c846f28d81227631bc88b512fa18e404a555cd871a1645828bcd1071cf245b457b9101177e43ec7908de5185e42cc6c0913b0e7228fc6258e77222545de6928db1184d39de5738a851d5544067378e249cf339e48808e771b013cae6d18a8521fd39de10185d11be939e6883916d1a1230bc5d38ba11e3e397473c91011b02433c8b68bbf21f63c8457b8de51b0244ec73b91131cde1ce4795914315ba368a795d16d177e43ec790910715ee37946c0913b1e3e39dc8898df91b62316c1f48d93177a36ac39c8c2f1aaa45345dc8f2b1b6a45dc8bc4e798d16455473c83e914e62aac54c8d2520e2364c51f907d17022e1c2d0880b1aea37ec079899d145a371c6da8fef18ae021432b910b1a6a176c6c34e799e3e39745df90fb1e42441c8b68af71bca44046178c2716e639e47378e25147e44bc7378e25177e43ec790916d15ee37946c0913b0e722a4c7f88f1b2226450c56e8da2a25f35546258ff122262a6c89782249b4f15dc6d351799d3639bc7128ff1023e368a8bbce6f1c4a28fc62d83e91cba34246178ba717422e045c385a11aea03cc5168da51fde315c0428657221634d42ed8d86a2eb) (ReplayFast.packedGroup 6 0x2efc87d8f211bca34046848f1f1cba309c5d48bf517f6456c70889f3222e2e9c5d08c6f18c2404c8b28da4a2e339246929149154e45c48bb8d451cba31348ab51639c921a2c1f48d25177e43ec7908de522922a9c54c91071a0213148b1916f2102360489d8df513e617441018f1f1cba309c5d58bf517f6456c8b38d272046348a724cd2522922a9c5df8bbd1bf236c46d59171183e351469591571b0237d42e8820322de2ee488b8f1f18b60fa45538c611c9236928b7d10122de30ba692d149152a441c5a18d491a4a443c6c582030ba2446c72a911d22922a64692910f220e362c6bd8c27154e080c2e8911b1556431454a8d49168639546808d09020a38246d390811bea360288ec9471bf5369e5d18ba517422cf45c38b831b4d2aae8a48a95220e2d0c6a4826f1ca9446e78d8df52235362e34583e9177e43ec7908de515262a5454c8d0922022d0c6a48f1f1cba309c5b98ba917562fd45fd8ff11c223c6c72a826f1b6e37ec0ca80ad225136de5418d01174e07748948f451a3631847868db71b15443e6929149154e2a5454c91071a0234245d18b43177a2e946a48dab22ee307c72e873902963c7c10185d11bea36047fa90811e36452c5c38b831caa2b9c541826f218a3b7c40a8d3f1e1238244ab8efc9dbf34845d18ba11dbe3b6c4ff8d11221d34968a49107177a37e46d88dab18b6307c1f48d931a4a2ee449c8195015a44a48898f1b1fea36046fa85d1155645245de8df91b56307c8838d2517720654056912922263c6c7fa8e6f19ea2a9c6808d0922f63bec8858108955736d4101512993e62b9c5419129202534966fc9149154e34946fc8db118b60fa46c98bbd1b56307c8a48a93220e34046849101147e2e9c5d08f1f1cba2aac6d88c5b07d2364c5de8dab183e052c7379149154e2a4c54a91071a0234248808ba316862d045d08d4911ee42047f88f291e3636cc72a8ae704de36d476f8edb13fe344488e4aaba2963fc45c08b8715562e0c5c38b811e3e39746fc8db118b60fa48838d011a12440451f8ba3174a457c1379106a2bf444c7bb83a71fde315c0428c251e1207cc6fb4aab9b6a442c46e808518ae3fbc89291131eee21745558da49a4b080c2e88df51b023fd484088f7229544966fc8db118b60fa48838d0922f934ee5d18ba1167a34ea8a5cbbd1b56307c4f98bbf1afe2a546178b431a923c6c7ba8e5518ba321c5738a831e8a404c6198b251845447688e8d84a293441c8808a3f185e4524625914b15ee44946928df90d160fa46c9915f228a41d28afd1072292440451f8c4b229630bc8598d8115ee4494692915f2292440451f8c4b22962bdc89281a314e645aa8afcdfb22be24e46928df9218a1a2c1f48bbf21f63c846178af71bca34248808a3f174e2e848aa8c2714e62dcc5d48bfb1af6456c1468f1f1aea43cc0798081162236946938d870bfa38bc0878dbd199a0d2466f8fdd075e3b4a8afce5d1e3e080c2e88df4a28b04b483e4d25985e42cc6c08af7177a34946d88dab1bea44c486785d11832068c1018f1f1cba309c2fe8bb8a24b440451f91491896452c61790b31b02441c87d8f21177e379489d89f3224a37e434583e91b26451483e820f098a39bc6ba8dfb190e06548098adb1b4545168a291251bf230bc8a490b31b02309c72e8f1f040617446fa516ba29230bc8598df51b0145168928c2f229242cc6c08bbf21f63c846f2913b13e644046aa910716e63fc473791451af63c7c8808c2f22922efc8ad8bfb17ea2eac5d491251bf21a2c1f490b31b0243ec7908de5227627cc51f8c4b2296441c6808d090c3235d464391671a4e2d6c691916b2026457c68d8c2b1a7145166fd81952256368a615cf0d1a821cba892d101147e4524625914b185e42cc6c091071a0234245d18b4316822e846928db11bea45c462d85d11a8a0fa41018d751b263c7c30c8127041e39747948c271b662ee476f89391b69452657b8b6d189e30bc8a48df9224a45246fc8bbf21f63c846f28b7d16fe2d9c5b691071a0230ac22483071bf624e40ca914518b60fa46c98d0921f63c845df8ba7174234a4832907b13e6321c079901322ca371a8a2cc27218a397478f82030ba245146fa8d80a24b44948a580b71c6241d488f5145832a3c7c10185d1228a307c4f98df51b02451a8a2cd0921f63c846178ba717423fd48a38f7513e603cc040851b1b8e38bc6c388dd1b6645142fe83af1b7945968b28ded1b0d45265b68c5b07d2364c5bf91071a12313c6178bbf177a2e9c5d08d251b5645245de8dab183e27cc5be8b7f16ce2db48838c2f1a4230ac2248307220a080c2e88df51b023fd46208f751d0230728a4d1252296112418380b71c62433c1018d811e3e3fd472e8f75184e2ee449c80f3010236d46d28c170bfa361c60c914911b944165de8dab183e27cc6928c5b07d2364c7378f1f1cba309c5dc8939032a36d48a38195177a36ac60f89f3220230bc8828c1f13e6321c8098adb1b4544167ba8ff12256368a8a3ccf51a1230bc7fa8f75190e03cc04091472025449678d8ff51b0234245df8bbd16da2d9c5bf8b7b224a39bc8678e250f061a047f88f77153e37d42e882031e3e39746138df915ee2ee46d580f3145a02048828c16a29730bc8838c2b2226452c85991831cfe37e48a58d091e3e39748aa8a7318aa)) (q (ReplayFast.packedGroup 6 0x1ce47378a851cc63aac56e8da29cc72ef46d58c1f04661ce48a48c2f1fea31048bc8681219e2ef46d58c1f0e72398c89e51159aaa312c889894722023fc48408bbd1bf236ac60f87391cde3caa53fcdf9177a36ac60f8e6f14fe368a8a5c5771c0344e4700511198ea3b22546c1ab1cb129fe119873916862cf474d8e5914fe16545468e12a21708cc39c8b43167a3a6c72c8a7f151a29d470951799eea2e9e74d8ab71cb1453626783491d0545ee7918bbd1bf236ac60f82332292440451f8c2f16862cf4891917b1e46448c8a69149189e30bc5bf8b7d139e1e0c71890cf040636047fa8f1b1eea444c78f8d011bf236c462d83e91b262ef46d58c1f15ee2efc5d38ba104de45e46da8c17191e39dc6d283dd1b0e442c46e514da29a3c8c6fc8bbd1b56307c3c190cf1b0244428a6cf23177a37e46d58c1f0e72440451f8c2f210235546258d8122264534867517ba10235546258d811fe2433c54d8a9d12c2302472c81ab1c2539de1198c5f1c6d448e6178b67101642cc8678d809e4737e46d88c5b07d22ef46d58c1f130645245d18ba519ea3c8c5b38b871706448c5dc91271cee274c7578ec32252340429891131e36446c7fa85d104063c7c6fb8f09030a3eb48bd8efa9cef448c5dc8f2316ce440451f8c4b2226251c6fc8bbd1b56307c39c8e76a2f73c7c8938df91b62316c1f48d9315ee39bc5de8dab183e445c2138c611b6a369447e917aa2473c8c5b38df9177a36ac60f89f3177e2bdc6bf9149220228fc47b912322963fd46c08df50ba2080c88a8f77163a444c573912f182e37e46d88c5b07d2364c84c51239e462d9c6fc8db118b60fa46c98bbd1b56307c4f98739177e2bdc6bf9101147e30bc8598c4b1b02444c6fa8ae70ba244bc1018c17213239da88acdf9177a36ac60f823318ba42e284cd17d04de363a791cdf91b62316c1f48bbd1b56307c4f98af7177e35fc8808c2f1a622d0c5a08f2315262a9c7f88dbb1f423c6c8a58d810782444c6fa8ae7150617448978203182e3c7c6238da518c21e247a24f239e462ee48938bbd1bf236ac60f89f31cde45248809099128e444c78d8ff51fe244ac6d150999772449c5de8df91b56307c4c18bbf15ee35fc8808eaf1d9a42648898f1b1fe219148b6cd270d0630d284cd127177a37e46d58c1f13e62bdc5df8d7f15ce404459b8d27213230d2791cdf9177a36ac60f9101147e30bc7918df9177a36ac60f89f31cde45245bf8b7d139e45b46c08df50ba2080c88a9123139e2df45bf8df9177a36ac60f89f3177e2bdc6bf8ae7225e45e460b5123a226448c6d151159bf236046fa85d104063c7c88a8e5d177a36ac60f82330e7236c462d83e9220228fc78e8f1b1eee3fc47058da504b63fbc4428e58a22b36046fa85d104063c7c5de8df91b56307c4f982330e7236c462d83e9177e2bdc6bf9101147e2e9c5d08f1d1e363ddc7f88c871c1636946c388dd1f9e4452791cd5518963c8a8bccd011b62316c1f48d93030e09bc6da84cb1a7645e2897cc891866404c69380231869448e8808a3f1e36448c7bb5115a22a3064574912e9e3b444c5738a851d5545b67fa916d1e39452662791491532459472491071ada2bdc5c08e4922ca4524553917e97032efc87d8f211bca452455390811b0244ec5c091071c9245948a48aa7153244046178f1f1cba4554613917714e62ea46fd828d21e6408c6044b81840617446fa4d6d96e604b46b651079c9245948a48aa71532441c5de8df915ee36c46d5917f17722e046c091310bfa30625c0d10722922a9c8b28e491bf245fc5dc80ad177a36ac60f916122ad45fe0d184c5219e36048404e4995ee452454c91071c9245fc5c08d8122e236045498a9522022d0c6a48ff11e3639548b182030ba237d25c0d17f1c9245948a48aa71532441c6808d09189e30bc7fa90811e362dcc5c08b87184e397478f82031c6216847ba8d691bf624e451690c51892442c0428c56a2e32dcc62acc271bea449672e91250ba1458e78f8e5d22ee251c6fd4d6998ba2a546a48b431caa2a0c5de8dab183e3d146858d68a2ff39245df90fb1e4237948b29149154e2a4c54a8a99220e34046849101189e30bc5a18ba7174235248bf90811fe2360478d913b1caa2a0c8b18f1f18aa39745399154a2c7080c6bd8e31184e25846048c5d1e8a342c13790c5221623746c387891cad45fe5b9880b1adb309c6b68e30a24b3c7c1014e49a2ca45245498a95220e34046849101147e2efc5a18bbd174e2e846a48df91b6236ac62d8c1f07d2364c7248df91b6245948a48aa71526441c88091251b0237d486785d11016080c7f8917f1e3944968b29149154e2a546278b431a923fd48408f1b101639547189125040539265dc8939015a39246c08df5219e17441018f1f1b6a39748b18b81170e168488588dd010a315c7f786d7129628b460b8da51eee337c72a8eeb1506318c7a25163a2022d0c6a48ff11e36251c72a4e49a20e452454a8b431a923fd478d89471ca93c7678d9112a2cb2bdc8b282030ba23c748a48a991c9235ec613910722c645c46fd81951a4a2efc87d8f211bca2a9c68085811c1235c46c0913b13e6445c637901315b6368a6b8cd0917462e94840915717022e1c5c18a2d1e1231241358d7118ad45968a48a991c92441c8b191711bf6065434583e91a4a) (ReplayFast.packedGroup 6 0x36047fa8b1d101616847ba8e9b128e37ec6d58c1f03ba458274dd10b153244548bc8b73184e397478f82030ba2446c8898c2f1bea36047fa8b1d0b423dd462e880b150e45246908bbd1d36307c6d58dfb13a63e0c50f914315ba307274dca97152a1ce41198e9b14ea396258ed17922162a6488a8b73184e397478f82030ba237d46c08ff5154e446c8898b83170e2a1c8a48c2f17462e9483a8b1d15ce34044a3810504de38248628f09030a09ac7d68dc11df6397478f82030ba237d45438bbd11ee37ec6d58c1f02963b7c6238c589df73bec7ba8da718ba321c1ee8ecb1cae1dc43c48f82988f31843c48f44a2f3442c5538a93222a440487d8f21185e34c45df8ff11b763c6c6c0911315ee3794892913b22f2442c5498c2f1a6236ec6c08bbf21f63c8457b8de5227608cc8808ff11e36444c553911522922c74623826f1b022bdc89289471bf62efc87d8f211bca44ec2f78db7040617446fa4c479812317485c5179a0ea45e44a38dfb12c230240ee9160a2f32a4c6178d311b7636045df90fb1e422bdc6f2913b04661ce48808aa7152e2a548a4914315c62bac8bc8d81177e43ec7908af71bca44ec4c19125153245244b08ccb1bf6445c4e98c611d5e374c6238f1f040617446fa51799812396453a8e9a9c7f165471f4a7594ea0892623cd1b177e43ec7908af71bca1a2c1f48e5d1b4a309c5fa8bfb22b6349c7378dbd1a4636145188e2f03d2311c09b8cdf021e3f747694db795321a2c1f48f1f1cba309c5d48bab1b6d442e88a90fb1e4230bc5df910b22262a148bc8b671cde42cc6c08af71bca449489d8739224630bc8bc8b67216636045df90fb1e422bdc6f2913b222a449488591130d160fa46c99149220228fc881894704de37ec47b8d75190e37d42e882031e3e36d473c83dd1cee3692881cae7185e2d9c8598d81177e43ec7908af71bca44ec39c8a851d55448e8918dfb128e3aac56e8da2a2eb13246ff5179a22a442c8899149220243ec7908c2f177e45e44a39175222a442c8899179128e2a1488090fb1e4230bc5df910315ee3794892913b1bf638545df90fb1e422bdc6f2913b04661ce45739149220230bc5b689cf1e463fc488c8f750ba2080c78f8e5d184e2a845518efd1cb229d41124e159aaa38547f8510395ce2a148859149185e2ef46c08ff5216631048818d811c2a3102881cc1f1b5637ec4e78f752206321c55e8ab7201243d472c51039dfa417402d8ab91fbe39628bad07522ea251c8a48c2f177a1e0c3408dfb1b5645dc60f8e5d04663c7c10185d11bea36047fa8c411eea2a6c54e9102a2eb42cc6aa8d811fe22bdc54d8a9d1bca449489d8dfb0466258460491039cb206ac1124f2396da3c8a8bcd1791e3e080c2e88df5222a442c8899103150a45246178d811fea42cc620868115362a747ba917500b63f7c72c81ab044945d669090ff18393cae6ec8eeea2f344548859113220645e48a4910121f63c846178bbf1cba455457b8d811bca44ec39c8983174e309c5b68d551cde3cac7f84ba795e22bbc7635179a292440487d8f21185e2efc8bc9149220243ec7908c2f177e45dc8aa8af71bf636046f289610f0644ec6048d550e7208cc5d38ff0a2f3397478f82030ba245e457b8dfb1bca25843c18c09216635546c08ff122761ce41198ba6a2f345246178bbd1b56307c39c82331bea36047fa90b318821a048bc5103a22a442c8898a8521f63c845df907515ce440c57b8de522ea360489d87391d55440e88a910b22262a1488a910b22262b9c87d8f21177e440c6c08af71bca44ec39c8eaaa20744548859113185e41a48598b6d184e397478f82030ba2440c8999112a20737ec4e79102a2eb2efc87d8f211bca2a146209175226a39cc87f8e23225545d65738a850e7245d47505155985e41a48598b6d184d41d66278c2f14e638c483a82031e3e39746138b6d22a944968bb91251be9442e8808a3f1e36312c7fa8b6d16ce36047f88f23953e31528bdcdf7093236d288ad11522f62a9c7918df9177a36ac60f9101185e442c8898947177245f44058961181207748b0517da22a3c8c8bd910b2226251c5dc826f154e37e46d88c5b07d2364c5de8dab183e313c6178e31219e080c6c08f1f1b6a3fd4840917d11ee0f747ba8da50f124582885ca93177a37e46d58c1f220228fc78d911b1fe229cc40585a117723ddc53fcc5d222d44568bd8f23222a2ef46fc8dab183e1ce47378c2f14fe442c88b8c5d1cc616847ba91431fea2b746d14e639a42433c8a18add1839442e53f8df9177a36ac60f9149185e2ee440588f714e6433c88d8d811fea442c7ba5115a2f62a4c7918df9220228fc8898f1b22363fc4539880b0b422ee488a8f7694ff2a4c6fc8bbd1b56307c39c8e6f185e34c46dd914315ba368a88acbbd1b56307c62e9116a2f73c8c8a49101147e30bc8bd8bb9222a2d9c8598c4b1b02444c86785a11aea251c53f5115a2f62ee48808a3f185e44548bd8bb91cc6251c7919149220228fc8898f1b1fea3fc46c090cf0d023ddc6fc8a9d15362ef46d58c1f0466440451f8b43167a39640d58c369cc73c8c6fc8bbd1b56307c39c8e6f2292440451f8e631e363fd47f88d81219e1a047bb8f2b153a2a6c5de8df91b56307c1199101147e2d0c59e8e59035630da731d1131e4637e45de8dab183e))) (q (q (ReplayFast.packedGroup 6 0x2ee48b7917f18ba321c71b5177a1f63c845df8c2f22ee42cc6c08af7221644547059075025a45246f2913b220235547f88a3f051a42246ba507f8a420eac8a74b43810605cc1a49150a1132a7454d8233151a0892705d10b185e45dc8598d8115ee44947058dfb177e43ec7908de5227627cc6aa91152292440451f9089168630bc8bb8e6f1b4642ca844d08916e6083c6ba8c8720fe404c5748dbd1c8e37d2844cbbf21f63c8457b8de52276260c4f9868b07d2364c880907d1fe242245df90fb1e4237945fa8bfb22b6448455f5089984e397478f82030ba237d283fd0fb1e422efc1b087d50ae641fa55fcdbd1a9a2afc2fe8ecc968730bc8bb9101147e44546aa8b431fe2083c6ba8c871cde2dcc88590b31b022bdc8928e0b1bf62efc87d8f211bca44ec4c189f30d160fa46c9914915b641646199013091215cc6fa8c5320ee174466382031e3e39746138aa1154642246808b9d1b022efc87d8f2115ee379489d8fab084e36146da86ab22952d0e67a91771c1644545a18b4117422aa47d090cd15b63152866d115024e2e748858c2f22ee42cc6c091251c1637ec62a8aa91b022efc87d8f2115ee379489d89f316862d04464912b20120d84244857318f2321483b8e6f1b0a07a47fb870f1baa3da48668fee9f433c1408481f51f9e2d6c34a8be11cce3e8262acc2f22ee42cc7378da29fdf2fec8904e0b985e45dc8598d8115ee442c34583e91b26445487d8f21177e068c262907520fa382c7f78ae918aa36f27f7d177221644542629149185e42cc6c08bbf21f63c8457b8de5227608cc8b781a320ea44046aa8ff113e638e455c8e5898ab456c62a4e0ba22a30bc8bb90b31b022efc87d8f2115ee379489d89f322de442c0d19075220235542628ff1190e08cc8a48e0b1a36405455c8e589c1730bc8bb90b3222a45bc88581a320ea44046aa84c51fe22d6c34583e91b2641f41c291491b022efc87d8f2115ee379489d8be104661a2c1f48ba11bea17441018f1f1cba309c5d48bab1cce35043978f0d1c1639646d288851fdd45de8859115016e41d41838b6d21f63c845df917722aa17f42138d01188236047918e6f226e368a791cdbd1a523152620d10b222a02dc83a8307185e3fd46208f751e46348460e8e81103a3f7c5bd5137973a30bc8808b671b023c8c7f88f75190e44dc4f98bbf21f63c8457b8de51cde2db434583e91b262b6c82c90131866446424485730ba241dc1018c531e3e36d46638e5d075e309c5508aa31f5636143558e00a2ab45dc8858b6d229245546c0913713062e9c6138e5d1e3e080c2e88df4a2ab2efc87d8f2115ee37948bb910b222a02dc83a8307229231048aa8e5d1e3e080c2e8906922f244d2834cc2f1fea3dd46438c4120d232f47779013202a3b345668493157203f432f87df1c0e3f7c34191111abd32f60a08fbb0cbe3b3475786450d06381a8bcd1151a4237d461783071b023fd47ba89f3016e41d47408c1ca2ef442c88a80b720ea0c1c2248c2f1a422ef46fd8dab22ee307c72e89f31e3e080c2e88df51b023fd46208f751d023072885d101147e30bc8859179197a42cc6aa8d751bf236046fa85d104063c7c6808db118b60fa46c98bbd1b56307c4f9814b1cde44545d18ba51c9a343c2fe8581084e30646fb8db518022e1c5c1812d1e12433c0c29127190e34f48098ae11b0a1aac6a54c01973a39bc5a18b411e523cb47d08d6503ea3c145f08c012096368a600cbbf177a3a44741879702e63002726cbbd1bf236ac60f89f3222a44045dc84c522fe3fc47408e4ca09734442bb904b1b0932f688a8449177202dc5b39179221637e45de8dab183e260c4f98af71cde45248808c2f107a32f486791271d863bbc61a8ff11eea321c8098adb1b4532f66fc8bbd221636ac60f8233185e36047fa8c4116f63dd261ac83d177a36ac60f89831d8627cc5df8d7f21762afc69390150ada30d463890dc9ddf30bc7fa8c411eea2afc643901496f72a7454d91491cb206ac112516d95b6321c8095179a2162ef46fc8dab183e260c4f98bbf15ee35fc88a9149220228fc617917916ce04b426290b31aea2ee46c090cf190e449c7668eaf202a1a0c59b8c22a2f3442c5de8df91b56307c4c1823315ee2efc6bf8db1222a45248808a3f185e2d0c5a09179016e068c8598d551aea3cb45dc8d811fe245b46fa85d104063c7c5bd8d1b177e2bdc5de8df91b5635fc68586831dde30d46958cbd1a4e36a42908bdf18312dee7638abb1cb145e68858bbd1bf236ac60f89f3220228fc617917922162ef46fc8dab183e260c6d88c5b07d22bdc88a9149177e2dfc5bd8b7d08922ee488d8df5219e1744732912704062ba47578f1f18321a0c2648d391a56369479580b2a23744542248bb916f62dfc8858bbd1bf236ac60f898304662efc57b8d7f2292313c6178d811fea31047ba916d224e38c41018f1f1dde3b1c55d8e58a2f342cc6aa8d751b023fc48678e811c993bbe68d8df91b62316c1f48bbf15ee2ef46d58d7f0d06132461a8d2b1b4a349c6708eef0a42043c60c8bdf1b51442e5de8df91b56307c4f98e6f222a44046178ce90c320c1c146820f22ae2ee46aa8d811fe2433c893912b1b4545b67668eaf0c8a45b27f7c25b1fdd445688a8c2f177a442c54c917916e6309c72e8f1f0406174488d8df52226) (ReplayFast.packedGroup 6 0x3f7406150bf95ee42fa8c2ca97153a41be83790669cff354c6cc8e30a3073b8c48f8edca20b1f8c76b4ded998a35ca855c2c9049a42aa8b4cb0922d1451e5848b2320852e9628d8b7d1c5e2fbc5d2511f9c5e32646918b7d089e2afa6e3cc9d157d41ee213899d1cb229ec75e4c2b96062ba43b58c2f1b7e0c7c7f48eb0a3032ba46199181202545ae64389f315b63a047f88d55132a408c619914ea28b22cc54650d198fa43428afca85128e1d3c7504aab94063daa780cb0b1e0144763e78e109b17322461990130046381a887cc7f221d399e3228e66a21f21c4806505998fa41628b3cd4f1d2131366648d459aa630fa6b8c44f2119349687c830498af05cc6de4c49928e13ec7554d69904a3a0a8b1ccf32011352636e8ed29e7735945c34c27984e397478f8d2d1ab6387c79d90a0a2e32c1c7a7513182d63daa5d1cadb174539e68a88c89202630cc73c50f3946a254c7b74b8195b232144649008a20f2f247484e499ac235e28b2c18f1d2534ee1798ee29d3b2c0c56f8e9ca0eb2b7408290749e3b428470f50fd96061dac87e5099a14231127a9cf53225f1a0c55f4c37960617f47594def972a35ac6a18def002a2d2c7474b3d81520b0c74f4e638bfa3ac28bec189198634e2826cccf195e35ac6c48fb71ff23b9c419904c9ce70d842b98e06a26711ec4a58ec69bdf115476e8def004e3cca55bc9471d4138266ea8e2d168a009c7ed4ad382820c7c8228ad2a2332b740829118a0971c3c704904a957b2b744648e1588fe402279dcde11a95412e3878d431baa2e0c8258f3a9cef37846a550919626424273cc023229d440e23f90fea24733245a2513d90ae36dc755913d150642aa6dbc7c50e9e42aa6d3cc7f1b4d45fe58c8b1522fd395e23e90809b4f257c72d4c59849a0b248604edf88fe10348604efb8f8a1d3c7c34e259cde3892700cadd1a02144c70050c58e3e336270dce1b200938265f28f6aa1d71f34875508b9d96262c7835059876e422c82c50b39afa3ba2613c68b07d2364c53a8c2716ea2ddc70f90a1216636642e850a1a14229b46ac4a75a0c636046fa8d990ba142ce69890b315322a4c6fa8c271b022dcc6dd514395b2403a859d0b3184e2a7c6fa8d8120cd42ce5b68d8321653a6e8b090d316e22dbc74d516196d62da474dd0a118892c7642b8eab1d8e3f0c04a511397ca3cba833d0671a6134ce5ad84df0d5634cc7474f2b99020dfc783506b999241aa732cad9191642d2835ce6520d534e67fd8e658602387288dcc810a823c1a5becd23004638ba61acde11e133c247b94d57952637846ab503d98ce40f2825cbe717da3cc27d0cbe11f413c967928eee9a9734c4784cf251fe5355e6ab8e1897072f6c5ea8f6a9c2728847094b8797c20d547414c019cc2016a726c5951df92e960c68dea974731f482c4d05983e0abc3788b0b1bfe341464c8df317e2305a62dc18d1a4d44465f08e829ddf3fcc61c5179a012422e38a900aa14342846ac4b3fa1422cfa842cd57210941c68388a3f153e2a64845506999d645225dfc7cd177d38066fb91198ff63a6275dc9770ae23aea5bdc7f51a432c1c81a5137861a3d12828cfd915864142791c8371fed31065839094a2ab39145968d5c9ccf26c474f4c5599162b94219900ea19b2b94050900e9d6b02a43a3813b1d693e860a485771d052e8629083e31d652d0620b85051c2140be23e902e9c37386c7414c6b98da31ac7a7514b860a3a0a7d5cd4f1d0544865438adb202640446388c6f020239a47a38e07157f2c247ae50978c3e2a1c6388c6f212e3d22723cdbf15d232447dd8fbd185e40447598c6d11b63efa844cc872011382e3c48c611f05442e4cf89311c2145fe4cf8931229d34ce6998ffa9b7f146c0f3885f1b7d437658490dc985f146c57490131866079c6df4c23903a3f7c764512796123722836cd7f06c215cc8364df995c232146194fef9afe05cc0419108a2df35fc32985e3221145ee6c9917b1e3d44062d48eda9adb2f7c840ccdb207d2ef63418f54a0eb1fec7504dfb8d062c245188dfaa22b44546bf4dfb992a3d5289dcc95227544561698257221144968928d7ea2af455c6b04c47950e311a892c931133e44225dcc2d118be3b2a89dc6db1ea943ee4bb8d04977f25dc75d4c4f989e35fa6c8cd911db5313e20b85052211455e7078da09baf375c7fb517789be3a3a8a4d14922ee455c62e8c4f177e43ec7908af71bca44ec1198bb9224a445488b8dfb034642e483a4c4fa2ee455c5dc9115154e2a648a490fb1e42313c5df8bbd1b0242042628d6d220245dc54c8bb9154e36048409157189e44546b68c5d229208cc85c5101983e36ac57b8dfb1bca44d46438c5d1526274c5438f491cd23e0c7dd9101135a143a880c095078e1dc48b690151d5e3b0c7648b370b0244045299016a20334345788244a2af45dc5dc8aa7222a455c6c0910120ea2efc87d8f2115ee37948b791251bf63fbc89d89f31cde445c637901315b6368a7f7ca991bea17441018f1f1cba309c5fa8fee97732ee45de8df91b56307c8bb912718ba445a893cbb91bf22ef46d58c1f13062efc57b8d7f22ee2a9c88a914922ae360488090cf224e274c76189f3222e31d46379013202a2b3459b90dd184544068808c2f025a0a346044bb99bf22ef46d58c1f046645dc55391152292)) (q (ReplayFast.packedGroup 6 0x348a8d8cdad17fa36c46138af722b6465c6de8df50ba246c46f285df17f62fd48da8dad17fa2bdc8ad91971b7a46c46848de523220e3c4498bfb17ea41fc8aa8dad17fa2bdc8ad91971b7a2fd45fd8de520fe37d42e88d991b2646c468485a9126a35bc6ce8517175e2dd45bb8a211f992ebe8c8889301a62ebc5d5826b035e045c6ae8ea91a2633e411e8cff184145568a885fd1bf6348c47191551a4d46d67f5871f07ba45446b79191035e426a8d1c6db2345465e6d68df50ba246c45fe8db1184e2bdc6f285df17f62fd45bb8b7514423f34059869517c2465c8da8feb212a1c7c8cf9150a12b309c6d885df236a3fac34a8b7516ee28847e680b317c2465c7b3859f1bea17446cc91b1232236e467b8b9d160e4254688817f1d0546d66d68b7516ee28847e680b30d2a2f848cb8c4521423d9c2cf8b9d1bea17446cc91b11a122ff457b8de517f62fd48da8dad1c4a39bc5f091931bea17446cc8d0917fa309c57b8de51c0a46445fd8bf516e62db468c91951d06346c5a190cf215635ec6dc8137181245ac6d151b5a2a246d48cf8db919d635ea8cfccf72362055c8cf8d6e9af738948c8898317f62fd45b98b6d099245a46238d231aaa349c85d8ff0a32b36c421b8feca36346c434a8dad236246545fe8db1184e2bdc6f28e05232235ec5fd8bf51fda2c1c8d08d110eea10dc7159150a343309c6d891a11c0a3fb48d88b9d175a2eac7b18bcb179a2f245f08e7b235a46ac305810904fa02147418ee5144239bc8c8814b16ee2dd45b98b6d1ece311418b90a11dba464c19d86ab1b0236146d18f05204a383c3ce829d1dea314a73dd1b117c22be48ca8b7716ea28847e68e7b01660ccc8db4f63a3623d8c6138db11c0a3fb48d88b9d23562f847484f6397c22be48d88b9d232a3a442cf8f631a8233648cb4e2b992e40d48ce8a5b1c5546de66c9196a3572ddc5ba91aaa34336c46138e051fda46c45ce8b7716ea46843ba91b717c246c28dbd1b71b5a2eac5d48db1184e38147f691a123621dd48d685bd1e1a346c0428b9d034633ac5fd8bf517fa2bdc6f291a922a2325c583919523220e3c6bd8f1f175a2f2c5e68bc91dca34bc17a8c8d206a3b647788a5b0cca36746d24d2f9b5a39bc5ad91b1173a2ff457b8de51a5e2ffc5bb8b75234a433c8cc8da31bde367a8d2d1b1173a34bc5ff8bfd16ee2dd46c08def1b4146de74891ab860a23d47d98dc1235537be8c986ab1ac63c646ac8def188946866d88c2723622e747028fed232a2ddc5ba91a11b5a2c1c5fe8af71bca46445fd8bf517562ea46cc8d6f1b7225dc84a8d110fea46dc8a851a18ba237d46c091931e32356470f51a997562ea421b91b790863c342de82291aca36547888bc91c7938ae6dc8db4a367333c7fb51b5a3222fec5fa894f1bf6453a8bacc99117645d28d8cdad17fa36c46138af722b636f48ca8de50bbe35ec8d891b51a020c9c3678feb236636b45fa8bfb17fa379483f9191112635ec78f81171aba467464f8c9b1c56348c0288d26a36736d46b78c210ba237d48d951b596ee2dd48da8dad17fa2bdc8ad8dbd15fe46548c88db9236e36b48d88b5b23522ff46138af722b636f48c888931a5e2ddc5ba84b1022e35bc2e88df51b0236848c98b9519a23c646ac8c45234209246ea8d430b7a00548d28e8f05c2307474e8c20a36f296c84a51b59b3217446fa8d8123263c646ac8e1ea3672fd45fd907f2322224c6978e9d183946c66d68e6f1b62309c7028fed17fa2bdc8ad8dbd15fe46a48ca919116ee2dd43048a211ece311438790a1232636046fa85d11b3236e464f8a5b206a12c48d7cd85172a33443558ff69c5b334471651a59b5a2ff46d88af71bca177c5fd8bf517562ea468d907f234946b65bb8b751b6632848d5c5d505e63b728d4cdad17f62fd45fe8af71bca45448ad8dbd232a46445bb8b751442311485091931b0237d42e88d991b72296c84d51a78c060f8c75251a59e1a3faa8d1cd230c06349a8caca21232946866978d110962045c6b785d11bea36845ca8b44978b39c45e28ed2a20f2b94258900e9dd32b9480751959c4a36b47378db1184e38147f6919517fa2bdc6f2915b2322052c5fd8bf5175a2ea45bb8b7516e62db47b38c4519421c3c2cf854b214223748c98d871b0233dc6fa85d11ade467c8a88cdf1dd232d46548c09220e36f462a8d85172a254c70e8bd11dd9441e21b8b9d0d2a2f848838eeca33f464464b87f51a4146760d78d20a33705a48b65199a32227cc5fd8bf515b639e28cbcbaf17522d6c4034d37a32227cc5fd8bf5190a46028cac4df175a2ea45bb8b75232a175415d8d36a32b328446e82bb1b0d464e6988b7316da454a8c8cdad17fa2fec5fa8e1115ee379284dcaff192e426a8c7cdad17fa2bdc8ad8bfb17ea3444304877522a236f464b8aff206934de6138e051b6234dc1798fec9d3b233474e4d37975a2ea469b8d86a31b2f7c78a4a6d8e1a3b4a6becfcb1bb235f46c34b3f9b2e2cfa841cd311cfe35e47f95085995636ac2ef4f219fd62edc60d4d579aae37847924e5f9a5a356c62290a11bc2352a6d6c3d91b5a2ed472f8f21184e3fb47024dad9cbe3c846138dad1c09373e5b98e2516da428a72ece25147d397e72f8e5d1e3e373c84190849e3329ac5108a6d1e31462e6968d5b1e3946266478e3aa30f) (ReplayFast.packedGroup 6 0x37d46d08e18a31f0fa46d24dcf9c0a309e8348c269b6315dc8d94d599912063468f4d759aea3dd25bacf75152a2a6c6bacd751b0b2d9c7f850fb889e43ea824cac32091397616e8ec4a1b3322480551b393fe46ca842c8ef21e145c66329170a2b313247624cab830e3ac26aacff11aa944266bf87cf0eae442275dc4271d75432e66d8bdf219546d68da8af71956435460d8bb522b24212851d1b52109412e8da904a9c4b38948514ad7a36a32ac57b85df21aa2b5c5ea8dab183e06bc86c8c9b206a045c5f08c18985b46d454f82c9185930267128c089b5b46d43458c2d21ce3faa6decdbd1b5941968328dac9eef39747bb4b79a36a2de2794d1b51e513fc67128ff09cdf39bc6c24f37a36a3cda79cd1b51e713dc68da8f709e5b46d47964c4b9cba312a7b4d1b51ed12dde8da8caa9aeb39746ba4d9f9cde367a6d1ce6f1b4537966f28daca3273214570900ea2930934164906698af36b460f8c571c2142466d68de5168636f48b78c16a19b32348664fef9fde05cc0419090a36b46d467591489883296c62051b5a36a17446fa8d8123262ddc78c8b751ab2387a8dad1b51b62373a536cdd514d936c66758db1184e177c8c78feb16e6464439c8a85128e3aaa5fecbe11e1d2dce7378b7315ba368a8c7cdad16e636048c78bfd1b62309c57b915b1c5231ac56a8aeb15ce36f486791b117c220946648e83235e23d2635cb7716ea31ac5108fcc98d736b46358d6f04522ff457b915b227a36f47148de517f62fd45d58ba9030e244478684cb22a2238c6d68bfd15ee37945fd8bf517562ea45b691a322a2132c83f8f0c98d736b45fe8af722b644f46de8ceb23221ce41ac8a851d55468e5fd8bf5234544f66d68e2919d62dcc6c0918f17fa2bdc6f2919113e62fec5fa913d231e2e5c7148ceb199246bc47a8c6b1f4235ba89ed0cf1cf233448d78229227a2eac5d489eb09963c3289ecc6b1add35a65f08d6898d709bc8c88739150a3aaa8d7cdb1184e463c8d88b9716ee2dd46a18b451f9938a66d68ceb16e636045fe8af71bca46444f98bfb17ea38a45078843235e433a714ce6f16e6368c6d68bfd15ee456c6de8aeb1a3633ac5b98d811bca464444989f317f62fd471488e322a21adc8679181202204046938d2316022a140c38c6b11b63aca714cdad17fa2bdc8ad8dbd15d6346c0c38b6da322224c5818eb096e72ddc8c98f1916ea356470f518f9cde2ddc8c78d8523263c645ba8d591c3d44ee580913aa35f2b9c73c518f9b5a46d45fe8af71bca2fec5fa918f1c4a36b48d791b517fa36c46138af722b638148c8814b16ee2dd45b98b6d1442387c6e78f6721422b8c4e283170a96464c6c08df50ba238a47128b7516ee387c85091931b0237d42e88db1236a373c5718c272322052c39c85df16e62db489e8e6f16ea2ddc70f90a1232636045108cd3184e46d46e78c7f2156352462991910296383c6d1513d9ade19b489e900f1fd632144b090ce9c5330246528c8b2156403c7f68d11096219b471e8dbd1ade2f3c0a48edca31f45446e78ae3231d369e56c8da6a0ff36b46d88bfd184e2bdc6f291911126177c5fd8bf51a022bfc758907f12223faa5eeccdd17ba432a855cdad1c4a464c6c08ae317fa36c457b915b232227cc2ef8b7316da346c8558dad1c4a346c8c98d8115c62ff46d88af71bca177c5b98b6d096238a47f586b7219e42b469b50ab9b7a0d2442190cf1fd642ac8094e29a322224c7144c7f9b5a2dd45bb8e1f2142464c6c091b51b9e2b8c5108bfd1b62309c57b915b2322224c2ef8c7f190a314c867919f1b5a2ddc5ba8f670a963c9c5fe8af722b62ffc68884b11b6e36f28cfd19f16ea2ddc5108f670a963c9c6138e0517fe2ff48ca8db6a33f36f46a48d1b0d6e3fac714c6d31c5135265bb8b751ece152c7938bff17fa2ebc5e08cdd1a912ebe3f486091c7936de1a48ed31c7a33743f48bc0a35f36b45fe8af71bca2fec5fa91af22a236dc5d78e25236a309c8c887391b62177c5b98b6d1916467c6c08df50ba2422c60483110d0a3fac6b78dcf15c644f2845cb7716ea3c646ac8e1ea33f2ddc5ba91931e32356470f4baf9cde36145bb91931e322dd46ac8e1e9b6f36dc5d791b5233e373a5d7ce6f16ee2dd46c291931e32356470f519fa322052c571900e9b6f39bc6db8dad17f62fd45fe8db1184e2bdc6f291af22a2177c8cf8feb099619b46b785d11bea36045d74db79b0a2eba8cfd1b51b9e2ebc6d68e6f17f62fd45fe8af71bca46bc8a88b7716ea36046c28df50ba236646c9866d1ade16a434286bb1b7236748cf8e25232208cc5b98b6d1b6e302462f908aa33f3c646ac8e1e9b9f373c5bb8b751442425682d8e1e975f2ddc8c98f1916ea356470f51af9cde46d46e78b7716ea288470f90a120b6464c6c28ae3231f32348c8814b05ea403a8cbc74f226d46d65bb8b75236a36048c98f191ab2387a8d8ce0504f23fb28dacdad1b6237d42e88d99236a46c46dc8bfd184e2bdc8ad91971b7a3794702919117f62fd457f8c9f1fda45546b78a5b213640d48c79151096228847378b7716ea3d9c622870f214246bc8c95155993e2bfc4448117206946d66d68bfd1b62309c57b915b232e36f46fa85d11b3237948c888930bbe2fec5fa8d010d9e0c9c26f8c211fd635bc83f81171aba01448ce8d271936))))) (q (q (q (q (ReplayFast.packedGroup 6 0x243c703906f15b62b3c7e28abe959f31c4591900a9ebb052c57b8aad20ca41bc4878e0719221b2c1a983b7208e326c7e28f5d028d362e8378adb0296307c57b9065121e381c60c8e61103a146c7e2814719222e9471790d1191232546c5904720162acc5478aad155e3d767c48acf1eb92a3e834814b183e41945fa90a307d2364c6cc85d11bea36045d5890f1bca3e5a6becdc11afa12bc76d506fa0d2052c60f906517ea428c1f48d931b3217446fa906f1a6230747f9506fa0d2052c60f906517ea428c1f48d931b3217446fa8c1d15912a2e6388f5c9593288478e9161214d2db66698cd11e7b3dcc6d08ff29e33052c57b9065121e381c78c8c9b02962bdc832890f1c0e398479e8c5d0c3e2a1c7a54f3d984e41a40a58c1f1cc220746438af7183230bc6de9065121e381c6f58bf5235e2eac85183e9028e324479e8feb16da402480a8ac9174a2a2c7cb906f18be288472f8f1f1b4a1c7c582506f828e2a2c7f386051f12446c8194f19a0d2052c5d58c1f20ca2fd485183e91b263f9c45989951e8641bc78c4a8b95162a3c7c44de5953637925b6cc91028e321c5b6814b175641947dc890f18ca3e245458f97157229bc613814b17ea307c8d78af720ca243c7038f3d1fd6398440e8c87183230bc6de8deb1fce18146e38ba51f2234245464f918296307c4128be117ea2e046d54dc7a0d2309c0a58c1f15ee2aa45108e5f1e3e243c730881d190e30646178dbd17ea46bc8328e071e7a3fac6f5914921460fa47f386051f8a371c6d28e5920d2342460f8af71442397c78f906517ea428c1f48d931b32174460c851b221620942b38b051c5e10540f18db51cfa082478685bd1aca435c7d0919094df18045374b6d82962eac8328fe7121e2a3c81981f11f2d3cf6584814b183e2bdc60c8fc5226a1a0c7ae4b05904a2f845fa8c1f1b562e0621b8c6aa29341a4613814b17ea307c8d78bab20ca428c1f48d9315ee30647f386051cc220744878ae1190a28846cc85d11bea36046d591491e32462c8b08f1d17023fac6758df9185e404c8048deb1c0e36f45d28b05193610dc79e90a516da309c8349149213e28848b0814b183e2bdc8328bf521460fa46c98d990ba237d46c08f1d231646bc5c08feb1832398440e8ceb1bf237ac6428c2f1b7a2b848098ba5121e381c5828c9b1b5610dc79e90a520123c647f386051f222a4c62e90411e56405a5b6cf97157239645f088251a1231aa79ec14b183e41945fa90a307d2364c7e291b11b6a19b40d79038970341a48a48f1d144245840a58c1f15ee41945fa90a307d2364c6cc85d11bea36046428ae1183231648a05149a0d2309c0a58c1f15ee41945fa90a307d2364c6cc85d11bea36046428ae1235e30648a490691a62052c60f8af717ea36ac83290a307d2364c6cc85d11bea36047fa8a21190a2b8460c8fe71226398440e851b17022a4c6dd90ef0a963cf45908c331c2226547ba8ba9174a38bc8058c9705ea2cc476c4f3da0d2052c60f8a211a622bdc8328bf521460fa46c98d990ba237d46c08b81152636ec8778c191bd612f4675814b17ea307c6d58c8515c22bdc60c8e61103a30bc80990091b7a346c5d28cf313b6160c79e51499fd645248a04ba984ae336c669831117892e06834814b183e34c47f9906517ea428c1f48d931cc220748338d990ba237d46758b8118392eae8348c1f20ca2fd485183e91b2646146cb4f1d96e22dbc78e5041990a2b04730881d028e32444ca8c5d174641047c44bf5983e2bdc60c8bf317f238426f2d0671e3146c64f591b0983330646f24bfb97de2fc46f58de498332eec5db8daa961b1dd427b8859172e3e846a78d6299fb01e488b4b15962a37ec60f90a295eb2bbc57a84fe96af46d48a7cb151632453a587cbdf02e62e6c7414d418e1a003c18e8ccd1736401476a8b850fd2400a7b2cf651a822f644034cb5a0d232d45af8b451ecd42fe5788aef1d89373e6e78bb5176e42fc57b8c1720f2428a813c78918c237fa74dcd9f1b423564867510185764402846c355018a3c4a859ce3d1da6126c65a90b29aab2a6454f8d549ae3383c6b04cbd953e32f2710ccf51a2a3882589cb13162a35c25d9ccb117652c2e5858b15211939b656f8d151cd931265738a8518912dee64b81af16f5465e5419196a0b32b6c82c4f23999e2e547914e13982a384a551caa31d35319e6339026a0772b0c81d5053951e414a820cb0f208140ce5879032a08f2a3c823503d96c640f25eccbd916ae33f2681caf3161a340a7f6cdcf18323fb26d5cdcf1b563fb289ecc190bbd46be6d585de96eb267472c50cb8eae432a5eec52517b945365cd914ca15f2f948574d33972a34ca5d0cadf1741390e56e8e42a32f31848cb513798c244da88cca85223141d654290749f432e5c7d050979612425a894c40d2251424e5809092a1a32b6c8684dc7889e371a7f7cfef0de141ae5c9906a9c172a1c7054d6d8eae35b2830cb7520c142de57090b6a0e733d48394b7596ea3c6284fcd97213d45866cb9160a3632f84834868517ee2fe46358c0b15f2389a605c7cf041a06e47898c0b1c7931ae3e789db0b063c4c6b38e3c9c5319b48ce4d859e3636146255153a2a634c26efcb6116c6377a86acb770bbe435460d8d2b176a36aa8adc51b20ca37328c8cb731dde37d46d04b739526) (ReplayFast.packedGroup 6 0x14a724ce491ee5422e7c48ed91396411a88ecc1f15ee447460c5195a0d23c741f48d931b3217446fa8d791b42354c3368db51bc136de64b8ef097ff4524642900ea33f095c84050ad9af234de7dc90a69a9302044a78c971de142ae6458ad9201d31fe60f8af71832194c2f18e10a0ff2fd460f89531b55468e5af8b631ed93cd66b58f349e972bfc64b8ea51db23f9403d4a83a0d2432456d8f1d07d2364c6cc85d11bea36047e18fc71d4244ac5418a8ea28341a478e83e91b2636642e88df51b023fd48528f751f7139ce8348e72985f3fcc8538d3122c12a2e6bc90a6a19341a478e83e91b2636642e88df51b0211fc7e2c40d151d2ae68348fbf1e3a0fa46c98d990ba237d46c08b3f1e8631cc5b58fb297bb2fd460f8d8b831e36aa78cc2791b552c0656d9149216941be6d58acf8b063842850c5951c2529b68348f1d07d2364c6cc85d11bea36047fa8f1b167e3d0c639909996e2416c6224d5b859244aa696d0691a5a356c73b9098a1132bfc7584e7396d62da47d94fbfa0d22dc45b78fb2a23b1d5c88e4c579a2a307c57b8c190106315a82bc74f0f8a304a7a0d14923253c765fa8f1ca13b2edc5dd8fec9e3b307c83290a296e736847f98d3116e6458477750619fea3dd47b990611e3a42725b6cc3d20733dd48b05045952a2a6c5474d9ba0d239bc5f990d32322428c6cd85d0a09f068c26284491e9e35e458f90cf1b02434c8278d931b9a0fa2827d0691cfd3f6e68d8bf117de2fcc30486dd1b562bdc6bf8d270a423f6c8474f4f898a11248534fdba0d2336c5f88bf317ca11f47ed9028a11f423c6134fc9a0d236627a1d153167d34a63788c1b16ee34a45f88bf716ad2c666de913d1a522dda639cb6f16d2360e6c19152a31741a46f08d4b23152c5e58b8b2122b7307c7088c18a31b41a44128be117e62fc4498847d205235947ed8e8317864632636d01120d22cd42498b11192231b44f9831f09b2307c5d5915b1fd236f41f48b031d66364c0ee88b71b322b4c2e88c731bea3e0c6c090c098db309c59a8493162e2c446488df9186631c46368c6f190e322458c8f43152e445c5438fc91e8a36f43e589991ea23d3c89e904f1fd641142e88df520723fb46888bb71a562db460b4f439b46430258cd06918da2c4458c8c1f1756456c6de83e91606364c6cc85d11bea36047e48de5154a3d0c7a085dd20ae3acc45b8fbea08336f47a8913c9bbf34c460e8ff296e736845b98ff316e22dbc69890989c2f41a4387838d1ed6385c5aa8ddf1ecd2a3e8339161187236ec7dccb7116de4262822cdbd208a3d4658b8b1117e62eec6955045a0d22c6489e8b7707d2364c6cc50c19442419c78e916121813f265818c6f150e3f24822864d1ea23d1a7e4ca87160631bc6368fbf1f923d242ee8f5183ba3aca818d0311ea14526834814b183e45248328bf521460fa46c98d990ba2381e6fa8c1d18852db65b68cdb17ca095c23e90810a963b4c1888f73183a3fca8a4cc2720d2052c60f91490a362bdc60c8e071cc220746ac8e2f20ca2fd485183e91b2636642e88df51f722a3c7408b6d208236fc6de9017235e243c7398feb1a362c847088cdb2112309c0a58c1f15ee30647038b211c2241046df8dbd17be2fd48d7890f20ca39cc7f58d1b0a36398440e8d591c5e336c2a5847d207d422676983111eb93ee661390690296146c60f8af71832381c730881d1ab238bc8208dbf1b7a405c5908e1117be2fd48d7890f20ca39cc7f58d1b19b6040456d8bf122923ee46758c33211231e46378a6d15063d2468590812052167c2a58a6f1daa2f2457c8fda94db41a40a59017183e41945fa90a307d2364c6cc85d11bea36045368b7116de23dc6c08ff51eea3dcc59f90a11fe62e743d28c451b423eae7d58b44a083381c730881d02022b6c675901094db2a9c5b99153214a2cfc1888a6d1e45381e0a58af720ca243c7039041159e41bc730881d02962bdc832890f1c0e41045928ceb22552b3e30f8a8ea08341bc56d814b183e2bdc832890f1c0e3064730881d1fce410454788c9159e2c0467590690296307c8329041151e3c645fa90a307d2364c6cc85d11bea36047fa906120d2309c0a58bf5183e46bc4878af720ca398440e906f225639cc7f58d8b202e30646f58aa922923c6485183e91b2636642e88df516da302a580cdbd1b7e2c047ac4c0ba0d20c443e78bf717c220945c089cf181646447138b9717b93d766c08ff520c141066138d8b20de2b6c78c814b183e2bdc832890f1c0e30646f5914917ea46bc7308fe72082309c0a58c1f15ee2fd46c58c191bd646bc1268feb05a63d7455c8dbf1b7a36ac2c1843713b63f1461390690296307c57b8c191bd6362c5fa91af049a3fac169840d154e2a4c8a48f1920ca428c1f48d931b3217446fa8b6d1b023fd4182859f11ea35ac6ca8e3d06223dd485290c9167e43bc6d08b9d16893f165f08a6ea08341040a58c1f15ee3064730881d1f8a36fc5808a8b185d41066de901720823fac89a914118e231bc7ac8ad11e95405e5fa8c1f086e36aa820d069154e052c60f906517ea428c1f48d931b3217446fa8be11f2236aa724ce491fe53e4683482d316da36042c189db14de0c142cf88f51ad6365471e83111ee642947f990ef1b42371e5cb8b4494df20947894ab99cc220740a58af720ca)) (q (ReplayFast.packedGroup 6 0x3d2e62b8b9b1e3a0fa46c98d990ba237d46c08c79191a323c6418b7320c209e48348d791ac21464760ce1d22631c3c1c68d6b060a41228d3cadf234d412613c8b97195e3a0c824913095772c1c55d4f639e3a0fa46c98e7f21063d8a593cef1164e3b027eccc1f1c4236f47ec8c1f15ee2fd48d786511fd610545fd8f1d07d2364c7a591951c8a35e473f8d59157613627eccc1f15ee2fd48d786511fd6121c20a8bfb1e3a0fa46c98cbf1ee63fcc6bc8ee31cfe356455d84d8997f2e5c6578c1f15ee30648858bdf199e32fc78f89cf11ee355a65fccd71e3a0fa46d28ce1115a32a4814902b205a32fc5b188f7139e2de45aa8b511fb1391647b89cf214d465667d8f1d07d2364c6cc8f731e123fcc8ca8e309e97307c5fa91af0ca23fac20a8ee29f7b3384456903e9dc73c741f48d931b3217446fa8d811dc536de78e83e91b2636642e88ccb19823922710cc1f15ee2fec5fa91af1832146c58183e31c42413c71786031d4a01ec7f28bad1fd636dc67d8c1f15ee2fec28d8c19209e38bc5d68b0307c6180c752807b1fca3f8c4cb864d1f7a2bb47a54fbd983e2bdc5fd8bab16060f8c28d8c19209e38bc3018ea50c9a3c741f48d931b3217446fa8d811bca41947cb89b119f62eb403d8fe51fc63ef44cb8e4513623c741f48d931b3217446fa8d811fea3c6c5d58b2f0cfa325c8218ef114b63bfc70982fb035633ac7a64db79b6e2c0c57b8bfb07c6180c75285dd1e3a0fa46c98d9921163c741f48d931af636d45108d2ca117393c71890831b6a422c20a8b3f0c323c226bdcf1d07d2364c6cc85d11bea360420a8ee392c21e0c40590a49577325c735c1af208536de3018db6a1171dac7e18a851c66427a576caed18ca2bdc33e8c9720863bc48458a5b18ba3bfa722ccfb15ee2fec3018b031d4a01ec7f28fe31fbe3fa47228ed91cd63d7c64c840315762ad47838efe975b2c0c60f8af717f60f8c28d8c19209e38bc3018ea500f63f944cb864d175a335c78e83e91b2636642e88df51b022eac5fa90651dc617f460f8af717f6146c60c904f1c5e180c58183e31d4a01ec7f28c651fd20b744cb864d15da274c6bd8c9721153b8e6f28f971362191474b89cb0cfa411c6d58c97208635247788cf7035e296c6848a21231641846da8b731e3e333c4ff8bdd1cfa36942578ce119523b8c82684549af739ac5568b2f1d59413e57b8bfb1606388478e83e91b26413c63f8e7f210635e4564504f975a2bdc5fd8b031c4234ec8278cdb1e3a0fa46c98d990ba237d46c08ff51e362eac6bd8bad15ee2fec5818e2122d6336c57b8bfb17de46ac6688e7b1da6397478f918aa3573c741f48d931b3217446fa8a2116e535ee790907f22b23b4c76a8d090fa628848c590451e3e36d47098e7d0ed613b47368d7b1d793bbe83f8eef182645844d88645158e3a5c68b8eeca35b2eac83280ed2359456683f8af717f6001c3868fd11baa2c0c60f8f1d07d2364c6cc85d11bea36045fa91af1442462c83090df188636d46bc876b1cfe39b45c9807b1fee33ac7ef8fe1194641ec0d18fea9e433c741f48d931b3217446fa8a2116e534ee78e83e91b2633346688e7f187d46b603c8f969cf7334478e83e91b26307c5fa870d000e37546fe8fb1158e3efc6218d791cfe2e4c8359005200614646d54ac78e1a37545fa8c1f1c5a36aa704c0071bfa1c346ea8bf5172641ac70490051fee33b467590d719e61aac0108a6d158e3aaa72ecb031e3a0fa45fa8c1f235e342426585a90d763fac6d28e7d0a4217f45d084c901ca3fa472e516b97ea307c8b5504f95ee2fec5818e21175a3c741f48d93209e41fc61f8e7b1cfd413e5d6904f235a2f946698cdb0d0a3b4c3868db31baa152c81f8c1f17ea36ac19f8f1d07d2364c6cc85d11bea34ec4ff8ff917a63b8a69dcb7302ca34ea8d6d1ad1606307c57b8bfb1e3a0fa46c98bf5235e354c6f08f1f1b6a1dac73689971fd20b747908d090622012c09b8feb1cfa369429080e522b146b66bc8ff31a622b2273dcf1d07d2364c6cc85d11bea3684834cce90b423902790cf2119a6336c78e83e91da6152c71586491b4a327c8214e2182023882790ccd319b6307c78e83e91b2636642e88df517ea33dc510918b16e641fc0d78db50d0a27fc769870d1baa36cc7fc8ee317a636aa613cf21184d461683491849aaf41a46ab4e5fa0d2397a841d069210539fe8348e7ea1e741a48794e77a0d239da704d0691c1129d68348a74986b41a461a50efa0d243ba86fd06921bd435e83490d69f6741a47d94fcda0d23f327f5cfeb184d36668348d989e6741a47994e27a0d2389a7b7d0691edd2f068348bc09e4f41a47934ca1a0d232826b7d0691add3d9e8348f669bc341a46f04e4fa0d2393a827d06915ee2fec1f18b031e3a0fa46c98d1b18fe3a942ee8fc71a3e39fc8418d79159141366578fb716c641325d6cc1f15ee2fec60c851b175a38bc827807b1cc2403a827cc2717ca336c60f8af717f60f8c5818bf5235e306428d8d771d4a17f40c38d1b1b7e3fac23e902b209e288455c4f639af23ee46175039a07245025d6c3e31606180c752807b1cc2403a715cbe5207d2d0660f8af7168230628d0d03d1ed945ae3048daa97ff2fd460f87751b553afe45d8ebea32b41a478e83e91b2636642e88df51b4246545ff4d7b9f7a) (ReplayFast.packedGroup 6 0x325c6d58bdf15ee30648858f1d07d2364c6cc85d11bea36046968b731e3e36d45cb827913d63a0c182859f1ad63ef46d28a5b2192317c8d990609b932fec6e4911f1a1623247dd8c89183e32fc6de8adb22923c741f48d931b3217446fa8d811fea3c6c5d58a212316384c78f82fb1b4a2c147a987f515752c166da8b05172e2a4c60f8af71832442c78e83e91b2636642e88df51b023fd45ff89eb07ba3e841828d651ad639cc2de91b31e1a30f468681ab19d63d32582cb7305ea40725c6cf470a36307c57b8c191c5e2fd48d78feb197e36f47a98f7d1efe33d45d590651f0e2a9c5c68b171e962c147a48f4b103a3f947f1814119123d4c17a8c9715da3b627a4cf4918f630145108f5914b6409c6308f169e93307c65f8dbd162e11f47a44b8d983e2bdc60c906517f63e2c30f8dc89e233c445c68f129857322456d914905ea403a864cf7d1efe37fc78bc51d1a063c5a723cbdf183e2bdc60c910b1fb2391a7a4cbdf183e2bdc60c910b207e167c7a490c91c8f2e5c8c64f499e3a0fa46c98d990ba237d45108b72960b307c65f8dbd162e342c3c48cf5154e3d2c5108f58a19320947ec4f5997be307c57b8c1922163c741f48d931a5a3c7c6da8da517fe27ac7de8ce10b0a167c8158e831f7e2e746ed8ef89e8f146c60f8af7183238bc6448f5315b62eac8328f471ab2404c4648f8b1f0e2c2464a8aaf1f0932fe7a98adb183e2bdc78e83e91b2636642e88df51b0230645d590650a362c0c65f85dd1fd23f1c7ac8adb22923c741f48d931b3217446fa90c914422c145b94f599c5e3d1c6ac88c91f1632547ac861f1bca3e1a864ca211a5a3c7c83f8f5d16063d4c56d8c1f15ee3c741f48d931b3217446fa8d811832146c8648f491b6a045c7238d2d1e3a0fa46c98f5316063c7c83f90c91e9236d408b8cbf0bba3f1c60f8af7183230ac78e83e91b2636642e88df51b0241147a98bab20ca187c7c38ceb225530ae7c28c7119d630aa723cd23209e321c7239060a0733c741f48d931b3217446fa8d811fea40e25eed07f1eba391e567870d000e37547918ab8997f2c0c7a98adb183e2bdc78e83e91b2636642e88df51832146c65f8a2123163c7c6da90c91c8e2dcc5ee8b031ea62b6c57b906511c642248d38f8b19363e1443f8e4497bb2f747178f499816304a723d149160b3214258901ca1932eac60f8af71e3a0fa46c98d990ba237d46c08ff51e3628848228e1315b630645428187219216545828b031c8d2c163948ea098173c741f48c1f15ee306428d8c7b19be336c6d28d23089e3e127a7cf1d07d2364c6098db51bc239dc6a98b3f1af23d3a609ccd11eba132c769870d000e2b1c6ea8ab90d562e547fb4e579e3a0fa46c98d990ba237d46d08ff31a623d3c59f4e4596063d4c64d90429ea7136460f8af718323d4c6de8dbf1c8a33ac8954e459e3a0fa46c98d990ba237d46c08e4514422a3a7aecc1f15ee306416982571c212b3e5fa8c1f159e36aa7a9cf53223a405c78e83e91b2636642e88df51b0239147ae88c921813d767ae8c8509b22b6c67590089ea7307c57b84d915b6306428d8e2f174a322467590129c933c741f48d931b3217446698cc71c913d7678e83e91b2636642e88df51b02391426c8f5d1d0243027aecf1d07d2364c6cc85d11bea36047228f5d119243027aecf5d17ea307c8d78ceb1ea63fac72284d915b63c741f48d931b3217446fa8d8120123d1c63c8e5718262a3c6d08b97168a37546d5870d159d395e1888c1f15ee30645548e571e3a0fa46c98d990ba22fd46054e579c22336c5ef8ed31cae152a7aece451e3a0fa46c98d990ba237d47ae51418c32273c7a14f53983e2bdc78e83e91b2636642e88df51b0239146f284d915b630645d59065226a356c8099011154a31c40808f529e8f307c57b8c190a3638bc5d290d89c8b13647228ceb174539167228adb1e8e2b6c8a48c85201a2a5478e83e91b2636642e88df51b023fd478d8bab033e384a7a3cceb183e2bdc60c8ba51b7e36f45fa91af226a3fac68d8f47154e321c8244f47983e2bdc60c8ba51b7e36f45fa91af226a3fac68c8aa70bd213646488c331bd630c430f8b2314423d1c62e914106222c127a3caf7150e3d1c7a4904718ca3f02567c311183e2bdc60c8ba9159e38f2824cc1f15ee3c741f48d931b3217446fa8d8118322fd4510906116e636ac8248f1d07d2364c6cc85d11bea405c5f08f90a093384466b8bdf17521c342a581b91aca4122722c4d919d63912597cfdd1219391656d8c1f15ee306428d90132022425c0808bfb1a45465657b906513a609348904cbf95b6307c57b8c190ed6045c6df90889663146c60f8af718322cc45fd8d23192a2c243fa8a310d063a8c7ac4b318fea2cc455d8736a14f28845b94b31983e2fd48d78b31192e1fd43288b07035e410c1a78e8496633fac5988c970fea429c5938c8f1dc62cc45108f62a14f3c741f48d931b3210547718e311cfe3c246bc88f7139e429a598cc97183e1fd468c8af718322e946448ed916622c1c0d7904309b233ac80a4fd986ce2e5c7414f4b8fea307c7a58dbd1606469c55d89969e972c5c5ef8a21035e325c3fa8b07208613646ac8737183e2fd46d58b1719ae3c741f48d931b3217446fa8d81235e3d8c7a58b271fb2194420a848715b23fac8308cbf16e5))) (q (q (ReplayFast.packedGroup 6 0x45ac83f8db5187e37846a94ab59d5e2ad47624c079da6301c7764f53983e2bdc60c906515b63d4c8649135232a0c7c7e3912f1b52318c88e9017183e2bdc60c90c9226a3d4c8a48de51e3a0fa46c98d990ba237d46c08bab20ca146c7e38f831f8e36a460f8af71832432489a8f5320ca2afc86482c911922aa404a8da918c6447480b8c1f15ee306489a8f1d07d2364c6cc85d11bea360458b90bb0c8a2f7c6848ead1cea34047b090c91a02318c58b8b21223a405c6878c1f1e3a0fa45fa8d131e2236ac2cf88f5041a35b46e08d951a7e3e7471e849b179e3a242408409067e33fc6ab8edb22f53d867b08d171c7a1c342a58d651ada3a0c5ce84091e852afe7c58c9b157d3e0e7c38a87049a3e0c7058c7518ba2afc830918b1fbe348c78f8cdb1b4a04dc769854b0c9235b2897cfe91b7a2c0c2fe8ba11d623e2c57d912ea32b307c57b8c19219244d47a98de5175641946ad91951f0d36a6631911d202e307c57b8c19219244d46878f5319ea37945d590650a36342c341883d13a6348c7c58f8717be336c6d48d6d020219145548d5b059232f424e859f0a9605046848ed31c7a334c68b8e971a263c3c5ce8ece98c743245d58de51ea641946318f870592307c57b8c19226a3d1c0a0851b1c5e3c741f48d931b3217446fa8d811fea3c6c70982fb224e307c8c58f1f1e3a0fa48648af7183244d46f28f471f8e2eac7a9906518c63e1c88f8da51b2636642e88df51b023fd478d8e1305f6288416481410a3638bc6548dd70d0620f47c58cbd1e9630aa6ebcc1f15ee306486491351bca3d1c7a990651bae307c8c58f1f1e3a0fa48648af7183244d46f28f471f8e2eac7a9906518c63e1c88f8da51952364c6cc85d11bea36047fa8f1b1c260bec51082c9012a050428d8e2f1e9630ac85d5127a0c206ac0408e67197a2fec7c5883d224d375e5fd91271f1530ae6158e671b6a34245b98ce717fe27fc5cb8ccf1bae3b9a88fc2c9012a146c60f8af7183238bc89a84c9223e22ec85d8bfa98c7307c57b8c19219244d46f28f471f8e146c7178f531e3a0fa46c98d990ba237d46c09065154e2a1c4e9824d1c163e0c63a8c6318ba2afc8308a212316348c7c58f1f19ae2f7c7a58c2b1b4a36d45b98ce111fa2ffc4ff8caf172e333c7fb870f1baa43bc7b6884b16c6319c7738f691066057c5a88e16a19337945fa8c1f235e2bdc60c8feb2192307c57b8c191b7e32fa864cdbd21922e945c650c99ea62fd460f91af1fd643248d88f5d154e45246f28f1d07d2364c6cc85d11bea36047fa8f1b1756462c7098fdf1e3e412480b8f5d150e3c741f48c1f15ee306428d899518ba382c7c18da50c3e337c6918ed317be4172824d049190a2c0282ecfbd0a9546c678e83e91b2636642e88df51b020c4438f918b20c23c7c4ca8e0b1b4943265fa8c1f235e3fac7a98de515ee30645d590651f0e432468d8ba51b7e36f48d89017175637947a990651f0e232478e83e91b2636642e88df51b023fd478d8a85023e2884709905d20c23df46428b009efb2b3c82490d70e1943266f28bf5183e46bc7f590c9171946c65548c1f15ee30645d28dbf1b7a46c44648f531efa3dfc8a48de51e3a0fa46c98d990ba237d46c08ff51e362eac832918b1c263f7c8308f1f05f63a0445981ab02823a7c5958deb1f163e045108f1d07d2364c6cc85d11bea36047fa8f1b16d62da470f844920b53e067a187a51f023d4c7bf8f1d21f630d27c0cf8119be369452d8c5f162530d61f48d931a12132c38f88451b6a372c6d28e7d186a317c4428c871d0222cc61151b19e3a0fa46c98d990ba237d46c089cf0c323d0a5eecf1d07d2364c6cc85d11bea2dcc5ee9038a193307c65f8dbd202e44745d58de51ea641947c38aa922922bdc78e83e91b2636642e88df51b023fd478d8a212316384c78f8fdf219245247ef8c1f23163c7c5d58de515ee3c741f48d931b3217446fa8d811fea3c6c7098a21197e36f480b911d1ea6306428d84cb236244745ef8c0b08fa4202605d11d1442336c4f584cb1756379478e83e91b2636642e88df51b023fd478d8e13202e167c2a58e471da62dcc63c8b00a363384469191b1161241846058e651da62dcc3868d651f4143266da90c917f62f7c66d8dc91c460bec60f8cbf1b7a2aa478e83e91b2636642e88df51b02340439a87a51bee3d0c4908a8307723ad2711ce231e862e748658d090622418474090f5228943268a48fdf183e462c78f8cbf1b7a3d4c7bf8af71832146c7088d231612302c87d88251f01388e4648adb150a09bc23f91031c46404287dd18b1e3e3c741f48d931b3217446fa8d811a120c4438f90611b4a317c87d4f81a02e44745fa8c1f1da61c346b28f1113b636aa7efcbab1bca3c741f48d931b3217446fa8d811fea3c6c7098a2119a633448308e6516e5372686b82c52051379678e83e91b2636642e88df51b022a546f24b8d960e3d1c7e3851b183e2bdc60c8e2f17ea46bc7f58b8d1b922a4c40e8fdf1912307c57b8c1917ea46bc7f58cbf1b7a442c7a98f811e3a0fa46c98d990ba237d46c08ff51e362eac5888b171e962f7c61590c9203228848c58e1316e636d45cb8bff13d63a0c1828d6b1ce646cc61e88b30356317c1688ec8a193307c5fa91af1fd632fc7a58b17183e36f45fa91af1fd63d4c5108bf5183e) (ReplayFast.packedGroup 6 0xfa408b90bd1ea612c469d8d1117ee44d450f88bd15be364c6cc85d11bea1c346778db31aae3c7c6da8da51222382415d8b4716e5372e6e5876b1aee1c8c6d581af1d4618e48c58fdf21f63c7c6d28df719be159c4778853178a2cbc7864dcba26a265c56f8b031ea6372c6bb818721922b7c89a89971606372c6bb88cd030e3c741f490bd028e3d4c6c990ab1b4e39248358f1f1b6a36946fb916b19be23bc7698fdd121a43c2864d0c91cae3e5c78e83e91b263c7c6da8da519be304a7cbcd571c9d3e5628d8c1f15ee30646918f5b022e44d44cb8e9d0a36307c57b8c191a4638442478b031ea6379478e83e91b262fd48d78bab20ca34444718e2f1f2a12c428d8c1f15ee30644718e2f1a763c741f490bd1f2e146c60f8af71832238c7178f5d1e3a0fa46ab8f1f1b4a37dc66f88ef1b1e3f7448690f09f2f393c6778f1f1b1e337c6d24f959fd617f43418dab19362bf42c18f571abe3e541ea8daf09fe2a1c7cb8a2123162ad47b18f1f1b6a34243298da51bee144c71e88e122021c32835ce4f1cee068c59f4dcb9e3a0fa485e9135028e3d4c5fa8c1f0e4636ac2c18dcb1fba24348358f1f1b4a37dc47790f0a0d7355c7274dcb9ea63c741f48d931c7a45ac8648dcb1b6a42ac6d38da51c9e36dc66f8bc49bd738f47f4c5831b553d6e89a899715be2c0c7588c9b162e3d6c5279054a20336cc88051359ea6307c57b8bf5235e306428d91351fd63fa46f58d110962045c4718e2f20d62d045f78acea0d738446ab851b183e2bdc60c88e31c5e045c2588d11168241aa6f5cbf5183e46bc89a8feb1fd237ac56f8b0315ee41947c28f8b07c63a9403d8e611fc242ac7714fe19fc2146c60f8af718323e146918bef20ca3e2c6a88e2f17ea46bc89a8feb1fd22d048a34d5790161e0c6ab51479b36451a7f0cdeb16062b7c8328c1f15ee3e147c583e31d4a01ec7f08e610a3630646918d511c5e2fd48d791351fd63fa45a08de51e3a0fa46c98d990ba237d46c08ff51e362eac62a907f1ef63c827c2cc9b1bd62c0c7c287cb208535465fa8c1f235e44d47f58fe91bd62b7c5818af71832146c6a88bf5183e46bc89a8feb1fd22b7c57b8c190a36388464a8b030f96410a710cd231c42323c7714d519cf6348c7108c8f1dc539ee64a8f849fd33d4c5108f62962f2b7c58181dd1d6133be7278f1d07d2364c258811719dd363e7ae8f1d07d2364c68881171b1e3b4a827cadf1ea631e469d84b1209d37ae5fa8c1f235e44d47f58f531e3a0fa46c98af71832146c68d8deb16422c5c3018e2f19b63fa468884b1022e34ec5678e7f1c9e30fc6da84cb1cf63b4a7f4c51b183e2bdc60c8deb0c0638bc5948b171a362fd48d791351fd62b7c5818de51e3a0fa46c98d990ba237d46c08ff51e362eac7f4876b1aee01ec7308fe11aa2315483f8f7b1e413fa66f58b1715be388428d8c1f15ee30643018e2f1642346c5fa91af226a3fac7a98f1d07d2364c7f491471b3633bc7274acf9ea634ec66d8f1d07d2364c6cd8ed3099636d48c54f7b9ef6067c709507f8ed62b7c7108c7919b63c741f48d931b3217446fa8d8120fe2b3c769871f2316418478f8bbf1b49315667d8b1715be388463c8f531dc633a462a91591e4135467a98a211ec533be5638db4a28f432458b8adf1c4231e466d8f1d07d2364c76984cb1b6a462a6cdcf531e3a0fa46c98c1f0f06202c6ab8d9b1cf636d27f4cc8b15173c741f48d931b323b8c7188f09139e3c741f48d931dc623dc73f8a8a9bd7346c5fa8c1f235e44d47f58f531e3a0fa46c98af71832419428d8deb1f161b6c7178fe91b56160c8a38d11096241ac8c55147a28e33dc52d8a21231642f47b18f1f1b6a36948b58cdf1c7a1c342a58fd11b6634d483589110ace3b840d18cef1aa23292835cd3b17ea307c6d585831e3a0fa46c98d990ba237d46da84cb122238f438680071fba37546d98dfd121a2b1c405906b16722cec3c18b78a0d72dcc8358b9317a6401476d8c1121c52b1e78e83e91b263d8c73f8ac7187d39ae8648f1d07d2364c6cc85d11bea2a14510918b16e6304c6da50c99e3a0fa46c990c8a17b132c38f90bc9fd32bdc8328f8b022e06bc8a3513595ee419489a852107563e2a89acadf1606307c57b8c190a3644d43418d231fd2045c7108c711cd53fa656f85fd226a419460f8af70d063e2c5d58de513a63e1c1f18b03174219343228fe913623d7c68b82dd0a36306469184c91ea63c741f48d931f8603b47668d09010228b47178cdb175a2eac6f2906513a63e1c07685fd15ee1a0c7c58b031742193478e83e91b2636642e88df51b023fd478d869f1cce0bec7094bad975a34442588d3b1dda3c946d28e7d215e31fc73f90831c9e35e461f8eef1b693c9678f8dcb1bc234b45638d449f872b7c2fe8bab1bca419489a89d31f0e2c0c57b86831f162e842ee8fc300fa3c946f28bab20ca3bec5c74f2595523d4c7924f7b822e2b7c80f4f259e3a0fa46c98d990ba237d46c08ff51e4a3d0c59f8f750d02420a792cf1d07d2364c6cc8f251e3a0fa46c98d990ba237d46c08ff5016e0a3461e4f259c623c941838f08a26b33ac2fe8b0320ca307c57b91351f162e847f482dd0bba146c60c8d231ef63de456f8de517563ab432287c11f0e36bc54384ff1cd22bf46378e20a26b2c0c64d8f84a193)) (q (ReplayFast.packedGroup 6 0x46bc553861f14da39ec30c8a311fd53d2e17a8c8d15b2403a55dc2f5191a2aec0a3901c9bd3307c89a8dbd1ea63d8c62b8b9b173e34b478f8f1d07d2364c6cc85d11bea36048028c11181e213c6758f0f060a08347d48e7321f234fc8a9816b16b60b2c59f8e8b1bd241d46fb4e3592c2328a5d8ccc917362ec47d083051ad637f47d78e1d200a24fc71a4bfb95ee2fec7a58f1d07d2364c6a482f51c9e36d47238c4d1a92344460f91351b7a391c62b9056989b3c741f48d4905ea393c78f8da517ea307c6d58d931b3217446fa8c4d183e44d46de8c5717362ee43b88d491a222f7c6648ec1161a40e464782d1226238747fb8bcd0d563c3c1828c5f15723c741f48d931b3217446fa8d811d9638ec6a24c4d94422dca6a2c64b151d44c65ef8cd72261393e7a98de11c9e31346a24bb99ea62ee45fa8c1f235e44d46de8d491c162bdc5fd8f4b1e3a0fa46c982f51a8a36d462b8afd1e3e442c7f58f7f1a2236642e88df51b023fd40a49057161e369464b8305117645d48138a2118be2dcc7398ec118792ee65108f629c17352417a8f1d07d2364c6cc85d11bea382c6648a2116e5382e7a98a211ec5442e6a482f51ea6442c7058f1d07d2364c6cc85d11bea33245108b729c1728847b1510b983e2bdc60c91351b7a442c6a482f51a222fec7a58bdf1bca3c741f48d931b3217446fa8d81175641946a28f1f1b6a27ac7d58b9b161e0c142cf8dfd1f7a40140d18da5170a33ac3c18e0b17723d0c7c38605150a2b7408f8e511df935265838c1f15ee2fec7a591351b7a3c741f48d931a92315c8c58f1f1b6a2ffc7ca8da520af33845ef81490c92415a7cacf951932296c8215057961e35948144d499ea628847b14f95983e2bdc5fd8f531e3a0fa46c98d9917ea46bc0a387371f2a3fac6a490571b6e39fc7188f09198a333c6b98da7187d415e60f8af717f61cdc5fa91af1f2a3fac6a48a1f028e3d2c82b8ad9191a403a6dbcf1d07d2364c6cc85d11bea36dc6648ccb1b4e3cf282bcc1f226a36f478e83e91b2635146da905718ae391a82bcc1f226a36f45ff8f531e3a0fa46c98d990ba237d46c08ff520ae34c48418f751fe63b046d05057983e44d46de8bff1a8a3c7c5ef8f531e3a0fa46c99057183e44d46de8bff17be335c78e83e91b2636642e88df517ea2e6c8348f7320723fcc6d08b45226236aa82bce7f1f5635e482b4e479ea628847b15069983e44d46de8bff1e3a0fa46c98d990ba237d47608da120d1415e2308067167e37dc82b90749d832e6c8d98d6b060a3e82855cd531e1235e48344d49991e35226a2cc1f226a36f45ef8cd71ea62fd46f08d2d1c9e2e6c62b8d449f2b051c60f91351b7a2f7c66b8f5315ee30645fa910b1f2a37846968e4f173642ac6a2814715b232348074d459a8a36ac42c82791d8142ae6f08d531ea6393c6648ccb187e42ac7844f958e6e051c57b8bfb1e963d4c78e83e91b26366478f8db51f2a391c8558da71b6e38c46f68f089f2b307c89a8dbd15ee2fec7a58f1d07d2364c6da89eb17fe3c7c60c910b0ee22f7c7ca8fab161e167c7de8bb91b49391e65b8c1f226a36f44f58bff15ee30648858bdf1ea63c741f48d931c8e31e460f8af71832442c5ef8bfb1e3a0fa46c98d990ba237d45878cc91996167c6d08fbd1fe636947b982d119322c9a723ce7f187e391c2cf847d207d2ee67718ceb191e2ee27d5cc1f226a36f47a98f1d07d2364c7b18e7f187e2e5c7d54f95828e2b64646900ea26b307c57b8c190a362c0c89a89971f2a2fec7358c1f15ee3e545fd83e3226a265c0a38adf16063d4c78e83e91b262fd48d78cdb209e3d3c7368ea50bfa1dac68d8feb20d636d47ed84cb1da6366c8558a8a9b372fbc7a98d9b158d41ae5fa8c1f235e2bdc7ca8bfb160644d44cb8f4f1cda17f47f581871ea641aa735ce2f11c6469a7a7cf95209e336c60f8af717f644d450f8adf1ea62fd48d784b1022e3d3c29083a51fd639ac7ae8d8f1c9e39dc0d18b3f19d63aaa7a7c117096234447ca904f19b6307c57b8bfb07c644d44cb8adf16062fd48d78eb3186e061c7f58f5d1b1e37847a78d449ebb3d7408b84b11f2a2fbc7a98d9b19dd3e5689a899715be2c0c7a98c1f15ee3c741f48d931b3217446fa8d8117ea46bc60c851b1a463e542278c9d1c961b6c4718f5a9c9738bc725918b20aa3c741f48d931b6a244478e83e91b2641546da916b09963c7c7ae8c1f15ee30647088bf7226a287c4cb88bd15be2c0c7a98d990ba23fa478e83e91b2641546da916b09963d7460f8af7183238445fa8e09183e2bdc60c8e1111de45ac2658f5d17ea1c347ee8db3121a438c6d588e11db5382671e85831b553fa66fb88cd0e4635dc2588d3b1fd233bc4058e090f064642725cfeb0bfa392c1d587231eb63d5c6af8dab1a2212c408b8f8f130a2bf469d8b1318be28848c590611ec62dcc78f8db513fe417c6fb86850a2644e46e84fe99eba2fd460f8fe91c79415628d8c1f15ee30646918f95193a113c89a8997028e2b7c5818bab0ed6045c4bb8d770e46415481b8ea3140e13447c786391b5e2c2c27f8c6f18be2a14510901d17b93e5628d8c1f15ee30646918e11226a265c0a38adf16063c741f48bf5235e3e5468d83ab16461b6c7f58e2f1b96346c78e83e917ea307c6888117074a25bc85e8deb1e3a) (ReplayFast.packedGroup 6 0x32bc5c98f2e9e0336b4780918e9bcb2bdc86a4c1995ee1bc460c515b95ee456a55bca85156d43de54289471d5542d656e90b497f735ac8d9506f9ad630fe22a8ee095672acc8094dc799a604dc7694c019e463d0a544ce13230a427a559cab32015390672a8c449a4b2e148024b0f9fe634c469bd1611a6d3d8e542826f1c653d4e2c182d31c793a0669d89f31d013b8e60d8b76a2af35e469d814b1bea455a806cd3b02962b64646900c9faf2f546d550179a7627cc56d8c87132a3d145929012a23b331c0838ed49f572dc45b78ca096ab2d545a88f6aa26b3c7411990a505a2323c62f8e369e532ce459d8f2897772eec5db8e2f9a5236aa628cc5118be43b25facf1d15ee2dec6e78d291836306483c8b769c233fcc6988ac8a12b28845b88b6f2129462e5bb8dcd21d2349a60fc5170a42357270ac6091a522bdc60c8dab17e62fe45ab4ba39a7627cc5d14c7d98fa07c470a4d3b9a76307c57b8c19231638445fa8c1f1c5e44d46de8b9b1f56359488e90171b56276c5f08f0ea31738bc666918b1fae3eaa8c5cc1f226a36f45cd8fab1aca38bc88e901717c23a0a7d5cfab15b2462c60f91351b7a38bc88e901715ee3c741f48d931b3217446fa8d8117ea46bc60c800f0e1a3b8c7a98f630e1a003c60f91351b7a38bc88e901715ee30645cf8b9b199a40145878e11181e303476a8be102d632ec6928f0e9ec728847b14ee39a762e7c5cd8ccd1dc640147f58ceb170a39046bc8b0f1c22303c606893f1e223b545f08305197643e45448b5d16b63d0c6b8894718023aaa69dcf5314423d8a7d5d18b1ea63c741f48d931b3217446fa8d811fea3eac69d90831eea168434091529a7738bc7a98c1f226a36f488e8f1d07d2364c5fa8d3b161e39fc6e38c3f226236aa69dce2f1ea634ec60f91351b7a447480b8af7183238448378f5317f6342428d8c1f15ee306469190f71c5e462c89a8dbd1bca3c741f48d931b3217446fa8d8117ea46bc5d590652156378478f8db5104a1a541aa8feb167e37dc3418a8515ba446450f8efb163a22a473e804b20c12fee5108f62a0df41bc38680071baa35946fe8dc717362fec8024fab983e44d46de8e2f223a405c7d58dd51aca371c5cd8be11d053eae7178f531a76307c89a8dbd223a405c7d58c1f15ee30640078bdf1c2238bc7a98d3b0e1a41bc8c591351b7a447480b8f1d07d2364c6cc85d11bea2e6c802884f181e39047888da1060a35ac5a28ff70fb640e27d5cbe11f552f7e7178f531a76307c89a8dbd223a405c5ef8b0f1f553f5e60f91351b7a2e6c7178bdf223a405c6b28fd71e1e37a666d8bef0bb60d546b68fff0a962f2476a4bfb981e2ff26e3ce2f1ea634ec60f91351b7a405c78e83e91b263d8c73f8dc7187d43de60f9135029236f28c5cf53231628847b1518ba3163c7c60f91351b7a38bc88e901715ee3c741f48c190a362e7c5cd8ccd21ee38bc6668c1f226a36f45cd911d202e2fd40078a551aca36545fd8bdf19b63c3c76a8bc91b552fee717800f1aca307c89a8dbd1736447480b8bf515ee30647088dab13b62f8478750f7a00a2e145878e111a4630346078be11e1e0c142cf88f51aca43dc6ca8bfb1daa342463d8cbb19be3dac6d28b5116ba113c62f8a5b16f237fc59d86391ca237a2587ce2f199a307c89a8dbd223a405c66d8b0f183e2fd46d58e2f19b644d46de8bdf17de2e6c88e901717923c3c6b28d40961f3b54386854b1aca35b42ed8b0ea0df307c89a8dbd1c5e447480b8af718322fd47698e3d19b641ba5fdce2f199a307c89a8dbd1736447480b8af71832003c38690051da638f466d8c0d1c2138be510851b183e2bdc60c8e2f17f6348c64a8b091c2244d46de8f531bca3c741f48d931b3217446fa8d811fea3c6c5fa8bab1a5a3d8c55d8c1f15ee3064708851b1c5e2cc462b8fa1183e2fd457b8c191c22315c5ff8bb11b5633246578b9b173e0c142cf8d651ad637f47d68e731f7e16f470e8ff72366401428c86ab21ee304481e8ed117c205247da8b5107a232d46f88f3107ba3ada598cd2d1e3a0fa46c98db51992315c5cd8bf5183e46bc6d589db04f206bc5988feb17c23c3c1828d6b1f4e3fdc0d18e3495772dcc56c8c8d05ea36ac55d8db517fe3d2c48781471cc23f9c821805b1c26296c0cf8f891e0631a47c68c1f226a36f44ed8f531ec6315c5cd8de51e3a0fa46c98d990ba22eac8328c5d1f0e2aa40d59105185e35e46b0893f198240140078d6517c23c3a781d0391e062a1c5368aad1c993e2628d8c1f15ee30645fd8d23192a2fd48d782f516123d2c0a3904319ee2eac6f28f1d07d2364c6cc85d11bea36047fa8f1b1c263f9c302890f226a36f46968ad9157636d45ff8e111b56276c6468ac11ea63d8c62b8f1f19263e248198f2b1a5a3c7c78e83e917ea307c28d8af718322fec6918c9505ea2c247a581472086296c6d28bab1bca364c6cc85d11bea36047fa8f1b1c26067c67b8e6100b6243c89a8dbd15b22aec6da8bff1c2236ac4ed8f531ec6315c47e8f93150a44647198df71a0223846c84f939f263e3460f8f531ec6146c57b8c1917f6348c6f28bab20ca29b47c382fb001a1f8c5388c290efe406c6748c1f17ea46bc7718feb19d62cf2795d03906fe3cac77991ad1a12078c7f58e7d13d612bc6c8cd911e2129b65848c1f17ea)))) (q (q (q (ReplayFast.packedGroup 6 0x59456c8bf117ee456c0a5900d033e2c1c5a190df000d2d0e5a19151191a0bd48a1500d998a2b645dd83e91b2636642e88df51b022fc45fb915b02961ce45f48be7203e403468891511dda1c347d590d71e86454c5428961213e309c4a38e32a16f39fc85b8c85232633b468882f522a23bb438680071f56435c7d28f431c1a3b7c8b14f3ba2ae354c6f08f3b1f6e33b466290a717760fa46c98db51f5e001c8034fb79e762eec1f48d931cfe2fc45fb8ced22b6052c85b4b89a13a39f673e8b889fff3a4c08a8ffe97132fc45fb915b11262b7c58188e3192e34845278eb096fb2fc45fb915b13e62df48684c5b97760fa46c98bf117ee456c4f98b93172e39fc84e8c5b21a145f68538bbb07d2364c6a98de11b6a27fc6678caf1e3e36642e88df51b022fc45fb915b13e62fb45f48be722fa1a144618de31dda2e245c98b970e1a001c73f909d1baa3edc62d8ff9194e32a40c48da518023eac76f912b188e2a3a8bed0a717760fa46c98d531bc236d44ff8ccf17e22fdc8a8917d17e22fdc8a88bbb07d2364c8ad889313e62e4c5cb8e7f213a2df46ac8d271a4632544718b16a2fb45f47b690a717760fa46c98d531bc236d48be88f71cf236642e88df51b02273c7a18e1f12c239fa7b6cc271b9f32bc5dd83e91b262fc45fb915b13e62fb45f38dfb1a46349c6ac8e7f173e373c2bb8be11fee1c3c7b68b5516be3d9a6e7cbf117ee456c4498dcf213945f6667818922fa30ec6a54e79a14e2eec1f48d931aa637846da8bf117ee456c4f98b951bc60a3473f8adb19d639e26f1c9ff199e2fa45f3868511863bb46f18ff6a00f2b645f88bf722b6052c5f48be7203e403468891510d0a3bb27d7ccc517da2fa45db8fa51f5e401c59c8b3b0d4e33c42fa868116f13cee56c8bf117ee456c0a58f3b198a2b648538bbb07d2364c6a98de11b6a2fa45f386851ce233146a98de117da2fa438680071b663e947d88e0d1a963bdc7d590d719ce40041468bbb07d2364c6cc85d11bea36048a98ad9214e36d478f8bf117ee456c0a587391e862a1470090b51cc634440c18edd19f2427c2ca8f3e9cc7407c0cf90dea16b2fc45fb915b029642d486f50019f562fdc8004e719ce23bb468d808d1a2242747318b1d1cfd3cee8a88c8d05ea407258ecbe917ce3bb4738808d213a2c0c5a14e6395b22fc45fb915b112627cc0a58c852016396c4dd8b071d492d0e5f88bf722b6224c5f48be71a3239c47768d1b0d6e2d0c6888c271cc642726a5cbed17d21a9c77b4c5b97ee2fc442f8c5a9cfb2fdc5f886030db62bd2853cbbb07d22fdc5f890a71cfa45445108d4b1bc22c7478f8d111e752c765108bf117ee2c746138e7d22a2334c853842717760fa46c98d990ba237d46c0915b11262fb45f48be71bc23c7c6d28ca9026e2f7c5f88bf71cfa4544669915b11262fa45f38ca9026e3aec5f58e711a36023487e4bdf9d762fac7388bdf03d2346c657909d1606394c7588e3115d62e7c79890d71f560a347a14d4b9a96354c8b090ac97d72f9c5f5854b1a6a377419f8eea97bf2eec1f48d931b3217446fa8b729e7736946548ebb99a62fa45f38beb026e3bb42a58d351bba0cfc7754e7d97e22fdc5bd915aa14f429c58e8c2717e22fdc73e915119a628845dd83e91b2625dc2b88bf117ee456c15784c91d0e36642e88df51b023fd478d8a911cfa4544213898301a62fa45f38ebb1d72344408b909d172e327c8138a8f153a2ad472f8e131a363c7c4908ed51bee3cec3864c0199a62fa45f38eed0e1a375486b8fab1801429e5dd83e91b262fc45fb915b1b3217446fa8c410cda429a73ecbf117ee2dec8ad4b1d97e22fdc8ad8b1d06222dec8a84b1d97e22fdc8ad8b1d16f645427e2cd990ba237d46c08ff51e3628848228a889c3f2fc45fb915122b627cc5be90aaa0b7288459f909518e63d0c82d8b6b1c3d42ae6448ae721562acc7e24c439ce63efc7a18edf21552c765108bbb07d2364c5f88bf722b61ce46698619163a1c3486b8fab188635e46cc85d11bea36047a18a8504de258473f8ae71dbe3aaa58ecbbb07d2364c5f88bf722b6224c5f48be71dda39c4688808d1a361adc84e8b030ed6394c7588aeb1f922cfc7188d4aa1fb43f484e514191ee4502729cbf117ee456c4498b0315d2394c7588b2918b7079c57a4b7d97e22fdc8a88c5b16f93bee6b08e7f081a2e8a88ccecd155e3b1258dcbf317f22bd66938d22a1ab0cfc7154c199a7627cc6bf8c171ab2349a8cfcdad20f2467c6f250539b32174263bcbef17ee34aa89fcd3b112644fa71ccdb91b3140c65f086951d052b4e57b8e81190e324456990311c7231dc0f8905298a3314460c514fa29e30625abcb571831381657b8e0521aa11a457a4e0597ee1a2c702851b16363732884caf722112df65be8c18a1232bdc8485181a302306273cce79183145fe8bf8c18a0db2bdc8365151a2a2306288acaf7222945ce8b98c18a2df2bdc8b74c4f95ee313a5a1cb431831449657b91249a572bdc6954df39be63062691cd23183135fe57b8d7e9f172bdc7c55077a0ee306260bcaf7182d373e5838dce94ff01e453f4ebf99b62f9423e90289933326475f50ab99122b9c80950bb8c8a42ec41e8ecca2bb187c64acc9522b941965ae8f6a97571e0c7a14dcf8bfa2e8283ccc1920f2373c60d8b76a31f) (ReplayFast.packedGroup 6 0x41ea7f7ce111fdd43ce70890f29d3b456c74e5059984e416289bd1371e3944ce5fb9132989334ec6244abd984e2af283acd3b20e9399669b8e6495ef377c88d506d9c2241b2890cc2715ee44825d0d15b174143ae6ef90eaa22b384488a516f9c2245ba627ce11189d37e66138df8a257309c89550dda1ba3c7287fcd3b21fd37ee6fd8f1ca22f445c78e5129a2523c72623cc471e39449670891249d5734ec7554ba797ee2e9a546cddf151945b6613916ca047408c78e4ac395862f6c0a182b316b134ae7088d2a9c1f34dc7075035a06a3c7279fcf3f1e39424e8498f1c9e8b3d1478e4da59b4a3c7a68fcc271a3d30ce6138c329d0b38fc7424f379c223cda79cce111e713dc67088f709e6738447994e279c22389a7b7ce111edd2f067088bc09bef37dc78f4db59b6a397a6bfce111afd42e66ef90b89eab3d5478e4c179c22305a719cd3b1c65390e69d8e42956334ec5584e6da2b639b272dcd371cb5374e5fb8dd29e0f377c7834f3b9a6e408280fcd37203d407669b901c9a9b309c6a65015984e4052809cc272025404661390109dfb34ec77e500f9a6e403a779cddf1de53bc657a8ef0a017309c8054b7596ea13fa76ccaf51db13b5e79d8ed69bff2fc46ff4ecd97ee3b32765cddf1d953b1e5fb8ec69d8b2fdc7624ec397ee3b0a743cbf11d0d3af671f8ebc9d7338fc75c4eb3a2b63aca758d15b1d613abe5fb8eae9d5b2fdc7564e959a763aaa754ce3f1d513a9e71f8ea69abb456c6ae4ea5a2b63a92750cd3b1d413a6669d8e989c0f381c74a50b1984e42c48cd4aa3963a2a8a564cf1d0d0a04dc6b791551b7145767088f1d1a32306463b802322b92ca66c98c2107d216046d64aaba0762aaa861cf1d1cbe3fac6d68c3f07d22dec8614b4f89ee2d3a701c5671c0535de8ad8eb1165235da7f9cbf118e231bc6ff4f1f9e3e397a858ce1120da1f546de4c919e3a324457490b0a08344f47f54bab9c222c6c5d591aea27b44f45fc9040a2f3309c8bc50419c2236f48208d271afd402661390092022322461f8feb06c215cc83b509d9c223fbc7414e5f9442397a61fce11182e30fc7088c17163e42748a84c3f9be62fcc8d74b1d95322a7c83351879c2244944f58f10969f358c5a78e92977b2fcc5fc8b569c0b384478e8b071a362d5c5fc82d3163236b42fe8e0519362ef273ed09b1e3942765fc91ae9cb334ec57581871561419666a903b17c241925d5cd7f231331dc6934fc596ee37d46c090d29bc32dac5b48f6699fb336c12b8ed2995b34dc83190ed1a3a39947374b5f96be32b45b58f6695eb0e3c78e515b91263c725fbc9831e3938663198f1c97e30abc78e4e078f563c725bac4691e3938fe0698f1c984f27cc78e4f3b8d2e3c7269bc14b1e39377e1198f1c9a771ce478ecf1d07d2364c6cc85d11bea34ec5108c1d161d2d865af8b611dcd44b666d864521763ab46848d0b22592eee5ca8cd11186351c7fb8b531ece1c3a708ce1117760fa46c98d990ba237d45108ddf183a34da708ce111e7638fc6134f3b9c223cec5ba8a931c0e2eec1f48d93150e2fc473f90831af22cfc2628e1897e331745f88bf722b627cc57a4f3b9e762eec1f48d931b3217446fa8d8120c12bd64ca8c8715b6405c6198af49c7f3cec5dd83e91b2636642e88df51b022fc45fb915b14fe41825bace11154e381c5dd83e91b2636642e88df51b022dd47a18e3f17760fa47088b75154e364c6cc85d11bea360479d90a518ba2fc45fb8cfd22b538fe0d18c2696eb202c6138e111c0e3cec5dd83e91b2636642e88df51b023fd45f88bf722b629fc7ba812d167d384679d8bbb07d2364c6cc85d11bea36048308bbb07d2364c6cc85d11bea384460e8bf117ee456c0a58b751c2235e45dd83e91b2638fc73f8d531bc236642e88df51b023f1486081ab155246245d58db496eb36847328fc497572fc45fb915b046633ac5d58b75184d46265dd83e91b2636642e88df51b023fd478d8e0720b62d6c8608fc5035638446bc8e3f1cfe2e4c6578b9f1aa6378478f8c1d09be1aac8c48e591b4a0aec84e8cc917ee2fc456f8e7d22a2230c8c38b1ca13b42745f0857721f230fa8c3d1871dc138fe7088bbb07d2364c6cc85d11bea30746c08e81218139665548e5901e62eac6134e5997e22fdc8ad823319d639628c4cbf117ee456c1198bbb07d2342472c80ed184e0f742658da522a2317c8c44bab9c0e2eec1f48d931b3217446fa8d8103462eaa703ce071f8a3cec5dd83e91b2636642e88df51b0241845f88bf722b61ce456e85951c7e43042b48a851df9381e5dd83e91b2636642e88e069f8b2eec1f48d931f8938de6758e3698fb2b9c63e4f3b9e763fcc6988ac899572bac5818caa9e772eec1f48d931b3217446fa8c1d1af23cec5f88bf7214e2eec1f48d931aa637846da8d990ba245f46b08c5b1bc645445c48bbb07d2364c6cc85d122fa35848538d531bc236d462d8de316fa39fc5cf8bf117ee45444ff8ccf195e2edc0a4857717c23fdc760870f071a35ac507903b1ed63e7c22a8305184e280c7488fff1b9d3cee5dd83e91b2635e46cc85d11bea368479d8bbb07d2364c6cc85d11bea368456c90a71af2354c6f08db51b022fc45fb915b13e6052c5f68be917ce059419d880322ae331485b8cc5214e2eec1f48d931aa637846da88030676)) (q (ReplayFast.packedGroup 6 0x2ba4642901c95ff2ef468d917d04ae2c646d68ae915fe045c28b8eb0978f327c6ff4ffb9fee2f1c7fd4b3996722cec7964d71927e35c2712caa71c4a2d348908f1b1fea360440590cea24344846c983e9177a2a648518b4d154e38947738d2b158a23dc7bb4ac5932a408a773cee72242364c1f48bbd1532428c6bf8bef1a4e2d345538e25158a403447b8f769dcf31948908d9307d22ef45438c9116322d348908d9307d22ef454c90a31e363fd45538e2514423b9a806cc87132a30ca773d12517de3eac75f8e111b45448678d91211b023fd2890cdf51b321742653cd990ba237d46c08ff4969b3c6c5a68ff5194e0fa46d68bbd1532428c836824d13a644846d14ca79e363fd46c08df50ba2364c6cc4ad1a02640446388c6f02022eac05d8f4515a23d525a6cf1b169a433c6fa85d11b32364c1f48dad154e389453f85a11eed2d366c08ff496a333945fa51779b062cfa5a9cb5316a245da5b0cb611e4e3cb45a68ca71dcd41be49586af20dd42de4618577182e36f26e2c9ff236637148c14e9998b62ef4769870d0a9635946988e2e97d3253c5d5506fa0de3fda5f6cd791c4d2f066dc8db49767283c6278dbc969703b45a55165987e37cc2828feaa0e714848394e2794422c3a5d0cb030bfa2e825a4cb0719361a0c7aa4b4b977a2c540408bab129e42ea699c4df172a09246578d3316962d247fd870f071a35ac81d8b8308aa3dac5f186af22ca389a699c4df172a09246578e8f1a66297c0e98bb310b22e0c5e04e418bfa45cc5e2cb031d612e460118baa996332c45f18b9094fb2eac7f5513f95be44fa6f4cbbd2145448e466913e9bc744f46de8feb182e37ec6954ce599ca450c5ac919b19f62ef47178f9f99922e6c5f08f9f17c233246578b9b173e0c142cf8de31ad63e9c87c91231fee2d6c3ed8ca29f3f34c4787870f179a38728a1cbbd228639bc83190a3144241147fa8f1b19ca466c5cd8f9f1a522fd456b8ccd18b6367c6f48a2117362e7c1828d4121be32ec7b190f916b62f9a742cb9b173e0f442ed8e83060a350465d90f89bc723d46b28d411b2a336c71e85831e6d37a67878e831a62276c2b78de916ad450e8a18c711c51450e5de8e2f0cda450c6fa85d11b3233948cd8f3b17ea31048ce81af199a36e463d8de31b5a109c7428ea71a1229f45e290df000d450e8a18c710cda46728a1cf9f0cda450c60e4b7192c21e0c6044be797ce2dc45b78e4099cb33945108bed1fea411478d8be9177a2c6474c876b16062ddc08b8aeb1aee3ffc5d54be9a12a2f9e7a18c1f96d62da47204bed9d322ddc5de8b19022e368c581876b1cda3ffc5d54e9999ca2ef458c8e9919d61e0c4058d55167e2bac1ac8a789d7b418c80e8e6ea29f141420b914e94f32a1474a4e999d3236b2891d0f322453a665de8b190a2e339408b8d1d1d32418c5108a99153e36145508a79212a3d8c6d14a799aaa2dac5b48c451caa3d8c6d14e99967e2a146558aeb21ee3a644348a791d7933965de8b1919ca2ddc5de90a31632045c694876b15ae2fb48ce8fff17ea31ec6f28bab199a068c6d68521183e2ccc5f3870d17d240a25f3ca21182a3eac86b8be69d8f337c38f8bc4a0e70eac5d54ce595de2bc467281a319d641cc6d6899d0a2e3b1a8abc6530bc6453a6e7cc411b712f9e5f381171ffd2f9e5f3811719d60a3471f8dcf21492f9e0d18dac97d3342c5e28d091d892fb65de90a322de2fd26e7cb770ed62c0c08b8bab1cda368a7ffcc9b23393e7e5108b0e9cfb2ef48518fef1cfa2c625dbc1871d292df66b785d0971317446fa8d80960332145804c6b904a2f844218c5b18d638f45ab854b08fa35b26f1cbbd1c5e20945f0884318b6337c38f8bc518d6152c7de8b5698b72ef421b8e2e99fb37543868d6b177a33f479c8f531c5d45f63ab87cf16ad356e5de8a9f214641b46ad50a79bd246d2698c43717c23a0c78785db13b635b47b84d41999a10dc47a8d651b2a35042c18ed4a1271a0c8494b59977a2d6258ecbbd0eea38ba8cdcbbd1fde05cc041914f2145397e64682f522852d6613c8e2e97b71f1487f507b977a063c7175105949e3ac2650cbe1029238547414c159442017460a8ca095eb41847a18aeb150a061c72c8e950c964302719cd81183a454c7a1909f150a061c71950179d0243045438c5d202d2fc63368e6e9e0341e4708802318ed30665de8e2f1d7e160c5ab515b83ce217c5d55067a0ce2cfa810d0cf21a2314a69bcd3714fa408271bcddf1c6d31f66138c7c9957456c65550ab984e42aa621cc27188544665fb91189c23384460c50bb97ee42ea55acbf715693c7e78f8bf11e012ace6138ab299332bd464c4b17a2b62c5a881cd3b2205436661390d8956f34ec55b4f639a763d8a53fca7f1e39307e8ad8c1e9dd334dc77451439a6e450a593caf5164d43de69d90f6a34f456c8d350d1984e43426b8cd371ae12c667088b189c5338a478e502797e2409a89dd13b1e39441e69b91069d37309c74d4d59984e3562636cc2718d942fe5fb90be9ab7309c6ad5171a2e23c72884ce11221145a68b48f1c9a43348478e4c4198823c725bdcb7b1e39426e84d8f1c986f456c61b5155a2aa3c72866cd372199465e8cb8f1ca2373c742a08c8104661a5c88d8c69220942467089090a21f34dc887519da33a3c7271fcddf1c7e) (ReplayFast.packedGroup 6 0x2b8c87b51099c4e2ddc5de8de9221241e48bf8dad162a2eac8cd90451d8e389c6f48bbd221241e48bf8dad162a31dc8228e11183a37d42e8919b16ee2eac6ac8de517ca335c7178bfd169629fc5108a8e97fb3af46b78b1d17fa2e5c65781491d212ff65108f749d8f3a6c6758df8a08b2fb4713919b1bd2442483c8b77177a45fc6d68b15175635646f28be519ae3af46a990cf1c6230746b78b1d029244946d08caf172e38bc8228ec71d2327fc6d8870f1ad611541828e9117962aac7494ec794423dd2822cb771b5a2d2c53f8a21151d450e53f90c0a24b323456c82f5203935666c08da31ab2433a8bfd17f224a37a275ecbbd1d7a2c648a184271b5a41148bf8ec6a08b2ef475e8b19208a316c5fe5045a08a37d42e88d99228607cc6108d01177a3af458c8b3b177a3af458c8be11aca16f42cf8b51208a37d42e88d99228607cc61084271b5a2ef47de8f3711de43c438f8bf496773c440628e2e96a3450c2138dad08e62ef45a890451bea17446cc8db916762b5c5fe8d19211a2c8458891b516e6167c47a919f1b2a342c7178c9f188238a45d4848b1cde40aa5b9d0451bea17446cc8b3b177a3af458c8bfd18b63b1c56b914303e630842138dad14de0314717508d967642345bb8b731755423659d90451bea17446cc8db922d2450c0f98c21084e36b45de8ebd16322b5c7638bfd1bca316c75f8d65211a38ba8a1d04516a2450c8678df50ba2366459d8b7716122c945d5902f1d0e2cec5fe8b251bca336c8178b7717562c245de8ebd1632316c7638ad7208a2d448a190cf1bea17446cc8d93205a152c324903ea05b371c3248d6d205a167c7e58dd91c5e06bc84690b31842342449a87c11b3a3b3488c823d059205a48438bf11d513a1e6dc89770ae213247f98e871ba63b1455a8a91049a2cdc072900b1a062b34565854916ea2a045524b2596122c948228df50ba2366458491691b722cec58f91b5177a3af458c8bfd18b63b1c56b871f1c5e276c7a98d6714dd2c965a48dac96132cec6f4904516a2450c867906d205e2c7c5848b25164633ea5b9cb1f16122c945918cfba36a37a48228b512286433c8368dad177a3af458c8bfd18b63b1c56b8b771bea174467d8c1b13b629bc18288f51b2a3d4c6848b72a05f36b459d8b771bca306c57c8bfd19b62ef475e8b1918b63b1c56b8cfb104a40bc23e918d1d7e3e6c5c58fcf1aca3f548468a6f17b22f2440390c518d52ff65bd9078972306345c84ec79bd22ef475e8b1922122dec83c4b3ba08a2d448a190cf20c62cec7374ebd9c4e41145a89143219e045c581876b21ca35dc75881e717562ddc75e9063190a39ba5a8d0451bea17446cc8bbd1c5e2d445fa8b07035e433c6688ec717ea2ef47178b9722fa2ff45fa917d172e33445de8e2f12a62d446578cfb1ad63e9c7d48fb12152436c7fd8fbf0a322f345e98bd117c234fc67989089a7f3c3c47a820d1b2a34fc7ce8ed51c7a32e466d90f916ae2d6c0b582cb1d1a3a2c6518f0b0622012c7fe4bfd860a2ff4698870e9d8f2c6408b876b22aa2ba46bb90351ffe36e47588c7b1756346c3ea8b771b5a418c763871f0ace368c2a58fdd1c5644fc4868b57210a30825fecb9712a6436c5e68bfc9ee72c0c57480f71d6141166c0906316ee306c7138bed1b023fd478d8a21208a2a5c70990631bd23dcc6728bbd160e06bc78e8e27160e36048318b77177a39b471390eb1ee633446c08ff51e3628848228a971c26418c56b8de9172e442474c8c1d19b63d8c5ab8be70d2a2e02736cb19022e1dac7ff8bab1cda307278ecda10cda38a459d8f1d188231c463d8e7f14e6403c4388db91dd22b546b08a931632331c5434f1da1c23c72543d1091d3143ae5f681af1b023fd478d8a21208a2a5c7098f7319ca342454990eb17da2a4c68481af1b02418c6f48a211ee633942138a8717da3dcc6c08d09151a41840258427152633448318de919ca33ec67591331cfe3cb48368d0b15692a1e5478a8713a644dc1268aad178d44de5f691371d5e36e48368e7ea1d736b4188884520c243ac5f68c5d155e42e46238a9ca1d743048758ddf228943ae0d58e7f1b2636e46ce90eb09da3fcc0ee8eb8953b36e473f4aaf97da31744ca8aaf178f39fc5e38db8a267364c6dc8d9d099244ca546cff51e3628848228a97151a384a549cd091b023fd478d8a21208a2a5c7098f730e3e04dc6d69061151b29fc86080ed15193dce5bd90789eeb3fd45b68f751ee62a4c7dc8dba952f2a5c54e90c0a21f41646294b738e3e0c446cc8d6f1b7228844448dff1f7e39cc81a8c5f17e2429284fc19f203d40ae6ff8c5f20c1347e42f8d1e95ff1c7c67e4f2d97da2ef47178d991b6a17446728e7f1e5a389c6fa8bbd1c5e2f9466d8aff207e40ac814870f0a96427c688843712a62c646d08ae9190a407284fcbed1bea36047fa8f1b1daa1fa45108bd11ac239cc7d590451b06427c5b98e271b02387460e8b951ec62f9a5b9cb7315c2443a796cb5717da36642e88df519ca39fc7968d811fea3c6c5de8a2120c641146f48de51512326c59d8b731ffe2b5c86e81171b5a2c6488a89db172e3c3c1828e73161e33a47c84b0f94422c3c6bc8d530ba237d46c08c1d20c2405c71881a320b633ac56e8a850b2a3bf259dc66d1e813cb67138bbd1a2210dc4a98b191b42))) (q (q (ReplayFast.packedGroup 6 0x17446cc8dad177a17f44a38b2916322cfc5c38c9b1aa93fc67f88add15be2cfc58c8d5519363e827f8ca9f1b0a2a647f88b6d183e2a144948eaa983f2cfc60f8d54993737842cf4d25a1de1bfc692507199e63adc8988b9321523af45de8be517c22c6456f907119e62ef45f08b1915be3adc8988b9317ca42a464d8cc91d6e44c45c98e1d177a38bc5e6851917a62f945ab86af12561f1c6798ff719da42a45658ebd1bea314c2e88c811b3235bc3558ecb1b263f4c6d98c251e7e29a460a4f3f94d6435c7d58e8b1db6312c78586bb1842367470986a3137e156479f4ecb8e1a3b4c7658cdf0b52301a765cceb1a123b2c6dc4c9b9b022a8c5588de51936424c0d18daca0e341c45de8be11632202c0d18ceb16e22cfc5428bb6a0e336b472c8de515322a7c5518d811bea17446b791b320e1396664d909295632a6c7fa8f1b156133ce7138eb7226233245c98ff721523af45de8c1d1b4637d454d8ff50ba23c6c6b791b30d563dd45f38a8519e62f8458c8e5915d6061c547864b1d2933ce7138eb722622e4c8548da31d7a30746fa85d11ade46cc7ba8cc91fee1aac70e8acb195e2ef4679800f1aca435c7d58fa115ea2c62679caa319da2b2c5cf900519e633ac5c28bef236a379449f902318a62a3c640854115ee31a476b4bef97de336c8d1881b0a96400c4fd8ed4a34737845aa91a31ed144c65de89531c5d3ade7138eb7163e2fbc83c8ebd177a2c1c8988b1911c628848d0907b1ade17446fa8d81183a2a8c8d38d271b9946867139079177a44c458c88e31442310475b8be519922e4c5cf8caf23421c3c6a1903b16aa43bc7b38de11e5e468c5ad8ce11b7236642e88df51c6546867139079177a44c458c88e31442310475b8be51c5e33245c98b9f195e387428c91a1001e1bfc82890d71f5632d28d0ce2714422f945f78cc917262b2c5cf8caf200a2e14801831d1036414486b8cb596aa32d45ad91a11c66338482951319d6e2f945f78bbd1c5e33245c98acb16b244c470e8b450a322f3478783051bfa3ec47df900320093ade5de8e2f19922e4c5658b9f195e2d5c75b913b16322f845ac89db1e1e0c142cf8d6b23462d545a28fb29d6f2be45ab8bbd1c5e33245c98acb173e32bc89d8b1917c22d644ed8f0f060a167c6b58fa71f5a43e469a906516aa2aac75b8ffb168a0f445ad8fbf1f662d946c387db1da20f74651513b960e2d5c5de8e2f20f23af4471909b188233dc3e58a4f144244ec6f28aa314ea36046d18db91bea2b7c89185d11d6230846b791730a26238483d8dad0ace23bc1ee8df11bce3b6a67ec4cb19f92ac65f38187150a3a545588aee9da72ef47178e3d1da6160c66d8b56962f44ec36d8b16a1cf437c1824c03932a2a3a863ca2120c232b45a58b76a2a7389c83c8dfb22fa28845e58de91bca31dc5f28e111e1e0c1486f8e731f7e2c546d08e6f219e454c1468b3f19d6251c5428add1d4316547504bcb9a3a418c7378b1595b232340cf8b14a057327c8155143a28641826ffca5b18be37fa788ca7f20c12f3e5de8e2f1c2a38145f0814917022d5c66d8bcf02921c342a58d651b6643547888bcb1db52f3e71e8bcf17923c442cf88f521aa431a74cce05177a2e5c6688e2f17c23a647d081491702336c6b28f36a21f443c86750539bea36e482950d981ee4362756cdb91bca35360f3916895df192c5474e059c4e2b2c5de917d163238146d68aef1c4e2ef48be8b191a362c0c2fe8d4d1d622ba456f8ad51c5e45fc4a98cd11d5a2ef48be8b191a362c0c2fe8d4d1d622ba456a8b4922fe1c3c51090ef1bc2300c6f290e722ae29cc7e24ead968a30746d190cf154645bc6f44aefa1ca2ef48be8b191a3635348cd4e05a2fe095c1698b56959745fc8b791571bd1300e8bf8cd1195e335c5f28c0316aa468c7b34d4d9c4e2ef48be8b1922fe2bf46a68acb15be2ba470285e3219e30726a6ce27177a45f458c8d1b169217f4581917f1d6635345778de916ee45bc5d590cf07c630726a6cd1b1692346c5de917d163217f45818eb315de2ddc5d583e3166a31b46a6824d1b464302577cbbd22fa2c642fe8d1b15e22bbc6758eac9d4b354c5f64b7da08a364c1f48ebd16fa2a52822ca951b32174254aca9b1bea360254dca9b152a4302535ca6b1829389653590de9b0b38946c24c4b9c4a312a8a7d1850ba2365c6c983e91d7a35ba8c2ca971bea36026cbd1851b2d45fe8bf8a751c4e2ddc8bf8d990ba237d483c914f183945fe7138bbd22fa2c6483c88e31a3645fc5bb904522fe2ddc8a79078a08b43648228e271d7a3a946b78bbd22fa2c645818b771bd2364c4718d1b1cfa313c77187cb149e36b489d8d5d1d62325c5d58d1300a22ccc56a8ae5165a30847628ed911c21b5c63c8c831b3a3b1c62984291b3e146483d8f351a713b1e60e8e26a08b433c60e4ea59c4e17446fa8c1ca1b32c0c57490d91ee63a940ee8b3522762eaa8a7cbbd22fa2c644718d1b1606469c5d58b17227545fe5de917d163241e48bf8dad229e238c8318d81219e3dcc884ca4f213545fe5778af1177a45f458c8d1b0bfa33ac756519b960617f4758517da2fa41e48cd8d1b22fe433c644910915b633ac8095071a0e22db47dccfb91fe12c5617a8e5aa213368c8319108a2ff44246c08a2115453b2e62f8eca96972d2c53f8a8e95c7) (ReplayFast.packedGroup 6 0x30746d18e2d1b66433c7fc8ae913fe1aac5584b6d9f8a244483d8eb7177a38145b68cd1099633f47698e2f0e1a001c7168db321ae3eac7d68ff913fe1aac77c4b6d944241e45de907b16da3dac58c91a716ee2b7c47191231ad611543878fc512222a646f090ef13fe203c83e8edd184223847174ab195623dd27fccff917a63b725b6ceb716da37a483c8b7714423ee45de91a716322e5c83d8e051f8a35a447a8db11a5240d48888afd20f2325c5de8b77234e2c646f48eb71c4a45a42278f0104da433c6c0902a9c4b2e5c7028fc51ad20c147398c4b1f7e38945f08b771d6e32bc5d58de51ab2335c7ba90f905a22f9c89a9027162d44466dc82bb1af940d65f68de91a5241e464b8b07177a2ddc8d38b19172e41ec7028fc51ad223d475b8c41206a33dc3e58d7d1b7239fc7808e111eaa31da7dccbed20f2366473f85d115b63c046448ab322ba37d46c08a8e962f15a45474d7d92220f742b38d7ca34f2c0c47191a7162e2eaa6b1c4f720f62ef46b14b6d944241e483d8eb7177a2a8c6c090cf153246cc5cb8b1911c6426c5278f729ac7358c42c8e2e95332a8c6c08a9f15322db46fa85d11b323adc86790791f723f14488907b177a0aec1ee8567222235f47175111977a23d48888ceb163203dc8b64fb99b720b446284b6d96da35d47dc5021a19e3c048104cfda0f63f146688cfca22345f47d050bb975603b485d4fc597da389c6d68eb7195e354c75e8bbd1c0a3f1488891431d6e41c48678dad1f8a44448388d150faa2ba472c8c6d0faa2ba461b8d13177a3adc7e28e2f1d7a37d42e88d6f1b3230e466885fd1c0a30248878e9d16ee14643f48c21217e23846848fa303723b4a636cda320c62ddc5d58c6d185a093427d9066a2872c645f08b9722862e5c7e291111c0a3adc6578ebd177a37d486785d11ade3e84182859f1ad641948d98c4b21e6368c8878cc31a72146471751439b0230747b5914317da3fd478d8a9b172e3af482c8b451fea3c6c5cb8e051f4243cc5fd8304968b35bc2e88d6119862d146248be6a28738c46b78fa1029246cc2cf88f51b82450c5a28b4f19662aaa8a1cff51e362a6c5f38a85128e2f6c8a14f6b972e2f847028caf177a1c3c6b5903b060a3c3c741816b1ed638bc66b89db1ee143ce8798bbd235e41b47028fa1060a38945a48d2917562c345f38f7515ce13ec6438c32a1e7418c5bb50719c4e36b46c08c1d216336ec6048b769f8b3adc5de8b59226230e458c511197da389c8888b951c0a3adc6578d531d7a2ef47918fc517da389c8888f23172a3adc6a98ebd1a2a30e466890a91fee1aac6b785d11c6237d46c08c1d21623dd27e2cb1917c240c487c8305196633545a28ff71f7e1aac6b785d11c6237d47e28d81183a46bc7ba8c5920da45b261cce270bfa30e2888ce27172a381475b8bbd0e1e35ac182911117da3adc6a98ebd177a34445ac907b21e641c2888cd012062444458c8cd1187144467138d6b060a2e547028eb7177a34048188b19160644447138bbd1c0a2e546b5830520622c646808dd50e1a1c3c81d8b5b195e3af47698d09159233ac5d34ac996ee302460e8df50ba236646b78ac91cb216a46f290e914422d7c66b904a98732c0c8885071963235bc83c85fd1ee638c2888d07922e6238c7588f7315be433c60e4d019c0a2ef468085fd22222c6275bccaf177a2e7c5658b9319923adc89890710e1e375481d870d19d630e45ad81a31ed636b45f28be11da62c6472c8d090bfa2e9c6f24c39959633245c990711baa003c8028b8519d635ac182870d02121c3c75b9131177a30e46d690ff1f422c6476985fd1cb234243428ba71da237945bf8be5210143fe7138b9319923adc8989071187236b45658ebd177a35bc2e88df51b0230746dd8b7718122c647cf8e2e9b7728845514c099742302261cce27159637540079005170a33ac6b583051d7a2ef467e8aff1ad21e0c6da8d6f163236e42e88c471bea360c61c8d81183a2cfc6dd8a85030e43fa838ce271d6e44c46648b9315962e7c6578ebd177a42a470e8ff720e2349467981a317de003c52a8fd11b2a3b4c18884cb19452fbe802896117de1e0c79b8bbd1fa236cc8288ca302d6280c2658edb17a638ba79bc70d1e6e303471e84cb1c5e35bc7cf85d1163237d47194cf3a0e233cc75b913117262b2c5cf8caf177a36b45508b7721ee43e46ff50f7a1ee2a845bb8dad15962e4c6648eb7226242a469290711fee38745cf8caf177a3fc475b9131172642a487b8cc915962a846d68d2520e22e7c6578bbd207637848d18f6b18f6336c0b58de521262c6474183051f5a3b427f8c6ff1fe2401458c8bef20e62d246f24dff96322e84604d07316922eaa87bd0f720e233cc75b913117262b2c5cf8caf177a2b7c58c90f9181236c47cf8e2e98132ef46798adf16322b745508dad15962e4c6648eb7226242a469290711fee2e7c6578b3f1fe240ec6f091a31ed6360c6048c7b19b6337c0b585d116ae37947178b811b321a0c6848dff1b7143de6d68b9319923adc89890a919e63fdc75e89ff1e462df46b785d11bea44346c08f1b17ce2a1487b8e430e9e2a3a87ccb5b0d2a43e48a54ff1938a167c7d08ca2954336b45658b9319923adc89890a91a4a33cc7fb8ebd177a2a845518d811bea17446b791b30d563fc45518d811bea)) (q (ReplayFast.packedGroup 6 0x427470d8d650bea1e0c7944be99aa641e45188be89933326433e8d9c9aa72fb4713907b1aa63af45de8d5b1fa236b47698e31219e29cc6b78d811b42461454a8c1d20e62c645e78ff51e361a148308e651c2541ce713907b1b422b942588d81233641cc8318b769da73af47698d6f0ba237d47e88dad177a316c7138c1d1b0230248318b7698b72c6462d8e2717da2ef47178ebd1da635bc2e88df5183a41ec6d08ccd15962f845cd8e851e1e34c46b6830516ae37f46b890049e1f2e6c5f08ebd1da635bc2e88df51b02333456586ff0ade167c8028e831e1e36ec60790a69da73b4c5658bbd229a3b4c2d4907b217636047378df5096217446208e38a1773f446d68e590d0a34245108f75154629fc5bb8a8f20e642ea8a6cb1917c205248a68e2f1a8233345cd8acb1da62f840a4914d060a37f48028b851f5a167c3428e15173e3f4465d90f920ca3b42769ce15199a2b2c7e88dad177a3b4c386854b1b6638bc535918305e6368c5518bcf163239646f28be519b6420486a85db1dc1368e5de8e15159633347698e2f0e1a36cc535918311c241ec6c08e6f1b4637d42e88d9918423f445de8bcf16522c64258913e94d738545658ccd1da61c3483d8bbd14d639bc6d18ad9179e2c64258909f182929ae70a8acb199a3b4c3868d651fa236b45de8a6b1732175419d8ca115462c646758b7720e634047888e59151e37945d58be517ee44b2535ca6b1fa22ef45e790b1163129ae7138fd1199a2b2c70a8ed319d61c345358dad20f6367c7fa8f1b15c628845f350b1a16236b27e8ce27177a3f447138d5b20f644546d090cf15962f046668ebd1bea17446b78e151da61c346b28b9b19413f4658c8d5b20f644546d090cf199a2b2c5e08ebd1bea17446b78e151da6068c3868db31fa23f747178d991cde1e0c4b08ceb10162ce47a18ca515d6460c4708c21013629e25c0ca9b23060bcc4708be7184233ac83a511597da28845e08d5b1aa63af45de911514423af45c08ccd15962f045de8e151da61c347178c15219636046d18ad91c1e067c629901f0fd212c48a750cb9442418c8658c8b12c23dd25c0cd6f0ba237d46c090631d7a35bc2e88df51b02432c64589611ee9445671890cf1cfe35bc6c08e1520c637a488a8b811da61c342a58d651a6a441c6948e15178231ac5e49186a20f2c64258910719163dd47018dce97032ef463c9107179e2c62865cde9199a2f045de91071a522c645f08b9b18b620948658b812369453e6358b189783389c83d8ebd1a120c4442284cb1782453c5be8db51ade364c2e88d9d1bea36046d08ff51e3641847098c8b18be1bf47794e1b97c22e6c4128e1a9ab7389c83d8ebd1ab645e487284cb229e2df46b785d11bea36046d08ff51e362c0470951799ab645e418890e4a2f345e45708ac11b462a5c6ad8ebd1e822c1c57d8afd21ca34245e09027205601f483090c118be2b4a872cd5b177a439458c8c5b17c245f47178c6b18322f246b28a6e97831c7c2658bc0a2f3389c83d8d9e9ab73af46ad8d811bea17446b78d991b5a41ec7378c8515c245e45de90e51632368c5e781010d0a16a46568db916ee327c86e8baa9ab728846d68aa31bd22ddc8368d5b185a2a8c6f4906d16ee3fd478d8a9b177a439458c8c5b14fe09344e98f75222e44a46698c7518de2f9c86e9015173a1a545d58de5166e432c6848ec2985b2a3c6168df916922eaa6fcce2720f637e46cf4d5b954637a48368b7715b6356c547824d15a1456e7408c0322d92e4623f8b90a1cb41ec872915b192239bc2588f409923418c5bb50e59c4e2c0c67a907b21ca32446388c851cde367c5ac88b700fa3acc8318f5507c6462a5acce2720f6324467a90e516b2389c83d8c851b3e39bc6438c6f11920d4c63281dd0bfa061c7a28dad2282421a5accceb202132467138cf520f64394675901298cb389c6328b0319ea41ec8728eb11d6612c457d8b351cde367c83188db16ee32445d5807d1ea941ee7138ebd20f635bc2e88df5183a28845ac913115652d665f68b591baa3af483d8d6f0ba23adc6a98e31177a353c58c8df51b022a8c5bb915b21a235846618db51f8a38145598aff1d7e3ab25accbed1d7a41ec6b785d11d6e354c7188bbd1a9e2c646fa8d8115462ddc8ad90d11ac237a45748ff51e362df45598d290a32436c5ca8be7150a061c8818e95172310345474d4f9a9e2e445f68b9716b245f47e28d690b3e32bc6a7906511ea36541828d6b1aca3af483d8d6f0ba237d46c08eb71aa638c46688ebf21523b4c5518fbf0622379480b90a497232884559cbed1d6e354c75e907b1ade38c483c8c8915b617446fa8d81154637a4780915d15662a3a6a7ce271d7a41ec6b785d11bea307283dcfc5177a41ec7028d4f172233f483c88e31ee6293c84d4d4f96322e5c6b48d4f17223a6467e907916da41ec5de8ff71ac632cc65b8da315462ddc86c8b6d1b462a8c57c8b9119fa41e4702907b1f8a32bc5f08d69231a43e41828de50046310a86ccb1911c643625c8ce2716da3adc8678c1c9d33389c35584f719fa41e45b68e0520f63f1475b8bbd1d322c645cb8d69060a30746d190cf1546310c5c88b769d33389c67e907916da3adc471909b149e3dcc8678c1c99fb389c5b68e051f8a244483d8eb7177a33442658cfd1d323b4c7178b190e1a) (q (ReplayFast.packedGroup 6 0x33346fa8d8114f6305c5108da119922e4c5cf8d251d2634445468d111726312c6cc85d11bea307460b8c3f150a428456e8b171b6a3d448d98d6b060a3e8467589611b7a3fac581917315d62adc5d084a720ee324c8b84a8da08a0a347a88dab155636d454681a321853a4e6258d990ba233346fa8d81144236845c98caf173e3a4c6648b931a4a312c6cc85d11bea29ec60b8caf173e428458b8db51ea227fc6208dab1b4a063c7fd88fd0e1e37546e18dc520de2d544258b609d2741145ad8e931b6a31048ce8fff1b4a31ec6f98be50c9241448144aab96b632bc35584df1ff61c3c1c68d6b1a862aac7cc4e9396b633245c98d2514f6305c35584df188236ac6d2818f1ff60aec1c68d6b1a863e667cc8455002a3a4c6718e8e9c832b7c7204ccd989628846d08b93173e36642e88ccd1df6346c8488df50ca61adc8b785e31b0230748cd8c1d15be2c0c0c38be71d663efc1f18f39163639648d7519ba08a466c68891511a8e1aac5b78bbaa2a3045c6da4efb999a2e4c5cf8d990ba234946c18efb1a222f9c59f8d93051a36d47a8811722a22a346fa8d80a2a32e7c5c98ccd1a4a364c8a88bb51f3e44f40d18fea9df7312c6668b931a4a2e7c77d8d931b6a31d44a98c1b051a068c6758f511fd638fc6cb4c75973e2e4c6668d251b2636d48ce8c7518e206bc1468f511b2e3a9c3b5842722a22ed47cf913d03463faa77dcc4b1b3217446668b931a4a360c59f8efb1b3217446668b931a4a360c59f8dfb1ea237d458b4efb9b6a37d4850519b95be346c8cd91ae97cf312c6cc85d1172637d458b90a11ea237ec6da4d939186351a546c99d1519329e6c98ca6a08b41145f34bed97da364c77d4fc99b263f22841cd93210539fe6c98e7f17d9369675e8da49cab411472a4d999b2636626fbcebd1bed36d66c98db49b2f365c8228e129ac335845f64c1d983a389a850ce27208a365c60e8f631c252c5e6c08b171dfb389c8228d97183a2b745428c4b21423bf26a3ccaf0d562d6c26f8d471fee1c3c1c68d6b15562be45c18f9908aa3a4c7b78ce391c2338a6d0cd931c4e36642e88df51b412bae57586d31d6545460d1908e963f36f46938fec962f192c58b5165987e45947f58b1f082e45428d7d08f1fd62ed48d74a7b97e62fe48a84ea79d4e29ec6758f069ea3364c6cc85d11ea23dd26fdc8c3195e33345cf91b30d0a27fc3878dd51b8637144258b6112c22d545ea8be51bf62f8c5ea89ff199e3dbc0c7906e9bf71c3c8d9818f1186423c6d58d2b1bf6305a7a8cdf51b01349e6bf8bf91ea2349a6e3ccdf1b8d2aae3578aaaa08b364c8224d979b2e364e6c98ebd87d2389c75e8d531ade17446fa907b224a36826a9cd5320f241ec5de8c97163228845bb8aa3219a39ba5bbce271aa641e45de8c97163241ec5bb91a71756367c5de8c9716322c0c6a9907911c62b948848eb0991b32340cf8e5a9757354c83c86db0c062eaa64bd07b192e39bc5548a21154639cc6f4830522fe35fa554ce27155241ec64b8e6f1b42314458e8d5321a637a46bf917f060a23d46c68d891a7a37046cf8ff5173a3594146833b2042460c5a98cc516c135967138ff516b6325c83d8d9f155239bc8698de91afe45fc6b28f2916ee36846fa85d11b322c740a48d5320f23dd45a58dad1db60aec63c4ff59c4e325c83d8d9f155239bc8698de91afe45fc6b28f291b4237d42e88d991fea3c6c54d8bbd1c5e2c746a98be71e02433c5cd8fa719d6258483a8dad184203148a94fa79c4e325c83d8d9f155239bc8698de91afe45fc6b28f2911ea37041828fa71b4237d42e88d991fea3c6c5de8e2f18a22c746528b809db7389c6bf917f11ea37042cf907b192e36846fa85d11b322ef47178c51163a05245f08d5320f23b6c6be88e11b723d9452d82d118be342c682517f9c4e325c5de8e2f163a05245f08d5322fe41e483d8e831e262e6c4ed8e9b1a4d2aa6713907b192e39bc6d08b1d02922f846a9917f20f22aa46cf8a2115463efc5478de9060a45747418b9b219d31e663c82d11b71325e58e814917c2354c8bf9079191a0bd464b8e8315aa407264bc8f51b820c148928df50ba236646c98d5320f20bd46468c97177a38bc6288b1d029231046908db921be33dc52787951afa34dc76d8dad11c212bc79d8c211b3a29dc4548e06a24b389c6a99079224a3072780cff51e362a6c6a9907915462f9c6f48f0121553146713907b18a2367c6a99079192e342464682f51de231045f48e2718a2354c83c82f518820f746dc8d990ba237d460e4be99b5a2fa45bb8af115e629d468e8d931b7234dc47e85e721da367437e8e191a0d31467138d09163a05246a9907920f631446a99079192e342483d8dfb20c639bc64682f5164e2f2c8c550639aa641e483d906311fa431a831ce2720f6354c83c91251b4237d42e88d991b2637ec68490631b722ddc2648a5b1756431c7f9894f14263262628cdad101e0f7463c8b7718a236e46cc85d11bea397c6d04c79977a46bc63c90a5177a46bc6bf8d5320f2325c7178be122fe0bd458a8b271a4e276c8738a6ea14b389c5de91af1aa641ec6d08e6f1bea17446cc8db9214a433c7088f0122d231da852cbbd235e31e44058783214a317c71b4c799c4e2f846a9917f20f241ec63c8c89190632346478da11cde3dd48678c531736) (ReplayFast.packedGroup 6 0x1091154e3a045b38f51188a0c1c6664aa794422a9a7a8ca211ea131165b48c4496cf2d9c55e90829d033a048414c4594422dac6224b6796ce32148414b67a10633345109091154e3a047a88307199a2dac8418a2121222a9c7408f5116ce36844648a9f15b6435c3868c4516d23614542847f157a047c8818db520222adc8048c7118de32240c38a4f03ba42dc68d8dc71e3d2a9e5538d9917122a3a6c2cb6b210631145b4826f150a440c6c28f631b322e225b4cb691f9239542e8910d1e352d9e4e78ccca107333451090830d022d9c6538f1a96cf42445108b671b2e39947a84b6796ce333466a8b6916d628846f08e73188a3c9c7e689c500c61c3c3b48da1210633245c98ac316ba32c48c78ffb0f8e24ac67580b70d023a2c6518d3919da14645e98bcd1e1637dc8488b6920ea39547e48d851eee174488d8d60a107333484191609963333466a8b5d172632c48c78bd51e652d9e5b38ccc954f2a9c6664b6996d2333266accd519992dae5b58ccda122333473f8c4b15b232bc6468d96995f39fc17a8ccc9cff333473f8da1195e33d45ca90131a3603dc2448023031a46248d78b1b1b7a3c646d58be11ad62dec87c8db519661aac7fd5013a02633d473f915b2121404e6d08ccd1cfe404c68d80f7004606348c48b1b1b7a2c346d550139cfe36642e890131bea307267acda1199a39fc67a8d990ba22cfc8558d1b004606348c48b1b1b563c6458690911bea46ca586cb0d16f636d2855ce7f144242aa59fce7f199a2cfc73f8a2121552cfe07b91891b7942ae8558b3ea313008c0c69188a0272b6c6668c8919d6404a6b5c82517c21c3c6b583051fb235a478a8bc31edd42ae6668d990ba242ac6fa8d809cff42446d08e7f199a2e7c5c98cc916f636d46928d1b22ee1aac5ad8b071a662c7c7fd8aab21de1c3a58fc6ab19922e4c58f8fef0aee11847eb8dab1fee2f5c8b351779a4a346c6668c4b1b3217448bb8b071766288459f8add128e2f6c6fa8d81151e457c2ca8d96a2bf34ec8af4b07960e238c84d8adf220934966668b7b1b6a33245c98b9f195e28846928b1703462aac8478d19163e2f842bb90f89a3334644718e40962f33245c98a21199a2dec6da8d191b3217448bb8b3f1bea360458b8f511b6228846758e949b6336c46b583051f4225846f18feb1bb6251c5ed8da5232e2a3a7f5d08f1fd6063c760913c9b6327fc6d88ffb163d2ece5d98feb235e3fbc89e5189a31235fa555c18f15553a5656f8b3f22ee061c74a4ccda122312c6cc8ccd1d4a38c45738b011b2d2b9e6668ae714422e446cc8ea51c62346c8ad90909723312c6cc8ccd14423a947188ae71a362cfc6cc85d11bea36048488b9122563a8454781dd2251456e6cc85d11bea36048ad8f5115b633ac30c9013202244ac6378101151e425c88b8a7c95cf33346cc8a211d4a36847188ae7182e36646668ea51c62408c6938aa31a22230c4a981e91b6a3fb46bf8ae916061dac7588d771d252a8e8488d990ba2408c6fa8d81172a33347528e31154636642e88df51b022e546578b5b1e4635fc643909522da347c7494f239ea23c8c3878dd51a8640ec3868dc71b4a35346958cd722252a8e5518f511e4637546b5870d060a18646e38da519d6311c547912b206241b48204c17982e29ec6018d111e32362c5d04c039b3217446fa8d81182e36845ca8c031b7a45cc6b58305206145ce6d08f231ea22a8c8484c039b3217446fa8d81182e2ba46018f5119d6186480491af22e630dc59a8e5920ed300e5748c87180630cc8b29012980722cc6014aa3a12a2a8a749c1e72311408e6cc8ccd1d4a38c48118d111186254c0f48db51b5636f43b58e9315d22f12811d091204636046cc85d11be9408e5ca8d99199a3a947189023212a3d44791870f21de316430c91aea047408c56d8d8317462fcc5fc8e931636460484b912b151d46066139180974736642e88ba31ac233445ca8caf21b61c3c6ea90ef0e1a33747b787e91daa32e466f8d931b4a45546da50db9b3217445d18d61172a436c28c8daaa04736f481883051ad63c8c7a88aa395462b6c6438e8122da30cc547902314fe30c47c585e8a12b3a046014ae79b3233345108ea51c62368459f8ae7212a305c53d8c731a223c646de8b03030e32ac6bb916498e736642e890951bea305c6668a211b4246cc8484d838202217c80850959442368484a9090967f312c6cc85d1167e360c6399098a12b312c6cc8ccd0ba242544618db51ec637d46c0509599a2312c6cc8ea51c62174484a8d271bea36048228bed1ec63a846da8187128e2be45d78b971f420c142cf8d6b1ede146470e4baf9b023fb489e8feb09962ebc3868fab1dbe3bf284acd990ba237d48d95177989636642e88a85212a45da8d9cc4b1b323a947188d81208a3d8c6da8ea1030e36f45cb8fa1060a35ac8d98b171ea13a865428adb22062a3c2068ea11b2d3d8e8228f631b2d33768778cdd17c644748d18cd71ee12fb66cc8ea51c6217448228d6117da31f45474e9390be3a4a5d0cdbd1b6a2c0c3b58ae91aee3ac48b2c1e720ed3a4e0f38b1a999b312c5109091199a3a4c7a8828d189628846cc85d11bea36048228ceb1df942466cc85d11bea3072749ce651b2d33366cc85d1199a37d460e8e93212245945d08e5920ed3a4e6258d990ba2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2000040040060000000000000460000020040400000400000110 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000040040060000000000000460000020040400000400000110 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have b2 : plus l z d 2 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 2 = true ↔ _s 1 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 1 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j13.mp) (eq.mp a))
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
    exact Bool.eq_false_iff.mpr (fun a => (j8.mp) (eq.mp a))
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
  have b38 : plus l z d 38 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 38 = true ↔ _s 37 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j4.mpr trivial)
  have b50 : plus l z d 50 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 50 = true ↔ _s 49 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 49 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j12.mpr trivial)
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
    exact Bool.eq_false_iff.mpr (fun a => (j6.mp) (eq.mp a))
  have b80 : plus l z d 80 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 80 = true ↔ _s 15 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 15 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j11.mpr trivial)
  have b81 : plus l z d 81 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 81 = true ↔ _s 16 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 16 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j7.mp) (eq.mp a))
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
    exact eq.mpr (j9.mpr trivial)
  exact peel_all [4,8,34,58,66,77,101,102,106,161,162,174,186,205] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b4,b17,b29,b33,b38,b50,b51,b53,b80,b81,b87,b93,b102]) rfl
