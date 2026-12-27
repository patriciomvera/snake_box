import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 51132995575837)) (leaf 455456154355)) (.fork (.fork (leaf 70926889525313) (leaf 48934106112023)) (leaf 470758843163))) (.fork (.fork (.fork (leaf 34638307680295) (leaf 4473337)) (leaf 43432789811215)) (.fork (leaf 68727060930605) (leaf 4358465)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 4342045)) (leaf 668530540958600925356459376646)) (.fork (.fork (leaf 141304224751841) (leaf 135805726941411)) (leaf 68725718491165))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 103915728511021)) (leaf 111610833232003)) (.fork (leaf 53332287348809) (leaf 470624609051))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 467671458581)) (leaf 4522421)) (.fork (.fork (leaf 120407060602907) (leaf 135804250415303)) (leaf 4391281))) (.fork (.fork (.fork (leaf 4276597) (leaf 443375084243)) (leaf 110512261111943)) (.fork (leaf 464449839883) (leaf 66526963769431)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 53331750363153)) (leaf 44535388905541)) (.fork (.fork (leaf 34636696870935) (leaf 85218258296859)) (leaf 66526963769417))) (.fork (.fork (.fork (leaf 52228882915343) (leaf 4366867)) (leaf 123709890928845)) (.fork (leaf 4555177) (leaf 26941055115281))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩,(incC true 16 32 5 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 123] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 0 2 (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 226)) (leaf 86322065793051)) (.fork (.fork (leaf 31339772813353) (leaf 4473303)) (leaf 4301323))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 40266702889)) (leaf 46843117578)) (.fork (leaf 1005271995260933923337441165334) (leaf 136903762043081)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 135805324288227)) (leaf 1015176725534081272640691126410)) (.fork (.fork (leaf 141304358985951) (leaf 132507057823917)) (leaf 130307497681093))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 141304224686305)) (leaf 129207851311203)) (.fork (leaf 583) (leaf 95119232573485))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 846815668756404478836625522758)) (leaf 96217938911367)) (.fork (.fork (leaf 51407077454) (leaf 120406926254107)) (leaf 96218610196615))) (.fork (.fork (.fork (leaf 4489723) (leaf 970595771292620742025836265480)) (leaf 2431034422976244434814670925645829369170640906)) (.fork (leaf 68727597867061) (leaf 134702322573365)))) (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 95118293082253)) (leaf 45501833335)) (.fork (.fork (leaf 70926889607261) (leaf 56924943)) (leaf 43432789794823))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 4563499)) (leaf 727958917284696619459446849542)) (.fork (leaf 1163737994057491022556762914902) (leaf 1124119076801887445271303995462))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 98] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩,(carry (leavePort h 12 (sub (by decide)) [14, 15, 9, 5, 29, 45, 78, 79, 73, 69, 93, 109] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 141300197744801)) (leaf 57449295)) (.fork (.fork (leaf 4588021) (leaf 4505991)) (leaf 87421577486363))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 4358523)) (leaf 106114751766673)) (.fork (leaf 124805644050563) (leaf 100615582834823)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 127008962797667)) (leaf 123705863938193)) (.fork (.fork (leaf 113811198697607) (leaf 1228113899115955198962762645616)) (leaf 55024167))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 625)) (leaf 52231030431771)) (.fork (leaf 136901614297269) (leaf 463107498759))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 679)) (leaf 66526426767385)) (.fork (.fork (leaf 54663675) (leaf 123705863938201)) (leaf 4243739))) (.fork (.fork (.fork (leaf 4292893) (leaf 4522453)) (leaf 4456879)) (.fork (leaf 58384693) (leaf 106115288703145)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 119311441666247)) (leaf 35736342749201)) (.fork (.fork (leaf 137997233119323) (leaf 4309327)) (leaf 124805778268291))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 649)) (leaf 85218258313243)) (.fork (leaf 101716973494325) (leaf 62127843418185))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 96 [95, 80, 128] (by decide)) (by decide +kernel))⟩,(monoC true 26 8 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 452637237995)) (leaf 141303956300021)) (.fork (.fork (leaf 132503030849709) (leaf 4260135)) (leaf 55433817))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 66526963769429)) (leaf 121510330736837)) (.fork (leaf 132503030833297) (leaf 133)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 141303956250849)) (leaf 137997233119347)) (.fork (.fork (leaf 4587981) (leaf 732911281978543932467369508872)) (leaf 4473223))) (.fork (.fork (.fork (leaf 43756789853) (leaf 2163392811492445440261135065858036871672676356)) (leaf 95115071070253)) (.fork (leaf 46734143692805) (leaf 84122371432583))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 42951385169)) (leaf 141304358985975)) (.fork (.fork (leaf 92918464454791) (leaf 737863646672391243276268879882)) (leaf 43488321625))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 4211019)) (leaf 70927023743073)) (.fork (leaf 138004481728715) (leaf 4424081)))) (.fork (.fork (.fork (.fork (leaf 53332555800661) (leaf 78624276406403)) (leaf 58006419)) (.fork (.fork (leaf 53330676293663) (leaf 4473257)) (leaf 136903761928345))) (.fork (.fork (.fork (leaf 40132468775) (leaf 137996964618331)) (leaf 807196751205625974773244248070)) (.fork (leaf 141302345244833) (leaf 440556167885))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 51, 3, 99] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 17044242358287)) (leaf 437603017411)) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 4440501)) (leaf 89620063739907))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 841863304062557166928214507588)) (leaf 114912455172233)) (.fork (leaf 443643552467) (leaf 141304224768245)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 29139004497941)) (leaf 4505993)) (.fork (.fork (leaf 461496689413) (leaf 437468783299)) (leaf 132507191861423))) (.fork (.fork (.fork (leaf 119310502109321) (leaf 43435608825863)) (leaf 861672762837928402911926845468)) (.fork (leaf 70926621089897) (leaf 89619526868995))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 136905775325399)) (leaf 35736342732817)) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 66524279119897)) (leaf 851768033450220264447797690392))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 57990033)) (leaf 822024830477183337389646970892)) (.fork (leaf 129207986053219) (leaf 4227433)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 131403384971407)) (leaf 53332690001951)) (.fork (.fork (leaf 99515801968661) (leaf 871577492225609516479219892256)) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 4538779) (leaf 15971647750865510403)) (leaf 112707257376845)) (.fork (leaf 47830836371463) (leaf 56335047))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩,(incC true 4 8 4 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 68] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 3, 43] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 124808731320451)) (leaf 792339658304644129070137081888)) (.fork (.fork (leaf 921101138278652443468940214356) (leaf 106115557138605)) (leaf 4407803))) (.fork (.fork (.fork (leaf 846815668756404478836625522710) (leaf 911196409186092210183895384112)) (leaf 58384685)) (.fork (leaf 439213826761) (leaf 4571545)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 67627683438643)) (leaf 129208120270947)) (.fork (.fork (leaf 4522423) (leaf 140200551833759)) (leaf 4424117))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 16084304263614980227)) (leaf 1049843277800734667185996464168)) (.fork (leaf 56908557) (leaf 55417431))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 118210990497927)) (leaf 99517413531813)) (.fork (.fork (leaf 42334217707533) (leaf 4309347)) (leaf 4325657))) (.fork (.fork (.fork (leaf 4588005) (leaf 97318390276241)) (leaf 931005867666333555936184696888)) (.fork (leaf 141303956250817) (leaf 121506840682651)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 1030033819615609698665949691936)) (leaf 1143928535060736335292688089166)) (.fork (.fork (leaf 14844279480323) (leaf 95115071037483)) (leaf 4424141))) (.fork (.fork (.fork (leaf 49796268086) (leaf 56875785)) (leaf 473980461859)) (.fork (leaf 136905372803273) (leaf 55810695))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 42, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(monoC true 15 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 132506252353681)) (leaf 123709622493385)) (.fork (.fork (leaf 53017886822) (leaf 88521357615247)) (leaf 792339655980340863884071403552))) (.fork (.fork (.fork (leaf 460020114175) (leaf 4588003)) (leaf 4325661)) (.fork (leaf 135804653084887) (leaf 130305886822477)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 72019286777859)) (leaf 99509627953173)) (.fork (.fork (leaf 44535388905489) (leaf 141303419248833)) (leaf 172))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 130306155323469)) (leaf 56892171)) (.fork (leaf 4211023) (leaf 4456929))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 136905775440055)) (leaf 812149115899509316028228730888)) (.fork (.fork (leaf 130303739125805) (leaf 4465183)) (leaf 106115691372703))) (.fork (.fork (.fork (leaf 4260137) (leaf 55630449)) (leaf 138004616012003)) (.fork (leaf 52212482138) (leaf 112711552966797)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 55974555)) (leaf 66526426865737)) (.fork (.fork (leaf 44) (leaf 585)) (leaf 693292364427729395758477246472))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 123708011454617)) (leaf 871577492225609516479488393296)) (.fork (leaf 70926084153425) (leaf 96218744414351))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [52, 64, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 432904823479)) (leaf 940910596906454227163330347068)) (.fork (.fork (leaf 107211712913411) (leaf 58039191)) (leaf 110510650499207))) (.fork (.fork (.fork (leaf 42817151055) (leaf 136904835670185)) (leaf 454248047345)) (.fork (leaf 136904298930329) (leaf 931005867666333557036501631032)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 673482904471784551806394269704)) (leaf 95111849811981)) (.fork (.fork (leaf 57662313) (leaf 7129)) (leaf 112705109794829))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 53331750395921)) (leaf 4555235)) (.fork (leaf 4497955) (leaf 57252663))))) (.fork (.fork (.fork (.fork (.fork (leaf 121510599237829) (leaf 123708011454623)) (leaf 54494462076)) (.fork (.fork (leaf 469013799703) (leaf 58384705)) (leaf 136905641074869))) (.fork (.fork (.fork (leaf 67627952005219) (leaf 4227369)) (leaf 55958169)) (.fork (leaf 931005867408065628105368862776) (leaf 4456873)))) (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 466060649233)) (leaf 69827243532351)) (.fork (leaf 4374789) (leaf 56711925))) (.fork (.fork (.fork (leaf 57056031) (leaf 72018481422339)) (leaf 970605442699177659059233914888)) (.fork (leaf 69827243729007) (leaf 139104933028021))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(incC true 1 2 2 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 27 10 (by decide)),(limitC h true)⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 25 50 7 (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 99513654517813)) (leaf 35737953558581)) (.fork (.fork (leaf 136905372803241) (leaf 117110136348821)) (leaf 67626341195803))) (.fork (.fork (.fork (leaf 109412615250051) (leaf 58384753)) (leaf 639)) (.fork (leaf 4325729) (leaf 132505178579089)))) (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 906244044492249402425136169006)) (leaf 645)) (.fork (.fork (leaf 4210971) (leaf 633)) (leaf 4538755))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 4358445)) (leaf 134705544077493)) (.fork (leaf 70927023611969) (leaf 1267728283084220669928156954752))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 48933972287513)) (leaf 139103053652125)) (.fork (.fork (leaf 4374801) (leaf 66528037642313)) (leaf 39033669476355))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 140204444672215)) (leaf 53330676293649)) (.fork (leaf 4243811) (leaf 70926889590897)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 127004935774343)) (leaf 98416693764227)) (.fork (.fork (leaf 4440475) (leaf 4342031)) (leaf 4456919))) (.fork (.fork (.fork (leaf 112707257344075) (leaf 53332287348821)) (leaf 18144022437905)) (.fork (leaf 140204713140347) (leaf 120406925860891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 51, 63, 23, 119] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 54, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 4473299)) (leaf 4309265)) (.fork (.fork (leaf 970605443289473469417939566600) (leaf 812149115899509319876720754696)) (leaf 72018749874179))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 52642485)) (leaf 4276521)) (.fork (leaf 31339638497305) (leaf 4276553)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 92919001391241)) (leaf 46732801122309)) (.fork (.fork (leaf 132506789404841) (leaf 56515293)) (leaf 452771472107))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 136903762043093)) (leaf 95111044505643)) (.fork (leaf 83022322917507) (leaf 4260119))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 945862961526514563876414799934)) (leaf 4407759)) (.fork (.fork (leaf 4473317) (leaf 29139004465157)) (leaf 141304358985919))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 4489713)) (leaf 445254361817)) (.fork (leaf 4506031) (leaf 134702322065461)))) (.fork (.fork (.fork (.fork (leaf 125909316427875) (leaf 30239321546759)) (leaf 87420906365063)) (.fork (.fork (leaf 50601672770) (leaf 4407779)) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 47832447049751) (leaf 112706183602251)) (leaf 140204444672231)) (.fork (leaf 85214231748619) (leaf 54628696190))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(incC true 14 28 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 114909770817673)) (leaf 1267728283084202655529647472768)) (.fork (.fork (leaf 846815668756404478286534066198) (leaf 35736342732825)) (leaf 14844816416771))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 124807791796355)) (leaf 136904298930377)) (.fork (leaf 4235779) (leaf 110512261177481)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 132506252353741)) (leaf 4407731)) (.fork (.fork (leaf 4489679) (leaf 4571567)) (leaf 1247920940039705221737177612408))) (.fork (.fork (.fork (leaf 54352341) (leaf 53221707)) (leaf 131407143362735)) (.fork (leaf 112711552868493) (leaf 734096635537178628))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 54155709)) (leaf 35737416605737)) (.fork (.fork (leaf 136905775554777) (leaf 53332555702301)) (leaf 56351433))) (.fork (.fork (.fork (leaf 4563499) (leaf 127008828350631)) (leaf 4342043)) (.fork (leaf 4588027) (leaf 44025258081)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 16084238292916330507)) (leaf 57088803)) (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 473711993635)) (leaf 4522493))) (.fork (.fork (.fork (leaf 4374827) (leaf 827006209981051255601953849414)) (leaf 56138415)) (.fork (leaf 4276533) (leaf 125906229502117))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 104] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(monoC true 3 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 123709890863261)) (leaf 103915460059181)) (.fork (.fork (leaf 1267728283084220674326203465856) (leaf 140204310323383)) (leaf 41877512257))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 70926621089889)) (leaf 131407277777123)) (.fork (leaf 4522497) (leaf 54483429)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 138004750229731)) (leaf 1247920940039705215139034103928)) (.fork (.fork (leaf 136905641205941) (leaf 4555255)) (leaf 18143888220177))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 445120127705)) (leaf 4325755)) (.fork (leaf 55073325) (leaf 53328528777233))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 1138976170883411369896697168012)) (leaf 127008023044231)) (.fork (.fork (leaf 53330676293661) (leaf 137997098901595)) (leaf 440690401997))) (.fork (.fork (.fork (leaf 435992208065) (leaf 14844950634499)) (leaf 891386950410734484999266664488)) (.fork (leaf 105015642808479) (leaf 139105066262651)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 140203773255855)) (leaf 4440573)) (.fork (leaf 112707257344069) (leaf 18144022454295))) (.fork (.fork (.fork (leaf 112706183635021) (leaf 1049843277800703140339202981928)) (leaf 1084509830362490931463398277174)) (.fork (leaf 1059748007188411278803332268172) (leaf 4538829))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [107, 115, 67] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 20, 116] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 54, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30238650327047) (leaf 112705109844037)) (leaf 68727329169461)) (.fork (.fork (leaf 35738356211743) (leaf 34638307581975)) (leaf 1129071441495734758279361364040))) (.fork (.fork (.fork (leaf 467537224469) (leaf 95110776004621)) (leaf 4530727)) (.fork (leaf 44535523123217) (leaf 70927023825007)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 4211043)) (leaf 29140078370853)) (.fork (.fork (leaf 106115691372719) (leaf 66528305913909)) (leaf 48185458718))) (.fork (.fork (.fork (leaf 4456857) (leaf 454113813233)) (leaf 99513654485013)) (.fork (leaf 132506789388457) (leaf 817101480593356630685620125706))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 85218258280459)) (leaf 122606352326811)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 53762445)) (leaf 35737416605713))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 4489645)) (leaf 469282267927)) (.fork (leaf 123709085556881) (leaf 88520954929289)))) (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 70927023743041)) (leaf 965653078595662189055595044870)) (.fork (.fork (leaf 127008828317795) (leaf 33538661785629)) (leaf 681))) (.fork (.fork (.fork (leaf 48453926946) (leaf 44535522664463)) (leaf 53332287332425)) (.fork (leaf 4473315) (leaf 54319569))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 3, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 11] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 128108474425541)) (leaf 54532587)) (.fork (.fork (leaf 88521357598865) (leaf 46173003905)) (leaf 4268551))) (.fork (.fork (.fork (leaf 69827243663423) (leaf 57072417)) (leaf 4522491)) (.fork (leaf 88521223381137) (leaf 4227345)))) (.fork (.fork (.fork (.fork (leaf 70926621122665) (leaf 4489647)) (leaf 4210987)) (.fork (.fork (leaf 4571529) (leaf 4407695)) (leaf 5021748))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 461630923525)) (leaf 841863303177095435342177665044)) (.fork (leaf 4424129) (leaf 4555189))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 455858856691)) (leaf 4301323)) (.fork (.fork (leaf 623) (leaf 125909316690019)) (leaf 136904835915977))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 107212249784323)) (leaf 58383297)) (.fork (leaf 18143888236565) (leaf 4456897)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 39058595863)) (leaf 136905775440087)) (.fork (.fork (leaf 53332689936415) (leaf 841863304062557166928214392852)) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 4538769) (leaf 55040553)) (leaf 4440493)) (.fork (leaf 871577492225609516479488393248) (leaf 43354087511))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩,(monoC true 10 6 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 1247918824308831417896466317432)) (leaf 1129071441495703231432567619656)) (.fork (.fork (leaf 55614063) (leaf 53332287234073)) (leaf 54680061))) (.fork (.fork (.fork (leaf 673) (leaf 55237185)) (leaf 45631544647683)) (.fork (leaf 127007083520135) (leaf 4555183)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 1158785629216065251710269030484)) (leaf 4587977)) (.fork (.fork (leaf 58203051) (leaf 89619258433539)) (leaf 18144022437911))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 469148033815)) (leaf 1109271653573455062324326301760)) (.fork (leaf 473577759523) (leaf 136905775554793))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 475188568873)) (leaf 139100905971885)) (.fork (.fork (leaf 4292909) (leaf 4506057)) (leaf 4506063))) (.fork (.fork (.fork (leaf 136905775456473) (leaf 1084509830141125496230477217846)) (leaf 673482905652376172523805573128)) (.fork (leaf 437334549187) (leaf 1030033819615609698666218192928)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 101717107974297)) (leaf 56171187)) (.fork (.fork (leaf 95115071037453) (leaf 109410601984131)) (leaf 4506087))) (.fork (.fork (.fork (leaf 4571561) (leaf 577)) (leaf 69823350956087)) (.fork (leaf 48934106505241) (leaf 122609976631495))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 911196409186092210184164016176)) (leaf 55401045)) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 4211031)) (leaf 35736342700049))) (.fork (.fork (.fork (leaf 88520954880137) (leaf 56154801)) (leaf 629)) (.fork (leaf 4456905) (leaf 127005875364007)))) (.fork (.fork (.fork (.fork (leaf 4588007) (leaf 123709085573325)) (leaf 70926889607285)) (.fork (.fork (leaf 99509896388629) (leaf 53332287348761)) (leaf 467805692693))) (.fork (.fork (.fork (leaf 38790127635) (leaf 127005338443943)) (leaf 452368769771)) (.fork (leaf 58384761) (leaf 1064700371882249584611865968686))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 123709622395033)) (leaf 4407703)) (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 1158785629363652716749034913876)) (leaf 472369652513))) (.fork (.fork (.fork (leaf 39034206347267) (leaf 141303956299993)) (leaf 101717107974313)) (.fork (leaf 100617059360903) (leaf 4391245)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 451026428647)) (leaf 127008023060679)) (.fork (leaf 141304358969569) (leaf 4276579))) (.fork (.fork (.fork (leaf 66526426882073) (leaf 97318389293101)) (leaf 4456945)) (.fork (leaf 807196751205662006868798095366) (leaf 472235418401))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩,(monoC true 15 4 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 38521659407)) (leaf 635)) (.fork (.fork (leaf 57729796874309) (leaf 125908377215173)) (leaf 106114751766697))) (.fork (.fork (.fork (leaf 123709890928797) (leaf 1049828770395719859609753681960)) (leaf 1084509830362490931464203714614)) (.fork (leaf 56187573) (leaf 114909770817679)))) (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 4424137)) (leaf 70925010313305)) (.fork (.fork (leaf 62125695672361) (leaf 118207768879239)) (leaf 38655893521))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 4440571)) (leaf 53942691)) (.fork (leaf 140204578824383) (leaf 97318524526737))))) (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 4342021)) (leaf 615)) (.fork (.fork (leaf 56548065) (leaf 693292363247137775041065943048)) (leaf 57269049))) (.fork (.fork (.fork (leaf 4506097) (leaf 1143928535577249675704961974350)) (leaf 436126442177)) (.fork (leaf 29138736029701) (leaf 140204578693311)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 4456951)) (leaf 134705812644067)) (.fork (.fork (leaf 140203907735727) (leaf 136904835899561)) (leaf 141304358969537))) (.fork (.fork (.fork (leaf 4440523) (leaf 105015105904783)) (leaf 91819355463811)) (.fork (leaf 841863304062539150880236142612) (leaf 4587991))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 52] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 104] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 64] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1163737994057486516208356474966) (leaf 140204578791547)) (leaf 56531679)) (.fork (.fork (leaf 140202833862871) (leaf 86322064891931)) (leaf 58384669))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 109411541508227)) (leaf 4260161)) (.fork (leaf 641) (leaf 80823165411331)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 42280214599)) (leaf 464718308107)) (.fork (.fork (leaf 4276505) (leaf 87421711769627)) (leaf 117110136316053))) (.fork (.fork (.fork (leaf 118211661586583) (leaf 62126769446957)) (leaf 55056939)) (.fork (leaf 101716972740661) (leaf 4243757))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 4465183)) (leaf 54303183)) (.fork (.fork (leaf 47834058006599) (leaf 464584073995)) (leaf 476799378221))) (.fork (.fork (.fork (leaf 4374829) (leaf 438945358537)) (leaf 985462536780692576485103419406)) (.fork (leaf 1228113899115946189564484649072) (leaf 39192829977)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 441898509007)) (leaf 69823350956063)) (.fork (.fork (leaf 117111747322053) (leaf 4489665)) (leaf 43085619283))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 34636696870927)) (leaf 53331750412365)) (.fork (leaf 70926889525345) (leaf 66527500509225))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩,(monoC true 21 7 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 99, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 47782756376)) (leaf 106114751783085)) (.fork (.fork (leaf 4424109) (leaf 53025075)) (leaf 463241732871))) (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 688339999733990172990103502854)) (leaf 53332555767885)) (.fork (leaf 58022805) (leaf 42414448713)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 54712833)) (leaf 57645927)) (.fork (.fork (leaf 444985893593) (leaf 57432909)) (leaf 4309291))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 92919001325703)) (leaf 112705109843981)) (.fork (leaf 655) (leaf 4342033))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 96216999387271)) (leaf 141304358772929)) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 57629541)) (leaf 114912455598217))) (.fork (.fork (.fork (leaf 4227393) (leaf 53286355050)) (leaf 141304224555201)) (.fork (leaf 130303739076653) (leaf 871577492225609515379708264480)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 891386950410734484999266664520)) (leaf 911196408632676376074215096368)) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 1030033818471898054197563752480)) (leaf 475322802985))) (.fork (.fork (.fork (leaf 450892194535) (leaf 85221748859011)) (leaf 132506789159081)) (.fork (leaf 593) (leaf 1242968575345848894931856703606))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(incC true 21 42 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(incC true 9 19 4 (by decide +kernel)),(monoC true 26 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 6, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 68] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 36, 116] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)) (by decide +kernel))⟩,(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 134702322327605)) (leaf 72019286728707)) (.fork (.fork (leaf 67626206978075) (leaf 53331750412305)) (leaf 24740957888517))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 1163730740281207899548793618518)) (leaf 51944013910)) (.fork (leaf 53332555767837) (leaf 131405532487823)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 136904298930391)) (leaf 48934106603603)) (.fork (.fork (leaf 827006209980988204657079271438) (leaf 931005867666333557036501762104)) (leaf 53002939))) (.fork (.fork (.fork (leaf 4407775) (leaf 4260159)) (leaf 1153833264669796396540917596242)) (.fork (leaf 123709085196433) (leaf 53188935))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 66524816023605)) (leaf 4227353)) (.fork (.fork (leaf 53205321) (leaf 132506252353737)) (leaf 85221614641283))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 87421577420827)) (leaf 85214231765019)) (.fork (leaf 4538777) (leaf 451160662759)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 51132727140421)) (leaf 4555181)) (.fork (.fork (leaf 911196409186092210184164016208) (leaf 58384767)) (leaf 4440451))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 1247920940039705221737177874552)) (leaf 455590388467)) (.fork (leaf 473846227747) (leaf 29140078338053))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(incC true 2 4 1 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 1134023806189564056888371396682)) (leaf 121509793341517)) (.fork (.fork (leaf 44964896879) (leaf 5021876)) (leaf 4227357))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 139105067032699)) (leaf 439079592649)) (.fork (leaf 1143928535577249675705230868558) (leaf 1158778375661147563935220793428)))) (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 4456895)) (leaf 53778831)) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 112713163448397)) (leaf 4489627))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 4555237)) (leaf 579)) (.fork (leaf 16079734143533146123) (leaf 1129071441200555326253214793800))))) (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 70926084087873)) (leaf 114912724033613)) (.fork (.fork (leaf 7194383321030331514884) (leaf 4456841)) (leaf 141304224751809))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 76424849481731)) (leaf 122608365592731)) (.fork (leaf 4358441) (leaf 136904835899593)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 48934106603545)) (leaf 139103322218701)) (.fork (.fork (leaf 48051224604) (leaf 657)) (leaf 4342113))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 136904835915945)) (leaf 4227333)) (.fork (leaf 4555201) (leaf 5014111))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 70, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [8] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119307817394327) (leaf 50467438656)) (leaf 4424161)) (.fork (.fork (leaf 4424177) (leaf 4366867)) (leaf 4309293))) (.fork (.fork (.fork (leaf 4538837) (leaf 112705378295821)) (leaf 130304007577645)) (.fork (leaf 4588017) (leaf 56498907)))) (.fork (.fork (.fork (.fork (leaf 4276519) (leaf 53332555735117)) (leaf 54876693)) (.fork (.fork (leaf 647) (leaf 1105924)) (leaf 69825498701855))) (.fork (.fork (.fork (leaf 4571543) (leaf 53332287299657)) (leaf 250)) (.fork (leaf 30238247673863) (leaf 24740957921293))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 53689057392)) (leaf 58186665)) (.fork (.fork (leaf 4571573) (leaf 47380054034)) (leaf 15976151900248694787))) (.fork (.fork (.fork (leaf 55450203) (leaf 119311307448473)) (leaf 4407799)) (.fork (leaf 76425118900227) (leaf 466194883345)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 57809787)) (leaf 70926621139049)) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 140204577906811)) (leaf 106113677893785))) (.fork (.fork (.fork (leaf 4506083) (leaf 46734412161093)) (leaf 74225826193411)) (.fork (leaf 101716973658265) (leaf 4473271))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 108] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 4211027)) (leaf 80823433846787)) (.fork (.fork (leaf 135805190037703) (leaf 1064700371882249584611597336622)) (leaf 4522465))) (.fork (.fork (.fork (leaf 26940249612303) (leaf 85222151577731)) (leaf 120407194820635)) (.fork (leaf 693292364427837485998026178580) (leaf 1228113899115955196763739390064)))) (.fork (.fork (.fork (.fork (leaf 141303956250857) (leaf 4555259)) (leaf 52229017165851)) (.fork (.fork (leaf 100617059377319) (leaf 99517815234611)) (leaf 742796666782183246296282071052))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 67627817787491)) (leaf 30238650343447)) (.fork (leaf 1030033819615609698666218127392) (leaf 732911281978507899821858521096))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 4571553)) (leaf 4424169)) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 18144022454287)) (leaf 54335955))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 43431850270727)) (leaf 461765157637)) (.fork (leaf 631) (leaf 442032743119)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 4260111)) (leaf 70926620958785)) (.fork (.fork (leaf 140204578660475) (leaf 138003542139035)) (leaf 4211015))) (.fork (.fork (.fork (leaf 122) (leaf 4571571)) (leaf 671)) (.fork (leaf 1223161534459014884902752075886) (leaf 141304358985967))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 24] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 53328528793617)) (leaf 4424165)) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 4268551)) (leaf 435857973953))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 88520954912905)) (leaf 135802505322675)) (.fork (leaf 4432411) (leaf 62128917192721)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 2698708711537573147103288501221146424141955106)) (leaf 4440531)) (.fork (.fork (leaf 575) (leaf 11545744547843)) (leaf 88521357615255))) (.fork (.fork (.fork (leaf 123708011454609) (leaf 1242968575382764907675556167798)) (leaf 4571537)) (.fork (leaf 4424105) (leaf 12645390409731))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 132504104607917)) (leaf 136905372803303)) (.fork (.fork (leaf 21441483431939) (leaf 141304224768237)) (leaf 123705863905425))) (.fork (.fork (.fork (leaf 57285435) (leaf 123709085556937)) (leaf 4210959)) (.fork (leaf 62127843385361) (leaf 58384765)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 47830836387863)) (leaf 693292364427837485998026178568)) (.fork (leaf 66526426865689) (leaf 46732801155093))) (.fork (.fork (.fork (leaf 643768717489364360317315907589) (leaf 97318390292525)) (leaf 53582199)) (.fork (leaf 52883652708) (leaf 123708011454621))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 123] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (leavePort h 48 (sub (by decide)) [50, 51, 53, 57, 33, 17, 114, 115, 117, 121, 97, 81] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 10] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 91, 59] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 4505987)) (leaf 123710025162959)) (.fork (.fork (leaf 136901614280873) (leaf 23641312026627)) (leaf 136903762026697))) (.fork (.fork (.fork (leaf 52828443) (leaf 26)) (leaf 35737953542169)) (.fork (leaf 45636067449) (leaf 58384695)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 56695539)) (leaf 1183547452611514839355532492894)) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 110512261243017)) (leaf 52228882915351))) (.fork (.fork (.fork (leaf 4325659) (leaf 114912724066501)) (leaf 1030033819615609697566438064160)) (.fork (leaf 85214097530891) (leaf 136904298930389))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 141304358969585)) (leaf 434515632827)) (.fork (.fork (leaf 1104319288916514748262704726078) (leaf 643)) (leaf 1064700371882249584611865968782))) (.fork (.fork (.fork (leaf 470893077275) (leaf 4489633)) (leaf 67627683438675)) (.fork (leaf 4325697) (leaf 4407751)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 478275953455)) (leaf 55253571)) (.fork (.fork (leaf 464852542219) (leaf 106115288703129)) (leaf 698225385127853240133640929290))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 70927023808609)) (leaf 911196409186092209084383756336)) (.fork (leaf 95111849844781) (leaf 812149115899473287231209766920))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 1 1 (by decide)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(monoC true 22 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103, 127, 79, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩,(incC true 2 4 3 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨⟨(incC true 22 44 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 70926889607277)) (leaf 80814775779332)) (.fork (.fork (leaf 53565813) (leaf 1208304440598833875863278780520)) (leaf 97318390243373))) (.fork (.fork (.fork (leaf 4522401) (leaf 35736342749209)) (leaf 114912724066449)) (.fork (leaf 128106594902153) (leaf 138004481728683)))) (.fork (.fork (.fork (.fork (leaf 787387293610796814962434359326) (leaf 53385567)) (leaf 4391267)) (.fork (.fork (leaf 457201197817) (leaf 4260113)) (leaf 14844413698051))) (.fork (.fork (.fork (leaf 1124119076801887445821395845190) (leaf 4292891)) (leaf 4456953)) (.fork (leaf 88521223397517) (leaf 4440549))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 693292364427837482149534138376)) (leaf 53331750395977)) (.fork (.fork (leaf 453979579121) (leaf 4571583)) (leaf 70927023808625))) (.fork (.fork (.fork (leaf 51809779796) (leaf 123705863954585)) (leaf 114912858317001)) (.fork (leaf 4227417) (leaf 91818415939715)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 1238016210762704572061983604852)) (leaf 443509318355)) (.fork (.fork (leaf 99516339658901) (leaf 4456849)) (leaf 53746059))) (.fork (.fork (.fork (leaf 4571585) (leaf 4522395)) (leaf 4456865)) (.fork (leaf 4358505) (leaf 132506789404873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩,(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 17 35 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292957) (leaf 54893079)) (leaf 4243763)) (.fork (.fork (leaf 4440533) (leaf 112707257475149)) (leaf 46440415236))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 50064736314)) (leaf 955748349207967563039883952259)) (.fork (leaf 4489725) (leaf 53401953)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 137997233135739)) (leaf 68725718556749)) (.fork (.fork (leaf 70926621024345) (leaf 4276569)) (leaf 58384727))) (.fork (.fork (.fork (leaf 4587983) (leaf 53328528744465)) (leaf 4571547)) (.fork (leaf 53959077) (leaf 792339658304644129070137147424))))) (.fork (.fork (.fork (.fork (.fork (leaf 15944730714125) (leaf 1143923699357457876775989264462)) (leaf 68726792233005)) (.fork (.fork (leaf 58384665) (leaf 99509896421429)) (leaf 673482905652448238364382052360))) (.fork (.fork (.fork (leaf 54696447) (leaf 118209782145159)) (leaf 66527500640329)) (.fork (leaf 1158785629363652716749034520660) (leaf 35738221977645)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 132506789388489)) (leaf 4309253)) (.fork (.fork (leaf 58384725) (leaf 103916265447477)) (leaf 4235779))) (.fork (.fork (.fork (leaf 4424185) (leaf 139104664461493)) (leaf 136901614280857)) (.fork (leaf 138003407855771) (leaf 476665144109))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 2 (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [64, 52, 44] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(endC h 42 true (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 6] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 11 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 4407687)) (leaf 138004481663099)) (.fork (.fork (leaf 123709622493337) (leaf 124806046703747)) (leaf 767577834835439091427274276886))) (.fork (.fork (.fork (leaf 455724622579) (leaf 57730333745221)) (leaf 87421443301511)) (.fork (leaf 99509359501333) (leaf 114912858316945)))) (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 4522393)) (leaf 98)) (.fork (.fork (leaf 106113677861009) (leaf 127005338427527)) (leaf 4227441))) (.fork (.fork (.fork (leaf 53926305) (leaf 4538831)) (leaf 4596271)) (.fork (leaf 935920755438411884356153589818) (leaf 4334095))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 4555249)) (leaf 62129453998121)) (.fork (.fork (leaf 105014032031895) (leaf 836910939368709853920291733522)) (leaf 827006209390692394298373619726))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 46574649350)) (leaf 136905372803301)) (.fork (leaf 132505178595533) (leaf 4522489)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 88521223397525)) (leaf 4587989)) (.fork (leaf 57105189) (leaf 4473289))) (.fork (.fork (.fork (leaf 4407791) (leaf 58384737)) (leaf 31339772813337)) (.fork (leaf 4424149) (leaf 827006209981051255601953849358))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 52] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 4407707)) (leaf 1228113899115955198964373258352)) (.fork (.fork (leaf 44535523156041) (leaf 121510330736797)) (leaf 139104127393965))) (.fork (.fork (.fork (leaf 4276485) (leaf 119311441764563)) (leaf 123705863954577)) (.fork (leaf 136905775308983) (leaf 128108608643239)))) (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 4292929)) (leaf 4506061)) (.fork (.fork (leaf 70927023349823) (leaf 4292941)) (leaf 127008828055651))) (.fork (.fork (.fork (leaf 56367819) (leaf 42334217674757)) (leaf 4596271)) (.fork (leaf 4292879) (leaf 139104127590573))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 460154348287)) (leaf 1064700371365736244199323451438)) (.fork (.fork (leaf 4489697) (leaf 4440525)) (leaf 119311441764553))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 1257824460501553204927940493436)) (leaf 39035280089091)) (.fork (leaf 137997098901619) (leaf 55990941)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 85214097530899)) (leaf 52822711)) (.fork (.fork (leaf 4292907) (leaf 53975463)) (leaf 4210983))) (.fork (.fork (.fork (leaf 129207851573347) (leaf 4571575)) (leaf 70926889394241)) (.fork (leaf 4506001) (leaf 4456911))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 116008879808643)) (leaf 732911281978543928618877485064)) (.fork (.fork (leaf 57465681) (leaf 443777786579)) (leaf 4506085))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 4243717)) (leaf 1158785629363639204299945443412)) (.fork (leaf 57613155) (leaf 140200551833775)))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 70926620958809)) (leaf 132505178546321)) (.fork (.fork (leaf 53795217) (leaf 54499815)) (leaf 139103053717709))) (.fork (.fork (.fork (leaf 70925010280529) (leaf 673482905652448238364382052364)) (leaf 139105067163771)) (.fork (leaf 48856629288) (leaf 41743278143))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 1084492905179650891422031331382)) (leaf 105015105904807)) (.fork (.fork (leaf 767577834835412069279418597398) (leaf 54843921)) (leaf 55827081))) (.fork (.fork (.fork (leaf 42145980485) (leaf 4243741)) (leaf 140204578889919)) (.fork (leaf 4260169) (leaf 1193447346517305449837751713954)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 762606125262424593148619816980)) (leaf 4538785)) (.fork (.fork (leaf 53008689) (leaf 4555257)) (leaf 4555265))) (.fork (.fork (.fork (leaf 134702591025205) (leaf 4358443)) (leaf 4473301)) (.fork (leaf 665) (leaf 1183547452611514839356069363806))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 26 9 (by decide)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 6 5 (by decide)),(monoC true 10 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(monoC true 17 8 (by decide))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 2 1 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 58384719)) (leaf 132507057627309)) (.fork (.fork (leaf 17043571204103) (leaf 141304358904033)) (leaf 732911280207620468745741565960))) (.fork (.fork (.fork (leaf 54139323) (leaf 53332690001999)) (leaf 4407743)) (.fork (leaf 53823291506) (leaf 757673105447744466510940487698)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 48930482233367)) (leaf 132507192058031)) (.fork (.fork (leaf 4334095) (leaf 1129071441495734758279226654792)) (leaf 125907840344261))) (.fork (.fork (.fork (leaf 476933612333) (leaf 21442020302851)) (leaf 42336097181701)) (.fork (leaf 99517816021045) (leaf 58384657))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 4571565)) (leaf 5014110)) (.fork (.fork (leaf 4276503) (leaf 4211055)) (leaf 62128917192781))) (.fork (.fork (.fork (leaf 58384681) (leaf 66524279136309)) (leaf 140200686117039)) (.fork (leaf 121509793800269) (leaf 57826173)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 43891023967)) (leaf 4260193)) (.fork (.fork (leaf 4522451) (leaf 112705378295877)) (leaf 55777923))) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 99509359386645)) (leaf 54122937)) (.fork (leaf 4432411) (leaf 4260121))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(monoC true 8 3 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 112706183602245)) (leaf 24740152582149)) (.fork (.fork (leaf 130307497500845) (leaf 4555261)) (leaf 121510062301261))) (.fork (.fork (.fork (leaf 53598585) (leaf 45099130993)) (leaf 4210999)) (.fork (leaf 120406926319643) (leaf 478410187567)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 931005867666333557035696324664)) (leaf 124808194449539)) (.fork (.fork (leaf 4530727) (leaf 70926889590881)) (leaf 1064700371882245078263190896686))) (.fork (.fork (.fork (leaf 4571523) (leaf 58219437)) (leaf 599)) (.fork (leaf 130) (leaf 141304224751857))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 4407683)) (leaf 457066963705)) (.fork (.fork (leaf 851768033450251791294590943256) (leaf 70927023824991)) (leaf 4522419))) (.fork (.fork (.fork (leaf 4407727) (leaf 72019286745091)) (leaf 653)) (.fork (leaf 58399683) (leaf 1228113899115955198964373520496)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 95110776053797)) (leaf 4407783)) (.fork (leaf 4407767) (leaf 47245819920))) (.fork (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 4587987)) (leaf 106113677910169)) (.fork (leaf 100615985488007) (leaf 4440499))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x331449281071072021c4bb8afb0a4133fe67d8cf519fe160c52685fb11c6032466b8a8904e6021c66f852116562ffc1654cdf8dce160c52685fb0192238c66f4cff99ea33ec471858301922cbc59a8cfd85962fec3464cfb8dce33d61138cf9914e09cc5098cf719f22bdc57d8cf499f333e417787b3114e0d741398a6b010e2f242904cf9820e133c4928cc515ea25dc5e08bc30a4229ac359835d0f6533de57c8afd19eb2aac662897719e720e44924cf186260fcc2494cef8a9a2102676c48b072e047c3e68aaf0c3a039c4f680fd122d33a62458c07180233a2675c92d0c8626744208ce099d32b3c01b867519cf1a3459582ca99cb111c2904ce382f6135435e854d19c30fec631821899bf1a3466b8c0515121484139808699bb09d40334cd99416336266dc6ad19b31f2c22f4cd799ae2cac59982cb17fa29aa66bc68d17f6300c1658b2d14d5335623c8b9f0fc9334e5d08ba519a311e465087e4999f0c7c5d08953194611e2666c21918d6254a665ca39199326fc663cab906fd3316398861699871d0c2d54cc1870616aa65fc56f0b5532f60d085aa997719942d54cb9854216aa65bc7db0b5532d623885aa996700f42d54cb194f616aa657c7090b5532b612d85aa995716ac21b81da995316ac16d81da994f16ac41181da994b16ac48581da994716ac2d781da994316ac1e281da993f183c34c4c9d847e1a6264dc78f0d31326620f8698992f017434c4c9595421a62649c8210e4e16aa648c82106e216aa647c821116a16aa646c8210ab216aa645c9551041322610d8820990f01044104c8595022082641c70f10413206450882098ff14d44104c7d8d42208263dc82d104131e6261882098ef03e44104c758ede2082639c8210b4212da638c821039e12da637c8210d1e12da636c821059a12da635c821095212da634c82101ca12da633c82114da12da632c821069212da631c821112212da630c5ab03e603ba62fc5ab07ae03ba62ec5ab003a03ba62dc5ab15b603ba62cc82110520efa62bc821097e0efa62ac82101ee0efa629c821122a0efa628ca290d31313e1988698989b21ec34c4c4b8a221a62624c1490d31311e4b48698988b180c34c4c4384621a62620c7830d3130fe2098698987b014434c4c3b87ea1a6261cc69900760b6261bc69906a60b6261ac6990a560b62619c69913020b62618c6990c4e0b62617c69904b20b62616c6990f420b62615c699086a0b62614c69913f60b62613c3bf01622082612c3bf146e2082611c3bf0da22082610c3bf0622208260fc54b01dd307613b80ee983711340774c19811603ba60bca1901dd305635d80ee98271da40774c11874e03ba607c8f701dd303625080ee981703bc5308906981303bc19f8906980f03bc28d8906980b03bc4b98906980703bc3088906980303bc120890697ff03bc210890697fb03bc02f890697f703bc551890697f303bc41783be97ef03bc26283be97eb03bc07d83be97e703bc48d83be97e31d6434c4bef872a1a625f6c8e10d312fae1df858101dd2fa61df81b501dd2f9e1df89d301dd2f961df867301dd2f8e08283be97c3248c1df4bdf8b860efa5eec01f077d2f6e56e83be97b31d9c1df4bd7874a0efa5eac8f1077d2f4e1df814f00012f461df896d00012f3e1df860900012f361df823900012f2e1df878900012f261df841b00012f1e1df805500012f161df8a9d00012f0e1df872300012f061df836b00012efe27c81da977b04b40ed4bbb87f2076a5dcca7f03b52ede38681da976b0b840ed4bb3904e076a5d8c4bd03b52ebe0ed8aeb0b552eb60ed87750b552eae1db81da9753076c4f885aa974f076c16885aa974b076c25885aa9747076c53a85aa9743076c1a785aa973f076c44b85aa973b076c45484b69737076c2a384b69733076c0bc84b6972f076c4cd84b6972b115c16c4b938d920b625c8c30105b12e3e12484b6971b076c0a589069717076c30289069713076c1198906970f2b3416c4b8583060b625c1c9a305b12e0632682d896ff0a0c16c4b7d8f820b625bdc45505b12de616c80770d312dde16c89fd0d312dd634d82d896e70b6416e869896e30b6425c869896df0b64486869896db0b642d8869896d70b640f0869896d30b641e3869896cf0b64004869896cb0b64574869896c70b6447f869896c30b642d2869896bf0b64074869896bb123416c4b5b8b22241a5acc1c1120d2d5e4f1890696ab1a1c4834b538582241a5a8c809120d2d3e24d8906969b03644834b4b94b6241a5a4c6f5120d2d1e02b8906968b0db44834b43920e1f140774b41920e025c0774b3f920e288c0774b3d8d8e241a59dc907109a03ba59cc907022e03ba59bc9070ba203ba59ac90707ca03ba599c907004e03ba598c907158203ba597c907070e03ba596c907119e03ba595c9070ae603ba594c9070a3a0002593c90712ea0002592c9070c2a0002591c16d05b12c864c782d8963f18cc16c4b1d84d20b6258dc7ab05b12c6621f82d8962f00045038906962b000435389069627000417489069623153c0004b0f82fa0002586c99f00012c2e3228000961309ec0004b078f760002582cabb00012c0e000894b077d2c0600085eb077d2bfe0008899077d2bf6000897f077d2bee0008625077d2be60008433077d2bde0008075077d2bd600089f9077d) (ReplayFast.packedGroup 6 0x84c61d4e6580fe2a7c73287a69cf710443008ccf0ff939e664783da9cef04341fd4e759bc2134a739c6911ce329bc128873508c63802737caab12ed33366678493045e33342a6884107f631944a94e6d9bd6139c3e68aaf0c3a039c4f680fd0f5208742f98631098e20c41da85a3102e12ac4498157085a01ac0ca865b145e0c2401b875b0916293409f85fb19ae26546728a6b151209cc71482e49cd7059c03e89ad08fe39a649e88d89ccf163c0ee4e6590c60cf2731c3b912c9398628681429c572fbc7154e5f9af6076272ec7ad02aa04aa72dc28d1cb3245c0f4883111f939367268af512ee133c67f84e70f9a2abc30e80e713da03f448b4e57975a10e272ac92916da0bca729cd7d18d2319c1d6876d0676296443f85ed1ade2f945f48c3a9a0733d4681875b14d6300c3464e518b522f6416a4e4f963236bc1bd8b4b83222d2c1454e4d998a24940838cff09ce1f34557861d01ce27b407e89169c9733ec5354e49949a160c2738e478f9a245c5578e4581fa18744f680e69a3b2bdc57a891701fa27b4073861d155e1f342738cff1a3a133c31d89770d66390e5e085209c8317ec3f882ca9c7f0a4c71ecaaf0c3a039c71dc9ed1c7303f448b4e3790a609c43308bef1afa0e343828e2703b1382e7058af09c6b3744171896b1aee0592713c3c11c4e0742719ce1f12c938c65c08daf08920a2a67bcd991205339657f8ce519ed38be6b282f1109610a266bc3970e2e10242fd8a4d0fe21d6c66b4e2d8cc2240a715c70503a138a65e38bcd19bd389e4f081ec9c4b2fbc64f84cb069a21d2711cd2f16ce2c8c5c38b3f0c4601cc08d823b107e349a710cdcd02462a4434482609c3f0ee45784e1d90c6293a70dc3df08c938664f083ca9c2f163c2dd4e158e760a2a709c70510e9384643182169c1f085c43185a69c1b1bdc705c3b9002938265788e0787722b8a683cbd1179a29ac57f8b3319ee1484683844719ae26543ad8e050e2d342e5958b2d0d1a29ac3ad8d0a9c0b29342fd4e03823e0e5c67a87f10b061d6c2fd84e70d1a07345998bc514d6337c67dca8904e538062ef8e01128206dc67d4e019a3a07341398dff978a2f2c66f4dfd98ce31b46fdc3fb043226740864ccf92a6328c6538ccf1bda1f945cf8ba51bf1333e3af84f1053a198c18983f3199d37e623c831f198e37de18983f29beb37b43f24df398ce31b46774df1853a0c4c1f9849308221804529895315aa328c6f7c4f10cc611e26f6cab90e7d331e663819e999333240594deb91c633ea67ac0c919e933e64b18cf89bd31cc44d84de7814a28b26f2c6cd060d378e42884e09bc3047449f4ddf8bb6082a6eec3ef0065376e56587549bb30e4c46f4dd78afe06c26eac9d10ce1374e15587ec9ba312140634dcf948e1b8a6e6c32310e1372e28281389b93100c0234dc7950a1c4a6e2c35b1145370e29e816e9b83264431a4dbf84da1eba6dec443010136ee07f89209b7316fc0f84db787a600626dacad90ec536ce1d088ec9b63162c0de4daf93ba1a0a6d6c2bb100533662c28cd89b5706e466c4da993ae33626d3c67919b1369615a8cd89b471fe466c4da199b2117434c4d9f99b2028434c4c5198a233626cec5d719b1366e1038cd89b330fac66c4d97805e33626cacac719b1364e3a88cd89b230e4466c4d8f91ba33626c6c57d19b1362e0d68cd89b130bac66c4cdb99b220cc66d4d8799b207bc66d4d8599b20f4466d4d8399b22b5c66d4d8199b21d8466d4d7f99b20e7c66d4d7d99b21f5434c4d7b99b211a434c4d79940a33626bbc6a319b135d61738cd89ae71cc44b04d718e6217e26b7c7310a2e0efa6b6c40d19b535ae5468cda9ad30d8466d4d6799b600d416c4b87970e336a6b2ccdb0eae0b626b1ca4919b535863728cda9abf0c9466d4d5d90e6336a6adc50719b5356609d8cda9aaf257c66d4d558bee336a6a9c22119b535462028cda9a9f33643b28cda9a9b33641d18cda9a9723bc66d4d4999b6163466c4d4799b6277c66c4d4599b60af466c4d4399b6201466c4d4199b2126466d4d3f99b6035466c4d3d99b6295c66c4d3b99b60cdc66c4d3999b62a6c66c4d3799b61fcc16c4b5d96ba336a69accdb05923362699c4a519b534c606f8cda9a5f299466d4d2d8df6336a695c34319b534a64448cda9a4f1cc40fd4d258dbe15e42ea87c9051224f40b388d912d611fc03e4d2399da04fa690c86d05c9332e6658cc7157200e42f48313063e0a740cf873f19a533764258cdb170e2e0c66e4d07872e2f445e68bc71a061fc453585fb15fe33dc38b8d070a41347667d8cf50b06238c52680c90bf62a2466b4d1f98e2254c37c859918da319c68f8cc71572332c636829d033e343439f835919a6128c18f83a90bd2135415c81471a39347e18980390572051c677c3fb19de086268ec54d043134464968c6d1a21346e15587ed18aa31644994d1983f231bc68bc279043134566378d13925a34464ce82189a1b331c55c8ba717460a740cf873f19a1343e67a8b39166e2cc46878b371662340c1658bfb17fe34343464d0f94d62ff460182cb0d1a1d6c0644d0d99be1d6c1398d0b949a34262fd8a889a0f26542234d05959e2cdc598848b0cea00dc67e4d0399ea0e5c06487f10eb617ec3468a89180a34061398cdf9426337c57a8af712ee148404384ce99bf)) (q (ReplayFast.packedGroup 6 0x31bc79782e5075204dc3f4874f09ba195421186f9094616641ac8ecd1a253e566698ce29f271edc2124f91843a263472681cd17a63dfc1728f8f8be6099a7c6c83106123e2e2d18e939d26196a7c4cdc7153e2f6c3064edf88f21f944638ede99fb0e5c52687f10eb633f2722c5f3155e1ea47224f878b0637ac67a8cfc9bef315c6298c9f0d5e21d2686cba91a1a37dc18f4f85843a18c27c1cbc71c9a07327c0cbd31a320b944f4840106821b7c3958579013e1752684cc0b1812301c600839719ae342c4ca82cb19ca1fc46848a6a99ab01bc6a188be998f0a746638ded19a93a1607e8e849eff39cc48b4e15970a20ec70a4f7d8a1a0f3a7bdcc2518462f145ff8bfb0f7a09f43998dad0ac5340e67a8583023e139c66b81cd132a2f145e58bcf19ca380c5a08d029ef32c6c35a88b89eef229467b4f75896a361c4f94f739b8235945a78b5b0c313dc65ae8b110c3d3dae6e08d651ed53dbe433869d025d3db66f08c990586287c5484f6b924e356c30c4f699b6a04ba71fce3f042d3d9e4c6882a9ecb0a743694f63835223144fa4f6198a6315411e4f5f86762b9463a4f5d832a28ba754cdc118a20fc42ce4d218772240275bc3591d6e090c0c78303005a19bc4ac8d210fd2347c7544cf19942329c23c8cf1063d3b6657b8ed89eb710943db83469cc7398c4804f599b8231442af8093058616745488f579cc2003a7aac4e71bd61a3272ece5d1b113d4e4b58d7707761de400183c10676296415f89e101e6085c45b80db1d36027411e8dcf03463a2a7a8c0290d3e2a7a7a7cf15173e37c2740c1a91d013b3665589530c023b342494ee197423b8275fc4ab1d7e0eba7a6c3df01853b366548ecd173e2e843f2831f1bda3a3e1f9829d06253be64438ef913d13b367668e8e9e9725ac74f4f499ada2bb268bcd1703f13d062b68f409e8b2f045e68f449e8f2f0c5e88f459e0e39327a1c4f108d63d0633188c719a937f663889530ebe124c3008dfc9cef267473b4f3f8f0209e279ec7c902313cee10e898d04ce39342f98bc705c93ce667585989e6f0c540058baa9e6b24b42cc4f33991e324c3234f0b80da3c2a78acce3092610443008a5312a63c5418f4f319ba20f0a732c69f1cc93cbe63784d51e1e0862796cdd115d93cae56a80ce9e53163c0f34f278a7220aa785cc3d1af61a242e98f0b00993c9668885989d5f3abc1724f239bc61f4a790c655109e0982764cec912a53c7e48b88310b453c7605d8479198e1b4a78dc3f100d139966d2874b1cc93c6670d86e89d030c7402c4ef78bde0ee40654ef998e634644a98ef9173e2e846718ef709260d643008e809e2f34542cc4ef9910e27a468c856d1dc23be46f883591d0334547404ef7995232ac3f2831f12a6231c3c0846b1ded3c5656a8ca71e2713c43f28f11918e11aa671c56d053a0c4c1f9831e9ddf37447774e738b7a39ca738c1d31ce13ad675a80209997332c33e4e0185263802667cccf19c53ade75b82c69d673acc35e4f0f999e1532786c31f10d60fcc3fe4f0b9c660b526fdcc6918de37ea668c56d19a13bc677889489be7333c6f94e9794a62b5418f4e3d843a18c426383b5102e224c21685651c7a3a5c18487a90bf617cc1728e2919f6341a77dcefb153d3c26001850d0eed3c1e1728f058be61ea2781cda1193e36ac4a78e35062e3c061dc85ee9dff22dc77ec50d00052ee66ed87531772082277dc49d1cce27d277ccca5195611e418f89530cc61e0477bc4f115aa294a757c4231d5d33be6678c6918de33ba77ac8d908fd3bce2ad884e9de31f9446387d69ddf2e5c5cd80049ddb036c775c15507813ba64f4857906821754395809e9dcf35dc66c809d06ae2a0c772cdcf1d1538f671e8e009dc70ee437b4ecd974a32946548cab08f21f9476689529dc3221c4f48ce1174a33342cc8a6306b232946548cab08f21f944a988c70f023b7e3eb8a53129223aa670c1f90f7209e40868ce0999b334c278875f092633ac3008ccc99a715b42358663118e334a76ec4f119a311ac33188c719a13b6e5498279043139966be8e649db337243c64ed194063b4276bc3b9144137c66f8831e9dab1ff44354ed386121d6a747ce8f063d3b466be8cd911ae399271fc8630f313a8e3a78ea29c9338047248cf91c7e204a767c2bf14b93b366f686010cc6124c278875e9d971e043dc4ec98926180271dce0105262abc30e8e3b01cd3b1e71c89ec9d8b36844a74e3f99ee38fc1d74cf79af633da73dcccb0cfa39ea761c3df05fd3b06184815700d6196a75fc15700d626d275ecdd302513aee5318aa49d73374c10a4eb795c23ad617b8eb382f6333e6678ccb05713ac628588129d3f030446c8e9f12793abe32a813709ba3ab63a787e89d57122c1cb83091d2b3a5432d4ea98e9e108c753c65509b93a9668988f9007d3a8e153807c99930fcc66480ba9d43278443b4e9f8caa26b426e81670e9e3a6c15382e300f93a762c787289d3729f466d870a9d33205c4494e97949a160c27389b51d2b01ac48b81571062168c2554e938956055c0354e9187be05fa747cca5195611e4678c953198e33c43004e3d9c7a0a4a746cda118a208d2745cbf918b2317c0f14e89821a27a2743c17f07be08aa742c9ed1d071f34073861d155d3a062cc8a629cff21042cc4ccf845e051c66784929cfb) (ReplayFast.packedGroup 6 0x1aac6db8ac89a172fec5e98ba308f23e0c3d480450dbe15e42ea809f0e562e9c48b87e51a1637b44f4866309e237f2685cc0117fe2ff44438341154a0d643e48b37039a24f434688d9018239b2701cdd118b2314c0a68da71139335e35283b49bd72ea45d38ba31f2d33d667a82ca9c932f9c5f486469c7b2f1c17285f30f5236d45e281cd1c7a39244c983ae9a07047c1cb848b027e340c6f58397091604fc66b8995178a2f2c5e78e0317962f1466f8273179e2cb45358a89072e342c24585ff1d61380e66f8ce514d60b2c1398a890dd63ac26f5c1cd09ce160c6f58a4d0d1a33e459588130dd60b2a680c11f072e122c09f8c0b1a022f140e68c0b1812301c60084e71c0637ac6734d019a123402677cbd305ca04dc3f48cef1f361d3a738c0fd1ce13a2e6e7890f1d1533ae5f78c99189e1c140e883631d4207b27d1cb3f04753b8662d8c6110e93c56544863a9dd33ba406088d9127a1f245528f1517523b8278acee90182236449e87c9154a32a45d78f151f460d645318ceb0b313cee51d87a316e9338631085249f473ba406088d9127a1f24552888713d2329c4a9831f1f4613c456a8a530f023382774c917043a18c441885a30956055c035865b1dd207341848e73187e30f46218c4116ee32a46538baf1e7638f47a38f451a1e20ac1d78e6d09e235946ac8cd31f2a3e8c668835912a63eac5808bc715560b942f987a91a3a03f437f89ed1ce22c64073861d155e1f342738d051f4a3e1c3468b3f1a5e11847c8861900ce2ec45da834b047627044404fab9e8e3d1410e86311d5604fc66b899519ca29ac71e83af1ab235947268cdf0f5209cc7ce80450be62a2437f86df05ca17ec7d5857918da175404f872b068227a468b87810ffa21ac100806702a60c544468b8e9a1f245c10e86311062168c255815700d6196c65483091a1e30fc48b8e731e7620ac61e8e3d075e35646b28f471e8a39b46208b7716022f1c55582e515ee17cc3d48d1d01fa1bfc4f68e711632039c30e8aaf0f9a139c6828fa51f0e1a3469784611f2218640338bb112f2149418a846d0af6018c45c8d190515343e7268d0f0f520d6402285f30dbe0b942bc85d5013e1cac1a08dfd13d134664e6848097632c6457b8b5d187a31045bb8ab10c3e2ec4236838f00c622e414589cd09012ec66dc810f01560f540a08d270bc200440808d4b172e353c5d880ad04513e4658c8b5d18822ddc291834714760a7c49784251a4e2b7c1454fa595562c645808d5916ba359461f8c3d18822ddc7d28aab16322c046ac8b5d187a31045bb8b57041a22e40f4872d00c60df418a846d0d9e14942f0861e9f4b18640a9888f068e0c54236829f0d9e14fc4468525084a187c45c8b8f1b722d445cc8b9d0bc23cbe6de86369a0b13442248f869dd330fc61e8c4318822ddc6548ca7175e254c7748bc51a0a30fc3cf815f14f23cbc7d2882b19523ed41ac8f910182236449e87c9154a298c67785989dd33ba468c8fad063e338c1ac8ef9154a1f2449e88d901822f147bf8f91087a20ac7c0878114a61ff456a886b09e208046684fa5988230fc61e8c4316ee32a45e28fb506b22f3c5e58cdf1f3a1bfc5e982e519de16647d28e3b075e356473d8ca917962f4c1728bcf1c8a29ac5e28cdf04e62a242fd8fa719da1f34557861d01ce38e44f64ced823e3eac71d83af16ba2ac430f83d90cae0a2c5848cec9cf721ac73d8f7f087a100436f85790baa027c39583411bf627a2676cb190f2934165e982e519521ea42f980c111b224f43e48aa5110e27a46828bd305ca1ea42f980c111b224f43e48aa514c633bc2cc4d0586b22e8c5d48cf11bf53cbe7978631195204fc48b88310b4612ac0ab806b0cb621546828359027e2f4c1728ced0f5217cc06088d9127a1f245528a6319de16627d6cbd305ca2f145e58cdf179e346477c8fad1dd232a45d78fb71a2a333478a4fb78b320d647d28153062a22345c74fad954a1bfc3e48f9d127a04fc46c80c10be61ea46764d199dd20c7c5e982e5178a329c7da8fa30f5213c42f98ad50182294c46c8d19127a27a43e48fb3910e2a92774cbd305ca32a46538ba919a6254c1ac891709e239cc3af843d0926100430086df1bf63ba27d2cbd305ca3e947d94f2f97a60b94797813717462ea43f48cf10e9e34547cd4fb3978a2f2c66f8273179e2f4c1728e4514d62a242fd8ca9122e3ecc5e982e5178a3eb27dacd0f122e3ece742811e9f5b343c1ac8a63154a1f2449e88d9018217cc7c887a9105638ec7d683ae9f631f2449e4faf96ba094a7d6cd651ab2019c7d5c4d1089233f2664ccc9063d3ea639882249f4f2cec7cf83591f4b1ea453185f3154a39a606087c91cd139166548b2d16662ce4672891706b226545318717154a17ec3e48cfd127a047c46c87cd0182391268ccd190f02254a7c6c6f90846195426e874f0fd232a458082e5026e07343188e4d0f5217cc06088d9127a1f245528a6306b2343c7c689169f472e8c5d38cd09f4313ec6a086d89eef36ec7bb4e139932384a7cfcb2f166a33f408f87cd155e187407389ed01fa245a7cec0490a8605d4672840914d5344632184d507520374121818f060600b4337895910da1fa4172874f1a223e6e26e85990caa1be42114f99820e133c492897715ea33127cbcdf11a2733c46fa4f2f97a6))) (q (q (ReplayFast.packedGroup 6 0x3fb66e981fe9fd7371c20e4fe99b8e2a7a7f3cdc704793f966e380589fc7371c3064b01960213327f0cde515653f7e61380d09fbb36f41374fdb9b7a05c27eccddd0ae93f5e6ee88d29fab379434a4fd39bca03aa7e8cdb715a53f3e6db88e89f9b36dc1cd4fcb9bb62b227e4cdb5025d3f1e6da831a9f8b376c1044fc39bb617627e0cddb07d93efe6e881de9f7b37941bc4fbb9bca1ce27dccdc7013133366e384589a2b371c5124fb79b8e0a1a6fdcd4f11cd38e66f0810a99db37842e34fa79bce1052722cde70f0939ee6ed87529c77376c0184f819b5e0a2a77ccdc70f8d338e6f0883c9f5b36bc4d74d199b5e15725d8cdaf0cad3e466d781909f0f2ebc4324fa59b9619da682cdcb13a934766e582b29f57372c3fb4cd19afa01fa669cdc70f15343e6f0804c972336bc0e84cfb9aca33ea7cdcc5d1bb21fba7b8cdbb1ee13e8e5c38fa29f5f36ec7d74f619b8e3d82746cde71d1933de6dd8cf699bb370466e4e9b9ba23a6a7bacde51ee9349e69b8d269caf359c72b4cd59bca33527d0cdb51f413e2e6e889091a9216b272acde11ca9393e5c28e4e9eef311c7bb4f419e82109a760cde106c534260b389ad127933a6286865c99f73704033828f0c31380e6bb8e0299fb33942fd8bd319fa0c240e64cc79b7a21ba6fecdbd0a053e767ce83b5102e224c216819517a607345178ce50bf6301c6008b2f166a0b2c6fe868c9d0b3a143d48917043a17cc3188cc719f633a44188273027e168c68484ab1d820732716cd7b1b7609c47164e079c0e2402674c91719d220c47c588549e8f0ee43f54e2185020bf47864eb18a6624f43c887c89f330424088812e9cdf35bc1ef887e95f7372c0904e438d660bbc2678e4315f62bdc7374e439c863e627aec817112610b47ae4d078486333e06e8ccf07513e7668886a5122d39ce73989169cdb0ea42514e85922e3a146804e778e5637b604f8eb78baa3dfe2bc86df1e0b3c1421e8f7e9a2305ac67fccff1a2237ac75b4cff9d9a3442782c0450f5210047824e4d9c9a1ea42f98bd105c93aae7558bc319fd39367558bc31c993aae5e781cc9e0b3e0c1724f958ebe3e542784cfb9c520b92581cb031e0a33ea581cbcd05c933166628bc119ff3e642738cfe99f733145e08e4c998b2f2c0e64cf399e633127cfcd171f3e17ea68bcd1719f62c0c57b8df29a2f2bfc7a08a6a9be72aac66f4cc797a60b927c1cbd31f053d067a08cc701de26a41df4cc7998e241c46a80ee998f00044e483be9e833d0466380010cd60efa663c907071603ba7a0c0ef03160efa6fec0370fe1342e6f282d299cb38a41398bd1179a1c5c544899519ca29aa786cf0d0ff63c345e98f830f52011436f85790baa027c3958c011a160d641a089e91bfa13c47a08a790f3e31c44a98cc7062637cc2cc8a63154a1f2449e88d9018208744c68631023231b468b8781195a18a419d822b17f638a41398bd1179a20ac7558dfd09e231c44a98ded0cc611e45d0831f07e6124c3008c6d18ce39dc10c4eab8fca2e9418f891707e620c43fe85a30956055c0e6806b1d5639b432d813f0d1a0c247ce8d071512142c7588bd31f0626344158de7119a38844354eb19d62356c52888129d63138c6b28db70f2d3d165e38f9919fe2f4c27381cc977337745134e219bc236dc528849110261bfc5c08b1d1ed62d5c62189af19323882786cc131e193d067a0846a9e1b3c345e98f830f52011436f85790baa027c3958c011a160d641a08c71198e37cc47c803f0b32298c55287c9127a2364060821d131a18c414489e91bfa1b4c2788cad0c520cec1fb8e2904e62f445e68bb917a63e0c10e898d0c6237f4278846b17f638a41398bd1179a37b4463866304ae27dc23c86ed0b9e2afc48b882b017620c47a285a3095636dc06686eb02ae07340358eab1cda196c09f868d06123e7468386ff151226e42858813022234b41048b550db12ee63f28b9f138e0e1423c8917017620ac33188311e8a15b42d1851313ee12ac6db80cd0dd6055c0e6806b1d56196c09f83091f3a341c37f8a891372142c5dc811110253c365e98f830f52011436f85790baa027c3958c011a160d641a08c711be623e401f859914c62a943e4893d11b2030414489e91bfa13c4656862906760fdc3748f0d1d623d1c5e9821d0c6237f42788bfb1c522f445e68b9f08f2245c331856d13ee07347558e6d027e1a347ce86ab19ce1bfc5f68e129e8f1f946f68f470cc62e5423c4f0d97a63e0c3d480450dbe15e42ea809f0e5630046858359068231c44a98cc7062637cc47c803f0b32298c55287c9127a2364060828913d237f42788c6d1a2e1e04656862906760fdc7588f0d1f361f92709cc5718a6384a786cded1e8e198c23c8ba117223c327a2cc5918a6059c6bc8da70a5d3d1e2358c5918a637b446386630ef611e46b38e571a9e35b40b38d790a5d3e6e6fe84f118e2254c6368d170f022fec5e98bd1179a2e7c5d28479063e245c33183f30ada1ff44fb886b0cbe0734736868d0d5636dc0184ce7907626e40184eb197a63e0c3d480450dbe15e42ea809f0e5630046858359068231c46f988f9007e16645318aa50f9224f446c80c1051227a46fe84f1195a18a419d83f717f631646298bd1179a1bb4455851308f2059c3318e9b0ada37b46ea89f70fca245c0e68e6d0d1a) (ReplayFast.packedGroup 6 0x12b453851779a7218b420b871ea2eb2eb443184f51d8945ce43187ff1fbd45c65af82cf14e145be5d683171d8945b65d680b51d8945ae5d686d51d8937ee1088dfaa2d319fc7ef4f6d912a310c7b64e27988e36ec6cd8bef1af636bc38a85271272389c16a4f639af636ec2a08f629e072eb43578f02a2cf2fd46d98320a2cb2fd46d98134a2c7378c0cd51619b8a31540d3515f9b8a31543f0515d9bbe22128adcb5d1b7610ba8accb5d1b761e6a8abcb5d1b762ac2717cb831b8238ba8aacb151b5a12028a9cdc50be145465c48dd70b11453e6e283fca29b36fc0534b279b662c9c489514b9aca37043cb51499aca370403351479aca3704214514596ba36ec558514396ba36ec30f51419aca3704126513f9aca370430c513d9bc626ea89dcdb90bc1373e6e78c5f0b6544e66e08c510b3944de6df82469cf3377c73c4dd99bb2317424351359af636ec4814e5f9b76397a899cd7b1b7627d2728cdbb1af63942898cdbb1af60b52897cdbb1af616a2715cc4f1b5e38aa6e4cc571b9231844054b299b9e2ca453b512d80ca14844bb871720593b665c68ed899a305544c58cd0a25714343178cd0a2530ee41328cd0a24f218c3d38cd0a24b10ec668512382d23342688c91703d2344435287729ce3245c73881e899af245c6888cd69d330ebc74c842d0ac938061d78e0101ce1872769c1cd1da61a327aacf5503993d767ae81cca24307341848396a23f07342738582a23b0b2c40986750a1533e616588130fe233e288dc2cb0cea04fa795c31f1e5621aa747ce8f063d446618f839d065d3ace1fd803f108223e2736c3fb06b23acc7364f8f87f600fc759876a9cff39fc1fd4e899d120fea6f6c3590a6637b453180609d6b0d6401f8eb509453bce1ac84d51cd93aee75d83589cef39dc1a083589a0f059c1308d071de53dfe0b382611efe26b408c4eb79d6e0a240b34f3d84c23cf47bf4e7385ca20ac7c78e729d5b0b947568136a22f1a3408f875aa22b00dc346511388f202ec331885c9de33bc423c4f1181761f94788885c9ecb3d9405d4ccf999e184c29951118f2214ca77ac07d1dea3c1279fc9531e7e0862665c95310d6332c3004ecb9d96254a887c953009e0232886c99d04313c3e7878218a21700fc26a876a99ff00fc49688f89e4f33fc7934b8f8f6e29a45c74b758f6e18ac5ba4d278f6e135c69351098f6e2b42883c6210dfa2e3a6a5c62107aa352a882c621021e349a881c621152d44063108724a1ff188405550fd8c420a8a87dc62104bd32b60aa889b195931d60aa85b918e930ee0aa84f3187543e60aa86eea1ef055457750f582aa2ad2879c1550e3943c628686dd026543be28681eb18e92c062868a11160135be28688071add43b62868364a1d7143424450e98a1a123a873c3b9079a31d2872c3b90d622c02871c3b901ae35ba870c3b91049437e071816316e9437607182f91a4d436e0718244975728ac4888baaa1b328ac0708b8ea1af28ac4c28b74a1ab28ac1f350d394561c02868ca2b069536262db826b1b11433e2db885f187530362db8597181943362db81bf1add432e2db8a66a19316dc42d50c78b6e06aa862c5b70559430e2db89cea18316dc54a50bf87be18a465650bd87be13fc09950bb87be203c60650b987be20dc58050b787be15aa85ac3df03ed42ce1ef81b2a1630f7c07950af87be1d1a856c3df0a3d42ae1ef847ca1530f7c55650a78dae22345c74b3d8dae0a1459e50a58dae28f2851c6d70731428636b8970a13f1b5c36d509d8dae15ea84dc6d71035426636b86cea12f1b5c52f50958c5a0d145c750938c5a006c6a550918c5a194459e4fa38c5a25bc7d1508f8c5a24bc693508d90260abc194508b9026122c28550899026293467c4e4394d61bfc20481749e2b29ac37f8f151c85421e431898319594216431801318e9420e4318a091b11420643185ed187541fe43182c5181941f643186f31add41ee43184baa0f3218c0e14f8795e63e1a72bc77b1cad41de07a8baaa0eb16d45d55073894e2e3a838c3511a9541be12e8b74a0db14a45ba506b82a23e8a834c5191f45419e4408fa2a0cb182c7d150638c463e8a830c9a71679417e0c38b3ca0bb155459e505b9086349a82cc5cb1a4d415e0398d26a0ab0584656505386aa32b2828c52d1959413e05e8132a09b246463a504b8d523622824c4411b11411e4a68c3aa08b072460650438d163032820c9e7181940fe0428b00a07b1a146b7503b91d6294a81cca930f7140de0fc89e8a06b23640605033923a168a818c11f072d40be245813e9c032abc7004cf38a8633ca816c99519e7111c6794e5d9ba239740b24f0b9b763c2a673cddb19cd3d466e38f509ccb371c64e8e649edf36d47b74f799b5e3de25a5cdaf169540ae6de8d5b041a166c31b4f1b9bb63c6a7a4cdd11e91374e6e98860a053374400250279bc22a42812cde10efd408e6f0871aa0433784207501f9bce08d280ecddb00d1372e6e5830aa037372c27450199b96215a80bcdcb128540566da8a42a02736dc3ae50119baa1922807cdd504fd40366d788b8a01736dc2c350099ba6008a803cdbd12b940166de85f4a00736d443350019bca15a27ffcdd10a5d3ff66f2881c9ff7374444e4ff99ba205927fbcdd106ad3fd66da809c9fe7374c4994ff19ba60f827f7cdd30225)) (q (ReplayFast.packedGroup 6 0x3f4a92acc6d18ce495292ccc6d18ce3c3c73f525798da319c92acf0f1cfd494e75d8e699cd20872928ce932241493e58e8b4a9f0f2f447148bc719e7390c57c8afd15fe33ca7bfcda322d532e600891cca49b2c7459a8b330f3e346410f824b239334ac919523d92f63d82922d1211e3e3a4a925cc0f182648dc6368c670ff61bac066923b2496491461bcf0f1d6549166388ec91f2a1e7c3af8deb1802347c59f8dd517a62f4462c8c531c5228740888abd012248fc66492451d36369c4a88c3722223ec481a8ef5043a3d843188f1f1d26448467e902f1666390c2b3815b163a48f2922cc711d9202446648d971d1e2af40888a1d1f2a300468f8423167e37546848eb7206a3bd4888821d0c623c7c7498cfd187e491461f8d9718e23b247ca8d4f1b463c346fc86c30dda2e5490a91c9001e493466552459c0e3c346fa864b193e1aac8b7916b22ea3b5c6908f610eda491465c856702b644e42418de31efe332c6df805b1f0d48f691e8f3c9c0f30fc6cb89450d86342c7039214a49b056c7b0523f980231b462c8c5318ce2e845d28f0f233e39fc8d98ded247e3a6a925cdeb180233945e98c6d18ce422c8908e931e3e18c410e90351f623aec924cf0f1cfd491e63691bea48b365c6388ec91f2a27dc65c89451e1a37d432586ab1fa638ec1f485711995490e81a8b1d24853d8676790eb18aa314c5e38f611ae73f8c1938d72a48731c47648f950f3e159c0ad8f21247b48f466552419d263e1681a8f851e3d46ce68f84231f063adc68491b31d7548fe6d38c36a47b14045c28faca47748dc6368c67238930de1fb8ec3025643dc78084f71b3e2f446cb8cb9061e2514786864b22de30dc6c44cb99b2e3fbc6858cb90c963c3291cd23718da443467f52379f063ecc73b8fb1236548d669592338b3e415a8bdcd5b1b720a6c72c820d0b363f6c69d8fc69b13362469c917aa46340dc6368c711e7d48be80a922da1fa223a915c29b225d48a664e807b22553fbe62c8c551fdd489e6028c0320f948966318e7ea44734b480152219bd6190a90fcb7f1706483475f51e99b461abc4d2917523d1487655580651e82433290dc6ed0b9e395a90ccd9b225d485e8f68a51211548562af9138a4272ffc5fe8d6e9dcf422c7738cf8a42326f4897520f96622cdc7698cf4a41b3c9c78f4eab980e42fa662cf45198a3aac83e51879fa6398c760520ba062482c8cd8e052116445c50a9186a417447c7aa908917f6285467a52098d12409a903c8cd0402344a902c2711326422c78a4b299dea3ec437c8ebb08463a147538ea2a1372c6456f8b4aa01f3cb4814900f09660d9c84d8b28a01f3cb481484b3201d480e7698cf4a40317044bd82e31fce3a6c4348ee49cd7447c7aa8bfb19e93c1678280110b3e39aa692cd251e09458e5209162a3ff0dd466351ada24246b28fecd59228547d68fa8cf6a3f73a5c76551f99f623cf40988ef49f831aac7e051f79ab63f228fad0b9077547ce6ac9142a3e342048f7cc23178a292c3bc9135225e0c9c6b850339c0a40cc74991ed17f63b4a8f6d1211c8147ae5c9906ca3d3169c68551e7972a3cda8c7d0311c0a1344224918ea3cb40d40088d08a3bb44848ee51e3987a47866cd8e50a3bf3d5488f8b2b19e9477667c91d32111476e6208d9b1c5947668178acf222a2cac88d51d795f22bf48eacaab2259474e5958ed29cef3ecc73b8fb1206a3a128e8ca79172a1bb42a28e571a8645228e7cec71c0147365908d3320ad472e6138c23024a37f28e4c3e31cad3d0e2b68f42a38f31bc63491c5a21a3a228e1cdef174a37d28e0cc6f237f3c3c88551bda06246ee7638e82a3372f1468b919b15f22bf489651b999fe31bc88651b798e633c47648025199146d681b8c6f18e63cfa7dacbc51f6639dc7d88fb5236740d48d551af90d23fca81cd1b117522e9c5d190391d9644646518ca71de146c68c28ba91d2d2ce68cc8acf16722cdc59891b1235e466a8d8d121166e2cc48d651afa11644745fd9114a327336403d85c11ff146b68448cf917f63b4a8c8cb39166e46448d68b3117f633d46018b39223e46448c951ada3363d528d5c21d1e0e18c48d4ce952315469e672919b210946768ce8df8a34b2cc467a919916722cdc88a8e4119ca466c7568ed30c623a528d1d199166e4454844908b1da633948cace931d5a46528d0cba71746467e7b28f1d233b32846fa519b979e464a5e4cf271e3e3a4c59b8b311c0a46447418ec71ece33bc8c4d1891da53c5678a8bc90dfe1c5c0ba4bc997862f2466f519999ae21547ae8e93232f33bc8cac6311e3d464e7258dfea323381459b8b312062463e8c39116a31b364c89a518b966e2cc467e5189a242461e5fd8e409bd3092c6f45185974e2e8c2b68edca307460c59c8b37166244847698c0518062fec6f98e411c95460e59c8b311c0a33d4773cbff17fa392c6f94dd19ba236d47734f539b8e37447a94efb9b8e35ec77d4de9955601946f44f5b8c7a36bc5c08f6b1eb622e2768cc951da138de6d78dbb1c6d40b6032852112ee29ac204902c99e7019429089770dfe01246794f599bc2310c7ac4e818a82371c7404e31963638c28c0cb5f0f6e1a4c5384ec5975a055451f8ec4a2ff2d7c07181d514e145f65af8a2b13de29c27efc5b713b63f7a8bdc3df092a3f7a8bccb5f0dae) (q (ReplayFast.packedGroup 6 0x481c93b8a551a9234d46988d29211617fc9068f271ece3afc10e90351f6234249418f251d924a747018e9b19921abc4578e571bf1499e2b68f951d923c9475d8fb1206a08747b385ff10f2422c91c8d29157a02449338ded1eca375c68d8d971f461f0c5538f291c4a2ddc5c2913906d23b5294ed0351f6236642118ea71baa13dc1fb8e9d1d863fd468d8a872539481e6038d1f08463e0c6728c7118b2314c9038f25248e3b24665887912ce32647b3908b043a4a4495090351bae20046fc8d091b5626848b75207980e3e0c6728c7118b2314c75d8fb1206a08747b385ff10f2422c91c929125423b246658dd7100237e464c91b31b5606048b7ce9b1e0245ba94fd2371f0633945e98c6d18e2319c5d4923b24e23c3c7668ec91d763e547d8879f206a08743188f1f1d2644848f691a9205e3e1c7128b811ece17fc8458d2910f249dc7594e2596363e0293cd24b246e31b46388c67247637ac7668ec91f2a49c47878ebb1f6240d410e86311e3e3a4c8d4850f24f23aca6fbcbef206a3ec468f84231d4e37545e88c59179a314c3578e9b12a213dc1fb90e9181a3b0c6fb8c151836149c68d929d9d460e048884cf19bd63b346388ec91bf23a3c6788df5253a3a4c78f8631043a40d47d88ebb19ae3e5453c8d1f084637546ad8cfb17062dec6658e99193e389492381110122342466486af1b364972712cbd1179a315c629850f1c4a43a4820529d98e23b247ca8a791d9a37546728bd318b2314c8f691a9253234a42878145253a356c67d8b6b1706418c6658dd710022fbc52a870524de491c06591b31e023a6a94ecd291f063c9c7b3821d206a3ec49419277248d4a8e6388ec91d1e2e7c6fa8cd71f2a3b346f58dd519ca2f4c9518b6d16ee2e0c5bd8ccb0e0a326494e92a123da3a6494f8d4f24354a765e98cd71eba3e5467292991d263a6478f8631043a40d47d88ebb1a9e486c94e52a398e23b247ca8a792546375c90391491a862e5472b52a398e23b247ca8a791d9a37ac6728bd325460ecc85d8bd319ae3d745678f9514f2347c2118ce517a22f3481a8fb11d76491c2e791491a8635046ac8d5b25323a649349043045a49d488e50bb843a18c478f8e9323da4a646948d5b22922ed45919062a54731c47648e8f173e37d45e98cd71eba3e5453c8ecd1a3e108c6ea8ce517a231645e68c53254642ec5e98cd71eba2b3c68f84231f2a29e46728bd1179a173c8a48d411ab2356c94c8e931d323c7c318821d24d2410c1169277223942ee923867b0a1e46a485d927b1d260fdc2158d5b1e3e3a6c8a486311bce087480e903504463ec468488cb22214a8e6388ec91f2a29e47668deb19ca2f4c75d8fb1206a08743188f1f1d2644848f691a9045a422c6ad8d2922922ed45919062a5431a04948529f97a22f347498f1f0c62087481a8fb11d76491c2878f6d1d4241126a7ce8f173e37d46a78d691992211c6cd8205230d481e6388ec91d1e2e7c6fa8bd319ae3d747ca8ecd1bd633942e7920719964a7c5e88bcd25423a4c78f8631043a40d47d88ebb248e143c8208e611ed94a866728bd323da34a45919062a53f4a647498f1f0c62087481a8fb11d764a76923929b8cf6143c93d529999ca2f4c89091a9045a422a6b6c4971ada395a94bcd5b1baa48dc9188c5918a62e7c67d8b83252a3b540658e1d1e021e6474d901d1a1222c417d8f1ca52b48dc9188b831daa2fbc93752938a1e46a474986f908463a9c8d28c5b1d763ec481a821d0c623c7a948cd291646418a947cb951cad4a366a09062a51745245bd8f1f1d7d4a2676783e924d54a1e6548ca51d1e4a1693e8df8a35333947028bd3250149e65e9822d1e3e494493c5283a506301c8d48ebaa50733947028bd31e3e3a4c940ced3165647b293fcf1d1eca49f65cf8df4a4f72b3c88e908b1656445293ccce521163904694927796462954831527581a6418c5b98e56a4b3173c1c292559bea37ba933cf8323563a146ea8c5918a6044455e91b31bda3a6c68d8f199d860fda925cc01167e304c9258f1909220cb4933923b24aa3a4a78cd24b1802347c2118c1118262cfc7c18ce518e23c645e98cd71eba2fec60091211d26445459b8f1f0c62087481a8fb124b23aea78cd02f1f0e3c6491d8b1d24bd3c667b3920d17920874749903519fa3ec475d8f251d923e543cf8f1924c949a681a8ea71baa31646298ee31e023a6c68485cd12623a8c9348cc8a4ab30046f58f1f0c62087481a8fb124b23aea933cce517a6448467e908b24e6462c6ea8111143a0244933926d24aa2ca2933d23b1e8a3a0c7c18c711d921d7c7ca8a7924ce40d47d892591d75499e10e86311ece356c7b58cfb229249641068de71096173c8d98b2918823964665919f0a4e32646c89266a4e748dc6368c671e1e3aca936d27123163e0c7a28c5518b2314c75d91b31f623a6c81a8951043a3b3c3188f671e3e2dec75f852724d949c66368c67249149be62b8c53193221d2936c7151fcd49ae62a8c531fd614247f1526998aa314c38a89391fd5499e6d383e9230d499658e8b4a9e3331c47648f950f3e40d462a8c5718a62dac5c28ccb1a3232646d685011e421a241bb901b1e3221d2931ca171c75498677691309dbb15b42e783851db9497e6388ec91f2a1e7c5c08f80a4bb37e466487bf1b46081492dd1750b4e) (ReplayFast.packedGroup 6 0x3e1291fd0351f621be42118ea71b9a21e44ec83f1234a3aec62d8c5d203a186c7b082991651381e6728bd3233247b47498deb1d9a3c7c9068631043a40d47d88ebb1c0e26e49234e079a3e108c7538dcd1baa2f445e6887913b241047b082991d4546666ea92371f0633945e98c6d18e2319c6098c0f233237ac7648e070ebe49c47878f591f6240d410e86311ece3c7c3fd86eb1d263acc890908b02222af4048923e9c0f304c6008f8319ca2f4c7038c711d9237ac60090351f623aec81a8fb11802347c2118ea7182637346ea8ce517a6316462982991372048c75192471e4229443fd8f61241a254430d8e931d364484684908b05f6232c6648e212221381e10e86311ece3c7c3fd86eb1d264484703908aa3333e0c8cc8f251802339481a8fb11d762f243fd89b92471466610e8f670ff626e491c4e0798e23b246f58dcd1baa315462c8c5303320a644dc8ccb248e3d645948f6112a21ddc74d8eb705f6232c6648ded1b2e0da41f48fe31eea3f4c19e89451b46421a93cd24b246e33945e98c6d18e2319c91d92711e1e3b247ac8f951f6240d410e86311e3e3a4c89091ed205e3e1c93c8a5113723aca921ca871e1535ce60b8c1b206a3a9c6e68c5518ae314c5e382991372048c75192471e4243164b39019032e0a548628ee31ae63f9a953cebf24eb35648a24e219c42101c80e504394f21e7c5c08b1d201a2d5c821913f21363e766a09056a4f329e43cf8b8119ca2f4c8908cfd21163dac5ab8b1d2019492e92592791f3a49d466e8bd3205e44847498f1f0c62087481a8fb1162a49d4595902f222a301c59892571d75337691b9231253e3a5c6728bd318e23e1c5c08b1b1c4a1e7c3c98aa71f2a499c8698ec91d2644848d48cdd2116259c91c8edd2292350452a8fa299bb434c5988d291ab63e8c8a48cfb176a2eaa930cc711d9248dc9188e971d26499c53c926119ba45246658b7716f63a646cc8a87254d49866a68d5d1ab2332474c8939187a2a1c9304e039d36375c9485275a4963e7493c929f162a48dc9188e9719ca2f4c8f68e9324ce1e7c567911b24ea3e1a952cff519b63f4a7accdeb1d9a3aea93acb81163a3e0258acbd319ae3d728c5d0351d763ec27cecf9d231642ec74950f3a1e626da85dc21d0c623c7a7ced2372462492c93c929f1d2e462c749926713ee375467290351f623e748c58e93241a49e491b923124964a7c74b8e9324ce40d485d8f871e4a3b3468f842319ae1e7c62a8bd118e2315c5e38bb11b5a2c5493a8b2d1c4a2ddc5be8b851d32332c6c98c991c4640b44ad8f2106ee1a247ac901b0f9e26dc8438ea1254949d693c92372462492c94f8e971d26499c81a90bb1f0e2f4c7928cd71eba2b3c7668d1f08463a9c6388ec90f3e33947209275248e380c7518e0724853e7637c92831f3a108c7938b8b16622e246f591991d4e2b3c8d28c19182a306c2ff8879223a48e455e80911c7644448d08de71a36365c3e18f29187e44e27ced0351f6248dc918924b24f24a7c74b918b1d26499c3cf8dd519ca2f4c37c92831d76108c7938c0718b631746548ecd1f3a4a1c66b8f5d159e481c5e98cd71eba31442119035246e48c49259279253e3a5c74992670f3e37546728c5918a62cac88a902f1f0e38945bb8b7d170a3a6476a8d9322ca2f4c66b8f5d084640d46ea8ce518da31646298bc724ee34d46988d291a1249ec74d895109ee04ac1fb929d1dfa431c87a8ec30e9a44d489e8d7b17a231646298da71b363ffc89a84f707ee0a6c6c4513d853644f47f75165a472276444a8f1b24f61e649488e1110024592903ce41223644547c38b33240e3e1c3cf9237246233944ec83f124f6493c5c28ed5249a2254594901d247a186a903d239240e092c58c8e14a54f174c93052a58302409a703c5ff1c0e44746cb80911991490e5d88dad17a6335c7ae8ecd1a3e108c81a8c5517a231c45e68c572082445467492650a02490c5c28f2124d2332a703cbd319ae3d745678d1f08463ec46ea8ce518b2314c60c8c15183617fc88e8111157a024468491111992346c6d387c30d8a3ca47088e9b1c0e32cc61f91389c0f31c47039086a0872c545e88bc71666087c8164e0397a6335c7ae8acf1a3e108c6728bd1179a28742e686c1223a342466485ff1c063c048215275976236b45e98cd71eba3b3468f842318aa2f446388bcd18ae21e4820911519d249942808b851e42332c45e92698d12406a85dcbd3249649e494f8f2519ae3d745678ecd1a3e108c6388ec91f62375462c8c53205e446c59591151832305460d85ff10f242349238111157a024468491111992346c6cb8da7187e381c3e186c51e523844843913919663a6a8b7c57107c624d48cf4e15987e317491b923118aa315c6298bb11c2a36b42808ed51e4232641bb90190d12065c3e789b7218238747508ee1204e30b4408808ea40f3a4c933879f043e2ec2930cc5518a649847f54bb197622dac68c51659d3634227f7cfef22c9499e91b923118e23e548d88ec91e3e3c94318821d206a3ec475d8ca519523d0a8c5d2372462492c93c929f1d2e37547c18ce517a631c48c5912123da46a48178c071832305460d8f871636499c92591a9180e347c211927917a644848178f871836305467291ed23164a7c6ea8f831e8a31c462c8c530f3e38945b68b7d170a))))) (q (q (q (ReplayFast.packedGroup 6 0x8743188f1e9cd3301c0a28e689c534a1c9368b3f166248dc7c18c6d18ce49c47c28f0f1d2646a4714924b1d652f4675d8f1f1f622f443184e29980e21e4734cebb1cd23d9a5e8d0350439492e925926d165a2f4c5e88e29224240bc4dc8e42a50f49b459f8b87249648dc6368c7118ce4a1c5cb8b9d24763e147878ec91d263e548d48a7924f24a642878d291ab63acc83881af16ce452293ccbd31f0a3a4c890902f24da2cfc8d48c7124763b247ca92711eb231b47878b2d1662492c91b8bd11c52319c7218299165249e46e68dd5178e3c9293cd2791d653c960918f3ca50f4a1c10e863124da2cc47928e851d76492c94992a3247249ac59f8dcd0bc63cf468d8f1f1d25346e6ea8c5518ae46a494c8c151836305c55e90191bda0a5476b8d1aa50f49b45988f2524964a4c9519239035e1be4211926b246e48c474b8dcd1baa40d47d88ebb18b6329465492871e8629e493b8c5918a635046989149252a3422951cf2524d649b459f92a31eb233c47d8924125314a4e79286f9084649ac91b92311d2e49b459f8b31249637342879293253646a474992671e3e29e4318821d206a3ec475d8c5d194a32a494392971bea4a846f74f25a4d649b459f8c711e4a3b3476492a31f2a33c46fc92991d263c7c318821d2536491c93b90351a3e108c59f8d311bee342294dcb1525363392935d23724623a5c9368b3f165a2cc49258dcd1baa31545e88c5718a638a49358d131c7e087474286311d764944721926116524a349368b3124d6344c9258e3f1d0a3aec59f821d0c6249449308b29165a38a45e88e431b9a37540918f3d178e46a478f8e92a51b48e40d780c514661cec9468f3d0ada3e549338ed51d261a248d48c151836372c14a8ee31dae3f8c68d83e91bda1d047b250c59bae17048318d311d6d2f1e62a8c5718a62f1c60d8c17218949869368b2d24962f4471482991c8549465e9902f1e3e494271fc6f9084648dc9188e9716562cb45988dd5162a2f4471490351f623aec6038c5b18ba329465491151e8640bc72182991c7e48e493cc1af018a4a3271fcb1b1b9a31640fa928d20c6379c698901d1c7e3a7a689d26b24da2cfc5968b31249637346ea8bd318aa2f446388c571c523b247ac8f951f621e7c0af9035043a18c478f8e93224246a48178d131836305c7218b8116360a6459492a71106386c80c8f3d139a4032953cf4518aa314c7f38fe3150e3774953526ba4da492c5e98c711e4a3b347648d1f1f2a108c753926b248e26ac0d780c5251a3e1c81791211d263c7c318927917a649b46388f251d923e54925926b248e06bc062928d1f0e40bc8908cd71b822cfc6e68dd524c2402c7b08126a4f33a8c10e528d94f22e0458d928d229149ae792926d167e2f4c9358f251d9a347c2118ea718e23b247ca926d1656492c6e68dd5162a2b3c62c8c53206a3ec493c90351d9a347c2118ea718e23b247ca815f19ae49b459f8b2b165a492c6e68dd5162a31545e88bcd18a638a44b391a9222a41048178ecf19d2390c5c08b1b24d23a8c7f38fe3150e377493a52799a26445460a8c1b24f2305c60d8c15206a3ec47928ecd1a3e108c9258dcd1baa2c545678c5518ae42347928ecd1a3e108c9258dd51ae542367c3908d07ba444468d809519d240641078f20a4f33a8c7b08951012a346c88892791f0e42344658e031a1149ae10e86311e3e3a4c89091a912ce344a93ccf251d9a347c211924b1baa35ca906cdd70b82418c6988d089a2731c47648f9514f23a3c5968ce517a238a4817908b1c8634a46ad8b811636418c8a48cfb176a344a93ad2751d3149a66388ec91f2a1e7c7668d1f0846373462a8c5706f60c348068ccb1e4236b4934526da41a49b285dc145234949b66728bd323da3e14749519981522e42906d24b246e3e0c5e98c6d18e2319c6008c13241a2ea491d92711e1e3aec7648fb11f2a40d453c821d0c623c7c7499121205e4664248832d019a3acc7b389ab035e49b4594520d98023e0c672920d1e4a42ec9068f25246e48c474b8c1317f630049258dcd24f212441969239135606bc9358d1f08463a9c6ea923724622f4c62c8c531a1a46c48d18a791ab604448a49295236549ae75d8b291f6240d410e863124d63c7c74950bba17646640668f671792494a935c1af206a0874318926b1f2a29e478f8e9324d949ae6ea9237246233945e98c5918a64484936908b14f20444048856d23663d9474d89511d9e49ac32f83e91da94a5694a8ef71d3548366008d1f08463a9c609924b1baa3e0c6728bd318e231646298deb1d9248346088c131802492c6728bd324f21244196926f043a18c478f8e932242422c620927303ea17246ad8c711d923e5453c8dcd1baa3d140d780910cbe4a2c6648ccb1b36326492e8d4f1cad483685d919909220cb40668f67241a0874749903522423ec48458ebb248e26ac08880911d463424664865f1d36332c9448950a4df37ac68f8423206a3ec475d924718e2373462a8c570cbe178c6658f2124de1a2405486e91c36406a936cdc11baa33945e991212116356c088926d229142ee5e9902f22423a4c6008bfb19ae3d7488a8b371e3e18c410e90351f6249c475d519999ca2f4c92592791f0e46648f68e932176381c79291991baa40d47d892831e4e48fc4dc92389f0b48ec9388f591f62) (ReplayFast.packedGroup 6 0x249c2cd922ea1cb149c4348b9121ca0052917cd5b245e44fa955cb2b249e3b1c8cd8e83222e3812954cb33253938566438e78a47b327434f8cd0a49b3c1c91f919b237a422a91fd23f2111493e5958f0724e53fbe3759164960304c41488b009b131c4493a513da05e3c1c8de51739a7245ca712cc991c4943d609882912171431e944926ea37746ec930529d9d8e3a0c88b51659c8e4982903d0810bf93886702923fa376447a703d26f203730f4944c9930cc233da6a7c99319ed49767428e4d16061de4528907ea4e7391c7aa526f9d8e380277bc3b120ad494e6498c8d210146ce543918c9c072aac8164d7399320ddc760508d98e63e5476491c6a4eb0df46634edba2323b6a934c15f20ae45146e18ddd1fd12f3667f8643221a318c7594f61863a42e26e5cb97173a41c28dbcc731d923a3c66491b7034a37d2946d11d233646b2930ccf52062447c720919a9c7f31046a68d591c5a3afa689d1d71c9537de7838d2298cf39345818f071f3e3c546338e05165a3b1c7218e8319be2f1488f4c679e0e3e7c78a8bfb1c8240c46368e829e2b475c78a4c379c8e4642636cf071d8d48de91b8c6d18ce30da68fcdb71f09473600891cca48f358466452978d123c82933cefd22614a6e1999062a4830ec47984cf19bae45d25e8cd7f198d446e4529130a4f3342481a4d499abe2dfc23b9144a003358c1de8257148a11448008d491f9148b66af9142a0872dfc05c9144978f35843f19144a54f02447e4500b9a5e167c711cd2720d13d962b883e31e6d38960ad85d31d814a0e36089c71f954a567ab8ec0a47334fc69e906ca53f45f486b4cdd89be39ea91ad0d320cd3e1e6ad913e9eff268492a4f0d9c1644d2862cc5b1d76431290dcb952435467674783850b9e46727a2cb7b1ab233ea874ce8f0302024c9424e139d1e1b0c325928499fb3c8477a4f278c0e3f8a936cc971cd3368c8ba4c5585da3f1272bc6ed172a2afc72b4f839f063a3a72bcd691cad3e0e17e8281250946a68d48e8ea5332d7c8364f5b96463d6a8d4c9a1143e4a1292bc9eb1e9145ee74784530aa64a1291dcb1d05323e02638c52717213e167c28c71247645ec5989257167e3a4c8d492991f0631547348d2924da095c8fb523b9f2a3b2491d5299a2f62cfc62a92991f0a3a4a672c09303020da493f517ba2f633945e991ed1f0a3a4a8bdd17b247549c60a990d30d963f2c73d86ab0dda3cda8bdd17b24e231540668f27065a33945e98c711bd63b247ac875f1f2a3ec453c9035043a18c478f8e93224233f48458d5b1c26332c5c1884b2291384e62a832d019a3c9c6208c11182649b43828c991c260ac43fa90e91cce3a847a28de7070a136c2e79027233e0b0c7bf8f0ca2f73154248923718da319c61b4f459e8a3c7c6728bd31d2644848458a791ab61c1c12b8e83251645248a5917b16d608347c38b3f19ca2f4c8908cfd21162ccc59a8fa1039648d41254f879cb22ca46c685d3225d49465c18cca98370604843525f9d523f4258acd2f20c5315e64c920898ab49c49368f451d0633945e98c5518e2315c58a8b3124be301c60d8c171d763ec481a821d0c62494478f8f871d26448466e88790bfe422c694929f1b9a26e40918199053248e479e8ccb16523b2480c8c4d1f2a065c12b8e67252a3f2475f8d4d1aaa174c9158e58a53f2c5459f8b3124e2497c6038ebb1f6240d410e863124a23e1c6728bd31e3e3a4c8908cdd0bfe422c694887918322c8c936923724623d147418c71253e3a5c941856d1f2a3b2491c8a5520d63e8c87e8aa7252a3f247128ebf1a9a358c6aa8b851eca396468d8ed4a5072cbc596879f04ae38945d88fa11c464a0a66ecbd324be2c545989271180e3aec7d89035043a18c478f8e9322422cfc9288f87182e306c591926d19ca315462b8f2719ba2e046e689b902460a6479e8b292032065c14a90c91dc6402c7d89035043a18c478f8b2318e2259c91c8ec91f2a057c9538f5b1a49402e805908b178e34a46ad84191f923adc3ef88011f453d6e698880120c5497e58a8b2b17a63394702925f1da54a0e583824aa4bf3e147494f2d8a263cb258ad271162a3e1c6728bd324be4a0c9388b151f0e497c4dc8f8517022c7458a926d19ca2f4c6388e93224247b467e8f5b1d26410c67e4f5b9f2a3b2491c8a5121163d6c6ad8b5716a244fc9168fa09eb740347ad806316a643f47d052839e4e4a0c4dc8b1d24da33945e98c710ff61bac91c8ec91eb23e547d88257206a08743188f1f1d26448467e908b16662cd493c5283a3da3e1474952799f42072c1258d2b15be415a92fd271162a3e1c93c925e97932e2c5c48fc4a4f349e47ac923aa4f33ec481a821d0c6249e491d524b8f3e095c9255279a4da33945e98c711d923e543cf82571e3e3a4c89091ed19fa1bac93c525fa4e23c9c9388b151f0e2c749388b152476497c7c34f279f0633947938f671792087481a8fb11d7630049414b15962a2b3c5e9902f223644846008bfb1d26445459b8bd0a52b357c7e44c539a5249da62cc2c32041346e61f8369040a49ae89c8e092455334e8988eed19a54a8e6959293964248ca792c1cb1f4149e6845924b97622d447d04e2983023b02943d0231c6648aa936cf8324da2cc49438e2924e239a49368b3f23523a4c9259271206a3ec47ac923aa497)) (q (ReplayFast.packedGroup 6 0x493c67a8f551be229e43cf8b031c9a38146898df31642337c9818c3d0cc21bac71e8e73077613445c08e9123f23cf414888f5143636fc397913f1aa239c2928c32d1e2947e609185011f59432e6f58ecd1d763ec481a930b1e0e3b1c741911f249e33d49818e051f3e432c7638e831eaa37c40af879f1bd63b3475d8fb1206a2c0c726911f1c0a344c6f98b2119be329c5be9309239a2d2c82b8eb71b9a0a6409181991a822ca46928f3d23f245140b982e311ea3f9c6ee8ccb01b63264621930ca1970cb478a530d9d42343a985cdf11bd63b3475d8fb1206a39345818f071d8e3a0c88f8e051a2637cc9858bfb23ae4982985cdeb1d9a3aec7d890351e0e3b1c5818e4d1d06447c7028d131be62c847cf8df114f21e7c7aa930b16ee310461f8c3d1e2a39cc93784d11ab23d3a985cdeb1d9a3aec7d890351e0e3b1c741911f249e33d45f893031b3e3d545818e4d1c0a344c6f98b211a6e337c7cf8df10f3e4c2c6f58ecd1d763ec481a8b031c9a344c66f8df3261a2c8469b8af51be2057c3cf8db51bd63b3475d8b7d261247345a590571d6e37342e48299024635146a0906d1652349479e91f922862d7c8b8817305c60a446dc90ff1fce44ec24e8dbd2182432c13e8d03226d4c361968f14a61749bc6bd86610dd638f473987791c3e35949299087193e411c1968b5f1e2a2e0483685c91695475e6978b2120ae20fc6db90629e9f40345ab913ea3872e848e152079932481c7124df19be22e847a753039bd63b3475d8fb1206a39345819303194e3c1c7638e83223e38148448d131be62c846958ec91f2a4a8c59491d717f649846db9063107e415a8ebc2571f6240d45818e4d223e38146898df31a56337c7838f9f23ae493c7aa8cf517e24c2c9378c3d0cc215049868f1510a6149c5c88f0d15ce00546a68d931b1a3b8c7398e711ea2249c2cd8dd51f8d4c0e6f58ecd1d763ec481a8e4d16063c1c7cf8ec71d06447c70290891a2637cc981925117f64984983930f26263c52928cdeb1d9a3aec7d89035160639347838ec71d06447c7028d1319be37cc7cf924f1eaa33d46cf8bf1260e29e49518b29261649bc6bd8c3d0cc215049868f1510a6149c7868b911b26363457380151ce639c49298e1f124e083472f8f870ba64942981cdeb1d9a3aec7d89035160639347838ec71d06447c7028d131be634ac69b8cdf08224c046498c8f191a3a5c5cb8b9d174237c49518b2926062fec2309261170e41c46ad8d5f1ce6380461f92d70cc24c1422753139f6240d47838ec71d062fec9308d2b1642415c41f9291142a0514739531195ce38443b890b11d173ffc7458ff8a61f34ac59086b520ae20fc831530d8a824a8c12b879f1a562c842e290572012370c56f8e71249634646c68dd50a0244d479e91f91cce159c24e8fe6a617095c3cf8bf11f6240d45818e4d1a2637cc6958b2119be3c1c7cf8d5f20ae3dbc6ea93091e2a310442986390a4e2e4400a80cd1dc639cc5bd9268a6132df484d53079e862eb46f853059d220eea981cfb1206a2c0c726911f1c0a344c66f8f07249e3d5467a8d9f17e24c0c3cf8fb1206a2c0c7268d131be634ac5908d371e0e3e7c6af907120ae2da46b2909b1ce6033478a5303a4de35ec61e86610a8242043bc855111164b5c89a87bd1b1a44da980c75f1d914bfe6c98e50a5f74bec81352fd865a08b48d252fb9eae44e297cc27505e2480a8b3c4d10892480a57dc68915f54b4e64c849f1a1d3b7e6558ca9194a2e845d28edf1e7d33a667490189e7f40dc79f8ecb25a542ae8558f4d22cd4a5694a9138a5ef30846128da125eb327c8405223908a488a85dc0cd21754b066118efd25724b02979cfc914024052978cfb31eb22f32977c0292245444e5d4911322314bb645b8ff4a5d73b947fb52e99baa3ec421183810b9a44446848a831aee3fd2907c6eb0bfe483a973c5ff0dd64692725c6f908463a9c8c18ebb1812302c6f98d1325ca3ab43184d139a262bfc7255183a3063a4c78f8ead0c614b9670292df16622cac78f8ebb1d26301c76952e39e9a401418792e1a15e3d3485c900519124582872c63917de255c8724edb9de23b6a889c56d174e2e8c7888ca122254b7e96f8ebb166e3c7c7499188a5bf300474a91eca5bb3afc6c692caa5b34b6c9078c0518064b6296dcbff17fa4b666898cdea5af198495c52d5a0123e8472c8db3061e4012969cc631d113fce70f8ed7231a2f6c5eb8ff29ea315047a88e81234d4b464608f811f8a436c0515189a3123812967cdd51c2241ec81a8fb10846444477288cb1a12170474f52cd986e3aec7238d00a59709c44298bef188238b470f8015128e2e441a69012a5932874594525f928e2b8c92f52c7972e2e748494e15902a1c1439b8e15207d3c365f785270e2a3c345c852c598e62cc473b82571f2a3b248e352c39aaa0eac80a52c198462f1477e90eb1ae2463295ccd9325713d8655b8f60a07738347f34df19f2a15b42088ec91be240ec6518ca7174a3bc295fcac3257b394473391229e9f15b47a74d4b972e2e746a550f3a1e62bea95cd2b9231947fe6138c2323fd4aee89a92b9864e44ba95bcc992101459e6fe8cc7017e459a95aceb72403106490052b39f9240545008b26a5631cec7c052af9abe451449b8f6ea01335542cd90149fe33fc44879008a55b) (ReplayFast.packedGroup 6 0x4a7a968cea325a23ec47d9903917522c845be8e29253d4b4675f8d9913261bac3308c3d1ece33dc5c08efd116e36dc5288cff25d24b42879d23f206a3ec437c84231d4e3ab43188fb31d7630046528edf19ea3d0c78f8e931da643cc81a8fb11d7632ac7d990371dbe443c60586f908463a9c756863125ca30246898cdf1e3e32947a18d0118c2317457b8f1516422bec81a8fb11f663b7c86c879295f72bec7d886f908463a9c75686311e3e34047498c0b25ca30246898cdf1f663b7c6558c0116422be4966817321aa05cc6808cab1f623ecc81b8edf221e32947a18b210df2108c6ca8c3f22ba44045a58ebf170a4b5c7958e671932174c0ad832b1e163b047908a990a024bc441d8d18a1ab3d9c8b38b8121aa47e475f91fd1e412bee594829923ae393c8808b771e563afc3308d4f0776386c57d8db71a3143ce81a8fb11d76300467a86311e3e3a4c7698cab1d2e3b2c7d99037221e302c9728c091a26337c6808e8318c2317457b8f15164234dc96686f90846477469585c5260e3afc3308c3d21e634ac59090351f623ecc7538aa700c64c7484790fd1a12370c2cf90091d463a2472c8cd9193a00a46c692bca1e7381c7b390f3187a34ac5908fb11f66364c96b8e671c3e497c72d90090cd21f7c693931d1b8634249778e88a1e72ca414c859f1c9e2ec46938f2b1b5a14043348f2120120ddc3448e5b21e6286a808c79321b6435c0518b931c763cac6f38e249e772c847d88fb316fa4a7c714d0d90f254296749920ea53f36dc5288f81137233fa881c6f908463a9c75686311e3e46148c88ba9171a2e2459b8b43164234ac8818bf11a562bdc81a8fb10df2108c7538ead0c624b9496d8d9f259a3ecc94f90a51a562df46db909ca14b3afc8528c3d1af634ac81b92d70ef20eec73392530656443c85f8e291e562e146db909ca2073a8c14c859f211e44145538a8f0a922db46db909ca14b3d9c31e8b81213938a664f85d302b638a284ecb2115ea40347c0812315be455484e9058a53f429c396514f950646ba7ecc4c9138a3f1257dcdad0a023c841bb8afaa2bb26e44ec92f09e9740d46848ea71e963a8a703c5c51aca2e045a5900d0b922d5c9908f6aa5df336464e92eea47f2c0c72690a11a2637cc57b8f15247e42845818e4d1a2637cc7838c3719be4c0c98f8b291c0e1bac8dd4e079ce64c6c92e8e0721323d547638e82967b083489f50d5970235945908d3715ee356486a9101201a17245ab9321227d44065908b7d1696435686c87929d0312747f28e81214700a4826509f93723eb284bcefd1ec6394401490eea3fb30f43308d4f1cce12741dd87790ace43d40158f50a1a330f489a50999ab22e0457a84d123ae1cb43c9909921a2434c8fe913f041a44ea98dd31b170235942cf8299186e39dc5908d3715f22bdc57a8f810e5a1e4c5538063212e426484f90a321a2434c86a908f220235048be913f19f6452486b93231726285c0e28b3d041a3dcc5e6913b22ba136c96891fd1f560e047ec914f1df14c7e5818e4d2142344c6e38df31e0e46ec6da930314a24c7c739931b1702359461b8b211a6e2bdc94f8d651cee2c8469b8af915ee2bd43968793154e018c86d9097213e428c85290d3263a440c05191791e762e545c985c9142e0bd40e2908f1a8244fc8a48cfb167a2eac7b98b5716a62e6c5cc8bcd1f8a457426d901122a6247c7d55153a2a63ae294fcf81201a2b7c2e49321264644fc6a0929f20b54c8e5ab9272a643054c1a3917916e94c7e37591baa63b2c840088d33211d4c6e2688f551d8e3a0a98cc77925ea34f298bc4d1227d42867838e20a47f2bdc783923f21963c5478390a11d8e3a0a8a8cb211a6e2bdc17a909b0f2645f486b4ed98b3e349a838cfa11f6e3f241318d55164d42867839313160639348658d1319be30dc73b90371d0a3aec6958b212606190c7aa926124de17143308c3d214235ec5f88d9f1d7634ac5908aa700c6423c87e8dc30b3e00448048b291d6e39c42a08a0f1af2363489a877920f6384492990871b564c52850d22f16da2e045c28e731b26428461e8d7b17e2367c75d8af91b862b7c2cf801117622ca475b850125ae283c6bc8f3d0ef2399c70f856720f63844929849d20aa3d446d59070a14341648828d2721422a3c00b8669201239c41468ed9051a364c61e8d7b17e2367c7ca92d70ef2387c9298ae3210e44e40c08ed51e7d3b665948299176236b42808b511e7a3b647d08549143a21148a88bad17423d0c98b90ed1e66286c88786891e554c5e0078ea920a231947594d3d8ef2387c9299054a45f30f433085c51a563c1c5908d3723ae4994806909b165217246d68b5716a2416c693922f0cd239cc804901525ae39c469e83bb051a435c7488b5f04f94c567fc90719ffe193c7725313a4e64c1e5be8d5f1a562c842e293070b8a2df46af8d2b15ea1cb43c980632132434487e8e3d22854c1e806930916a2349c33490149c7b402489d50cb9e0e3882985c2f5211d49463cf8b2320c623cc7c051d7963a0a645a553039bd63b3475d8fb1206a39347838ec71d06447c7028d131be24c0c6f58ecd1d763ec481a8e8317f6498458191d71be54c0e6f58ecd1d763ec481a8f071d8e3a0c88f8e051f3e4c0c9278cf524a237ac7668ebb1f6240d49858f07219649bc7638e83223e))) (q (q (ReplayFast.packedGroup 6 0x21d2778cf131f6240d49274d279a5e2e1c5908d3715ee167c8059105142e45c48374ee199563264770869f209a127c3f38d0e9dbf3ecc5d48edf1d753b5e76b80149e272bdc78990351f621be42118ea71d5a18c49728c09259a3ecc81b8b211a6e48fc6db8bef1a4e1ec415b832d25fa19ec7b3926119ea3aec9788d651d0632946558edf1e863c7c749910f1da63104429911921aa3bc41dd8e1f002a38ac5c88f2b0a4e1cdc5c98b8326423c6c8a38d4d1ab235446ae8dbf09c63afc72c8f110cc21c449714d2795ee3c4c81a8fb10df2108c7538ead0c624b946048db7259a3ecc81b923f1a4e36dc81a8fb11f66469481c90bb234612447b38cff21f23b6c7518a1d08ce3b641828bc89a4f3aec6008ca51956340476f8cf51e863a0c78f8e93221e3b4c8ee91191a56349c7d88fb31dbe32ac81b910f22322bdc6048d010c623c7c4298c41194a3d0c5f78db7259a2be437c84230c72149c5c8877115ce00547be90b11c3a384470f8ee3024e4b1c0dd92011ece3424008915d1d7e198472f81a920b54b1e6558fb11f663b7c74b8ecb1a02318462d8c010df2108c978901325ae3afc6af92c71a120b8c93188749a4f2ca42cf8ed90cd2402472c8d2725e206ec7b3915d25b93bc66208e3f1e362dec75f8d991c593c6e78d90d31de1349e76c86691a56167c59090590c623c7c50e84671ede349c6af8f651d7e3fcc795505b8052469a8aecd651a562c8469b8af722ba2dec82c905b1de245e45ca90d69db73b6c81c8cff10a631045f7863917221dc45738e659ab634ac81b910f17522be45aa8fc9202a37540488db322263d8473291a698131be42118ea725b6469475d8c0918164bbe6898cdea57b3bfc9744fa79722428e00a8e171c3e397c0d490a29db334ac5908ed89d03375455e8e8110d244425aad0a708e5349e6958d270cd20c147d08b551f953b6e5d48ba7174640dc6358ca31db543e66958b211b9a149c751859f143a43740518bc8a4c732747444f13a47e3c4c93152c99926323c0474edd9926323c2274f139e0e0cb48dd5263a4c64932759c85318822fbc6bd82710cc209f42a88e9121021dc44cc8b90a4e3356c5bd91429e6f1f7c8fb52c79a563e6498e87dea4c73c1c61b8e772606498c6328c6b2389498e91f8f07237603347398d5b1aca12446098db7214234ac61b8e77160639346898cdf1a6e2be457b8f9524c64b1c6a58f3f0a461f7c8308f3717062dec9388ed49e6f356c6958f8716a64052931d2631cee40dc981923f1ab63cdc937910f04e2214c6208bef1d662e0c7858ff31e563d0c7898edd193e138c8a592c9172246cc57381ed1c5a476c87c8d871f4e45d2931cf551d8e3a0a8f3cc8f192635ec33092530aa2113a78dcd65164234dc57b8f1aa4e33fcc93752c99b9a149c96492709fe71984138885318822fbc3828e371c5646cc3b88e5f054a3d7a785c66104e231045f78f9519fe3b2c76a870523663c2c7524eb39cee40dc88782711aca214c5908d3715ee3acc8698ff32292054c8f393209d6735946208b211a6e2bdc7ca864319fe47ec7658f1319f64c845c98ed51c6e3aca869cd65164234dc57b8cfb0d560e1486993210d9617249314f0b854a397a7f9d1191e2636bc6f3884b09b63cac788820519d53cde6ad8d651a5639dc5908d3715ee2dec8ae8f1323f63cdc78dcb950b9e3c6a79bcb211a6e2bdc79b907720ea41648bf82f516e93c6e9909148a3f747ec67f515d9ab635948ae8f44a1ab0e142e78ef095f72e4c32f8e38a367387c00a8e2390a62e42838cc6b1d4944060ce8d8d257545766958d370a464b1c84a523fa47e457491f8b2f16621be42118ea71d5a18c488090351f623aec9728ca51e2a3d0c83886f908463a9c75690351c4636dc7d892cd164643cc8058b8114aa3d9c4ec92f09c4740d47d88b2b0df2108c7538ead0c624b947aa8db70df2108c7538ea3166240d47d88ebb195639dc81b8edf221e302c6048d1319be317c62d8ead0c623c7c9668d2f16462cb48798e2316ee2df45c08b851d7e3d9c79586611b3246cc64c85d302b6425c3bc8e6712a212741958f4b15f627647a88ec11002137c9788dd521a941c63188f1f16563d545988ebb195639dc81b8edf221e302c60492e51a26337c7498b2f1e2a317c62e8c5b259a3a0c6978af516462cfc37c91dd0d6a43cc7118b7716fa2e045c28ebf1ece3cac330907119322cc475d8c0b1812344c66f8661165e3c5435a8cab16462cfc59692d72206174c0ad87791cce396c24e832b1aaa3d447608dd515323f2497887df14aa3e8a838cb290b3e402c8478a5506de2a9c3ef88db0f4a4bc45d89155112a41c46ea83dd1e3644447f9824ea203493c91f515da49e40d47258fb0a1ab379c73d4afba63a423c6848dc312d63a6a852c59f24764b468828062a207364c95c8e1f24bd43ce6978b231c463e04553908f107e3e8a711cd2f164607d456f8e22a47f48fc81a8fb11c9648fc81a8fb1259a3ecc37c84231d4e2bdc5908ead0c624b9478a90f317162cdc5c49191230a469481c8f1f25b63a4c769910321124b4475391a517e218c478f9191166e3a4c76990891b3e2ea45c48b8b16862c8469b8fb11f6640dc0b98f3b1d7e42946bd8661187a3d9c5288cf71aca2e0467f87791cce4c644dc854524a60cac5af910f2022) (ReplayFast.packedGroup 6 0x17fc73952fd98223c1c5fd92611d8e3a0a745ce47223d4bc66959056a14b2c848524c09a23e498435a908899d32fec879926118da3a0a608cc112143392c7d89035160639346f990a11a253b7e5908ede98231be42118ea71d5a18c460892e515ee33a478a8c0925e24b347838e8b25fa340478f8853188232ac6528c5f18b62fbc3d890351f664c0c6db82b70cf63d9c92c86f908463a9c7568c11259a3a2c31892e515ee33a478a82b71ece36dc60492f11e0e4bf46808f1f10a631047418c6118be317462d8c0117de1ec453c8dc70a4e2e443b88ae7002a07b470b8e1b1c3a384470f8ea11dc240647a58e3f1eb644648d2913f16f63afc3308f76a4b33a8c92c8ebf1b32198471687790776387c7758e111d223d3485690af216a00545c8873708963c847ff8dcd0cf636dc6008fb313ee3d6c88c8bcd0b9a144c62a4fff9a1235dc74d8fff005606146c090b91c2a458450d8c89200e44da92cca7902be2dec6ac8f43228a379c5e68ddd08ee4964675875f1daa3cfa8d2d0b51d2236fc1068e590e220df47b08e7914354bf637c84231d4e4bf475d4ce99d1630449668f070df2108c7538ead25e24c0c674501982620a442b3901899d340d457b863125ca30249668fb3164203b43cf86f908463a9c6db8ce9132636648d28c0118b6317462f8c610cc230f489a877907763bf47758e111c3622dc81f8ce9187a366457b863125ca30244c98661226a0eec76187791c2232ac62f8c5d18b630046db9035259a3ecc5908af913ee1e7c37c84231b8e47f47a58f211eb6048c88c91f917023d9c4ec8fd9179940fe75182990b3e48cc68c91cd1f0234bc6d68d09170244647b3850113b23c845e692e91f6e371481f90190056112c74d51a59b322bdc60489931af636dc9668b211a6e1e7c37c84231d4e3aec8d28d9f17e21bac7b38661187a35945c0913526322d7c83685c91f013f6617685131fb23f148888dd5229d33a66db903515ee18c49728c09259a3ecc590879f0df2108c7538ce91b6e40d43188b2114f21e7c7538ba3174e2ea48c891a51e3e37d43758a511d7e3d9c5be8f43239a4a7c7c08de71a1244344dc829918d647ec7518f031bdd33a675d8c0118b6317462f8c611a023c7c75f8b7d239a43cc8068f81223236b42808dcd05323c847518f4b026233a44a84e8ba5e21be42118ea71d5a30449668f071d162fbc57b863125ca30248d78c4704e23c641388c4717de2be48d291a31b3e4a8c75188530cc2149c8f38b9115ce005470f8e5f035200a48d34f199d7630046558f1f1d264774429866125463a8c7d3c5271f4d46be6db8af70c624b9460492cd04ae1be42118ea7235e36dc5f78631164246448d190bb1e3e4a8c7b38ebf1d46310442986390a4e2e447068f12a35f3aec6008c5b18ba317c6808f1f1d263afc8ee8d5f1a564a8c8e6901525e63f247518db3222237548d78f191d3d3a2e31892e515ee3c5460492cd1642095c3cf86f908463a9c6db8e8b180234047418f1f1d26477469592a3261e3a8c82b911921364c248048b7717023afc72c91031ecd3a2e6db903515ee18c49728c09259a1e7c37c84231d4e3aec59b9191234a468c78f8d9f181e2fc46098d2b254632e47518d09213a0b8c5bb8b7d17023afc7b38d7b1d15440e330828d22053bc656189cb2109446667a8e951da54a6694c908098233ec481a924f1e0e46ec608924d065a3ec481a8c11249a432c57b8f15249e3c1c8dd8bf11b3e2c0c72690cb1a26337c7428b211a6e4bc453c879f1b6e1bac7398d65170244649378d7b187a19846a7931916be41b417a8ef09dbf0a647c04ef194f21e7c80690572646350489f51199ab24034991913e98233ec481a924f1e0e30dc86591bb16422bdc97892a31652304478a80cd1f6240d47398527249e432c7838c41160639346898cdf0c7246ec5f68853172200547718e1f15ce367c6db8f1324de19848f38e5f035200a48424f139ab634ac12b8b7b23ee37549344c119f6240d465c8eb71a562c8482b8dc3249e3c1c8dd8d791b3e2c0c72690cb1a26337c742879f1b6e304c608931315be49bc7c08d7b187a2e047398e8ba5ae1de469e907b1c2236ac74552f1a5e21be42118ea715ee3ab43188f1322323bc476f8fb1206a493a88cd24f206a3ec49728c08a5e3392c7d8903516063934850923f9a2637ca778cef1247e19ec15b8db70f623c4c5958f551d062cc473b90371a5e1be42118ea71d5a18c4590924f1e3e3b1c81a8f671f6231044298ebb194a32ac978910f14aa44647d190d50a463d0c75f8d990cc238b47868efd165222dc23392e919b93d0e6dd8d59251533767d18cdc9de33c4c59886f908463a9c7568631167e2cac7aa923f1de24b9475d924f259a3c7c62d8c5d18be31846528cab1d263d0c8ee92cb0df2108c7538ead0c623c7c4298c4117de2cc475d8cab1cee40dc8878d2f170e2c8469b8af7011229548348fa320ca460476c84df1d4618e42938b9115ce07b470b8e1d1d423b847958b930cbe3d945ba8e7b16fe3a0475f52cba5e20d344298c4117de2cfc57c8db703763d9c9658d5b17de34bc2118ea716f62d5497990151f9244446d98dd51a4e3a8c31c91af1dae2e42965cebf04e219849658b911b0636343b88ae7002a3a448568e1d1c3e44dc72f8eb3143631fc61791a718f6)) (q (ReplayFast.packedGroup 6 0x21e45e6525d8bfe3a2a774cfb1206a42845fd926118da3a0a847c1451e294c4e64c815b0ba631247288e670656389465b8d0ea63f1124879526f9d8e3802745ce8b211149ce1069272a45f19847d350a1a142319c7d89035249e3c1c8dd90cb15ee48bc78a8ca7260649bc7d890352142432c57b922f1e2a3c1c92791bb263e42847d893131dea167c633903521962bdc9178f151e0e493c8dd8c3716422be47c68d2b1db2423c8828669146205647749271227641846db90089dd33ec481a80cd1ce54c7e196924ca4df49bc98f8fb117da40d45818e4d2196344c66f8f0710a6310413886611f4e3bd40668e73186e39dc6958ed90cd24c6a98fc32d24994c6e6db849123ee28745e650e78b36402471ecb4d1e5d4c4e7d890352142432c57b922f1e2a3c1c92791bb2626319c7d890352142432c57b922f1e2a3c1c6208b031c9a344c66f863910a6493c8dd8bed0a4e2e445908f8d1a5603347398b7b1d8e3a0c7aa8927181e304c71e89271aca1dc47a680151f6240d48658f07160639346898cdf164234dc57b8ca71b86004417a8eb726424c447c38d871b0233646df820d21ce39c455b8a351bf938f68478a3102b21f7c71e9270a6270cb49264ded937206646f6522f9f6248bc77a9035249e3c1c989924d26361e7c98f8e731702475c7aa8ec71d054c6e8508c671f6240d49278f07262649349178ef5160639348658d1319be4c0c98f8e7326363ba492e90c721323d547638e829bdb3b54604531f8dd646ea989d0a11f6248bc77a859f206a2c0c7268c672196344c66f8f0716422be457b924f1a563b648478aa7262649bc98f86610cd20a6461b855f187e364c82f8c37195217148048d191ce236b42808b511e7a3e8447a83dd143637b445680af12ae3d1c802531f9ce62e0431e923aa45f3ec481a924f245e4c7c926522f9f6240d4783922f1d8e3a0a917cf55214234ac7d890351606393463390cb1a26337c7838c3716424c1c937922f187a19842e2855f25ae364c60883bb1c3e36b45ee82911e9a2b8c79e9139196a048c8028d191ce2018c87e9008a45f39cc6b28b8122a24b449174c11987a19842af92d71b260eec70f8e9115c6286c65b913898cf319c60890351c963ec2608cc11180630146338df31a263c1c7104c6798221be42118ea71d5a18c463390351f624b9457b8f0b1e2a301c75d8f1f1d262cc466b8f5d159e2d045fd8e6518221be42118ea71d5a18c463390351f624b9457b8f0b1e2a301c75d8f1f1d262cc466b8f5d159e2d045fd928d18221be42118ea71d5a18c463390351f624b9457b8f0b1e2a301c75d92cd1f664c0c6028c031a26337c2308c410c722fbc2938b91002a3b8c70f8771216a3a4457386311e3e46446db850f182a30640a28f6125923d9c5e68f131d7e198472f8a1b21ea174c73c528d845a4a32732cea31cca167c5d48b211a56429c82c4e65845a4a32789cb211e263992785cc110df2108c7538ead0c62301c63390351f623aec78f8e9325ca46445c68b8916622e2c9668cd71eba2b3c5908b4117f64c0c7858b6d16ee2df45c08ebf1ece4b9c9468d2b2162064c6c98c051806344c66f866108c23ec47d984230a824b5c1dd8e1f1b6e305443c8e9121723d8487a8ae31d4a286c6e288691e4244e44dc8ddf2222379c6828abd1f96442418250b1a1ba3a8a785cc11180e319c81a8fb11d764c0c66b8f5d159e1be42118ea71d5a18c478f8e93259a3c2c8588f66a1bb0a642cf90dd0efa152295acda9224d4c2e5908d3715ee4c2a838cd65164234dc57b8d2b20e24c2e3968793154e45e498590d6a1632ea4598903516422d045fd8e2920e24a349798fb11f66259c5e652f3937215147c050719a5618f484e4f0b8df2108c7538ead0c62301c81a8fb11d763c7c7498b3116822fec97e85ff2519349e44a8ec0a5fb34ac60390351f623aec5d48b411c5236dc84e4c679822300c60293031e0e30dc9668e771f62432c6898cdf18ce4bf47638e83223e349c7858d2718ce30448658f0718822fbc7638c051806344c66f84e50c72149c5c88771002a07b47488e1f028a39cc5bd8e010cc23b7472f81a9005231d2785cef5028a39cc5bd8b831c0208b484492a318be143c8388f0a9a4f319c6088f0725fa3b1c74192cd1f622d046938c671822432c7838c4117de4bf47638e83223e30146018d1319be139461b92cd260618e42938b910ee200540f68e911c3e051473992f309ca310431c8bef0a4e2e4400a8ee315ce38443b88b41045a42c46978e77164242249058ca5179a4ad490091051d6e200483552f39c02198472f8edd035200a463a4d279dea0514739822d2416349a670ce7718be143c5e652359b7e44fa652cd591a5e2c8457a8a55194a48d487d90fd19c240549799271141a2c9a5dccc99177148d691a913e98bf2c8413a8a55201532ae7728ffa994b022452a906a981341c47658cfea5fb30447838bfb24c23b1c74152b58b3e004495a8b2898cf30446fb8c6725fa30246528b81195530266088f0725fa3b1c7418df718ce432c9668fb1186e39dc5908bfb260630248798b7716fa2e047008e7318be064c6c98c051806344c66f866108c2301c2a092b9182a1de41dd8e1f1d2242d47b090f515c63b7450d91391cf206048434c5f9dea402c52a8879179932966db90f29957) (q (ReplayFast.packedGroup 6 0x295443c91b8a27b319c89e8f07206a3ec473b8f59238d44f689e92cd1f6240d4955513da392319c8cd8e0517962f1466f8bcf18023aec7d890351e0e44f47cf92a919e61e5458e91f10f3e46f48388b3f1fdd41c673990711d8e3a0a8ded1f114f21e7c6338bcb178a337c5e78c011d763ec481a913d19e62c74783919b1c0a49348de8e731ab63d3c94e50719702381488b918f20e147c66338e771be2471a677cc6719de18c478f532198ce39dc6f891c6a5574aac8b251bd963a47246338e77233638146008b3f1d763ec481a8f071f3e4aa48de87951dce2fc461f93210f3e471c628919b1c0a30846398c251d8e3a0c88b85c5043e40345be8b85239e332c6c98c9923e14c866f891c6a63f23948a1523984ae1e7c58e900d1f022c1c2e4906d2472351c80a5071843e40328e4cc67239240d47d88e771eb2471a8e4d1c918ce2f2c5e28cdf23362f3c783907117f637dc67990310bfe39cc5c0931f24c23b1c741525197022c84697844924a140c68458e47206141c663391c917962f1466f8bcf20e249346338f07233638149558fef1ce64c847ce91171d8e3a0a990ce771be2471a692ceb7165234941718a870ba6056c77d4f9d94f21e7c5c08d65164245447ce8f4f970213447a74e29970235945908d3715ee35647148b4b201a17245ab9321227d49469289056a487366492151c99642319c73b91c918ce39dc70390351f623d648e34e079b6e319c5e58bc519be2f3c6118c251e0e381c60c8c171bee33cc6748ca926162ddc73991cf25720eec748827c9c0f319c5e58bc519be2f3c7038c5118ce3c1c7428db71b6a2f2c5e28cdf179e308461192ab227a45946798bf11952473c6c98c45257647bc97b83bb1a7a42a47488f7a9c0f39cc9859070a3932ca48e48df1238d41c689e8cf2a61735946958b211a6e2bdc5c0930b1c0e41c27bdc55f1ef532a66958b7d260e42743cf8df1238d319e37c84231d4e319c65490a11d76460c75692cd22322cc431892df16762cdc78a81451ece3c7c749822d1672143c6db919118822fbc96c84e51e0e3ecc653930320723a8c31c852717221dc457380151dc63c4c9178ebe9e273c4c5e650399a562c848e48ed9207219a492e4b3798ce446465490a11d761be42118ea723063ab43188f1f1d262c8469b8fb317522cdc9668f8d260636dc6048c671952428475d8b3b0df2108c753918316623ab431892df1e3e3a4c96c9119232211849668f0716422e345c4920f167234ac97e8ebf18222e2c7518b6d21b930267b38b8120e22ce44b38e291702359459d8b3725e63e048068c09024617248aa91b0a5fb319c65490a11d761be42118ea7230644649668f0716fa4bf2852c19d1a9d2e2e88c8c191b6e1be42118ea718ce32a48508ebb23063ab43188f1f1d262cec59892df25b24b347838b211a1a2e245c58fb3194e4c0c9078d9310f2311459c8d2b214a3a8c84b9313001e37b489c90db1f0140ce65382c31a1e235c3f39084a233428437c84231d4e319c6548ebb1d5a18c459b8b31223240cc8d186f908463a9c6338ca921423aec8c18d2b20663ab43188f1f2322310459d8b3125be3a4c96c8853166e44645f692cd1e0e329c7d99037221e4c0c85d8f6726364b3437c84231d4e42ec7b38631166e2cc488c84911826303c6db8d2b1b6a3c7c6208b3b25be3a4c96c885317da40d45d48fb31b762d545e691af23ee43e498e8091143a34248898ea305c6369c31c931117214c6e75f82710cc23e9c7518ed90cd24c6a8d1c32d23454c76695931d02223cda819d0a10df2108c7538c6719523aec8c18ead0c622cdc598911916764b7c78f8e9325b24b3478390351f663e349818f152066468c88286311e3e46447498b211a6e329c81b910f1a1a2ea45c48b3b171636dc9078a511ece35945c09185164234dc5d48b3b166e38a479d8f81201a40e409185c922a9461675f8d99187a19849898d4f1bda399c7c0832b0f3e1cb48d8918522f2404460451059d463a4c5d48db7241e3d9c5c08e291dbd4af695e8d4ea2ab4554836917d158940ce8508c670df2108c7538ca91d76460c5988ead0c624b7c59d8f15166e4b348198c671952428475d86f908463a9c8c18ead0c623c7c8c88d2b16624b7c59d8f15166e446474992d9259a3c1c5908b8d17123ecc98191051a562ea459b8b7d1c5236dc84e51059d7e44146c98c3f1a1a2e245c58ca718224c4c84b8dad1b6e1fec0078ded242a436c68c51059d460a642cf9105151e15246db8b6d214940ce7b38b8120e1436e6f3879f21b646c40518e3b181142866338f8d1f6240d45818e4d21422d048198fb1206a432c7838af71dd23c548508d2318ce3ec481a90cb1e0e2bdc7748f1518822fbc8478e7321422c0c7268d1319be118461b8e7715f22d04653930318be36d461b8b4117f62dec7638e8324c2482c6708ca51652310431c846117de149c5c887711cee143c60a8cff1ec2443262fd26f04e219847d38ef51db2417c62f850f1799348e1168e8aa06737cc6898f0715563e7c8198b2d1a4640b292ecdb70a1e47dc50e8cfe9dd33ec481a908f1ce62e048508bfb263e49846368e82a11f3ec481a90cb21422bdc8478c671f6240d48658f0721424c0c774925d206a2c0c7268d1319be118461b8e7716421ad48798b7d24de304477a900b14aa) (ReplayFast.packedGroup 6 0x44c27cdcf891d4535ae69980111ad53cb69518ea29ad735ac4988f2c9e2f1c548984c819a56358c9534d0b9a1632047e9512d96fe451261bcc4104e2198472f4f0198de31a49245215987e4852870d0e11e0239de7728e9a9e2b345c78a4fb19c0a46d4741911ea463493c78391ba9f672c0c7268cdf1a263c1c7105237a46e2d0c6334ecb88223b2c6358fb32462319c8868f349d973ecc9188c671d963cd27aecacf232f2154749919719ae3d727d9cfb31f6240d473b91aba35630da57fcafd15f22aac57f912c97a72f4c6398ec897a72f4c78b8c669f6b30fc64c86891f6932f665e8f9a96532c0c726923ea38b449c2d34f5991823a8a8cacb2f166a46548c451b59d8e3ab47b34e8997c237ae7f589871fc93ed667292fa9f3f3e7c7108f550b8a3c525a1cf8f22164b366318f0e98cf319c9668b431f6a37ac6378c69221a3a22610cb231a5e48ca966d2cd184208b48da52cd98ce4b3478390351f6239dc7ac8c6f18d24712966d2cd1f6240d459492aa9adb2e546b64b2998420cb48da4c2198422ca46338cef17f6301c75d8fb1206a3c1c5a091b5236e39dc0a28e7325ee363483491c6a5ef4bdc6778c071d763ec481a8c67236a46dc7838c21028a39cc5948c471cee471c8cd8bfb20622d046038c7318464c046f88c2520d23b1c12b8ddd1d0644bc930920b0ef20eec69492a1210e3d348fb8baf1552472c228919ea5ef33bc6038ebb1f6240d463391b5236e3c1c5fd8c21028a39cc5948b411cee4bdc6c691c720d341a48cd90311f3e37c4763825725463a0c3ca92611a5249ea97bcc4717de4bdc3bc8bfb1682308c8978ddd184a471a587c467143a3e845878fb8984b466c8188d5b20d23e7c6f88ec704ae03b49518e830f2a49849058d29252240540fa883f161e3be2610ccef180e3aec8db8e77236a1c546338bfb1f6240d47839069233640c47cf8b41188e30846118c2517de05147398c1715ce005470f92bb1b0636146c38d8d21024c8438c804b04ae4c4475b8d2d239a49ec3ca53219be2471a93dcec71ce23a0c90592c2982f149c5f78c17172133be6778e9310aa319c8cd927b18ce39dc9908f07206a3ec47ac91c6a643319c9908bcb1d8e3a0a93dd27b249a30048c55321a64246d48db8c671cee30046cf8bed1d763ec481a8f07019a39cc8e38d5b233638149548f9f14f2095c6238c2118e630947638e83222e249c6808b2925461e540e59223202a3adc69a8f6b184e30846378c23184a2f146348dbf041a39c46c690ab0776116c8258e7d225e369c5dc4f6b9ed6452c5c18de71996326438290cf0656482476090271e7a37746ef820f0dc2262468e52879b1a4a1a680d19b1c0a3b1c7419117124e356c6108c73184a34047b5914b1706379c9038cca9a03309c6118bc51b7e08347388d8d21560eec95d51b7a36e319c6808bfb180e3aec7d890351e0e473c5ae919b2062357c5a08e77236a31bc63481451ce62dec7cb910d1d113e5e6b28a791d8e3a0c930920b1a524a8467d8dcb1f2d46de6338e771be231bc634910d1d1134066808c671cee31bc63491b71d0a2ca473b91b518ce466c7028c2118de31cc6128c691802367c5f68ebb1f6240d4783924d1abe03347398b7b188242340af8a791a9245146ee8e89221a3b1c6658e830e0a326488b90cf124e0cac72e9148a36f4aac81a8fb11eb247125e5d19b17963812680ccef1d7e473c680918b1e0d4aae78392aa9cbb379c7604e8598ce39dc6378c691d0a40d47d88f59221a3a22742cc671d0a3c1c9268ebb255639748da8f07019a4aaa72ece731cee473c8468c6918de39748868e889cbb2dec6af815f228a29e412b8d9f2336381463993011d8e3a0c88b89271ed645247a2820d16a639c480a8fa11a6a34b46ea82971d6e0b8c5078e5d236e2e848cf4e5d984e30846d38d911cb942368468e769797445c5959260a01f3bbc80751b598ce46d46338bcb178a337c5e791c9227a301c5fd8ebb1f6240d47838df71f3e33cc8348795258a463c96285ff2279463e739918f1cee1e7c6f891c6a31f3b1c58e8b8125e636d473b919b18e6308c7419261231e38c48068dcd053206645848b291f26057c7ad91f31d6e473c1718d99187a349454392bb19963d4c86291b8a36b2d0c6f58fb518de31a48868e889f2737c48e34d1d81da207c77c880d1a394c7e6a9931ea58b4724633913d180e3aec7d890351e0e3e7c5fd90690f2a2f2c5e28cdf179e37dc6798b1d233640c49628c67233644f45fd8c071d763ec481a8f07206247247cf90690f2a2f2c5e28cdf179e37dc6798e771f2646d412b923b16ee2df48e792c11b260aa498286b51a524b0c7388c1523fd4c165fd926118da3a0a91dcc67180e3aec7d890351e0e2fec91d86b524c231b4741523b82be2c746118c25201a48ec6d68b09165248b48e78c452572064c98251b5a3362fec8188c07236a31cc7ca8df11d8e3a0c9308193187e3de45be8b85239e3b549608d9323de003c60d91389ef31ad461f8b1d236a308c6128f811ef237344dc8123033236b48dc8f3d1daa09f454c8e8718ad4b167398b810c7a4b1473b879f1be2471a962d00d160e4b149308c6d1d054b166ad8d29258a4052982d30504f9306e0498c1aa0d32cb48b24f93a3362fec8188b1d0f3e3e4c6f88ec71d06498435a8d2920d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1db4729920997e62fdc8414d1182b64b4a66bcc9d19b2448a5b9cd1f16e52f4e70292daa23b112486f4db183523b2257ec2a51d912c5e6028afb99e6337a8bcc0a9202604f47154b7397fe2ff486652979a3e301460190cc9b133e549804fe79a3e40d455592cd08463a9c75686310b8a4c1c6958ecf21da1e7c12b92f1254641a4804909b15be3a8c5bb8b8517623f9c6d6850117b215047908e011dba46d46c48d1f15563a9c75686310b8a30fc695879f04ae4bc48048adf1cb639645d8837d252d362672d8a1b0b2a3cd27f3c5c515561e7c9788dc315be492c5d88dd50a023c8409885671fcd4a5e6d68501252e286a74ccd2f04ea49da966d2252599332e6658c66a44b319c6128d0d244945b66c28dcb220e41ba757cd1f17523c7c9668eaea61f447c7358e0521124c3c78a51d39d7e447c7028c2725b64982773d12121164224773923f23a539a667c908b25b547065968b3321bd3abe757863098e71d7c88650d79a3e46d26ffc50f09222f2a8dfd1bf18cd49269248c66979f347c75651979e2a4a048cb8bc5179e33cc6ff4bb99d96305c6868ef29a7f300c5fe8e959d2a4a025ded147177a29e46c24bbd98ce2ef42ee84e31b7e2e9c6b28f4519f6353469f8d411ab635746c28bb9165e49dc59190d71eb6418c7658c731bae419460b8ef32216108c8e086311cfe347c78f8ba5173e2ebc64e8df91992368c7348f8322da3b1456190c30256380475f8e991d8e396488f8c0518063c1c84490cd206a0ce46c48d091afe464a5dccd1f120a2e9c5dc8b73164224ac71c8ecb18e6480c7498f1f22f218c25dccbb917262bec671906d162e37748be905d15f22bf46d8911d155601945e99203207a3a4c66b8eeb245634425dccc671d96419460b8f3518c639fa855cecb20ca305a613cebf1d32447c6028c031c0a4bba833cf0d1d45437e8c492db19ea3b4c7b5cc0518064bba92dc83f15be38ea8e0d1791d952f4e6338ba5173e2f4c8e08df91992132c7c18339193e368c92d5179a2f241965d28b9f194637e28bccd1f174e305c77984231d4e3ab2901caab231248fc96d920298e731cc6378f34a1af2e4c6a08b2321ae45e435b8f6b20c9435e5918b931a8234fc86b90df20ce19047b5c1f51c7141be8b8906e9a033c7c19585fd1cce33147418ebf222f48ac72c4e69a642368c64f8281099639a43bc88c30b4e3f547e983391166422488f8ebf242248ac79152a99c0a3c52600d11f2111462e77190e109fa3f8a988caab247e4b6c5e553219b3a366c8448ebf223d3e560af8f95221948fe6028c03247d36167ca910d98ce332e61292259d6e48947644beb9ac202447b74dc99c66397a648c08924ed388e31c8e229c3b325c0c08c4d1d8141e683c8e1d192221d298ac95105be4c52793c2e31e4d39b66338c6b18c639fc7368d0d1d6d3f7e61f8c6b093e421c64b818120413d0655b831d21e147f64c98aff23f92c6e5cb90949f3336d46968f9899d736bc6f08ceaa5e72e0458e92f298af310c1bb8c569a370a346cd8d1aa3a32e042e791d0a5372c6c94d511b9b32311c88d4e039e82380a69ccd391fbd45a669c9168a2ef2e748bb4dcf97f2347c6e7517397ee45ca648cc9117d6372279acf3519964432764cf351d92443260bcccb0c853ade7648642a223444475b527b943a3e827a8caff1ea138366208e0c9f6b0ddc7da4efb9b763bea79cc7bf1e713aee2bb8ebaa50f30f494352fb989a4bea8f3cc3d23cd47a664f91e8a5a7310c9694f0d988e3c328fccb1d23f136266c78d88a55b0834956524b8b8a492a768cdc71da138de6248e36a53734c494d51df88ee44b297bcb8525ed41a631e9068a5af30f496b4e2598923892908cc3d242138b66238e2ca1d343a43af52b9988a4ae2978cb1925e149b63df926c9dcf447477351f396f647ca8c6cc4523192f2e5e591dea23b447457f51d59a2e475296dcd1725b5398e7318f74a3971ed48314bd197a23fd2940d2811c09482e5fa8bf7198d4b3677992cd1cd930966338c6518d649227aece9924c23c7c75f4e9996563c7c75f8f549dab108c68452439bc2490a79acf3518cf347c633511595c634847e9511da1162cb4599911d17f64452915cc3d1b1a48aa92bc49724ad48866ae9140a3b32a1c9554b13833233b267ecc991d8235cc0ad8cfc962f2c5c589906ca50b3a3c42387bf25093ce66d18c97230d4c6679c93189a7b3ce469e5197a32e476275acf390df23ad4910910a9cdb3ce47364ecb9daa3b2a606cf391819410679c9040a22b465c88a4cd799ae3a62656cf391959414679c9050a0ab3ce482a50539e72414a85fcf39217d421e79c9086a08b3ce4822507f9e7241fa779cf391de544767ae911c9d2f3a5c7654df19e721582919cb2124654c066ac8b7b2289308e13a9188a3873b2c74b8ce51daa384c66450439ac2410a874d0e90302024c8e152479c26491c818c75f1f2a057c8218cc923372e845d2919e9f0b285449391889e733ce46db8f84a0d32e0458c879f25e22b7c7c051c78d3e449a914ccd924514afe6cd8da5257d4bde58c837b1f01349e64c8d26a54f358c4cb92a69e733ce463351b7851a44e28e2d1c51fa53aee6d28c95230d301e42c866d1ee93b366798df29e733b3479c529b8f6a4a6a677cd2b20ad383631c88531fca38345c852ab9b32) (ReplayFast.packedGroup 6 0x39628c1d277168540a66c282d717362e5c0088801205142862f28f7b85fa3dd2854d0a90ef23bf498587771b463694843924905fa301a854cd1b24554c2e61287791dfa1ddc7e98c350502421a68dc9cb1586492284dc705230d3d4e96684231d4e36145438f05a5263a8a888cd8505ae2e6c5cb80110a2640a26e2cd8524c22f2c4b38b431b6e49da689cb031c9a319c7188e211a26337c6e28e73165234dc6c28d651b96356c7458d511ce21c446ac926f033a264c8888f05187a4a241dd8efd1e9a22dc5e88ff506ea3d4a6e2ce311d8e3a0c7808c671c623b1c741911f1c422ca46c282570f3e42246e28b41213638c47638e831b8a2cac0669260a1373c547cf92f120124c1c738909b24de2e1468d91bc99532e1c6e54ce998e62e945d086c30c964952873cd850e0e095c5ce8b9921cd37166338e311d8e3a0c7aa814518ce38c47108ec71d062ca49878d84a22336146a68d971b9635947394f0596424b342118d850de2053478290569f17319c7188ec71d06447c5818e4d2196344c66f92cd0846361434b879f17322e6c6958d331a5e3a2c9308e6b1b3a3e2c6ce8ba5174231cc6c28697259a2e645cd8d811b4e368c6d28def249237d455b81c70bca3dd46ea8053067244445a184c91ba63af46e28db303ca43c473882a90e5e49d27c5cfd51fa621246ea83390de205348888b431a12132477a8ebd08ce2d245a88bb11cb932fe5d28ba118e63abc74992cd0846319c81a8cbf1b4e368c6d28d091bde49246968df51dce17947c58f74997f40d47578e93259a108c6c2869718ce2e645cd8fd51fa621246ea8eb11f163b9c6968d291a12480c3c388fb1686132475e4f8b9baa40d496684231d4e361416b8b9b06721bc40a68b431d4634244f585131f153fbe6d292489ba341c45d28ba118e6112c31f82c31bea37bc6d1916b2256127c92450718aee11ec92451bd984a3cd460b8c631cfd2de65bc8c9920da2e0c7654e878126060492a4ec59b2204947ea51f1980a300c7374d6f980a300c6b752bd97d22f948404e0791ae3b02841cbc11786410294ecaf5223e38149884ecd955630146018ecca553447c6ff92a8a62f354410693169b5b36b488591911de6108c7538bc517f62aac7aa911f1632095c3cf8f9d253a20d452890891a564bc42e292a320123c1456f8bb11d4639fc9258b511ce638c46ea901524de39c46a6828d210536b68c88ef308462f14555911f17f63d5458c8f9d239a4a746d68a0f1e0a342497890351c0e42226d6cbc517f62aac7aa883b0f3e2c644dc8bb116b22d2c5bb8f9d23223bcc88f89f71b5a379c92d8fcb25e2422468184231d4e3ab495e4dad95562c648c88ef3178a2fec7aa883b0f3e3e744dc8b4b16ee2ec45ac8dad1556473421189f7193e11148f890571b86496c782883f1bce36ac6bc8fc51d8a37547434dad8a022d446d684231d4e3ab488f89f7237a41c455591911de6108c7538ead178a447c6ea88af1ba234ac7f74dd19d4e2aac82b92931b863c147518e7f1ce638c464e8cd924de31cc7fc8d93257e13dc93f8f29242941c692d92f11fdd46f65f88aab239a3a9c7568bc5223e367c4fb80ed04ae3f147d0883f211246f48388e731ece40d4751926f1a123c847db8d151af619848f38d99132637146ee8d4f23ea1de41dd8efd1cce34f483d8e91116e23d40158dd11436421465f904e9c0f1bac739529d9a6a35e478290569fdf422483892bd9ce63d9c81a8ea324de19846cc8993257941c65fd8d02a37b2f1488f908917f6254477e8d031ece4a249374e8782563fe28f8c4231d4e2f14555911f1a5642248f8844508463a9c3308d9913261bac67b8e730ef23bf481a8ea3116e34249748dab1d0e3f2a8f8ce010dd646d2743cde72589335e03d8cd69ca73a9c81a8ea31a1229cc7684c7d9b26485470492109c3b02447dd4c979b56325c0ad86af1c3a39848b54c7ba2522592841ccd91afa31446228ea9001e1db477e8e1121063fe45fb8c7b18fa39447294c1b9c623b1a812cc9d245244ac684869f1de93f0e73d8b4f1f8530d67e98cb51ff9408e8118c35204947be62482c320453de62488f14a3ff19ec5289196a60b366c90852c19b2e4852975d07b1c224baa91dc38d18923b02862cf671d1546e61528c49093e40827a9cd75246134968da8e009e0336d42ff8d02a147347c8514c679e02319a7d3cd1f1f4d465668f9194a463347c9184fb39a3e3eca5a1cb4318cd3e4e5a18c669f63347c7d851b59a3e46d2778cd1f1de13fce68f8ff2a197347c86550979a3e425a927cd1f249d493668f924c98db347c63652279a3e489a90ecd1f2439484e68f92129f1f3e3c63350cd9a3e4332871cd1f21c539be68f8e6ea217442c6334ead9a3e3ab2826cd1f20993d7e68f8f5ea10b347c84250ef9a3e43ba63acd1f18e940f668f903c9cff39fc6334d6f9a3e35ba83ecd1f20f938c668f8f069ce7347c739518f9aee48a403d89511ff14b1664f91749bef3b1c7418e6aa2e745cc841513d9baa2af47fe830f1d61472647d8eb09cbb3814844832d1e2947d661e899323e9382e13882a51c56382c61b508d8a82397a742ca03224d4ad664f869f25693e5e0ad8c990586343a8e7cf951ab24512903ce831a3b3dac5e54f3d9afa3cf28e3cc9d1b4a471a7abcc3f058648547ab90209e7b)) (q (ReplayFast.packedGroup 6 0x4704890902f165e380c94e8e83167e2e1c648923721523b9c96684231d4e3ab43188d850e0e2e745cc8dcb16ce2d745b78c271a3631147048c671d5e3a4c890902f1b0a1e7c44f8b07201a06ec96f4e099dde39647978fdd1b7e36e489c8e0924312ce659c8d8504ae35541d590029673396477787871a1220047df4f59a23246d46ad8a151b963da45b38dd52292379c7ac8d1b1b36435c9154f59a5863962935c28d24d53fae6338eaf1d26448481792df9d9a465a648cc6721523abc7498ee71b0a324496684231a2640d463390a91d5e3a4c77392df022234247538a1d1d4602dc7f58ddb238244848178b351c06072c94e8f591b2e366c88c4f599d062d046d392cd08463a9c6c282571eb22cc463390a9259a108c7538ead0c62361412b8ce91fa61ddc0038efd2426432491f8f5d1abe40527acd1b51ab64052648cc9124053a161d58fdca47f311489887151fa14b7e63390a91d5e3a4c77391c1224240bc6c2825725be319c8548eaf1d263b9c6488d84a5bf437c59a81091c06072c7d050d79dfa399c86b4feb98ce42a47578e931dce47046c28f051922480a782cdd518ce3abc7499121205e361412b8b350212380c0e58fa0a153344c81a8c671d5e3a4c890902f259a108c7538d850d2e0b5c5cc8b9b172e42a46ea805306721bc40a68eb116863a8c6848fbf1e620ccc1d88aab240647046f4cb350992380c1e48ebc966f2cdc5a14df3865a3c52854d0a917f6319c6f990a91bd24b6c68d91e31a2642a46f492db155640d49668423231e3424888909c9be737cc68990a91bd24b6c5558f051aea367481a92cd08463a9c6c2869717322e6c7f58d13215237a496d8aab259a108c7538d850f3e4b7c8388b31237a3a8c727832d1e293fae7fa8c1314a236cc5f08a8316863ac488884c91a123af46d392e925d63a8c19e8b3105c63faa6f9cf550dd6446296fc37321ee063445b8d13215237a496d8aab1aea367481a92cd084629445a191111a12369c507922925d64b7c7fe4de9a1522cfc5fe8bff18ce3abc7499121205e4b342118ea71b0a1e7c70291952312447c5998de918ce381488f92cd084642a4375911914a22d0c6899035222234248c792109bd32aac6f48df320fa1de43758fb12232346c88d8cf3043e2c742688b81201942765289236a1af1ddc8f850a99d5e3a4c63390a921ae3814940911f0bfe446286bd0a9259a108c75390d70bfe427486b923f1b0a42a42ff911924c22c7c7b585371b3a344c81a92cd08463a9c3cf8e85205248fa742cd091aee36dc4b3822d16863c545c08b371fea3e047428f58a13b46d4700923f168236143cf8db7045a3c545be909c966f4b342118ea71b0a1e7c0b98f591f01446675792cd08463a9c7418ebf223246d259dcda706e643dc0c68c251fa63ff461a830f210e322665992ea9d0b369c1b990f7031a30945988fd31ffa30d48438cb119663a1497592df89da4922598c74b0cda4922782d2cd08463a9c6c281731e09435e85492cd08463a9c75686311b0a1e7c6338bcb1eba3a0c88c90d716622aac15b8f1516fa2c646db89d91f0226e45a14b31a152319c96684231d4e3ab43188f5d16ba2f2c7418eaf1d2636143cf82b71e2a2df458e8b3119d2367414692df051a33a45718f291e8e34848f8930b187e322296fcc3f22712cc672c8d531b962e1c86f8f531c7a40327cdcb5d1b0a372c5b88b6915564b342118ea702be1e7c8a29057169637746e18dcd04063e6a88ccb5d1b0a35946ac8dca9c7b36143838b9d17322d2471e4f539b0a1c1c5ce8b9916ae2d447974c8995c634846748c511a1649247bdcc771e793bbe61f8ce918a20a3489c8ae31e523d1c69091f12616342c9248c9d1e794c2e6c08da50f3a49246418dfca3e330947e98f751b4604948294dc5938a370c798518f9dfa1ddc3bc8d1b1af636746128da71aee463a854cd1b1af636746899035259a108c61290a91b8a47c49888e8323aa346c6ce8d131d5e3a4c96684231d4e36143cf8c67261636146db8f5aa617480c9858d1b1b3a344c81a92cd08463a9c6c282d70f3e2e6c5cb85131f7e3bbc2e689c51b863a8c7588a871ef6399c644849d1b4a3fac27e92489ef7446c8ec8f1516ee087c891530ba46e4c2c68d8ba5174231cc6d18da51bde49246fa85e505fa3dd43bb8efd26094c2e985911b1e2a2c747bd8d1b187a47627bdcea305322d2c5c089d921ad42a66848da71aee48443bc8efd0eee463e7e98ffd186a421c6d08cb322e60c3c97552119b4e346c6ce8c252422492464e922900f6463c89287770d5e30d485f5123963a20ec84f4c89984a1de477e8e670eee12747e98ffd186a3fac6449087249232c489151f19b8a2aac68d8d9d1a2640d46338eaf1d26448481792cd084636146128e05250247b488f91f1252e3a0c1dd81d722363b348548da71b463694684905324924a6c2f28f7b246d42a696684231d4e36146128fd3186a33a482991b5050211248c14dc59d5e3a4c6c28c671b8a4a048f68db712ce460a6e2cdc51d0642a46898f531a3635ec6ce9035259a108c61291111a12369c6bb8c3d22621de477e88b70eee3fd47e98c3517ea305484390411b4232c495e50a9a46e344c69b8d1b1b3a4b342118ea71d5a18c46c2879f184a36dc4ec867b236a3c546b28b811b963b7c6a88ea32152) (ReplayFast.packedGroup 6 0x36946848def249237d446292d90bca38245558d13259a108c7538efd1cce1ddc7ba8dd524823a8c18e904ea5b34b647b18ea2a3cb478c3bc8efd22e61ddc6bc8fd31a1247946ea8f30a09f071c82750fb9a6e4b342118ea71d5a319c88c911f1eaa42248fb8f6721ce39c296cce0923922aaa692d2df1a92382455590a91a2640d49668c73174a2e846928efd1e824b641878859024a3ac49248df51bde326c8958dc3206a4b342118ea71b0a0b5c6338b9b172e48ac8e491191d46447c50190891a12232c79852d9a5be35246928f41169e30947ea85a71a424b6496f8d491a4a3d047ea80072186169c5a78e09155642a46899035259a108c75390fb1b9e3bf46ea8d79259a319c915837d0e5e4464802911f12ae422475892eb157a040c91b4dcf9b9e181c8e48ea29b9f35e477e8d850d2e4b346338b99173648ac1be872f223240147aa8db312ae3ac49758ebd020613245a150fba5be35246928f411dfa382468990fb1baa35247ea85a720f6373c96684231a2640d468481d71d86001c8618e0921522f5c9668c67033a2f7c5f191191fda447c75888cb21112f5e39792cd18ce40145eb895722663ac488c88cb180143ee9668423206a34245558d8505ae2e6c5cb91e51e614b6682a92d5888a4b128e4d2931b093d067048d13206a4b342118c73174a2e846c08da71b4636946848def249237d442c80711e8237547ba8007218637f48038cc117c243c27a0caab259a108c75392411d46071c7a04d259c1230941548d251b02368c6d2905124920494038872f1bf934963bb92df1a922d3c6899035259a108c6c282d7184a2e6c5cb8fd31faa3b146ea885920a2492464d916b1bae020c7dfcfbf1a1135267048aab1a6e42a468992cd08463a9c6c2815f18ce41c468d8b31237a4464751911f211247dc6a48d24a5bf2d3c6cf8e091b2e33a496f8d7b1a36311464887791dfa003c3bb9139181e47240078ce9184a368c9609050a3933f54824853b22e54b7e7578c6725be2d3c7048aab1a6e42a46898d8502be095c63391c9169e33a46cb8e09155634dc6899035259a108c7538ead0c6236140af92d525b236f459f8e0915562be457b8af51b0a095c5d48d5f21f638245558d851a6e357c6e5815f16d245146ee8ce91b2e095c7b78dd523e246da87dd06121f636dc95952d9967e319c8548eaf1d2646b4890908b1b0a1e7c0668f15184e1fec91b52d59cb2354c6e58b6916e2451482b8ddd1b86167c8e68ea31a12369c3038d79141e383a8e4ce83223e3d5470290891abe3dbc6e58dd516d245146ee91c91d9e3e6c0668f14a39333a46cb8c25001e1ddc7e98da32582414296fcebf1eaa42a46338eaf1d7e447c8448e0119d2365c7048aab259a108c7538ead0c62439c72c8e5b236e0df45718f4725be37547ac8b430212344c81a92cd08463a9c75686311b0a095c7d092d523914b7e7048aab1a264b342118ea71b0a481c59892a31d45481e6748d9723e246da873cd5521cd383e7e98e0f1ff1309e5be89b924c92d3e7048aab1a6e2be457b8bc3178242a468992cd08463a9c75686311d5e3a4c6c2815f04ae319c5d491dd1796420c82291f71d063bf487b91b519d2324475f8d5f1b962da45b88b8719de37c495790e71ede3a8c72c8dd51fdd32466cb8d1b188a3942704cc671a3a42a46038e09192234dc96684231d4e3ab43188eaf1b0a319c8fb8b4f170e2cfc6e58d5f184e2dbc8da8fb1240d2d3e6488d3723ee2d3c6c88d13259a108c7538d8525463a8c59891bb19d247c48db4e09992234dc96684231d4e3ab43188eaf1d2636146338e831cb235546e58b8721ce437a68ed11f1c0a4b6c68e4c0798ce3abc749912121164b6c7b591dca36f30fc8db4fef966236447e98c071fdd47c66c88ae31e5234848f851f79b0a35946ad8dcaa377319c96684231d4e3ab47b38fb125b646ea5a7cc911a2640d47578e93259a108c7538d8505ae095c6338b9b172e37547ac8b4316722d3c6488f5916862ce46ea8d13206a4b342118ea71d5a18c47578e931b0a095c63392411a1226947588fa11f9223ec6af90df184e346c5b791f7245646d43bc8e8319892d3e75186070e4234247588fbf0666437c47d8fa096df346c6c88ce9187e49aa59cceaf1d26319c044810921bd49066c282d717362e5c9204f599baa344c81a92cd08463a9c6c282d717362e5c3c385151a1249047514c919d5e3a4c63391c12152344c81a9121205e4b342118ea71d5a18c46c2869717322e6c7738c91246e3d6486f8b351c06072c94e8e83167239645b78927169e46d47048dd511663af47584e099b223bba5b7cc671d5e3a4c8e09121205e3d6486f8b351c064a7474192cd08463a9c756863121523b9c59c8e591b222dbc6ad8d5f236a474c6748c451a3649aa5b7cc671d5e3a4c8e09121205e3d6486f8b351c0642a477381cb1b0a095c80a4b399b0a095c6aa8e3d25853d6663390a91d5e3a4c77391c1224240bc96684231d4e3ab43188d8514f2095c5c38b2f1c064a747418f5918ce3abc74991c1224240bc5978e03253a3a0c648923721523b9c6899035259a108c7538ead0c62361416b8b9b172e365c59c8d9718ce3abc74991c1224240bc5978e03253a3a0c8548ee7259a108c7538ead0c6237545b78d551dde39625b7cdd519d2365c6338eaf1d26))) (q (q (ReplayFast.packedGroup 6 0x4b342118ea71d5a2c94890902f166a380c94e8e831d8e36445558f051dde3d9c49381cb1ba649e46d38d351b0a095c16f895124f625446d38f051b2242a469a91e52326342c924527b968649ec7518b3105c632ac7fe509ba59a108c7538ead0c623abc6c2815f18ce377468d930123a530be6d38f051b223ff49148b6f90b24922717d0a924f2319c7578e9322422c146958d2f1d1642248458c0719f246b488f8e2f246e42a46a092cd08463a9c7568d8514f21e7c5b78f671e9e124478a4e2f9b4e3c146c890a91a824b342118ea71d5a18c47578d8514f2057c3cf8b6f1ece3d3c1788e2f1e2a36fc507837d1882214c9038e672182476c13e8ebf251630bc9808de71096377484d91bca40f369c7828d912152350469a92cd08463a9c75686311b0a29e44ff84f7000e3fe47fb807b1dca49241878d0b1ffa379c68d928a96df3c148548d411d5e36140af8b6f240e3afc6ee9071228a2dfc8de4dd398ce38c47108e8b1a562ca293cd2cd0846319c93c4f05a1524b342118c671e0a306c93c83391686014c7828dd521522c946338eaf1d26448481792cd0846361434b8b991736374c7588d091a6637a49014dd3a15235046c28a790f3e319c81a8e311c423b1c5948e83160a39ac93086eb1ce63d3c1968f14a4f349e46958d2d1556342481a8fb2a4f33abc74992cd0846319c7738e8b1a6649e260dcb2518ce3abc7499121205e4b342118b2f1a5e34c47018d09253a40d460d8e82a4f349e47184f059baa42a46a08c671d5e3a4c89092cd08463a9c6c2869702be2e645cd814d0f0e181c4d28b431e0a2aac5828d2b1a5e3a2c844908b235a38c488f90351d463a0c7588b5b09923af46e98b4904c63c8471791b51c1236446f28c73051a3ed2704d1bd23be2dbc75f4f058f0e2d0c0a690a9164a3abc7498c67180e34ac6948f0521bd38be7578d8514f21e7c6128c67227e3d3c7178b7b1e2a46f47f98ebe96b7361434b8b9917362d4c5ad8ebca15342a47048aab1a6e4b7c5a091f120c20dd48ba91f71dfa47945a183bb1e9a1de470492df21522aac69b8b4123e241841ff90fb033a346c6a48d13206a4b342118d8505ae30945cd8b97200a331c4be8431196a0c3c42c8d7f210e3ac49248cb319624bac8938dc51a1145d68fb83bb1e9a1de470492df21522aac69b8b4123e241841ff90fb033a346c6a48d13206a4b342118d8505ae30945cd8b9722ea38248548aab1a6e4b7c5a091f106ea41828bad0d71baa401412a8859024a49248438c9b22ea3efc89351f79c1243ec68d91e2a0c34b342118ea71d5a18c47578e931b0a319c83092cd08463a9c7568d8518ce47dc8da8f671d0639c47358d55195141867459089235a3d9c88f8b871d06372c6a88e58a3e343ec6a492df1c1233a46228c911dfa003c7accc19227143ee6a492df16822fec7048aab1a6e2be457b90a91a2640d46338eaf1d26448496684231d4e36140af8ba921f633a47ac8ebf23e233e48308d5f1a962da48a28ddd2392473461f81931d46342489c8da70c0e44528f8ceaf1eb23afc74190a91c122aac69b92df168243ec6748d49259a108c7538ead0c6236145c38dcb1aa639648f890a91c122aac69b92df168243ec7ac8e83259a108c7538ead0c623abc75f8d85170e372c6a98e590cb20ffc58f8ce91a92344c81a815f1bba41c459891bd1d462dfc8ac90571b7246dc6e183b10eda2b8c684907b1c223d1c6d39275200a35fc69251f1a36e35246899035259a108c6c282d7184a2e6c5cb800f0eda2b8c1d691f11e8234846ea8fd51d8a216485f9249193645d48958fbf9bae01e47df4f59a15238245558d3725be2d0487d8ce91a92344c81a92cd08463a9c75686311b0a319c88f8e6b21122e1c58f8dcb1abe35547008e5907fe19648db876d15c63d6483d8e111e8e2cc49858ea320ae0df493a8dc3076240146bf8d251a113d667048aab163e35246c28c25001e1db457183ad23e23d046908f591faa3b145a18859217e02249248c9b19e2418a692c15d19570c3c65550fba59a108c7538d8518ce446488f8e6b21122e1c8fb8dcb236a357c7004d49a5be2d047048aab1a6e36146338d4d1b2e366c6e59119170e39aa96fce09155642a496f8d491b22366c87d4d49a5be35247048aab1a6e344c96684231d4e36140af825718ce34945a791f7236a3ec47418f5523c6380489e8d5f1d9e372c7b78b6916e237546778f9b1b864abc78a8ea30a4e3e225a7cd2525be352470490a918ce422488f91e32231349669292df169e367c7048aab1a6e42a496684231d4e3ab46c28c670ef23bf470f8127002a47945909299169e4b342118d13206a382496f8d251dfa47945a192d91a1235e46d387770ef235246cf8aab1a6e3a9c6c28c2523ee4a8c89e8ea31af6181c8b98c351ffa41441878c88a5333a2c8448f67223e359488c8d7b17e230f47e7885304e238ac5c891bd13322e4c5c19298a27b319c96f92cd08463a9c8da8e831eaa42a47568f671d16344c81a8e091a4a47945a192d91a12369c3bb8d491556361412b90fb1c0244f46af8f6ea5b3444455551e5984a0bf414090509a4b4b7c6a48b4f1b3e382455590a91a2640d496684231b0a0b5c5cd8b971a4a43ec6bd91e52152382455592df1a4a43ec6a48d13206a4b342118ea718e62e945d08da71b46) (ReplayFast.packedGroup 6 0x350469a92cd08463a9c75686311d5e3a4c6c2815f18ce30bc6958d331a5e301c86f8d9d1f6640d4684814d1b4e2f4c7418e591c7a3c148548c2f1a56301c96684231a66319c7d990351a1205348c792109e0b3c148e98fd323be1ddc2d38ea3204a3fec7678e111c6a492431f84fd1e4d2f4e633911f17a64982782d0a9185e34bc6a08d8514f2379c67491bb17064522617cfa921522c9496684231d4e3ab43188eaf1d26319c8ea929d1d0639646178d8502be2dfc98f4c2fa3a6366c91a8efd0eee32fc6948c1b1dce05348c74cbf98ce42a459291d5253a3a0c7638e311f524b342118ea71d5a18c472c8ff71a823abc7498d850e0e2e745cc90df001a3cbc10691bb19d232fa91acd9b1f524b342118ea71d5a18c463390a9164a475494e8e831cb23fdc6a08eaf1d2636143838b9d1732426c86f800d1fba36e461e912ea13742a46338eaf1d2634a460d8ee7029a4842940cc67259a108c7538ead0c6234fc7578e93244e41f45ff9280a3ab319c7578e93224240bc96684231d4e47527fbd0a91a82319c75792cd08463a9c75686311b0a057c6ee90711a3646f47fb91d29f5342a46a08c671d5e4b342118ea71d5a18c46c2815f1f52426c8e992351bba41c47fb91bca46b48d46178c671f523abc74990a91836437c59a8b25224240bc96684231f6640d46848d331c064a747538ead0c62426c8e98d411b0a29e46f38ce923762dec5a6928aa46b48d47828d911fa63dd46d28b6e9fef2dfc8a251d59c0646548ea4b4d969a450284dcfa921363c146c890a91a823abc7498d8514f230946338d1b1fee1de477e918f21ae479460d8de719d22d0c86f91bb05e245245c18ee523793fde68d922a9dcb1efc42390869ffb390c66f4c2fa46a3c146c890a91a6a30946d38c2f1fa630d47fe82df12a241441878ee519663fda7d4d09b1e0a36448548d350e223ea468d8993033a3fd477f91329f5342a45558d33160a426c38892351e0a36446a08d35259a108c6c2815f18e62e945d08fa9206a34246d38e2f1fde2df48a28ddd1fa630d459d8df51fea37bc6db8281166d3fbe5558d2f160a350475792cd08463a9c6c28a790f3e319c75f8e011cd63d3c78091b49c5f42a45558fa91a5e426c7578c671c5e4b3421190a9155634cc81a8d091b4e34bc91a909b1e0a36446a08ea71b0a057c7f78da7215248d47828d911a82361453c815f26022dec6ee8fd31bce36dc8a44fef9ade33a47f78fd31d4641c48ef91bc9c5f3afc88f92611c0a0cb478a4d6fa59a108c7538c67236a3ec47418f15065a49827d4d0a9155634bc84d8c671c62432c763926f1d0649847d490a9155634bc7188ec71d0649846338e6b213636143cf8c2714a248da7d4c32d1e2948d684d8f051b2242a469a92cd084636143cf8c67000e3a7491a8fa91fea481c6db8d6f155638bc4c981731a66342481a8ef51c62432c739926f1e2a2dec76f4d6fa15234d478280071d3a426c6c88fa91b6e481c91a8c1b0eee4b342118ea71d5a18c47578e931b0a1e7c6338d6f2426437c7d99197206a3424699921d043e2f6c3bb8ec31dfa48aa5edd1d316fa2c748064fa98eee3bf484d92cd08463a9c75686311d5e319c3888ec31f52426c38890a9246a306c5ed8b7b1dde46ea5edc00718ce42a49668423246a426c3888fb3206a3424699921d00863ac460d8eaf1d26437c6d98d411b0a1a5c53c815f17322e6c7b88eb909923dcc91b89d923753ea691591d29d8742a46a092cd08463a9c75686311d5e36140af8c671bba41c468d91bd23a62dfc8ab5235a13642a46a08c671d5e4b342118ea71d5a18c46c2815f246a37748388d1b237a3b0c38891d316fe4512761d23520e246f45988d1b1b4e075c76185a7000e3a74861877721d6426c7828d912152350469a92cd08463a9c6c28a7902be30947fa92071f5236dc5e08bc3155638bc5ed8bd925e6304c975830f1fe240146618dbf210e4b546f3914b1ce646d475191df1c0148d66d381d721663b0c0038e9d2186169c3bb909b1e0a36448548d352452492442c8eef1ff6010c7fa9207246a11d45ec8bc117862aac8788ff1200a4bcc6608c1f14a216546ec5235a15234d47828007213636442d38da71ff6010c6db8eef0eee48a4924885921863bf46a092cd08463a9c75686311d5e361453c8c67198a3a0c90891b50e7a474c5bd923520093fee708907b25d63b942988ffaa40f04f47fa4eef800e3ca46c88ce9236d38be87b8bc117861bac2ff9044a5e734bc87b8eaf1d264b342118ea71b0a1e7c633926123da41147418f1512ce46d49798b42a137426c6338e2f21522c947578e93224240bc7738d2924062cd4701929d1d063b1c55592791e0a364496684231d4e3ab45b98a0f1dde3d9c6db9206a137319c71790a9164a3abc7499121205e3b9c6949203166a380c94e8e831d8e072c5a08aab1ba640d493c8f051b22350496684231d4e3ab43188d850d2e29e40af8c2517322e6c7778f67124e426c93d8777000e169c77e90ed2452430c915924923a64a2c42c873d16f63dc46f38f871ee63ae46df8eb1241647a483f908717d22f9c0e386bea4f738bc5558c671d5e3a4c77390a9164a44848178d2924062cd470192cd08463a9c756929d1d063b1c6c88f051dde3d9c84d9279185e319c7578e931c5e3b9c8548d292406)) (q (ReplayFast.packedGroup 6 0x2f1c75191451bba34bc6958b051d2629e43cf8c671f5231cc854919b1aba36140af8d651a6e372c8a28ddd1a5e34ac7578e9318ce12bc42986391da2057c8a28ddd14f22d346f38cea9da346b44b58ed124920c7424f8fe51c1a036c61c930c9f533c547a791ad02e625ac7d48dcd14e63e042a28b429f533b44924831d1fca036c75092d299d3437c6038b4d1e9e136c78a867b246d3de66b28c732152466c6ae8d851a6e372c6978d2b160a29e43cf8c67223e39ac9308f4f1cb948d663990a92336361491a8d651aba3de491a8c3d18e642a48cd8d5d16ee319c7578e931b0a29e4702911f223233a463990a9233635745bb8d8514f22d148a48115188646f2674d189169a045462191bc9ef33de46748d371f5133a661e8c732152466c6ae8b77259a108c7538ead0c623abc6c2815f18ce2aac8e991570172310c8de4f79987a31cc854919b1aba2ddc96684231d4e3ab43188eaf1b0a057c6338f79187a31cc854919b1aba3abc8868c6719d2359463990a9233635746c28d371b962c145bb8a790f3e2d347a781151e2a313c8de4ce99cd63afc8188c4323793de655591d322ae02e462191bca46b4b342118ea7236a48d463990a9233635848869031188646f291acc3d1c013fde5c38fa99a5e372a854d2cd08463a9c7568c67215234d47d48ff7155634ac69992350b4e3de46748c31186635bc81a8d091b4e45cc6cb8d9d218935be6748f79187e39ca674cce91ef235bc91a80071e52169c8548ff7155634bc6958b0515ee2f0c5e08b251a8a351c96684231d4e3ab46c28c2518ce2ea483891bd172641b48be905d168241fc5988ff717862f0491a85a715562bdc8548d2f17522c946a28d6f1a8e2c146c28ce920e246f45c9906d22fa41745a0907f0dd63de46b790a91fee2aac6978b051f52350496684231d4e3ab46c2879f1ece2d6c7384b31a4f23a2c6d38a0f1ece4b14960908699d33de46b790a91fee2aac6978d2b1f524b342118ea71d5a319c67491b51ece3ec47418e8b1ce239ac59892609ef335bc8548ff7155634bc5828af71a822c946a28d471b0a29e45d48f7924aa35bc91a85a721523fdc5558d2f1a562c1457b8bc3178235045928d451a8e319c7578e932242361453c879f17522e4c836917d20ba2d045a68f4f20fe212c90b5255988646f27bccf791bce49545a691bd20be2e4c5ba4f799ade48d42d390a91fee2aac6978d2b160a2bdc5e18bc11a822c946a28d4718ce3abc74991211b0a29e43cf8ba920e246f45c9906d22fa41745a08b4d1e9e41fc425921696eb46045ba5217a46e485c7bc5071a0e248d43bb8e611ba135be91a87771cc22ddc6b78b77246a001c79487771dfa169c8548ff7155634ac5e18bc118ce3abc74991211b2e33a46489139183241fc68186eb019a3afc8458f8a9adf35bc5c191bd20e249546e84d6fa46a169c8548ff7155634bc6998d2b1f5234d496684231d4e3ab46338e73236a3d9c81a8e831d1634249308d9d1b4e367c6b7917316fa35ec7004dd1993240846e88ec09f172df478a5235a1523fdc5558d2f1a564b342118ea71d5a319c91a91bd1f1633a468d8b83170a46d47b38fb11e2a3a0c745832d24c1346e63390a91fee2aac6958f8b19d2379c6978b051f52350496684231d4e3ab46c28a790f3e346c741911f1cd642245a68f671ce22d6e7a98e3d201a35ba5a6cb4d22912cc68548ff715562c146a08d850f3e3d4c71e900d065a3c5268dcf8b19d2379c91a91bd21523fdc5558d2f160a2bdc7d48d41164a35146a392cd08463a9c75686311b0a29e45d48e59236a45245c98e3d20da45f482e4f8ba46a46f48548d41259a108c7538d8502be3e2c6ee8d1b166244b47008ec71c623a8c7c58d1b246a46f48548ff7155634bc6958d411d5e36140af879f18ce477c75f911f1cd6498470290891c9e0cb478a4f8ba46a46f48548ff7155634bc6958fa91a824b342118ea71d5a18c47578e931b0a29e46338f8b1b4e30bc6e991ad211240d488f8e831cb22d6c71e8fd31b2e366c90f8b3d23693e2e8548ff7155634cc96684231a1240d47c55235a1523fdc5558d33259a108c91a925520e242a47fb8aab1a5e34ac7d48d41259a108c7538ead0c623abc7498d8514f2319c6d38c2f1ba646b48449035223e3a0c72c8e3d16b63f4c6cb9321236a2dec59e52359a1240d491a4b5ba15235046c28707259a2e745cc8dd5134a3ac40f28b5b1e5d48d692a907121523fdc7c58aaa985f36740a68fd2a4ab31cc5d28ba10f7e211c92a4ff7a1523abc7498c2518ce3fdc61791bd246a34bc6948c1b1dce05346d38d9d186a42a459292351a5e47547d492cd08463a9c756863118ce4a747418e59183630bc8de8ff71d5e36140af8efd2136474c4728f0523e633a48da52359f5242a46a08b25259a108c7538ead0c623abc7498d850e0e319c5ce8b9921be2f4c7418e59246a319c7d99035185e46f47fb90a9259a108c6128d2b1a66301c6848d9d029a369c61a90a91a56301c966842318ce3abc74990df1f6640d46998d09029a35047d48ea71d5a18c45e98e831cb238f461791bd1fee361453c8efd24223c146f38ce9251646ea91ad1d5001a3cbc7ee820d11ca46ec8e98d97246a3c2465f4c358eee3f4c61a87bf20a13c1673092291932310c924849f204130be7fb8fa92152) (q (ReplayFast.packedGroup 6 0x3abc6c2815f223237747bc91451d7d446691a8ce9184648dc6338e211c6231cc854919b1aba35947578e9322424b342118ea71b0a29e412b911918ce33a4702911f18e642a48cd8d5d246a3abc6c283bd02be2e645cb8f85246a33a4611923718ce38847188e05223e31cc854919b1aba3abc96684231d4e36141de8b99172e2c9491a8ce9184648dc6338e211c6231cc854919b1aba4b342118d8514f2371c43e8a73247236dc8a48de7204617f44b292811dc62aac0b98fe51a660c747299248964b3a8c3f185571d7e3eec6cc8de71fd622548114f859fc23e146f38c23246e36647f5889520453e168a28ebea233422c88c902b1b9634dc55592810bfa3e147b4845122923a8c6f38a73204544666338ce91c0a447c63990a9233635747578e931b0a29e40af82571d7e44645928d2b1a5247548c49157169a072c7684b45a37a04545c18fe122922d346ee8a451f0a4624751908b168a48e27c2ceaf1d26319c7c2502b98ce381488f8e83259a108c7538ead0c623abc7498d850e0e2e745cc8d2b1a522aac8c4928120561de488b4feb865617f47338e51250148e66338ce91c0a447c63990a9233635746b292351b0a372c88c8d3723b22aac94087789847319c7108e31206a381488f8c732152466c6ae8eaf1d26448496684231d4e36141de8a7917322e5c26d8fe11f7637746ea86c1012224c4751908b1a12308c5bd8ebf23b22a1c0ad82e31609308e8a48b4d18452c16733849d1fd133a68549235259a108c7538ead0c623abc6338ce915564b6c582923916f62e0c5c091d3237a3fac6bd8f79114a446c64c870517de3bf47338e1f066a0cac00a8ec11a1e19ec7158cb71d1a232498c523998e642a48cd8d5d1b0a29e491c8db718e642a48cd8d5d1b0a29e48a48c732152466c26d92371bce2c146748b292622357491a92cd08463a9c7578e931b0a29e40af8c67227e2d1c63990a92336136c91b8de719d24c447418aab246a4b342118ea71d5a18c46338b53041a396464c88951d7236ec7bc92d29d732c146c78c732152466c6ae8d8514f23dcc26d92371bce33a4594903526222bfc8ea92351d5e4b342118ea70d2e057c3cf8b9917363afc88c91571ee234d46ee87e31d723b047518eb1065621f40218e9d240e3c5458e8f4e968f480c5a38c732152466c26d92371bce2aac96d8aff23aa35746c2879f1b323de480f8b23193222545838ec1201a0cac7f58e6722352d1e75f911922ae2d1c6988c1b1bba1f8c11b8ea314e6408c2fe89651cc2384430d8ee3259a108c7538ea3206a361490682e31d3e407487087dd1fc548e68de81151b6e452284eceaf1b0a057c6ee8f7922ae3afa811cec12046325484e501f9ef236ec96684231d4e3ab43188d850e0e319c5ce8b9919322254760832b1a02399c7ee8db9225d2c16674931115fe475463990a92336357491a8eaf1d26361453c815f04ae319c7738b0518e642a48cd8d5d1d5e3a4c6c28a7918ce04545c19149169a407a582d1bd160a319c6398eaf1d263b9c9888e8316522bfc8ea8d172152466c6ae8d651b0a29e491c8e831ef236ec6338c731d5e3a4c7739035155642a48cd8d5d1aca4b342118ea71b0a29e412b8c990e0a49e46e58b6716ca326463990a92336357496684231d4e3ab43188d8514f21c1c6338b9d17322d348158de725a52d969018a151eb63da48a48d091baa11446f38ea31d821c5417189651dc63fa291ccf15170218f48a484db246e2c7491c889516ca2d8c93c916c960b3afc88c8b7b1a52455c8a19203161a2d34768c927052e3e8280fca152405427624f9248a5a7340476052799ef236ec6338eaf1d263b9c55592cd08463a9c75686311b0a1c1c5ce8b991a5249e4901902b1cb2340491592d31cce335c9244ce998e642a48cd8d5d1aca48d46338eaf1b0a309469b8dcb1a5634cc6978ce916f62e0c5c091bd1e2a42743828c99246a42a496684231d4e3ab43188eaf18ce407c7688b41259a108c7538ead0c62319c7d4832d1eb9407e8e98fb3206a34247bc911b0ef23bf4733833506564b4c6878ec10cf64924161901f1b52383284ed089180e447c7f98ebe99d3359463990a9233635746c28d371b9634bc6958d351d5e3a4c1de8a7902be319c5cc8b9719d246f408a90431fc22d347dd8ddd21be39ac8d68dd51d7e36644c98b052139383603d91269ef30a941c692489f534a241968efd21053b4668b8aff1d5e3a4c6338ba921be2f045e1832d045a37c2582cefd1ca133a66748d6518e642a48cd8d5d1b0a34dc6e58d2f1a562c1457f8c671d5e3a4c8908a790f3e3b447d492cd0846359463990a9233635746c28d371b9634cc7bc8e831d8e38c481a8d091a5e34ac5828d3518ce3abc749912114f21e7c7068c732152466c6ae8d85077a2e645cb8d9925123bf484e8dd5046e3eec26d8b429c1b46b467c8b4d1e9e136c78a8491246d3b466b28c732152466c6ae8d851a6e372c6978d2b160a3abc7498a790f3e319c86f8c07169a3d3c26d8f150cf648da7d4c993240a3d3c8d6509d916e31cc854919b1aba361453c8ff51b6e30548a4908309b64272674cd6518e642a48cd8d5d1b0a34dc6e58d2f1a562c147578e9314f21e7c6338ce9259a108c6b28c732152466c6ae8d851a6e372c6998f791d063b1c71890351a123a9c0af8eaf1d7e) (ReplayFast.packedGroup 6 0x3a169888c732152466c7578e931b0a095c3cf8c67180e358c7428d37163234ac6e58b69170e437c2e28b449d0b31cc854919b2622301c6b18eaf1d26319c8e08ce9259a108c7538ead0c6236141de8707173a2e645cb91d5253a3a0c7638e311d0a40c48e98c45213a0eac7ee8f2f1b7236fc94092bb24be44ba84ed311180e33a46338c731d5e4b342118ea71d5a18c474991c123aa40c48e98c451d0a4a747418ec71c6242a48cd8d631b0a0ef45cc8b971cb2396c14d928124564aec92fcddd1d4611447de528199d2319c9888eaf259a108c7538ead0c62301c81891d3188a3a146d787791c3e4a0491392db24bd40c67428c7318ce4a747418ec71c6242a48cd8d6319d24b342118ea71d5a18c46c2815f221a40c45be8bc7237a427498f8ea3189a43a464c815b1cb64a52742cc67253a3a0c63990a92336358c67492cd08463a9c75686311d5e36143838b9d1732362c6c98e591d7e23947425311a62233a46818f9f0bfe2aac69b8af915ee2f0c5e08ce918e642a48cd92cd08463a9c75686311b0a319c5d49083179637c477e8e83170e34bc6e58d611aae3d7472c8c4521493e7e6818aab16323abc7498d8518ce3e7c6398aab163234dc854919b1b0a1e7c6b18d2b25e2372c56f8b691b6e3e027cfd1ad1a5e415c41f8db720c5340e9888c671d5e3a4c8908d8516562d0484192311a063e7c9888b4121063bf45558ce9259a108c7538ead0c623abc7498d850f3e319c41d8c81184e47747ae8c4525113e7e6e992369a073f9c67c4dd393b233a2988caab163233a47578e93259a108c6c2879f221a319c59f8bfb2622374c81a8db70ff62d0c4dc8ba51f022ddc5c28b7d237a43a464091ad1a06140475f8f211b263de462b8e331ca1320663990a92336361412b8c80a49b2d245a8900c9ba72c6469b8daf18e642a48cd8d8504ae1e7c6338e311ba649347638d631d06372c7358f9f16d22d168068b5120294c463758ce998ce4b342118ea71d5a33a47b38fb1236a3a0c9888b451a563a2c88f8d2f19ea397452892369cbb319c96684231d4e33a47d891b51d064c445a28d2b1a5e39ac88f8cf51b0a1e7c72e8c67259a108c7538ead19d23d9c7d891b51d064c445a28d2b1d1634bc735911f19ea35046c2879f1c7a33a496684231d4e319c7d891b51d064c445a28d2f23763ab47b38d2b1d16264c6cc8e73206a34cc6848e6b223e33d469a92351b0a1a5c3cf8b9917361c440ce8cf71dfa22dc7fa8dd512d606146db832d1d463ac478a88c109922ec45a88ebc9c7b39c47a98e3d174a0cb478a4e5d9c02309c72e4ba593722ec25a2d2cd08463a9c6338c7319d23ec48da8e83262239cc81a8ead1ece48d4854919b1b0a2d146a68d611ac6355c7008e8b1ce22e945958f551ed614dc4c9819d1a9e3bf445b90291a1235dc7fa82371b6e460a5d2cc67259a108c7538ead19d23d9c63990a923362d146b18e8b236a3a0c88f8cf51a9a35d46ab8e7123761c446b08e011326067491a8d4f1dfa22dc5288b431f623fd49888e73206a361416b8d6b1a1225ac9498ea2968b36145a28ddd259a108c7538c6719d23ec48da8e83262234dc6e58b691ce6057c5d291451d4638045b8c1a9005249225a2d2cd08463a9c6748e73168a3a8c5d2cc67259a108c7538ce9236a3a0c7d89311252636125a2cc67259a108c7538ead19d23d9c5a28e8b174a46f48da8e831f624c4469b8d851b9639cc81a8b7112d621f4684911116852dc66748b87237605cc96684231d4e46d47418c671cd62dc45b48fb1262248d46c2879f20ae370c8738dcd095e2d2c78a50e79fd2439c6748b87237605cc96684231d4e46d47418c671cd6447c67a8fb1246a36143cf8fe901b63b3c75090231be6309450f89a120a137ce5a18c271be5439e24e8e011cce47625a2cba5237a4b342118ea718e633a48da8e8318ce3ec49888d371b0a372c5c38e6b223e33d48dd8b711ce640d491a90a92336095c6128b451d46439c96684231d4e33a48da8e8318ce3ec49888d371b0a372c5c38e6b04ae2e847b750e79c022fac67792371ede370c5398dd505f63e24684833d01b63b3c6bc81031d424c548118caf143e421a5a2cc732152466c6c2825708a23dba5d2d2cd08463a9c6338c7319d23ec48da8e83262234dc6c28dcb170e3ab47b38e732152466c1de8b99172e2e9463392cd08463a9c6398ce9236a3a0c88f8cf52152466c5cc8d85077a2e5c8dd8b451f7a3f844578a51246d2e967458ba51d46439c7008ba11f7a0e247dd50e7a15240c48864ba1a59a108c7538ce9236a3a0c6338b871cd63ab47b38ba11b1a439c7384ba199d246ec2a092cd1ce640d463990a92336108c17d8d09012248dc6339235184a394484b8e6705be254424e9200974b31cc854919b1b0a0ef45cc8b9708a229147de4b459aea33a47399035259a108c7538c73236a48d4854919b1b0a0ef46128c6717322e5c05c8389148a38047dd8ea3132636646ea9097116e3fd45288a8316861d047584ce998e642a48cd8c671d5e3a4c89092cd08463a9c6c283bd14f22e645cb8d5d19d238847188b4518ce33a4702911f18e642a48cd8d5d1aca48d45d28ba11d5e3a4c8908d85184648dc88c8b6716f6372c75f8f79205622548458d991fd6408c7b68f7ea233319c6748e05223e31cc854919b1aba))))) (q (q (q (ReplayFast.packedGroup 6 0x34ac6af9014a3cf31bc5f88d9f23ce3fca796cf2d1b0931a664c8c68a3a730846c2523d9b4a1d2c91e4c29943630a435f4afb9d1e32866508df49637003c94e8193163641427d9cb8722c92ebe6c2800f16be45fc8408c9f20a22ebc94e8afb1f653a566378e94967331bc5ff8bfd20f937f642c8dfc9c9b368c7ea4c0798de36147108e8b25e23c525cecbef10a60d345c851d59b0a31bc555911f211234ac82b4c37877a3612811c9051b0949264fb8d84a37b0b5c6c24e1d903e3612886c0ed1b093fde53c8d8498cf1c1c6c24eaf82be3612825c2571b0934e63cf8d849cfb2fcc5fa8ff497ab149c71151e1983244e2742c1c7156e286a954cc6f25514ab65e18bc10dd617fc6064e2397de388a7cacf9516f64ab28c6c4610326286a846c661211934766378d1ca36f31146c98d7b236e31bc3308c451d2246346228d931b3e35ec3bc8efd001e4a74742908717e2494a8c6d18d23c22f5456189cb1dba3d7a8dbc3bb23c22b0c4e591b71b3e324c6468bf11cf946de63783ad253a2ff46cf904d1d9243bc7099051236e368c6078d3920953a166cf8c0f246d4a763619214a46f3bf400787791b462c6c146917296a729e412b892722962d4c7e34fbd98de311c6cd89391c4e44c45f3907d0ef13eae71d89e51f553f866c19130972f310c6bd85d30e2a411c72f8b998fb22e4295ccefd25714c4663785c50d6a39aa98bcb81262d3bde6998b191ded309e6138f1496272e145c98b12960731bc581509398de4734901511d98de35745c08d69169a44728ffc96723fd425e6378c3f17862f046c9909710f2424a6f7cca3194e37d46f7519b97862f046cf9040a58b0d7c96250a99d5a18c2650cca11bf1320623d91be9d2f32643828ec0a0ef31cc53c8d6517262e0c67d914920da08048bf90769d0f3a1c74b528598e64a12923cc73248d470e63991c29c5331cc714519d98e6467293fd27f1d2d3e0e6398f82a2df45bc74b4e1398e6384a8bdcc7322f533966728e96a35331cc8d44df998e637e278ecf1d1d2d37be6f78e96a0e731cc839510798e6441a5c7cc73171d429e63990a6a1b331cc86c4bab98e62eaa747cc731d1d41d663990749f6731cc83b519fa33e3a5a664cc7319912bee90d8e7298a702246294ce99b46327c265916aa1271fec8204b1b8c9630fc89c4e6d9b1646da6b4cd5d170245227e0c6ab1f8222ac7e5528f8d0235a49474c6997e24202637cc6f18d23c3c73f51a19d2e46847368f0f1de545364d9914ca01f35ec62290469dab3ad48078ed4a20330f48804e9798e63a5a8bbceb51d6142566398af5227642545184f959abe34ac69b8af915ea35947ca9271227628c48bb8b1b212531ce6398ce9019a2bec6398ce91b6e1fec7d98c8116852bee5558afa98e731cc854919b2622358c7d95311a622377463990a9233636141de8b99172e3f847de88af253a48da988d31115563a1463990a923363abc7498c671fee4c448868ce91c3a46f48748c4d259a108c7538c672492408c0a28ce8a04748c48418ea31dfa39848118819168630dc5ce91d49fef3c548f68ff71ac63eca924d31117862f0467492490656051460651d5a6222aac6748c732152466c96684231d4e3ab43188eaf18ce3afc7ae911f24c23fdc6b185ff21114c4663990a92336319c7578e931b0a095c8e0931123aa4a745a18db71f66358c0488f691a52437c0e58fa0a49344346748e1d237a43a462684af20461f9c46b9248a6232bec6749311180e393459c8c809c9b06ec91b4b9d98e642a48cd8d611b0a0ef45cc8b970fc61b047de4e1d9c3a48dc94ece8519d23abc74987fb037621e48cb4afb95f63a147578e9317fe30148cb4afb98ce4b342118ea71d5a18c47428f151a7e3abc7499121205e2bea70ed0a918e645bc70e8fb39d0a33a46338eaf1d264484988908b1e2a03340a291dc9c3b31cc854919b1b0a0ef45cc8b971ac63872988ce8519d23abc74985ff056e1bac8cb509f963a427a742ce8519d227645a18db718ce3abc749931123823ecc8ea929d1d063b1c7189035259a108c7538ead0c623614383879f221a2e745cc8e4d23a62e946ab895b043e2c1c5848b851e42480c8de868906ee43a47bc928724ee39646a08fdc9aaf2c744dc8f809c9b3a1467489d9168636dc6398eaf1d26319c98891c11f664754854919b1b0a057c3cf8d6116fa450c5848ba497d32fa45f3827c9f673ecc6a08d85262239349498d569c9b319c581cb031c9a432c9774d5799d2319c9888c731d5e4b342118ea71d5a18c4854919b1f6635848e98c451aae2c647428d951b0a1e7c7518b7123b21de477e8cc5001e3a0c72c8b77237a2e146e98b431b6e4ac25bbcce9221a43a48db4fb39d0a4c4496684231d4e3ab43188eaf18ce3fdc7d9903516ee46f45e9900d16fa474c091829919323c849218ea297a7319c9888eaf1d263fdc86f8bd316a22d246c2879f17612dde7fb8b8520192f4e9888ff717a63a0c6338eaf1d26437c6748e851b2a4b342118ea71d5a18c46c2879f221a40345bb8b8516fa46f48e990e91ef2407c9358b431cb220ec4dc8f5317613fde69b8ff71b09403658c8db72622319c7578e9321be3ecc81a8d850f3e2d2c6e68bd31d0633a47428d95259a108c7538ead0c62443480685011ea6066472d8f21237a1a248748c9925f5) (ReplayFast.packedGroup 6 0x31bc7af508598de4212877cc6f21dd40f6637903c9e433c8481a4e1d9d462ca283ecc6f20f93b4e6378ed2a23f31bc88f512198de448261bcc6f23d946b663791ac9edf412c7b7506da0da36127ccd04b1f313da68258f68969734e45a54f719d5e3dc27b9cff71ee53ebe7578fae9e9346f47a45015a09640528acceaf22b1455e7579156a2973fdc8a551499fee45228a3cff7228d3cbe7579144a2873abc8a15003a096400a8a0cff7228144fe7fb913e98cf319c7974cd5986e33527edcc671fb53f2e9248fca9f43412c7d04fc9a0963f227e3d04b1f8d3ee68868fb8999b44346664d15a21a34527dbd10d1f6d38e68118e3899db408c6764e7ba49239ea71dd2491c753e0669c8f809df3443477c4e55a0463952671d02319c52ec669c8bb09f2334e47c84fa59c3a3e92639cc6f18e6347c45d4e4f9a72393a718c7112009415664782c320a92ede6c391269c17214c7054e75a04633b45db8e7496071d2c8e34e739ece49ba928d2511b0931d6637866d0e9631d2891cd39224540d681a8b28a49b46744258ecaa55b313464c8ec1255a0caa594cff718de2ca46df924d1ce62c0c7188f9510a636dc60c913f229648c45c18b7b092249bc8f38e46965336dc6378e73165249345818e311f2a3acc5af8c2d192646ac5d98b7b24de3fcc6378ff7185a49347398b29160638c47ca8eb316be36dc9398d851b6e2c8469b8bfb0a1e4aa45c18c1722163a648b25273a46249cc248913f22962e0c7234bb39fee36145908d3715f22bdc6b2906d19f6452489f8bb3142e08345d58b1520b947ae6c28d65170647aa723cc171c8d30b66c28c6f249a39cc5948b031c623e547598b5f192630b44298c411ce20df487a8db7212a3a2c951927124de36347d38b9d1dea0eec77591b31e9a3a4485a8dcd0e6e30a46ef924f07fe4b8480280af0e063852927cff718de492470e8b291c6239cc84a8e8b24e249bc590924d16063e544298d37188236bc8d5924f246212448f392a91706305c7658ef32216108c8ce8ea71e42452c5e282ed26463eaa5e2caab1d5a18c457c8af7178a424478f8e93174e480c8c48af715f23c5482f90df17822f0c7358e831d7e3c1c72c82710cc23b646c69135235a1de4116832d20fd3c1e68f8f1f1d063afc7638e590cc2214c7838d8d20cd4246848914ca55336147fb8d6520da33ec8a48bb317262bec723cecb233a442a938ceaf24e14256637924d045a0cb49185271a12a49c25cecd8d1c593ace759924d1c622e748858daf1c8e4aa25cecc6f1d5e3fdc5ce924d16522c0c4298e311ce631048d590ab182e2c1c55b8f0e960f09f474887711c5609c43d88db724de3a2c5838b7b245a28347c34afb9bde2bea855cd851a6e2bdc5908db720ed2bee57d8eb6973b3614759924d16522c0c4298e311a6e2bdc7398c41235639c41be827d16423a443b890f51c562e746db910b20ee305e60b8ca7215543d66378eaf04e21ec49378e8b212a49c26e9d0a70e923f5a759cd85249a39cc5948e991c622c0c7598d9f24c23b1c7414eb39b0a31bc74c8ec71d0639ac9308eb3065a3a2a7cacc6f1882356c6ac8e8b24de08b47d44eb39a563acc7ca926e9ce7374c7394e79a16a3d8487a8e789ba749340a28c6f249a033491850ab9d9642ac6fa8e8ea49b31bc9268dd318de2ca48658f151b6e38847188e291fee31bc69c8d851b6e2ca48658f15170235947108b191c622c0c69b8af7249a46ac6bd8c3d20361de477e8b772462466c5288bf124a64adc6378d3916522c0c926901b1dfa38c48658f15163236dc7108b811dbe1de45bb919b1af630f49188bf124a62944733832b1aba33149918fad213e06640918eb52216305c2118eb71e3a4a141028cfc998b34e47fb8c6f1b0a46f46ae8d411a862ca4581924d20363bf469b8e3121963c5458c8db71c422e0476f8779198a37545bb919b1af630f49188bf124a629446cc8d6515ee36d48d5914716e21bc40a68ef51d8e3a0c7359151175e34e48de92490b92285c7d68ed516b23f125d7d06d16be2ebc840910b1daa327c75b8bb51bf14ade89f932320ee3eb484f85c9221641b460b8b5f256d38a69378e291bed374e73985ff0dd648c25bbcbfb24c23b1c7414cc598de2ca4581924d20363bf445b89931b32432c78a8b811b6e38847188cc517f649847638e82998b31bc7fb8e31160648c46ba8ff50e2239c46a89273227d2dc67fb913f228e357478e910b070a173c8cf52efa1d23b02710cd85163234bc831883f20ad49366378d39209636145948b03219649347188f1524de3a2c6038b19187a34ac7638e83262238846378d85165238c47638e8316824c3a710cf55246240247ce8e711fba2b7c7398d8d176246dc5a890151ac6470c78e926b1cfe00a46d64b299c422ca2926d04b1a7231bc6c290cb1c623c547458b1916fa357c6958ec71d064c4480a924d261d38866378e311c413c766648f1d19922eb4977927e9e3b3c746518eb6a54f412c69592a6a397361458c8a551a5e472a6a2cff70a8a35a2984cd391b0a2c8469b8b351e2a4c245be9057169635142e4910720dd36566648dab19b249fc73f92ef994e3ada7eecd39170a06645a552879b0a2aac0088dc3254640d47538d091d46369c7bccc6f1b0a447c7028e6b24c235e450780cd262a3f9c78a4b07a096)) (q (ReplayFast.packedGroup 6 0x3f2c82b8dd51a7635047fa8be10e2239c46338de31e1e0a9424f90bca3af347480d8e67093a3bf445b8c3d1af6418c5e58d9f17e21de49298e1120f635d44c98d9913723d5441d911f1c0a475c8fc91231c3a2d647e58ce71baa375c0788ff51ea247f4541844b1a0d301e8448c0725464a9c9258dc31c3a3c747ee8dd50a82366c49c8c1702b63bea73bd2b52109341e73b8d06a3a320ec5c091d122462bec5ab8385228d418e68e8aab223e38145fd92612396314c78a822d21113c363308bef1e1a360c851c2710cc230f45ea8d7b15ce494c8514b1f9f1e318c7874fa9987a08b47d44af795ee34745558bfb24c234bc58f9057107e36dc8314b5396a639fa57bcaf71a3a3d5488f8e051d423c5483b8bcb1d5a18c4976911f1c0a3a8478a90771a3a2aac7aa8ead1fbe2bdc7aa911f1c0a3a845e58a511c0234e47c94e0195ee3d5488f8e051d423c5468e907723ae38743788d9d02e62f2c6ba8ead0c6238048da84d1262e47e472c871106fa2c027efcf1d1fbe35a47b3930924dd4bb69768e01236a134498b91f91cb2363c388837d14a24392976d11f1c0a34e4528910a96033fd445b8b011e424b3421150e595ee34747aa911f1c0a3a8478a907723ae38740b98bcb1aea4644779910b0846439479086f116024bb283bcb8116fa41da6b4c4d11ad233ec0128afaa1cb447c7028ea11e2a3d5469c883b1c0246d45c08b7116ae448a89bc7110de23fd261dcd7d193a30ea856cecb1992305c8859307237a020c57f4ee39cfe30945a9cc631e693a8657b832d179541de8da8e009c474934885915b182d4c1e60b8ecb2216332472b8df895ef3d5488f8e051d5a18c468e8aab1a6e2bdc8c89089260e34ac7118e01236a356c4938c4116424a8c42990771c3a18e42938bd50ee22b9c0f68e911d422d4c7118ead260e447c70290891eaa38048da8c411a3a2aac9518e1d17aa07b400a8ee30ee242b47488ae7124e2bdc6ad91911a6e2c8483b88531baa44dc68e8bd503da3a8400a8ee30ee23a44573885315564a8c88f8e0523220df48728edd1fd21a7c17191a71a1234449678c171de544de89b8d1d0c72214c7b08d1d17c236cc5558eb12006375459092a319de38746e1903a9d6334745558d2b1d5a18c470091b51cb2249c8045137a26e469c34f903b10d23fa25a9cfc716a636cc2cd88fb1bce3d8472c837d21ca3b7475891a7193a381c5dc5137994e44dc9644fe99baa149c68e8639232240ec7f4831d18ea39cc8424e239d5a4c1c68e8aab223e42246958f551abe3dbc68e8aab2546387468e86390a4e2aac5908cef1b8637546af8d2b23223104429903b1c462f8c18e88690ee200540f68e911dc63b747c492691ebe31d45bf8e7391ae305c7658ef3199207f47585307a23e42247aa8e051a3a2aac78a93071f3a39ca791d11f1c0a3c5468e8aab21124c447ca8adf176140ee62086390a4e40ec5ea50039a56357c8014fdf9ac235747394c7da60a31f43bc8e6706563f7a7eac8c30b4e3f4c7ea88491e454b169629126a5f70a3434492fa980b1d1457d5033a06630146018ffca067465c5ff8bfd1ff935ae58e8f809a17369c3c38d0aa0972f0c5e08d93028a03347168eeb20893d266d28f3c9a6734cc7a44eb58c62333e78f8e929e93125c7a451778302024c8435205955644844c98af920ae35046958d2f240a3d3c8d650239b4235ec6cd8da322e53ece6b28f671f653fde2a08f60a08341048c6907c9a231f9c6884b119dce465c5c28b1d03323f747c086b5240544be152912ea2b708044668afa9e5b3cb45944eaf9d5e2c448ad4b5396a6361298bcff7262d309e77b8d849a7334e46134b13a0462c4a849d0931b0944767fb911c9f8349247e04fc3a4923f0a6b4cff71ad141de83b8d84969b3fdc5a652219fee4882684d0351a12044446591769a1334242118ccf157a3ad28a2ceaf22894a3e9478d8496f32de46c24c5398a63612896ceaf22592e9669c8ba49aaf34e46ab4f5d98de3d7269fcc6f1a7d4c3e6c28c6f261d3ac67589034a52f31bc94b4b7398de2dca680cc6f1a01470663791c097d7412c5f550df98de437a735cc6f1cd5480e6379202977b3fdc5de525ba492496a74cce991b093f9e5948fe71b093b9e6378ee69adb35b46c24cef99de36128ded1bd1ad5410e7579042984330846c2529ba5363612851cc6f2145495e8de9256a63f3abc98f4d1f98de347c819524598de49128efceaf23bd3d3e7fb8d391e9d4436825910d161d4bde69c92f6a0d341a46c24f9d9f3a36127a1cff71e853bc66378ef0a5f331bc97c522d9d5e48b2967d2cf165148ce9198d84a587412c961516798de459a8fccd3923f1475e69c91d6a3bb31bc8ee4f95a5e236128c4cc6f23113b7e69c8ede9f0f3fdc7c35269a4d23612804d04b20112f1e7578bc6a5274a4c6c25001a0023612951d2a31b09488e8259222a44f31bc9134f459fee3d12932cd3924c9486e90d8d849caf395c6c25277a4ee36127adcf5b1b09484e63792129e4b412c792524ba496361265cccb91b094a869508d84a5234a446c251f39d5e47ca866cc6f2199438e63790e29cdf31bc7375057a0ae36128e6d1cd1b0947468e88d8499cf49246735063a0c63612683cd0720692bfe684903499f73fdc67d4f5598de3d528d3caff234d4136637904c9ebf) (q (ReplayFast.packedGroup 6 0x34ac6ea8fc89f173c8c5558bc317823e2c8cb92c920953e2e822907f21ee473457f8f8b2386491c6654f8b9bba412c2f38d971b4e3f546178d0b1fa14b267538f23032630fc6ee8aab1b2e4b2489c8e1d15c64a8c69091cd18424c3c57f8cf9166b369c6174f759fa63dd46d18da5210e17948775197a096384c6654b1b9cc243bc73f8c8f191a408460b4ce5a28a377461f8ce515ee3a9c61f91451bba3ab4318846103263c7c75f8d930cc239441dd8efd1d223ccc58d8cc9199533967538ead0c62420c7ae8efd25fd45168a28ce5232e379c8e18b7f166a45ea8a2cea71d5a18c48a28f1f1d2545167538c3f155605148418f7d17aa0adc70e92a323b9465e7538ead0c62465c78f8e92a32f3a9c68e8aab1d5a18c49198e1d232e412c6cb92c8a32f41148cb8e1916fa39b47978d531cb148ce9198c211a8230dc7c59144a59311840c98c3f2272003c87692c915c634841d6876d160643bc55b866d1d0a46347558c851c99468661b8f14a09733246654ce595ee3a9c756863119ca412c78f8ebe99cb2bdc7538c3f15562f0c5e08ead0c6233948d0517b999645ec5a151e1801e420c6c98c4523c146867538c3f15563ab431891a11d4e2bdc75686311e3e3afa672cde719ca470c5898f151d2a118478f8e931d7e44846c986610bfe422c9518e1d257630442a0877907763bf47489041182a39e28d0cd930cc2468484192451dfa406c95d8dc31c39468675386611b2630fc5558ead0c62064c2ff9139001e3bf478f92bb1d2638748908dc3a546308467c4dfd8e9637f257ccea715f1345e68b8ea79d4e3c8e9668422a19b36947eac76d1b2e39b49608fd4a52b326462688952529430686090c31b221cf49058e4921993e562688e6aa6233bac822511f9f0239ae22490de98f3171486f4c7792f610642e0918a9907265c39d8d6aa24f379c712924ca32b08348a54f59a44e1db47ac4b33966644848179194a4132ce495e920920fd46568198199163a3e045a5919498b347648468b2a965f285486f4ee7965e3b9a64acc5324ee3b9a8b5cda922d5499e9338d9b1b4a312464a922b226231640c49126a4cf366c6d28c49192a3f4c8e28ebb0eee194c9334dfd9b4a327434f85152389465635a90dea40732541c68efd1cce387c1959021247641546d4863f22d52cb634f8029193a366c8e392bf0ef244c438a90329d8f3b1c68e4af995f23ab43184af996663c7c7494b3396662be459692029a2f345c6379194966b2e4c32f8cec9ed734b47e44b2f98a6480a706ccd91c1931ee64a8cd900f631ec6934c598bfa31647ea51c1a24240bc55591c1165e380c629920302123c92595d1211cd2422c8448b2b1ed63b4a597cb2f166a480a666cfb9098233326c0c73d1d8a36443978d811bf9418e62187791cce387c936832b20c544d68988c83226941165e090449afb35f470c876d18ee3dec95e904597864112850c51521413dee63c8f7aa61f42a48904bcb9d5a18c478f8e9322412d4e60b8b529c0b381496684229c0b40bc8908e931e3e18c47538eac9e0330fc6c989bd257542a68548e9297cb3a5478a4c7197ce2f946384be19cfa40f48228be11aea3fd291bc9990e322c12776ca8723b23bb46f54b05960a44c269ecc51246e34f268ece8315ed42a68548f1e95ef2bdc7808d1c9a6700446994d1d9a3a2aac7028bcb16824c3c7028bcb028a2bda702ce05167e39ac68e8aab223e42246958daf26223e547918b51239a4a8c80a8d631b862bdc8d08b291b0a347455592f1167e4a1c96684229b87108c7538e1d1a3a370c57b8d95250e2ca26cacaff1b2a3de45944e05a23e381478a80cd15ed464654c917b1d9547462a98453210d36ee32f8e7a95ef2bdc75392cd08452c666979056a4ef34bc93b4b1f99b2280c98a4af795ee2c7c88f8b191b7642248e8911f15ee2c7c58c8dbb2112464477984231c0a34745558f55180e3c5459f8f951cd6370c0088fe71cfe2bfc6bc8a0f19b24c528e8d1d11c3936ee88591911de6108c6dd911f1c0a34745558fa91e2a472c9308dad1c3a3474555911f1c0a3ea478a91cb24c22fc46bd901b0ef230f46cf92531cd620ec5d291fd0a023c826d6cd1d1b8e36b46c24b19a23e2c6470e91d71796475458c91d11c3947564b39088a3af3474555911f14a24a8c8444b1995ee34748c88b1f1de6108c88f8e0515563d5478a8b1923ae2cfc5288e6b1e4642248ea85c51fce2d4400889511f4239fc57f8dd51af2464a8ebd11f1796301c4b39088980f2f2c5a08d1d15ee3d545558db5261d2c7e88f8b1f180e347455591d715ee34742a08b1f12f62aac6958db51d5a447c7028b211ce237fc58f4e719e2a41a49888f95261e3d9c6e18adf1fba492c8048c171baa39c433085d31b1a3bea8ebd2a31c39301e8448a5112ce2f2a8e8cd1d25462aaa7aac8531e19418e82a9020963f2c7c57b8d1d1556447c8318bcb1eaa0cb44298f0d21124a8c70e4f5595ee347433090631eaa2aac5908ead223e381478a89b923a23d9c60390631eaa20ec5e58d1d155636644c98d7520363bf473388b7093a475c6f392f7065632648dc8f0ea5ef305c97b916f1c3a1bc449c8e891fe9475e68e9063179635d44dc8f5510762aac59091d7174a2e1460b8d1d20363bf445b83bb1326366441d866115562d445ab8b5924b6) (ReplayFast.packedGroup 6 0x2f0c5e090a71aa6478c3bc8efd20fe22dc3bb8d17132614dc59a92a515fe3ee46374f1d9992332a928d25110a6429c7098631225a3c746648f1f1cfe3afc68e8e371e1a3062928d04b15562f0c5e090a724a245c461e86611326406c3bc83bb1dfa41fc74888b70eee118429b8edd254a3bc470e8b3515fe309c78a8fb9215130667658e1d17261f445c18e7519da467e100919ea25b2fbc620885317862f04896866123b609c43bc83bb1cce387c83f8e91002a305460c8edd172242e461489990896321c95f904ca25b384c3188f1f1d7d474e95191d319f13ee680d8efd0eee2cd457f8db71eb545c670986311e3e3afa928cd531a2f19845558b211a6e34747538d171c3a4a8c67c908b24a23c5268bcd9b187a4aec3bc8e6716060cac73f8e25182e47ac8838d1722e1354e70986311e3e3afa8a2c2011bdd4a966ce86f112724a928e2cc9d1b4a3674378874b2389429e853904aa38b1a7c8e250a7a32e429c8a28d53214e45147dc912d1c0a37747098631056e33946af8b5d219a3c7c7498f5716fe2e4c9168db91e8e181c28a8aff1f1e47347cc8ee69e8f3d1c98f8e03164234ac8b68b8721be36dc8044d53856e384c3188f1f1d26387467291c103762d0a58ccdd50c0e3f246968afea14f45147dc8e130c62365c61f8f591d2a3c545be90a71f7238147098631228a365c61f8f591d2a44b470986311e2a371c7eb8ce50de237748668e7f1632354c8ac8e589633384c3188f1f1d263c5458e8b7d16ba450c6dc8f47263e380c98490df170e2c6469782f522d9429e70e8b1d053236dc7c04fd796fa384c3188f1f1d262ccc7eb90a70e9145667a3873d1e1d44b68968e1d1c0a45646908d5f2546380c7578ccd143a06ec5a14d21856e3392896d159056e33946af912d1eaf30947ab866d0e9631ca7abcc251b2e433473f8c73182e344464c8f5712ca39840dd90511a423e3c64b8b2b15fe36dc7b550cd98c643328acce051c2618c46cb8c3f1eb23a5478a8b7d1e5e35048ac92931c2618c46cb8c3f1eb23a5478a8b7d1e5e357c6728d5322b236e462886f11cb63d1c89c8d7d0cda3c3c73f52939c3a2c7494982991c062c247c84f47987e365c72d8e592272003c3b68ae321da3d1c690920b1eea41f45f38f32a3834a8c50e91c095f32be45964ea79d4e4c3a5e5cea7179542a675390a9186d3c8e79190aca0672be48194c6f9d4e31bc6c28ead0c623c7c7498bfb24c247b47418f1518da3bdc7514bcf9d4e2f3a8b6cd1722d941be68b906e9f633a9c6378fb09a3b3a9c8da8d1c95ef3d0c57b52cda59a4ba481a4e3f9c7e2bda8c0cd17230145fe68b917e95ff3c8c57f4e4395f2390a709cea71d593afe75f8af69e433c8c7904e1d9d4e3872701cd1715f2380a72cce591a39417e68b8af920bd396e72d8d1c993f3a9c57b8ead0c623c7c75f4fb9a0963ee48a28c9f1c26332a64fcea71b2e30fc75686311eb2327c7ae4c7d9d96419479a4c799d4e347475686311cb24b0c35a8c78993f327c6ee8f491cfe305c63e8f0e9e9335ec6cb8c3f1eb231446d28c9d24123d2264fcea71bba3ab43188c9f185e3ef46678ea7184a3874960927d1d4e35ec6cb8c3f1eb231446d18f492412326c8429305056e3bf4672877716563cb293ecccb1d1e49f46fc4c2f9d4e3c8c64f8ddd187e365c9358d7b1d5a18c47ac8e9518a23c545c28b1d190633946178aff1e3e4a6c7498fdd21253cb679691c09e931de49828fd4a583365c960800f0eda2b8c77e8d2122363dd46728dd5254647027decd97187e31447de8bef1e924b0264fcc9f03762d0a64fcea71bba30fc6cb926b1af63ab43188f59248a3a546288f15193e38747e88b431e3e3a4c4ec8b109f733ee48258e1319953ee68a2904b1d4e30fc75686311b2e3d647dc8f5c98d746fc8858c6b1d6d328e6518ca724fd3ee67028fb9221a272c5618f0f1cfd44367538af91a2e2fbc6bd8c3f1b2e3d646288f4925820adc0dd8db71f7a387467292a31c0644347c78c631b4a32749048fd49f733ee44e58ac31e1e39fa7dccea715f2345c7918c9f1c3a38147568631187e365c7ac8e951e2a35ec9228c5124d60a647e88e031f723a9c7918e1d05322c746bd8efd1cc243ac98291311ae230bc57f89eb1df22c2c4c48f911e4230945c28c571e693ee63bb8db717622c2c7dc8ef91baa27ac58d4b2b9e4637540888b1a99cb3a9c756863119ca2caa7decbef1af6365c61f871522623ef45f98d3c9e9335ec007876d1e923bf4929930521dd2c6e7e98da715fd3f467918c272546474c57f8c2f19f13d2664e8f48985f369c6bb8c2f22e6169a64fcc3f1b2e3d6464f8fd11d4e3ab43188e951e2a2c7461f89391dfa4c146db90cd163606645c28f809fa3049c00792c11fa233a46129050a19b2c0c8664c9f927235ec6cb8c5123b21bc454387791dfa3bac77688b717c2276495e8c8d193e3e2c64f8c9d191a2a1c0f68c7117fe13bc84290870352321c64591d907763a44724855f1f993e2e3bc91d9035224e48df8ec91bf2395c6644ce59e3e3a4a8a2d1451f163392832ce8f194e41946fa50d99a2e2be461090d920b9472e67c908b23963c527c5d1971f1641140a28f8aa08b412c8228e191cda0adc6ee8aab1b2e4b046db8ea71a3a43dc7568631184a3c7c72c8cad1d26354c6d191dd1fa6)))) (q (q (ReplayFast.packedGroup 6 0x35dc8b98e7d204630ac83e8be71c56023c65b8e44a28f384c85391ef1d8e3d9c64f92511bce3a545f28b811c2618c478f8e931f2a2d2c8a491471c3a35346a88dbf1cb230f414d92bb0ef23b141dd4be99b36384c3188f1f1d26379c6ad8b2f229636fc5f48d5b1c2618c478f8e93165e452c14d89bd1cb234a410685dd15fe437c9508def1de2335c8424be997d241f45f9920b2046396410685dd21be4a846f78df9183946fe1dd8e911e9a1de47098631188e36dc8a491471aa236fc72c829b23b53b766ad8b2f2291486670986311e3e3a4c90c809b1272272c70e8edd1bce356c59791c1229246fc5c18f831d953b766728f77053639646a88edd1706398a76ec09b1bce3b745a691491d96305c86f82751f06442a762cf4d1d22476e9058be920f947be92891ef23b6429c7628d1d1c2618c478f8e9319922f2c5558fa91eaa387495191dd19f23a642878c6aa3b7429c7628d1d1c2618c478f8e9319922f2c6518aab164234dc5e18bc11bce30f433091db0ef20eec77e8e6720fe3d3474890b7116e0cac23092050cc230f46518cc90a8236c46f08ecb1f2e344473b927ea40b38742cf91d3240a366429b91f51c723b2c8e3837518522f44802849f0586458a8e3ce59238e2e0478a8c371d32389c63551c79aa2379c6db9148996b32d465d90049c4f287c4d0927e9c732e0c5c991eb0fa22d7c71c8ddf089d476e61e8aab2036474c70e8db121193b1668e8ec51d4e389c8ed4ec59a3a2aac7538d9b164234dc5e18bc11bce384c3188c3d0cc22cd43bc83bb1dfa41fc7a68e91116e11847628f83250a471c4c985371f0e39646a89141182e442c74c90a91e2a2e042a29148a38f366c5558ea7166a1de476290651de24a147c18bc1178641fc2308e67093a0eec3308c3d23a638742a08de1238e305c842910b063a3fdc8e58deb1b66356c69581771baa3f1a731cecb20ca3cd276ecb931bba24e467687d11c393b165e08bc31b362aac7538b350ef241fc2308efd116e0eec7488f4d0cc230f45908d371bce384c3188ec5132614dc7c38e591aa23b7473191411d953b165e08bc31b362aac7538b350ef241fc23083bb1d22198461e91d31c3a15046f08edd183945065c191eb22822d7c6df827c9f0f0dd4802897d17a130767318eca9bc311847488aab164234dc6f091eb16be113c13e8cb7183a39e2731c7bf108e421a59ac661187a2aac80d92bb23a638728f7ce130c623c7c75f5251a4a2327c8f7904b1c26429c7638f671996419459a8ddd1272272c1028e1d1e6a3a3c5c18b930fa233b473a8e62966b3814709863119963c7c7499065188e429c7638f67166a384c31890651b362e0c7c38ec51cb235446db8cfa966b48643bc8efd1cce3b1491387770656396474b8d51182e2cd477e87771cce1de47028e130c623c7c74990651b36311c6d78db519d2384c3188f1f1d26366c6d28c9d15f2335c7e992c51c3a2bfc6ea8df91a5a495a674d08519d24a8c8e08e0322160eac685922315fd33a670e8efd024e33a48094b3599ca2cd433d8aff221646746db8d289fb7311c72f87d919d534a66a88f5b2587465486f52199c2618c478f8e931b36311c88d9219226248ac6728db90e2a39646ad8b2f1c3a4a8c70183ab258634ec69490a11fb53b1677e877707763d343bc8d9b1d8a393267dcb831d1e33ec73191489f0f384c3188f1f1d26311c88d91312456339438a8e591c3a4a8c7018b2f1f0e4b0c106919e965f249c597519f9a52437a731c2011941428610690de99d33bf43bb877919d2428484351ef9c26429c9288ec71ece327c74a8b8123de33246518e631bba2bf47658b9303322c4c73a919e9cc7384c31891ef1e3e3a4c66490a724a23b1c7b38e951702327c5f28b4b1c3a398c94b8e13214e3b1c7b38e950c623c7c7498be517023f7488f52979d963894195929722ce3e028f7d2511d2a384c8538ec71ece327c3188be523de3c7c7498b4b1c3a24e47099251193e429c7638f671c2618c478f8e93173e37340cc89b9024607d47908dfd1cfe3ce460b8e591932490c94851efa4a2327c74a8e13214e3b1c7b391ef1bba272c1028ec91d96451458951efa4a238145f28e13214e3b1c7b3863123de384c31890331e3e3a4a819d2511c0a327c5f28e13214e3b1c7b390331cc62e7a8f7ce1d23de3c7c74951ef993e384c318903317020a648f78299170235ac7ee8e6aa3df3b2c8f78c99187a36f49158d0120c618fc76051ef9cb24c5c8f790de96972e0414c8b4b05322e048f74b4b9696437a762cc3d1b3635ec91587791dfa1ddc7624dfd9b36318c8e38dfd0ef2442c9338c169d2b381470986311e2a3a5469f8b16a3df11247c04e63993e384c3188199024607d47658f21193238949218d012523339498b863d2522437a5cfcb811c2618c45cf8b8124561de491391671f012e7e72c931721be11247c04f399d1e366c73f8f8f182e14546248f391bf22e7c6fa81251cc647ba5f2ce051c2618c45908b1d1d9a2f92726d08510b236047264ec5a44e369464e8ec5241236848434e279556389c70e92a304e2311c5f78bc317821de470f907f002a13942878b91045a26642258cf9257e3a647c74e27988e366c713893909ca4c447285145919a4512726ce4d210d4946928912d1e3949466648cca9e3b3c749288ddd1556) (ReplayFast.packedGroup 6 0x34748f08efd16692c4e70986311e3e3afa95ccc9f1c263b1c7b392b91bce2c4c70986311e3e3a4c6c98c51187e35ec82a8bef0e2a3c5c73f90af187e364c70986311e3e3a4c82a8f171cfe1c546bd90010a4e2fbc6f38c51187e36243bc8e1f24a600548e88b911f1e36dc15b80a90cbe32546728f2121be02441768fcaa0033c0478750af982e43a42e991310ef2494c75b4b139c3a2c4c74a90af20020adc67250af960a42ba95cce130c623c7c7498ec71ece4ae470e9199056e33948e081bb168546667098ec71ece4ae470e8d891d2a46647098ec71ece4ae470e86311e3e3a4c6318c651eb23a5414c8d8917262e145228e7519da1d1483a4f599eb20e3479a4f599af6364c7ac8c3f22623dec6328e951c3a364c6288c3f1af63814696921518ca318c14c8d891c0a39849148aff09b227ac6138fb71c063cd44c48d731e4148560079215127641446d4904917ee45a2696cc9d19ca35c46968c9b1495466673f919905322e4c5c28a451cea30146765199982e46641528f0ea33339fc60b8c99187e46643bc8e67065646e48108c8f2109466673f8c171b2630fc8978f0e9627379c6c48b13215e36246f38b13160942be73f8c1721d2332a582cc6518c63cd4669d0e919952c4e5228b129e2f1c542938bef18c600a434f8f1719a62c141dd8e1f11a242bc00a919922bd415661f8e9520aa3a5461f8d891bca3194014919100523a5461f8d89170a2ccc62c917b0ef2332c72b92b51bf146468c8926b22164a9c3bc9177256a4c1a82ace7f20aa3a546f38d9318a230fc6bd8d891bca2e145898b331bba339462c917b150e17fc3bc8efd1cce332c72b88b71bf232c46575055a322305c7c78c990ba6056c0c092a71cce387c19590551a1d4a9e4dc8d8923b23164953809124963b9a7accc65187e3d646289086a573364c6bd92b90a4e1c547998e7f25ea3c0478752b9a57230fc6c98f591c0a384c3188f1f1d2631446bd8e9521923a545c2819917ca36dc7c050c9a1924ae461f8d931eb231447028c65193a00a434f8f33150e33946968aff19b248a47068f3d224a049c90a90bf22d61de4265923ea19339fc60b8c990ba6389419585fd1cce432470892bd1e02476462c923f20fa42146968bf924a62bfc2058a8b08323a6a97acbef18a230fc3bc8efd1cce387c929800f002a44e490a8b9120a6270c97a4d2d9a5a32e463c8e029e6730fc6c98f5918a235ec63280292262421e8438778a3c347848418c4515562f0c5e08ea7166a1de41dd86610bfe064c2308e912082474c7998cb71c3a305491285411cf12cd67538b349e2f00a478b4c9b9c1a2bfa843cefd001e48548438c9b1b5248226fdd08515cd40066c48db7200132be95e920920fa32bc73e896b1bf549ae6318f0ea25f26f48974fc99a563f227bdcc511b2631147368f7b24d54ae6736829b2572003a669c69f0052149c38a8cd2a4a346f457f52258302024c8284b359b262cd27e4cd6308a23f226c4d04b1c2618c46c492251bce49446ac8b7b1e3e3a4c5a68af71f0648946f392511b1235645bd8b4d1556429c86c8e1c9f07437c13a8f831685429e9288d891c26429c7d98b5d15562dec6e38dd31b1248649284f839f06332a6c4d0a71a3948968258e05244a36245868e1324a2429c7638f671f662c8c6ee8b191b6e471470986311e8a2bdc73f8afb0b9e19ec7c74b199c3a11dc6db8b189647384c92890a71d8e3d9c5bd8d591e5d2c668f98c251882367470986311e3e3a4c5bd8d5916ba3d1457b913f163236fc5908b230d72164c4958e0321be3dc498f8b091ee63edc72c8fa51baa3c8439b92231d963a5c75d8689065643046395223a33a19ec5a14b0d9c2618c478f8e9324a2429c7638f6716f62d747d98e9517ca3e547a28b19a20e41d47ebcb9520dd362670292251c2618c478f8e9324a2429c7638f6716f635647d98ce5165e44fc6c491f31b7e3f5c620904b1bba2c646dc8e130c624a8c701931f161a39649118fa11b222bfc6ea8fd2963338746dc8ddd1c2618c45ae8dc71632374c80a4fd7a4a2384c8538ec71ece33946c48e9517ca2d2c7eb50159c064c7c5868e59202a36446968aff1fa7369c7e98777000e169c87690c323b54896912885324a247bc8ad87b1230e2dec8e784771bba30946758b52a30f38748258aab1642451c8c3515b95563a9c6e18e1d1c262aac92891ef16f62d748538fb31b8e374c90ccb7b1ab23cba912caab23de4894928921922b63a9c61090d91c824c228adce1d2096456c8c3cd9d17862f040b991c50de239fc60b8c991886056c1f48ec1230e0cac66d8e9d181a14dc7fa515b9ab2477c8ad8e1d238a39fa912ce131d4e49445bd8b5d214e3ecc8e98d891ba72c848838dd3172641ba83acb8f244a41d290cd1ef24a2384c3188db715ed451e5ae91eb22fe41ca86cd22521b147be8538d1ca4a33814853925123de327c8a3904b1c26311c6bd8ec71ece379c6cd8bef24321de41dd8efd1cce387c7a68e91116e0cd400a91bf17062fa467288a50cf635dc14d91db197639145fa8bf71cfa25f48034e45a0fa2f9c5c88e2b133239146d092bc9aef311c6cd8e131d8e3d9c90c87791cce0eec7a68e911bce46fc5c18be919ca22946db8e1f002a19ec77e8335116e18c478f8e931af639646a88d2922962bfc6df8da7029a)) (q (ReplayFast.packedGroup 6 0x150496b87791dfa399c929849d0656425c8428c6303520c746888deb1baa3c8c6418f1f1d25320e7098631248a320c5c28d2b2096358c7b74b85a1163c545c281991f1e45bc891883b16b23f2a641cb3f231246b478a8b8519062d0a842cf0f19464214885802919ae4942791cd611d96305c79193071992442c8de8aff1af20b8c6d593149947328c6648ec89877384c3188f1f1d7d31166b092b917e2311461d900f191a41325fdcbfb1ac12cfe59f8d6097fb2ff46b052b99b3e35825ffcbff1ac335847098631257236246658e371b6e2bda6b0cd89257235847028e13219e313c7638f6718a6380c7578e13189e3b1c7b38e9520ea314c15b8c4b19c93abe70e87e31d5e333445784511dcd314e70986311d2a313c7638f672572362478f8e93056e314a83acd892572410c7714c4f9a3a3a5462790cf1b123b8c3a2866720e93a568678de7257236247028e130c62347474a8aab1b124ae4709863124662fac6218ccaa46738743f192331e3e3a4a74ace9516fa3cbc6ee87e3210638746268ccb17ca32640ad8bc71d82380c195931f1e5239b472c4f2fa5722df46c48d611e5d2fae95c8d8920863b8a867cd89257235847028e13219e2fac8678bc3189e34725f5cec71ece2fac7018fa1056e2dfc5f58c4b19c93e8670e87e31d5e333422886c11dcf33944ec8b429897381470986311e3e3a4c7018c4b1b12334c6398e97065606ec7948b431cda3b9c0488e59001a04247d04beba572362470986311e3e0adc7498c5399ca06ec6958b4318a62fac86f4b7f9b124ae46b0908322ae2dfc7715083a572362405c8ee2989f313c5558e130c62051484192451efa2f5415b8dc31c392f0e8678d1d18964ae46c48bc31782358477180b916fe477c5c98faf1c3a338c6dc8bd51bbe1dc45738f7d1d224102867cd89257235847028e130c62433c87490cf2572362470986311556332c78f8d1d1d26310c7f050e99d8e3a547b38b7d17ca332c8748bc71c06455c6ee931f2286396472d8b091b164a547c889b916852f1e87492b916fa36246b08b5d178e473479791071c3a2bfc6ee8c971bf2359c7eb4c439556310c8748b8f1d4e343464c8bc3178231cc0ad92ef255a0cac606887916822d0c82f91cb011249da639cc250fce235c6394ee3982e3b8a7f0ce1d0fc648ca867d0cf257236248218c7ca19f4ae46c48c631cfe410c60b4c8f9af6324c6478d0f0656399c7f090ce9b93174c4de8dc91a214ae66c492b91aba37046f28b2f223a311c7d491491c6e4884955877907763bf47338e1f244e22dc0938335002a45e4832917ea2f345e48098f211b3222947158db717ce452c7378e7d1baa2efc4528d990656489c64c8705188e35ec7128f171a3e3a346574bbf9c3a083c5a18e571f962efc6505013a5563bf40938fa90ef2489c6e09012965f384c3188f1f1d7d4aae6c491491c6e48848328fa9223a311c9558d89229238dc9108e051c2618c478f8e931f5244746ae8b2f237e46a48988e1d1f9211447018f25233e3da28dfcd89229238dc9108e130c623c7c7498fa9223a35748df8e130c623c7c74985d317de48ac7c792c31cb146fe70e91c116854aae6728d99114a4aac897838d18e548867d4911d244246fc5c18c171cfe318c63e51bf9c2618c478f8e931dba46fc6cc8ce4a44345247d4911d24422e0c60b8e7f18c631f2910ce130c623c7c7498d891aba48845a68edd21be33949478f7719420a6c2ee8e589e2f327462380291e2e1a7c5db4bef993a2fbc6238d7b0e2a149c0148f170d3e397c6c18d8719a244a482381ed173145267d4911d188e36248a48de7022a136c01281a51d9631ac6f7923b1fb644c46d78e1ca2933ea488e8dc11c2618c478f8e9322923b2c75b8c6b15fa1de41dd8efd1c3e489c45b8127002a4be48bc8f210bc6404c6cc88a51c562f9c7378e7d1baa3f2c73d82ed14aa437a57ecd891d6e31ac88e8fa922923b2c6ae8c251c2618c478f8e93188e3f6c72c92c319ca229457e92aa9b5f384c3188f1f1cb23a4c6d78d891c0a2cbc7e484511c060eac7d052c3965e314c9614eb7a23a45247658c471d6e399c1958f6d184a399c91d89a120a53ade612911d1f5245247658e130c623c7c7498fdb1cb23adc623838d223633945978d2915fe31ec9148a1f1342414275bceb71cfd45266c48d5d170636dc8a44fa9a23a384c3188f1f10a63a4c7d48aab1eaa387495191dd1d4e33e474c8d4520ca382c5908d3720e6305c73f8c6318f938de01281a51941382e1388e0b1c6e37ec7154d458a1e31aa88ecd8917ca44746c48d451bce045426d8025034a37bc6508ecb18d6312491d8bcb23a535165558e130c62332c8328f1f1d4e3a4c6a28c3d1f2a474c8bf8b429f2b2f945558d3720e6305c73f8c6318f9447674a8c3d223a379c08a84db004a06946f78ca11d9631ac91d8fdb1c2618c478f8e591d264c5c86f8f9516963d6c70e8aff0ba6389463d82e30bfa259463b9084a2ff46a491d5073a3d645fc8394d459b123a646a291a0a3a73124555901b23a638742e9908c9b5f36bc6724c7b871a31ea6d7cdaf23fd3f6e57e922aa26332645f78c471af61c542e98e2522623f6c1958d83219d48ee44a8c990ef2399c195923b1a4e409c63f9084a23b36247098631223a3c7c7494ca199423a3a95cd2b91626) (q (ReplayFast.packedGroup 6 0x38dc6648e231ac2337a711ce2319023a5a845ccdf18823ad45bd8de72116377474b8c6b249a3472635cd6118d5337e75a8cdf163a34746ac8f4e9d6b2cfc75a4cdf979e337a71bce371a393a5e59c8e9696f734746ac8b7b1699422e8458b7b1ab2455a6b0c4911ac12ce659c85fc99bf2cfc5ff8cde96732cfc59c8d60967f2dec59f8d5916ba359468e908b15562c8457a8ccb1a1a36dc7a2913f19422e54837906d21fe460482f820d227647ca5bdd08b16f634726acd08b1ab234725aecb5d2117422c64f908b1c2618c48518d61065a422a851d0a31e3e3afa64fcc9f1ac234747058ce51ab62ce42fe8b731d6a249c9518bfd19f6305c68e90651d1e310464c8705229634746f38e371d2e0814664514ba296138c6fa82c31a1e0e34152904c982f388c60b914b09c632845d68d6d260e2bfc73f8ac319ad2ff65ff8bfd1ac2359468e92b916722b9c7058ce5254617f43bc90e317da384c3188f1f1d2631ac8e08e1d0a4e449c76e8b6116ce2dac5c18b79172e3b2a951c4911ac13ad659f8eb49c170cb46b050a3a572358459f8d1d1556384c3188f1f1d2609c44298bed1996419485184911c16387471192a3235a34dc5c18c1722160bc45ce8d1d1ac2119c178885318822fb43bc8e1f1c2200545c88c13181e1cdc2258f2105da38ec7e585131baa1b0457f8ff91b4e33225cecb9d1c7e465472c4d379a3a388c5558b210cc234dc4298c411a9a2d347168d43077636dc7488bbd1c72328460b921b2215353668e8d4d1b3644dc5a6508ba116327c5ff8b3f1a3a384c3188d9919be2f2c5e78f1f1cd22e047498d5b21be49944958f4e9b332ffc5fe8b3f1a3a358470986311b3230f459c877919be2f2c78f902f1d2633cc86f8b81262e396414d92bb1c3a0a649324eb59c263ad486f4bcf97fa2f3c7218631248a40ba845cd611a3a2cfc8458aab1c2618c478f8e931d7e30f4330901b1b32264c52883bb1dfa3d346e48d61167e34748458e130c623c7c75f901b1dfa22dc3308c3d14a2264c6cc8e93199635d45c08b831e2a462496692b91ac2347474783bb1e9a35ec5f8877924a6366470986311932399c6f39285199235746db914b041a138c72c8df50e2232d2966ce23182e442c23392cd05e23f047e186ed194135d66b08b3f1a3a2aac70986311e3e332c8458ebf20363bf445b8779187a29444c98d991af63a4c5908d751a6e3b7c78a91891aa24ae46b28d611a3a31a45af906d172a37e4650844524da138c6db8b709aa3388c5a68d5d1aa2332472c87111fea36dc6ea814d177a2bfc6998ca09b9338746e48ccb23d62e045c18f151e46305c8c486f11272442c6ed91d91c3e005477e8127116e3bac3bc8eed150e36646bd8b4117c231c495e8c511b3e3f3295ed237257947ae59f8d1d1c46343445b8aab164234dc8f58d1d1d1e384c3188b4d1cbe35746a88dbf09c6332472c8df5024a38c28f5d05f230247ac7918c171b3a39fa733ce67065646e4901904c9dbf2aac6db8ede9cbf358468e81731aea384c3188e5ea26f38dc6644e239c46347272fce5f1aba354466491371cb1397e68e8db7227d37266b08c3d17e232646e485d302b6397c64787790776399c826832b256a3e5c85f508b967e34745558e130c62491478f8e931d7e422c59f8d1d1b822fec5558e130c623c7c74991cd15fe41a49518d2b1e2a38748c48541124e402472c91010ef23bf4733907b1c22049c24e92011f9d422e84591ad1f3a3c526b2cd651a3937066e08d1d9ac234747d880cd1ac234747d88db70ff630ec5e5902e98772ffc5fe8d1d19be30ec6798b7d1aae2d0a68ecd1d1ac230ec3758b3f1ac22aac6518e1d1c2618c492292a321163c7c74991ad019a4c226cecbff17f61bc46ce8b03247a1d2c0c6833d17c237aa651cca31bca35845fd831d156e2fc455591cd15fe283c1718ee318e632640ad8d11093e17f44b2822b217a41e48c58c771c3642cc1489017063232f26f2cde52086412a6f2cde51ac2328c3368d97155647346bc8afe9bcb37948cb4d79941e35e417186071b4e383a651caab194631f49148d611e1e283c6bc8e7f18e62c7a914d1cd15fd2c7e9148b1e9947328c7878c251939328e8218ca2993b39fc34f8c9d1b2e2c0c6d2874b0eda3f54892929d0c9642fa61dcc3b193e3ec46b08d9316721de461e92131e0235c489a521397fa2ffc6b08b390ef2484c00790e3207a2dcc6228c93209a4344649904d1e1e30f46c9923d257600a4651846f19ae3aa489c8aff221636dc6f38b050a2624c46dd50d19c3a43446b08d932426003c94e8ac320a2192c7a450d1994643445828de70fa2291472a917b1d9143466b08c3d1b262ce43bc9213001e44e46b8846f21a145ee8bd86c11cae33545dd8ca09ae3358459c8a4b019a1bac6b84fb19ac23ec496d4c3b9a3a35845fd8aab1c2618c461d86eb25ae387495190891da635845558b2125ae38742cf80cd1c2618c492286eb2546422c78a90571a8234ec8db8c3f1c9e334c97f82991b2620ec5d88b570a022d645a88f2123861b0472b8d1524924a0a68acee31a2a3f2c7438c9906ee4bec2758c671cb1470e6c98c3f1992470c7658c571c6644ba97fc7fb1685334e7878c7d19a639fc1c6920325fd3b4e7698f1f1d254b5e6b092b90dd62fc406691b71af630fc5558e130c62) (ReplayFast.packedGroup 0 0xeb516f6379c66f8c41211638dc8ce8d1c9c6f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000000002000040080020000000000000450000020040400400400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000000002000040080020000000000000450000020040400400400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
    exact Bool.eq_false_iff.mpr (fun a => (j8.mp) (eq.mp a))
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
    exact eq.mpr (j9.mpr trivial)
  have b50 : plus l z d 50 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 50 = true ↔ _s 49 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 49 0) = true ↔ _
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
    exact Bool.eq_false_iff.mpr (fun a => (j5.mp) (eq.mp a))
  have b80 : plus l z d 80 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 80 = true ↔ _s 15 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 15 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j12.mpr trivial)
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
    exact Bool.eq_false_iff.mpr (fun a => (j6.mp) (eq.mp a))
  have b102 : plus l z d 102 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 102 = true ↔ _s 37 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j10.mpr trivial)
  have b121 : plus l z d 121 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 121 = true ↔ _s 56 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 56 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j11.mp) (eq.mp a))
  exact peel_all [8,34,46,58,66,77,100,102,106,161,175,186,205,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b23,b29,b33,b38,b50,b51,b53,b80,b87,b93,b102,b121]) rfl
