import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 53328528793617)) (leaf 80823433846787)) (.fork (.fork (leaf 131403384938639) (leaf 29139004465157)) (leaf 767577834835439091427274276886))) (.fork (.fork (.fork (leaf 601) (leaf 76424849481731)) (leaf 114912724066449)) (.fork (leaf 1143928535577249675705230868558) (leaf 1188499817268455153417690808416)))) (.fork (.fork (.fork (.fork (leaf 65427854876711) (leaf 1188499817268455151218130681952)) (leaf 54876693)) (.fork (.fork (leaf 4210971) (leaf 55089711)) (leaf 467805692693))) (.fork (.fork (.fork (leaf 39034206347267) (leaf 457335431929)) (leaf 4596271)) (.fork (leaf 140204578824383) (leaf 4334095))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 123709622395033)) (leaf 139100905971885)) (.fork (.fork (leaf 130307497500845) (leaf 4407695)) (leaf 136905641074869))) (.fork (.fork (.fork (leaf 470893077275) (leaf 4555237)) (leaf 58383297)) (.fork (leaf 123709085556881) (leaf 4456873)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 4473337)) (leaf 69823350956063)) (.fork (leaf 140203907735727) (leaf 47245819920))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 112707257475149)) (leaf 31339772813337)) (.fork (leaf 55530505150469) (leaf 4538829))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 119] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(monoC true 13 7 (by decide))⟩,(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131404458746023) (leaf 4571553)) (leaf 56631493189671)) (.fork (.fork (leaf 69827243728991) (leaf 437468783299)) (leaf 673482905652448238364382052360))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 107212249784323)) (leaf 4456879)) (.fork (leaf 123709890896077) (leaf 442032743119)))) (.fork (.fork (.fork (.fork (leaf 16512136888808595571) (leaf 43891023967)) (leaf 55253571)) (.fork (leaf 132506789404841) (leaf 693292364427729395758477246472))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 990414902064898750246649167888)) (leaf 56138415)) (.fork (leaf 4538827) (leaf 125906229502117))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 56629748359175)) (leaf 53778831)) (.fork (.fork (leaf 4243837) (leaf 33538661785629)) (leaf 55024167))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 673482905652448238364382052364)) (leaf 4571547)) (.fork (leaf 4506031) (leaf 4260217)))) (.fork (.fork (.fork (.fork (leaf 125909316427875) (leaf 52642485)) (leaf 639)) (.fork (leaf 70926889607261) (leaf 130305886822477))) (.fork (.fork (.fork (leaf 4571561) (leaf 693292363247137775041065943048)) (leaf 4522465)) (.fork (leaf 473846227747) (leaf 132506252353681))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 119] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 57 61 125 (by decide) true) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 51, 3] (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 119307817394313)) (leaf 4424161)) (.fork (.fork (leaf 141302345490653) (leaf 58384705)) (leaf 141304224751809))) (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 1084509830141125496230477217846)) (leaf 454248047345)) (.fork (leaf 127007083520135) (leaf 4407751)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 48934106603545)) (leaf 95111849811981)) (.fork (leaf 444985893593) (leaf 681))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 141303956119769)) (leaf 18144022437905)) (.fork (leaf 53959077) (leaf 4456937))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 54712833)) (leaf 58186665)) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 53332287348761)) (leaf 132507191861423))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 130306155323469)) (leaf 653)) (.fork (leaf 52212482138) (leaf 139104127590573)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 65427989127267)) (leaf 4555181)) (.fork (leaf 4292907) (leaf 141304224768245))) (.fork (.fork (.fork (leaf 48453926946) (leaf 106115557138605)) (leaf 89620063739907)) (.fork (leaf 4432411) (leaf 4505987))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [80, 68, 108] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 128] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(monoC true 11 6 (by decide))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 66527500738633)) (leaf 35736342732817)) (.fork (.fork (leaf 57465681) (leaf 89619258433539)) (leaf 1124119076506712518494186946630))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 123709085556937)) (leaf 140200686117039)) (.fork (leaf 4432411) (leaf 466194883345)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 78624276406403)) (leaf 4309253)) (.fork (leaf 136905641205941) (leaf 69827109511255))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 68727732084829)) (leaf 4456865)) (.fork (leaf 935920755438411884356153589818) (leaf 132506789404873))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 141303956250849)) (leaf 99509627953173)) (.fork (.fork (leaf 623) (leaf 109410601984131)) (leaf 452771472107))) (.fork (.fork (.fork (leaf 42145980485) (leaf 58219437)) (leaf 4456953)) (.fork (leaf 4538777) (leaf 55417431)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 16408554645524209763)) (leaf 955748349207967563039883952259)) (.fork (leaf 112707257344069) (leaf 18143888236557))) (.fork (.fork (.fork (leaf 4538769) (leaf 57629541)) (leaf 4407803)) (.fork (leaf 123710025162959) (leaf 48933972287557))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 26 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 57 49 113 (by decide) false) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 54, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 48933972287513)) (leaf 56531679)) (.fork (.fork (leaf 136901614280873) (leaf 54843921)) (leaf 121510062301261))) (.fork (.fork (.fork (leaf 467537224469) (leaf 53286355050)) (leaf 4522491)) (.fork (leaf 58022805) (leaf 4522487)))) (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 53331750363153)) (leaf 1247920940039705215139034103928)) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 4473257)) (leaf 698225385127853240133640929290))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 827006209981051255601953849414)) (leaf 103915996749877)) (.fork (leaf 132506789388457) (leaf 141304224751857))))) (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 29139004497941)) (leaf 4407759)) (.fork (.fork (leaf 7194383321030331514884) (leaf 4555255)) (leaf 38655893521))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 767577834835439091427274276902)) (leaf 55958169)) (.fork (leaf 4588027) (leaf 470624609051)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 139105067032699)) (leaf 53331750412361)) (.fork (leaf 48051224604) (leaf 132505178579089))) (.fork (.fork (.fork (leaf 52228882915343) (leaf 4473303)) (leaf 470758843163)) (.fork (leaf 593) (leaf 4440499))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩,(monoC true 21 7 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 4 (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 4465183)) (leaf 4522421)) (.fork (.fork (leaf 31339772813353) (leaf 4571567)) (leaf 476799378221))) (.fork (.fork (.fork (leaf 4424189) (leaf 127008827564131)) (leaf 138004616012003)) (.fork (leaf 53332555767837) (leaf 134702322573365)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 57809787)) (leaf 52822711)) (.fork (leaf 4571529) (leaf 43085619283))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 1247920940039705221737177874552)) (leaf 69823350956087)) (.fork (leaf 48856629288) (leaf 4260121))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 53385567)) (leaf 827006209981051255601953816590)) (.fork (.fork (leaf 4473237) (leaf 473711993635)) (leaf 742796666782183246296282071052))) (.fork (.fork (.fork (leaf 56630687899719) (leaf 4538831)) (leaf 42336097181701)) (.fork (leaf 76425118900227) (leaf 4260119)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 4243717)) (leaf 4530727)) (.fork (leaf 1079557465668652625655670014100) (leaf 141303956119745))) (.fork (.fork (.fork (leaf 4571585) (leaf 4456841)) (leaf 4301323)) (.fork (leaf 52883652708) (leaf 140204578791547))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(monoC true 28 8 (by decide))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 5 (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 96216999387271)) (leaf 103915460059181)) (.fork (.fork (leaf 4588021) (leaf 135805726941411)) (leaf 812149115899509319876720771140))) (.fork (.fork (.fork (leaf 26940249612303) (leaf 438945358537)) (leaf 53330676293649)) (.fork (leaf 641) (leaf 106115288703145)))) (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 132506789388489)) (leaf 57731273482279)) (.fork (leaf 58203051) (leaf 4243715))) (.fork (.fork (.fork (leaf 141302345441441) (leaf 4522395)) (leaf 1163737994057491022557568221270)) (.fork (leaf 99517816021045) (leaf 5014111))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 72019286777859)) (leaf 457066963705)) (.fork (.fork (leaf 130303739125805) (leaf 136904835899561)) (leaf 48185458718))) (.fork (.fork (.fork (leaf 4260137) (leaf 16084304263614980227)) (leaf 134705544077493)) (.fork (leaf 121509793800269) (leaf 792339658304644129070137147424)))) (.fork (.fork (.fork (.fork (leaf 132507192058063) (leaf 134702859460661)) (leaf 693292364427837485998026178568)) (.fork (leaf 58384725) (leaf 100615582834823))) (.fork (.fork (.fork (leaf 4342099) (leaf 124806046703747)) (leaf 14844816416771)) (.fork (leaf 101716973658265) (leaf 4407707))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 24] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [108, 128, 80] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 42951385169)) (leaf 141304358772929)) (.fork (.fork (leaf 123709622493337) (leaf 56515293)) (leaf 55827081))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 4440571)) (leaf 445254361817)) (.fork (leaf 29138736029701) (leaf 4424081)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 1109252612881106658073752371264)) (leaf 70926620958785)) (.fork (leaf 575) (leaf 4440451))) (.fork (.fork (.fork (leaf 43756789853) (leaf 4440501)) (leaf 4473301)) (.fork (leaf 130) (leaf 43354087511))))) (.fork (.fork (.fork (.fork (.fork (leaf 95119232770093) (leaf 138004750229731)) (leaf 1015176725534081272640691126410)) (.fork (.fork (leaf 21441483431939) (leaf 4489665)) (leaf 139103053717709))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 4342041)) (leaf 139105067163771)) (.fork (leaf 4473335) (leaf 767577834835439091427274178582)))) (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 45099130993)) (leaf 46843117578)) (.fork (leaf 56187573) (leaf 56498907))) (.fork (.fork (.fork (leaf 109411004637315) (leaf 18144022454287)) (leaf 56630151028807)) (.fork (leaf 68727329169461) (leaf 134702322327605))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(monoC true 17 8 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 467671458581)) (leaf 4391241)) (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 4374849)) (leaf 435857973953))) (.fork (.fork (.fork (leaf 52828443) (leaf 1257824460501553204927940493436)) (leaf 141303956283625)) (.fork (leaf 136905775308983) (leaf 54483429)))) (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 123709085573325)) (leaf 132505178546321)) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 841863304062557166928214392852)) (leaf 141304358969537))) (.fork (.fork (.fork (leaf 851768032564776548909739212824) (leaf 649)) (leaf 4571537)) (.fork (leaf 85214097530891) (leaf 12645390409731))))) (.fork (.fork (.fork (.fork (.fork (leaf 70927023824959) (leaf 4342045)) (leaf 5014110)) (.fork (.fork (leaf 4374801) (leaf 732911281978543932467369508872)) (leaf 4522419))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 42334217674757)) (leaf 85214231765019)) (.fork (leaf 58384693) (leaf 70925010083873)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 26)) (leaf 1143928535060736335292688089166)) (.fork (leaf 464852542219) (leaf 54729219))) (.fork (.fork (.fork (leaf 99513654485029) (leaf 53332287234073)) (leaf 53582199)) (.fork (leaf 4506001) (leaf 827006209981051255601953849358))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 1 1 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(monoC true 11 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 58, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 4210947)) (leaf 55401045)) (.fork (.fork (leaf 55614063) (leaf 66528305913909)) (leaf 4506063))) (.fork (.fork (.fork (leaf 4522401) (leaf 16516702610843853027)) (leaf 752720740753933180650568089616)) (.fork (leaf 4588017) (leaf 1030033819615609698666218192928)))) (.fork (.fork (.fork (.fork (leaf 141303956250857) (leaf 30239321546759)) (leaf 139103322218701)) (.fork (leaf 4522423) (leaf 1005262323854377006304043515926))) (.fork (.fork (.fork (leaf 131404458746027) (leaf 4358443)) (leaf 871577492225609516479488393296)) (.fork (leaf 30238247673863) (leaf 96218744414351))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 42280214599)) (leaf 4506061)) (.fork (.fork (leaf 47834058006599) (leaf 122609439694991)) (leaf 172))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 123709622460577)) (leaf 30238650343447)) (.fork (leaf 4292913) (leaf 95119232573485)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 112705378295821)) (leaf 114912455172233)) (.fork (leaf 50601672770) (leaf 1228113899115955196763739390064))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 643)) (leaf 732911280207620468745741565960)) (.fork (leaf 4424149) (leaf 226))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)) (by decide +kernel))⟩,(monoC true 15 4 (by decide))⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 113 117 125 (by decide) false) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 24 [23, 20, 32, 8, 56, 88] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 119] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 71] (by decide)) (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [108, 104, 80] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 23 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 4292961)) (leaf 732911281978543928618877485064)) (.fork (.fork (leaf 56628540137479) (leaf 1158785629363652716749034913876)) (leaf 119311441764553))) (.fork (.fork (.fork (leaf 16404050496141025379) (leaf 140202833862863)) (leaf 110512261111943)) (.fork (leaf 53823291506) (leaf 88520954929289)))) (.fork (.fork (.fork (.fork (leaf 112706183602189) (leaf 119311441666247)) (leaf 688339999733990172990170652690)) (.fork (leaf 44535388905489) (leaf 124805778268291))) (.fork (.fork (.fork (leaf 56367819) (leaf 34636696870927)) (leaf 4227333)) (.fork (leaf 1030033819615609698666218127392) (leaf 56335047))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 132506252353741)) (leaf 54494462076)) (.fork (.fork (leaf 58384665) (leaf 70926889590881)) (leaf 1109271653573446052925511303232))) (.fork (.fork (.fork (leaf 4563499) (leaf 851768033450251791294591041560)) (leaf 111610833232003)) (.fork (leaf 110511187435657) (leaf 4342033)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 4588003)) (leaf 4587989)) (.fork (leaf 1247920940039705221736103870584) (leaf 70927023825007))) (.fork (.fork (.fork (leaf 129207851573347) (leaf 46173003905)) (leaf 139104127393965)) (.fork (leaf 4506055) (leaf 1134023806189564056888371396682))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [27, 3, 51] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 57 49 113 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 27, 43, 75] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 11 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 60, 12, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 455858856691)) (leaf 1064700371365736244199323451438)) (.fork (.fork (leaf 1267728283084220674326203465856) (leaf 4309321)) (leaf 136904835915977))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 141303956299993)) (leaf 1188499817268446144018875940960)) (.fork (leaf 120406926319643) (leaf 4243813)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 466060649233)) (leaf 4588031)) (.fork (leaf 57662313) (leaf 99513654485043))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 125908377215173)) (leaf 74225826193411)) (.fork (leaf 4424105) (leaf 668530540958600925356526526474))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 4374811)) (leaf 4587977)) (.fork (.fork (leaf 53205321) (leaf 56924943)) (leaf 69825498701855))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 53332287348821)) (leaf 250)) (.fork (leaf 132505178595533) (leaf 4555189)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 88520954912905)) (leaf 45631544647683)) (.fork (leaf 66526426865689) (leaf 138004481728683))) (.fork (.fork (.fork (leaf 40132468775) (leaf 99509896421429)) (leaf 4268551)) (.fork (leaf 437603017411) (leaf 116008879808643))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 108] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 15, 23, 39, 71] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 3 2 (by decide)),(monoC true 23 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309349) (leaf 136905775325399)) (leaf 80814775779332)) (.fork (.fork (leaf 44964896879) (leaf 137997098901595)) (leaf 39033669476355))) (.fork (.fork (.fork (leaf 131404458745999) (leaf 55630449)) (leaf 51944013910)) (.fork (leaf 4489725) (leaf 66526963769431)))) (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 127004935774343)) (leaf 58384717)) (.fork (leaf 70927023349823) (leaf 460288582399))) (.fork (.fork (.fork (leaf 4325659) (leaf 123708011454617)) (leaf 123709890928845)) (.fork (leaf 655) (leaf 120406925860891))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 127008962797667)) (leaf 53331750395977)) (.fork (.fork (leaf 4489697) (leaf 7129)) (leaf 4538755))) (.fork (.fork (.fork (leaf 16512198461460668643) (leaf 53221707)) (leaf 101717107974313)) (.fork (leaf 70927023825015) (leaf 89619526868995)))) (.fork (.fork (.fork (.fork (leaf 66528440279127) (leaf 688339999733990172990103502854)) (leaf 58006419)) (.fork (leaf 990414902064898750246514917392) (leaf 72022508003331))) (.fork (.fork (.fork (leaf 4538779) (leaf 812149115899509319876720754696)) (leaf 4358451)) (.fork (leaf 91818818592899) (leaf 38521659407))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩,(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 119] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 113 117 125 (by decide) true) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 33, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119307817394327) (leaf 693292364427837482149534138376)) (leaf 767577834835439090877182820374)) (.fork (.fork (leaf 53565813) (leaf 99517815234611)) (leaf 141304358985919))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 4538849)) (leaf 461765157637)) (.fork (leaf 99509359501333) (leaf 134702322065461)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 762606125262424593148619816980)) (leaf 121509793849421)) (.fork (leaf 55528894341157) (leaf 53746059))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 58384737)) (leaf 53331750412365)) (.fork (leaf 123709085196433) (leaf 66527500509225))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456847) (leaf 53332555735117)) (leaf 4407731)) (.fork (.fork (leaf 42334217707533) (leaf 585)) (leaf 125907840344261))) (.fork (.fork (.fork (leaf 55450203) (leaf 1242968575382764907675556167798)) (leaf 55056939)) (.fork (leaf 4260169) (leaf 886434585716887172541300916262)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 4522495)) (leaf 4456961)) (.fork (leaf 53008689) (leaf 136903762043081))) (.fork (.fork (.fork (leaf 55531042021381) (leaf 4440525)) (leaf 58384669)) (.fork (leaf 635) (leaf 124808731320451))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 91, 59] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 1143923699357457876775989264462)) (leaf 940910596906454227163330347068)) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 633)) (leaf 123709622067353))) (.fork (.fork (.fork (leaf 54139323) (leaf 67626072694811)) (leaf 822024830477183337389646970892)) (.fork (leaf 128106594902153) (leaf 44025258081)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 4260111)) (leaf 134705812644067)) (.fork (leaf 4276505) (leaf 4522493))) (.fork (.fork (.fork (leaf 4587983) (leaf 1109271653573455062323789299776)) (leaf 85218258313243)) (.fork (leaf 101716972740661) (leaf 4456911))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 1158785629216065251710269030484)) (leaf 645)) (.fork (.fork (leaf 4292909) (leaf 871577492225609516479219892256)) (leaf 127008828055651))) (.fork (.fork (.fork (leaf 58384681) (leaf 4424089)) (leaf 4596271)) (.fork (leaf 1228113899115946189564484649072) (leaf 54548973)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 139103322218709)) (leaf 43432789811215)) (.fork (leaf 140204578660475) (leaf 110512261177481))) (.fork (.fork (.fork (leaf 58384741) (leaf 4268551)) (leaf 46440415236)) (.fork (leaf 665) (leaf 47782756376))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(monoC true 10 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 1138976170883411369896697168012)) (leaf 68726792233005)) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 1105924)) (leaf 85221614641283))) (.fork (.fork (.fork (leaf 53598585) (leaf 114912724066501)) (leaf 931005867666333555936184696888)) (.fork (leaf 129207986053219) (leaf 139105066262651)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 990405230067978467210733617168)) (leaf 4260193)) (.fork (leaf 4530727) (leaf 56711925))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 53025075)) (leaf 57731273269289)) (.fork (leaf 140204713140347) (leaf 440556167885))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 673482904471784551806394269704)) (leaf 46732801122309)) (.fork (.fork (leaf 141304224751841) (leaf 4407779)) (leaf 18143888220177))) (.fork (.fork (.fork (leaf 67627952005219) (leaf 136904835915945)) (leaf 1153833264669796396540917596242)) (.fork (leaf 58399683) (leaf 53188935)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 4489633)) (leaf 4588001)) (.fork (leaf 45636067449) (leaf 140200551833775))) (.fork (.fork (.fork (leaf 57056031) (leaf 120406926254107)) (leaf 55433817)) (.fork (leaf 57449295) (leaf 4407687))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(monoC true 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩,⟨(monoC true 26 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 112706183602245)) (leaf 1129071441495703231432567619656)) (.fork (.fork (leaf 66526426882073) (leaf 47380054034)) (leaf 110510650499207))) (.fork (.fork (.fork (leaf 109412615250051) (leaf 4489645)) (leaf 4391289)) (.fork (leaf 44535523123217) (leaf 131405532487823)))) (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 54368727)) (leaf 4210987)) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 140204577906811)) (leaf 66526963769417))) (.fork (.fork (.fork (leaf 4407727) (leaf 4571575)) (leaf 4555235)) (.fork (leaf 70927023611969) (leaf 57252663))))) (.fork (.fork (.fork (.fork (.fork (leaf 123709890961621) (leaf 4407683)) (leaf 124801482793059)) (.fork (.fork (leaf 56548065) (leaf 54499815)) (leaf 123705863905425))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 454113813233)) (leaf 140204578889919)) (.fork (leaf 137997098901619) (leaf 58384765)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 1049828770395719859609753681960)) (leaf 443509318355)) (.fork (leaf 4440475) (leaf 4358465))) (.fork (.fork (.fork (leaf 123708011454609) (leaf 1064700371882249584611597336622)) (leaf 970605442699177659059233914888)) (.fork (leaf 4473315) (leaf 66528440148023))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(monoC true 9 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(monoC true 10 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 475188568873)) (leaf 4424165)) (.fork (.fork (leaf 66527500754985) (leaf 112713163448397)) (leaf 54335955))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 4243741)) (leaf 141304224555201)) (.fork (leaf 69827109511271) (leaf 56627600613383)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 441898509007)) (leaf 53332690001951)) (.fork (leaf 457201197817) (leaf 57731139051561))) (.fork (.fork (.fork (leaf 476933612333) (leaf 55040553)) (leaf 136901614280857)) (.fork (leaf 56908557) (leaf 476665144109))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 135805324288227)) (leaf 29140078370853)) (.fork (.fork (leaf 51407077454) (leaf 53975463)) (leaf 1247920940039705221737177612408))) (.fork (.fork (.fork (leaf 4325757) (leaf 140200686117047)) (leaf 56892171)) (.fork (leaf 141303956250817) (leaf 58384657)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 35736342749209)) (leaf 35737953542169)) (.fork (leaf 117111747322053) (leaf 66528306044981))) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 119311441272983)) (leaf 54680061)) (.fork (leaf 1059748007188411278803332268172) (leaf 58384719))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 3, 51] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(incC true 30 61 9 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 460154348287)) (leaf 54532587)) (.fork (.fork (leaf 442301211343) (leaf 130304812884013)) (leaf 35737416605713))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 66524279136309)) (leaf 629)) (.fork (leaf 66527500738601) (leaf 136904835899593)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 85214097530899)) (leaf 70926889607285)) (.fork (leaf 4489679) (leaf 54172095))) (.fork (.fork (.fork (leaf 4456857) (leaf 4563499)) (leaf 112707257376845)) (.fork (leaf 56628540153895) (leaf 1010224359954776731096469012504))))) (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 4309289)) (leaf 4301323)) (.fork (.fork (leaf 4276601) (leaf 1262776220732490710621275799678)) (leaf 4489627))) (.fork (.fork (.fork (leaf 4227393) (leaf 21442020302851)) (leaf 4456927)) (.fork (leaf 631) (leaf 463107498759)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 50064736314)) (leaf 4440573)) (.fork (leaf 137997233119323) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 4366867)) (leaf 1129071441495734758279361364040)) (.fork (leaf 85214231748619) (leaf 17044242358287))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩,(monoC true 10 6 (by decide))⟩,⟨⟨(incC true 7 14 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(monoC true 8 6 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 48934106505287)) (leaf 114912724033613)) (.fork (.fork (leaf 67626206978075) (leaf 1129071441495734758279226654792)) (leaf 15976151900248694787))) (.fork (.fork (.fork (leaf 455724622579) (leaf 4325753)) (leaf 124802288115811)) (.fork (leaf 4456905) (leaf 4456897)))) (.fork (.fork (.fork (.fork (leaf 443912020691) (leaf 51132727140421)) (leaf 66526426865737)) (.fork (leaf 106113677861009) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 4571543) (leaf 48934106112023)) (leaf 473980461859)) (.fork (leaf 4497955) (leaf 55810695))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 136904298930391)) (leaf 52229017165851)) (.fork (.fork (leaf 92918464454791) (leaf 112705378295877)) (leaf 14844413698051))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 105015105904783)) (leaf 1049843277800734667185996464168)) (.fork (leaf 1188499817268455153417153937504) (leaf 24740957921293)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 136904835670185)) (leaf 4325661)) (.fork (leaf 57105189) (leaf 4276553))) (.fork (.fork (.fork (leaf 134702591025205) (leaf 53332555702301)) (leaf 4309293)) (.fork (leaf 970605443289509498214958530568) (leaf 128108474425541))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 8 16 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 71] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 141304358969585)) (leaf 4309265)) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 737863646672391243276268879882)) (leaf 57269049))) (.fork (.fork (.fork (leaf 4276485) (leaf 127008828350631)) (leaf 1158785629363639204299945443412)) (.fork (leaf 4235779) (leaf 478410187567)))) (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 4456951)) (leaf 128104447402121)) (.fork (.fork (leaf 106115691372719) (leaf 58384767)) (leaf 1010224360840251973481186525208))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 139104664461493)) (leaf 599)) (.fork (leaf 136901614297269) (leaf 26941055115281))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 4292929)) (leaf 70926621122649)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 127005338427527)) (leaf 99513654550581))) (.fork (.fork (.fork (leaf 4292893) (leaf 92919001325703)) (leaf 4210959)) (.fork (leaf 1158785629363652716749034520660) (leaf 136904298930389)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 119311441764563)) (leaf 4538785)) (.fork (leaf 127008828317795) (leaf 58384695))) (.fork (.fork (.fork (leaf 4440523) (leaf 16516641038191779955)) (leaf 67626341195803)) (.fork (leaf 138003407855771) (leaf 51132995575837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 57 61 125 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 945862961526514563876414799934)) (leaf 615)) (.fork (.fork (leaf 140202833862871) (leaf 141303419248833)) (leaf 4342019))) (.fork (.fork (.fork (leaf 4538837) (leaf 46574649350)) (leaf 4473241)) (.fork (leaf 4522497) (leaf 39192829977)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 39058595863)) (leaf 35736342749201)) (.fork (leaf 53795217) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 118211661586583) (leaf 1049843277800703140339202981928)) (leaf 54122937)) (.fork (leaf 46734143692805) (leaf 1124119076801887445271303995462))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 67627683438643)) (leaf 57645927)) (.fork (.fork (leaf 453979579121) (leaf 103916265447477)) (leaf 18144022437911))) (.fork (.fork (.fork (leaf 4588005) (leaf 53331750395921)) (leaf 129207851311203)) (.fork (leaf 18143888236565) (leaf 1119166712108022117865006071876)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 66526963769429)) (leaf 53332555767885)) (.fork (leaf 53332689936415) (leaf 757673105447744466510940487698))) (.fork (.fork (.fork (leaf 49796268086) (leaf 53762445)) (leaf 141303956300009)) (.fork (leaf 455456154355) (leaf 4473299))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 99, 75] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(monoC true 8 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 54155709)) (leaf 138004481663099)) (.fork (.fork (leaf 4424097) (leaf 118207768879239)) (leaf 4506089))) (.fork (.fork (.fork (leaf 673) (leaf 4489713)) (leaf 67627683438675)) (.fork (leaf 31339638497305) (leaf 871577492225609515379708264480)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 55974555)) (leaf 44535388905541)) (.fork (leaf 4391295) (leaf 66528440164439))) (.fork (.fork (.fork (leaf 54352341) (leaf 56875785)) (leaf 70926889394241)) (.fork (leaf 583) (leaf 54319569))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325721) (leaf 4555259)) (leaf 668530540958600925356459376646)) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 106115288703129)) (leaf 54431396159491))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 53332287299657)) (leaf 99513654485013)) (.fork (leaf 68727597867061) (leaf 4456929)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 40266702889)) (leaf 127008023060679)) (.fork (leaf 44) (leaf 42414448713))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 58039191)) (leaf 125909315919971)) (.fork (leaf 871577492225609516479488393248) (leaf 141300197744801))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(monoC true 23 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 96 [95, 80, 128] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1030024147065341137164166103072) (leaf 66524816023605)) (leaf 35737416605737)) (.fork (.fork (leaf 107211712913411) (leaf 4260113)) (leaf 43488321625))) (.fork (.fork (.fork (leaf 88520954880137) (leaf 4358445)) (leaf 114912858317001)) (.fork (leaf 4325697) (leaf 451160662759)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 881482221023039860632889884708)) (leaf 56171187)) (.fork (leaf 1168683104938148213610415063128) (leaf 4473289))) (.fork (.fork (.fork (leaf 4407775) (leaf 5021876)) (leaf 69827243728959)) (.fork (leaf 4555177) (leaf 4538761))))) (.fork (.fork (.fork (.fork (.fork (leaf 4391253) (leaf 4522393)) (leaf 464718308107)) (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 55531042086981)) (leaf 53002939))) (.fork (.fork (.fork (leaf 114912723574861) (leaf 15971647750865510403)) (leaf 95115071070253)) (.fork (leaf 100617059360903) (leaf 84122371432583)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 140204444672215)) (leaf 4260161)) (.fork (leaf 4325729) (leaf 4227345))) (.fork (.fork (.fork (leaf 112706183635021) (leaf 4506057)) (leaf 4506085)) (.fork (leaf 1228113899115955198964373258352) (leaf 69825498701903))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 96, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(incC true 2 4 1 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 4342021)) (leaf 132507057627309)) (.fork (.fork (leaf 136905372803241) (leaf 125909316690019)) (leaf 35736342700049))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 4522453)) (leaf 72022507970563)) (.fork (leaf 124805644050563) (leaf 931005867666333557036501631032)))) (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 931005867666333557035696324664)) (leaf 137997233119347)) (.fork (.fork (leaf 461496689413) (leaf 4555257)) (leaf 4456919))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 85221748859011)) (leaf 452368769771)) (.fork (leaf 16079734143533146123) (leaf 1064700371882249584611865968686))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 56695539)) (leaf 54303183)) (.fork (.fork (leaf 1104319288916514748262704726078) (leaf 931005867666333557036501762104)) (leaf 68725718491165))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 625)) (leaf 136905372803301)) (.fork (leaf 130303739076653) (leaf 64328208916533)))) (.fork (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 841863304062557166928214507588)) (leaf 70926621139049)) (.fork (leaf 99515801968661) (leaf 4374825))) (.fork (.fork (.fork (leaf 4571523) (leaf 141304358904033)) (leaf 4456945)) (.fork (leaf 101716973494325) (leaf 139104933028021))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 4571565)) (leaf 24740152582149)) (.fork (.fork (leaf 17043571204103) (leaf 1228113899115955198962762645616)) (leaf 96218610196615))) (.fork (.fork (.fork (leaf 4506029) (leaf 14844950634499)) (leaf 123709622509769)) (.fork (leaf 57613155) (leaf 57826173)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 1238016210762704572061983604852)) (leaf 965653078595662189055595044870)) (.fork (leaf 647) (leaf 55777923))) (.fork (.fork (.fork (leaf 48934106603593) (leaf 137996964618331)) (leaf 671)) (.fork (leaf 4424129) (leaf 141304358985967))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 92919001391241)) (leaf 66528440279095)) (.fork (.fork (leaf 4473317) (leaf 1030033818471898054197563752480)) (leaf 4325717))) (.fork (.fork (.fork (leaf 51809779796) (leaf 445120127705)) (leaf 1109271653573455062324326301760)) (.fork (leaf 123709622509721) (leaf 4243757)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 57072417)) (leaf 439079592649)) (.fork (leaf 55269957) (leaf 4555183))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 66524279119897)) (leaf 132505178595473)) (.fork (leaf 66527500755017) (leaf 4243797))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(monoC true 28 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(monoC true 14 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 679)) (leaf 72019286728707)) (.fork (.fork (leaf 44535523156041) (leaf 70927023824991)) (leaf 114912455598217))) (.fork (.fork (.fork (leaf 460020114175) (leaf 970595771292620742025836265480)) (leaf 436126442177)) (.fork (leaf 1005271995260933923337441165334) (leaf 55990941)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 16084238292916330507)) (leaf 124808194449539)) (.fork (leaf 100617059377319) (leaf 475322802985))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 112706183602251)) (leaf 53332287332425)) (.fork (leaf 473577759523) (leaf 44533509529617))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 137997233135739)) (leaf 4407703)) (.fork (.fork (leaf 72022507954179) (leaf 85218258296859)) (leaf 57731139264581))) (.fork (.fork (.fork (leaf 54696447) (leaf 141304224686305)) (leaf 53942691)) (.fork (leaf 437334549187) (leaf 734096635537178628)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 85222151577731)) (leaf 69827243532351)) (.fork (leaf 1049843277800734667185862017064) (leaf 4440517))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 443777786579)) (leaf 463241732871)) (.fork (leaf 136905372803273) (leaf 140203907735759))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 68] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [16, 24, 40] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 1084492905179650891422031331382)) (leaf 66526426767385)) (.fork (.fork (leaf 4325683) (leaf 132507057823917)) (leaf 4522391))) (.fork (.fork (.fork (leaf 42817151055) (leaf 72019286745091)) (leaf 985462536780692576485103419406)) (.fork (leaf 464449839883) (leaf 1193447346517305449837751713954)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 47830836387863)) (leaf 123710025179351)) (.fork (leaf 4473267) (leaf 136903761928345))) (.fork (.fork (.fork (leaf 70925010280529) (leaf 65427854876743)) (leaf 4440493)) (.fork (leaf 58384761) (leaf 4473271))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 4227401)) (leaf 132507192058031)) (.fork (.fork (leaf 53330676293661) (leaf 47832447000599)) (leaf 5021748))) (.fork (.fork (.fork (leaf 435992208065) (leaf 70927023808609)) (leaf 841863303177095435342177665044)) (.fork (leaf 931005867408065628105368862776) (leaf 41743278143)))) (.fork (.fork (.fork (.fork (leaf 57731273482311) (leaf 56154801)) (leaf 4407743)) (.fork (leaf 4407767) (leaf 4571545))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 4465183)) (leaf 4211047)) (.fork (leaf 121509793341517) (leaf 452637237995))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 70, 38] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 1208304440340565946931072008296)) (leaf 792339658304644129070137081888)) (.fork (.fork (leaf 35738356211743) (leaf 836910939368709853920291733522)) (leaf 1064700371882249584611865968782))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 43431850270727)) (leaf 131407277777123)) (.fork (leaf 693292364427837485998026178580) (leaf 140204578693311)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 478275953455)) (leaf 98)) (.fork (leaf 113811198697607) (leaf 4342113))) (.fork (.fork (.fork (leaf 119310502109321) (leaf 577)) (leaf 91819355463811)) (.fork (leaf 112711552868493) (leaf 812149115899473287231209766920))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 88520417992841)) (leaf 99517413531813)) (.fork (.fork (leaf 54663675) (leaf 105015105872015)) (leaf 52228882915351))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 53328528744465)) (leaf 53332287299617)) (.fork (leaf 4424133) (leaf 1129071441200555326253214793800)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 124807791796355)) (leaf 107211175518211)) (.fork (leaf 54909465) (leaf 103915459813421))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 1010224360840251973481320742936)) (leaf 136903762026697)) (.fork (leaf 48934106505241) (leaf 99513654517813))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 68] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 33, 65, 97] (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 118210990497927)) (leaf 434515632827)) (.fork (.fork (leaf 4424177) (leaf 119311441666201)) (leaf 4325657))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 4227369)) (leaf 673482905652376172523805573128)) (.fork (leaf 136904298930329) (leaf 91818415939715)))) (.fork (.fork (.fork (.fork (leaf 123709890961569) (leaf 4473305)) (leaf 57088803)) (.fork (leaf 4587981) (leaf 4424141))) (.fork (.fork (.fork (leaf 4374809) (leaf 72018481422339)) (leaf 140204444672231)) (.fork (leaf 55073325) (leaf 54628696190))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 648721082183211673325238550535)) (leaf 68725718556749)) (.fork (.fork (leaf 4571573) (leaf 138003542139035)) (leaf 117110136316053))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 127005338443943)) (leaf 4391251)) (.fork (leaf 138004481728715) (leaf 4440549)))) (.fork (.fork (.fork (.fork (leaf 53332555800661) (leaf 1163730740281207899548793618518)) (leaf 136904298930377)) (.fork (leaf 53330676293663) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 4506083) (leaf 69827109511223)) (leaf 72018749874179)) (.fork (leaf 35737953558581) (leaf 50467438656))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩,(incC true 2 4 3 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 80] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 136905775440055)) (leaf 4210967)) (.fork (.fork (leaf 4440533) (leaf 110512261243017)) (leaf 56351433))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 119311307448473)) (leaf 39035280089091)) (.fork (leaf 439213826761) (leaf 35738221977645)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 101717107974297)) (leaf 98416693764227)) (.fork (leaf 1124119076801860423673539772486) (leaf 4235779))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 46734412161093)) (leaf 132506789159081)) (.fork (leaf 83022322917507) (leaf 1242968575345848894931856703606))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 4391293)) (leaf 4505993)) (.fork (.fork (leaf 134704738771141) (leaf 657)) (leaf 990414902064898750246649135120))) (.fork (.fork (.fork (leaf 4489723) (leaf 461630923525)) (leaf 52231030431771)) (.fork (leaf 4210951) (leaf 732911281978507899821858521096)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 109411541508227)) (leaf 1084509830362490931464203714614)) (.fork (leaf 4522451) (leaf 53401953))) (.fork (.fork (.fork (leaf 122) (leaf 4555261)) (leaf 792339655980340863884071403552)) (.fork (leaf 141302345244833) (leaf 54893079))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 107, 115, 67, 35] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 98, 122] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72022508068867) (leaf 4555249)) (leaf 812149115899509316028228730888)) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 1188490447982663666200514658400)) (leaf 440690401997))) (.fork (.fork (.fork (leaf 4506097) (leaf 43435608825863)) (leaf 4407799)) (.fork (leaf 4358441) (leaf 4522489)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 451026428647)) (leaf 45501833335)) (.fork (leaf 34636696870935) (leaf 46732801155093))) (.fork (.fork (.fork (leaf 65427854778423) (leaf 35736342732825)) (leaf 455590388467)) (.fork (leaf 4555201) (leaf 29140078338053))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 124801482776643)) (leaf 129208120270947)) (.fork (.fork (leaf 123709622509781) (leaf 4456849)) (leaf 112705109794829))) (.fork (.fork (.fork (leaf 57285435) (leaf 4538775)) (leaf 4325755)) (.fork (leaf 53332287348809) (leaf 53328528777233)))) (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 57990033)) (leaf 4276521)) (.fork (leaf 443643552467) (leaf 133))) (.fork (.fork (.fork (leaf 643768717489364360317315907589) (leaf 464584073995)) (leaf 41877512257)) (.fork (leaf 123709622493385) (leaf 432904823479))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [9, 33, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [51, 43, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 33, 113] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x30d43df82da95eb2bd461a4c83986a0b1c6194c8188fa30d263fc0dd186931f65008c3498f71afc61a4c79867230d263bc849186931d637f81fe987b30f409e4c73906a2c741724c719866219c1ec88bd0d1631be0098c6d876614aa613cc271846293401e85b306120c5414c81a30e1630b2634cc4b188a155c45180c9186131ae5ec89090d7a158c63385c908d631ac6118a4d184e2f3c14c81a318b61c2c1a88c2d08f60c541d185b3056a05040bf8c6898d70c241f08b1b062931a63408c5e98cf2f3c3058c6098cb0a9c3dc8bbd178223ba631c60b17a231864028c5f96320fa262eca9315322a7454f875698b7308c5268b43167e0a640d1870b185531664f58c578b8a288262acc4501921c8432c4c5384ea313a628c98f0c920b32627c9bd189e2a34547892b09f202442544c4f9842238408287ff012224ac54a84f8989b31142ab80c9189a2b2c1644c4d8d5a228c32c4c4b8d5a31161168c4990d209d44de8c4718922a3c54a8c4498933124176877d10d20d5c13a8a0301222da427c4c49820a12a44708c21151a24ac5b08b6309f2280c33d83570ef9311e5488a97188b28f4610892b18871ffc4704c4186120f842354c3f95262a643ab81d0987b11841c8811d0f36290c2f180e3134603f44694c3b8cb22b2c1644c3995262a6451e8c211256019c47087ff186f10bc27c4c33937630ca61ac67718671e642224c318cb22b2c1644c2f88aa2cec3d74c2d967a2d04615c45518061eba614c315167a24246028454984f276c612c971184729341be4c218dfe177260fc70f0ae930761c085749837150c2ba4c19835215d260bc62d0ae930563d38574982701042ba4c118da215d2607c25b0ae930362ba841b03bd302e2ba82dd03bd30262ba87e903bd301e2ba88c903bd30162ba857903bd300e2ba83bd03bd30062ea866497ff09043324bfd8ea219925fdc4070cc92fe6031866497ef28dc3324bf58fca1bd42ba4bf38fca0dbc2ba4bf18fca21e42ba4bef8fca14a42ba4bed92161f925f5c04b0fc92fa650c87e497cf218c3f24be58a1e1f925f1c7f30fc92f8624e87e497bf03e43f24bdd8e6e1f925edc7e50ad6123a5ecc7e503aa123a5ebc7e50cba123a5eac7e50596123a5e9c7e508fe123a5e8c7e501c2123a5e7c7e5140e123a5e6c7e5067a123a5e5c7e5109a123a5e4c57503ee03b25e3c575079603b25e2c575003603b25e1c57514de03b25e0c7e50fda0ee25dfc7e5092e0ee25dec7e501ea0ee25ddc7e5119e0ee25dcc9d10cc92ede1f18664976b199450982da9767199436782da976319941a382da975f199412c82da975b19943b282da9757199420c82da9753199403c82da974f0ee405a87e4974b0ee44ec87e497470ee434a87e497430ee418387e4973f11e40764b9d81da27f44624b9b81da0cd44624b9981da1fd41dc4b9781da127c1dc4b9581da03ec1dc4b9381da235c1dc4b91871e19925c7c3b90aaa03b25c6c3b9037a03b25c5c3b9130e03b25c4c3b90c7a03b25c3c10307712e1646f83b89707163c1dc4b8183f20ee25bfc3cd07712df600e83b896f729c41dc4b798e5e0ee25bbc39f07712dd645883b896e70ee40a4800096e30ee4490800096df0ee42e8800096db0ee411d800096d70ee43a6800096d30ee4200800096cf0ee402f800096cb0ee4518800096c70ee4377800096c30ee41b4800096bf135c0ef4b5d8b76077a5adc22103bd2d6602281de96af285c0ef4b558daa077a5a9c34d03bd2d464d881de969f0b840ef4b4d8926077a5a5c1df150615d25a4c1df0e7a15d25a3c3b103bd2d160ef89a70ae92d0e0ef82d30ae92d060ef84870ae92cfe0ef8a0d0ae92cf60ef83430ae92cee0ef88570ae92ce60ef886b091d2cde0ef851b091d2cd60ef817d091d2cce21e82da9663027c16d4b2f8842123a596c081091d2cae4db848e965312642474b2781ee123a592c8d1091d2c8e32b848e9643123c49487e4963f123c2ed87e4963b123c43f87e49637123c29987e49633123c22187e4962f077c0a188c4962b077c48e88c49627077c2e588c49623077c11988c4961f123c32d8000961b298416d4b0b83120b6a584c61305b52c1e3c582da960b10ec16d4b0385b601f43324b018cd20b6a57fc2db0922199257ec2db0af6199257dc2db03ca199257cc2db000e199257bc2db01ca199257ac46305b52bce2af88c495e307244624aef932a2312576c64f11892bae15f88c495d31f4c4624ae788e62312572c0d511892b8e4fc88c495c31bc44624adf86d6231256ec8c50f1a03b256dc68911892b66462811301d92b5e462859d01d92b5646283d301d92b4e462802901d92b464628a5701d92b3e462838501d92b36462889301d92b2e462854501d92b2646284f500012b1e462814f00012b16462892700012b0e46285d900012b060b782da957f251416d4abd84da0b6a55dc77305b52ae621382da956f000404488c4956b000433988c49567147c0004ab183020002557c95300012ab63068000955709e40004aa98f0a0002553c001099e0ee2552c00112020ee2551c0010b6a0ee2550c21d00012a7e000803f07712a7600086cd07712a6e000885907712a66000850707712a5e000893707712a5600085ef07712a4e000825707712a46000841707712a3e000807707712a3600089af0771) (ReplayFast.packedGroup 6 0x104c29c8d971bba0bfc3b885c50b7e0b946c08d5718a938ce1728e318b7e1dc2717ccff1802342c4828d91061a38b61d985b89c5733e44c6868b118638a643d8e2789d2000a5abcd3b0e362d5c1054e25862a24241f08dfe9c47301c6068455062a24243148749099a29a44f84e21913611626fdcdfb0edd387e29688129c3b1ebc44787a29c37035c70cc1550775385e6978dd09b2f365c6344e1587661aea701cb41180e302c60684550f5e380c4844c2d8a821144314888f1859384e2668c2b88a218a44478c2a9c230af434e4dbb99aa36ea703c9b51c0d383e1d989c89a9b353418a4e0d9a9a0c52705c2ff0e4137566ea83149c1314b425d4e0799aa343444c8dba9b3320a43ad4de98e2e37a26d0cc691b4231246cc87dc9c0b0af44fd4e039a921724314846b099a1c9a700c7490f0537fe23585c89b2b36544d14dfd99fe24126fdc8290b8d36666238d990751311e6698c469bf30f4417b4df785fe055c03786229beb055c0378966986b347461a4c3393fe28e261ac42d0ef230d40a28c329be729d4613c2f3185305fc6148c270569379605f889b1bca23da6f8c7170f65376e6ed86229bdf1c5c2048ded8c3e12ea6f5cc61116a01226f4c2a3010530961f08c250175379e4c9883e9bcb187c4af84bb02ce1c5c6f082a305c6020a6f1c55d0ded378650a8ce70da5377e3ef88509bbb27ac2ab84c312ce376e03788d302ae1fdc2b684809bb312040ab806e9baf0f440c14dd5980e303422a8c419212308c62085c89b2f365c1484dd399fe2ee411a4dd197322f045e381e69b9f04244cd4dcd98da09326e5c18307a208ba6e4c9a31b8f1e6c07185e3148537164028562985308c40a08c2908d536ee0428a331b761dba6e1c6611412093c382844718d1370651e892a9b7f15740f04dbd948a2ca42f24dbb90520cca6dccd270ad217e43c74db78766246a6dac4e9027d360e5c88d829b67334c0ed4db197262e5c5cc8ce910ba36be3ba8155025536b61458dab91a607ac3fb88be9b532d2420e4da799aa2f445e783a70e660cc44fb88430b6e331c5c48b8d176d2de62b98b7905ad2b8e0cb8ae30511369662684c30f36290c2f180e3134603f44694da39aae280a6d0c9eb0aae130c6cfc79b11a6290c07e85e31346038a6cecb6109f1366e2e287bd059136661488d979486178c07189a31b2b03f44694d93903209cc3138b9119aa0e243648d8f03b535866b08a889b2334c4171891f199e05826c7c3bb1afe075a6c6cd791235362e4c987c09b130efc0aa892c9b0f35044ab8651144d311e67c88c2986f2a6c61b8c4698630e4436f85c513d61ef43908c309b0b189c4614d838d92075a6c0cb6716da313a6bfc99303e135f65c88c01094a0d0441e4d7b98fa2be45608b0d0bda01d408c823d100631d26bcc3b3151135de41489ec9aeb04fc27485e09ae71ce46b8c3d1089135be4c983be9adb27b44148a7e9ad715742c24d698d9220f26b3c3331acb20a410f4d638d7635861d980129abf2a246aec3b314f131565b88b6d14062a6c5698c4709f231542178c31129a1c846ad86de98b32b2c566865914061c8462c4d5b93d617126acc11d072231143de85570e421714261865903a22b4c5b28a03189e355e510827498d316ac6344d5596ca2dac6274c618c163182614c909180a30246148d490f5e2cec5a08d5298531c9c26682990c520c241f08c289aa7115418a8c231aa30c241f04d4f9a921eba6a6c29906120f8423583fd0b9227c44848a69180a352e266862908a93526526870a9847308c0d14c25984a02da625c8a3189531160648c44989324646244d47815a27526a2c69105f9350e40b84be9a83046c47c4d3f8b4e083269ec3dd006934ee52f871c9a730e344504d378aa206e269ac9850c7534ce15387b89a6311740624d2f93ca1aa2696c319107134ae27081369a530fb40274d27943a1b6a692c35310c9348e28981709a43251c2ff4d1f84e21dda68ec42b011d346e08088da9a33162c0fa4d178792005a68aca6d0e55344e1cd88aa9a23263c3244d0f85721f32686c5591865342e0e08c329a13262c6194d078c8230ca682c2b11865340e3e38c329a031bfc3b54cff986611043324bb9977230ca67ec5a3186533ee1048c3299f30f646194cf7806230ca67aca5b186533ce38c8c3299e30e2c6194cef913e30ca676c54d186533ae0da8c3299d30ba46194ce798661fe461a4ce59866236461a4ce39866162461a4ce1986607cc61a4cdf98660f1c61a4cdd9866005461a4cdb986629ac61a4cd998661ca461a4cd798660e6461a4cd598661e843324cd39866113c3324cd18dfe021a667c66f1865333637f891699971bfc2e14cc98dfe0fca663c6ff09e20ee2662c7471869330e1fc8c349983015461a4cbf944a30d265ec6e3186932ee1ad8c34997330d401b82da961b2c3461a4cb7986a1c7c16d4cb593ce30d2659c6ab186932c618d8c34995f20ec61a4cad89c630d2655c139186932a64898c34994f170461a4ca5845230d2651c3ef18693286619872d1869327e619839d186932764568c34993730d42ad8c32993330d40e28c32992f30d43258c32992b30d43e78c32992730cc2388c34992330d40688c32991f30d44fa8c32991b30d435a8c32991730d41968c32991330d45168c32990f30d415682da990b)) (q (ReplayFast.packedGroup 6 0x3ad66ce8eb49cff1f7c42884131cfd30fe01782f918470654712c2431be737cc06d83a31c4a0c2461184af187e182a6e1cdc311a53bc61d1847a9b93234c6e48c5298e731cc05986930336104c42887df075e12842fe8c6103a13bbe37c80a91c631684752c5490d4e3bae77584251d4931ce441875d0d8a0b3c54082e718cf05b4552caa518ce3acc6394c3f9d660d42552cdd518cd3bae026877107d63baa6d2cda50ee216fc5b88aa505c931366268c3e9b4b369461fcb6f03a13bae7758da5187d3bae62c82e49c6b1c9c71a84cc9aaf36041728a93147a355c6274eed9dda38c47754eed96da355c1724c21984231362618c4c9dd73694610cb6b03a1310e6218c209dd33ae409e846107220bfc61f4eb99d722a965498a99153a10326abca931532019a773cee71aae2a945478ee49dcf2a6c61c8a029dcb28f46274ee398ba2dcc1724c5996e6316261ccc391dc603b44ac83b89dc73b8c462889701d93b8e000897b077130e661c8ee3000218cc1dc4ee3918a0e1c0764c3981da06441dc4eb9953a2a7c75c8c38987f2a7454f8c3e9dc3351416a4c379b0209d45b88b6d0dbe28844a68c3714053b7e57a86cb02ba229420a84c718693b766268b730986074276dccbf05ea14f2706c2ef1612103c5798e0c9db3348432a4d69977e2eec6b44e0d900225ac0194d499a622f045dd81471a0e217274fc8190c4e3a7a712cb1b1c493a7e68d8cd31a223a7c45e4ec39a82344432880b100ae3b4432f4c4b8ce20eba759cb4516862cfc7594c3b9a3a2522622cc45059135665c58b8d0c1d37ee68a82849d57056c7558dfb06b936866a2853d164a1c1a6cbcb67147a2a4c17285bf0ee234545b281d11b2e36844a583a898a704745ce8c5316ca07445ce8b9b098635646258c3a98a730c46294eb784261962630cb7318ba0b946308133167e2d0c3d98eb718c63b0c3d78d491636383275bceb70e2d3b5e5d18ba1040e33ec2b94ed59a8a326c6498a469ba334bc4658dd09da72e445fd86c903ae0d74768cde703e13b3e5e18bc910793b363c98cdf139d319e58e8c669d9728843024ec993ba1d9c5804ae1925e13fc18584530502212c125806915ca2b8456d4ec78bd213fa762cd1d0c013ae675c894c9d87318c58d8e4c9d83211c51c4ebf8f2a23da75ecaf504a1309661283149d77136464986a09d3b346c74e4d6997f635a275cc3f51405362e5db883d1b161342633c60b095e0e8c06d8243032a0be40178639121a20d43d982e50e2e319c75bc4bb0ac6187c35e84089d6b041425488e112562a346104eb39a9a30b67268d4e98c32dcc5e88c5d18be0b941d181330f661c5c25d861f08121af423d856306a237546304e35985a38d2758c781081530ae2df826a98b713345888b15167e2d0c62d8c2b0d2e0b6405d8cbf03c537666ec86229d5f349c5198b7b0ba53ab61c887bd059136f668d8af51b793aae66a866d01093aa65dc8d2111713a9e5df8bbb180219e441e4d51968a316c6a8831498af08942fe4c599b4a0742618cb9d17360e446188c59129a0b2461b87bd18ae280a617c073192a221a611cc0b180e0a646118d49185d372607e8dc89d4b370c4694ea389d20f12750c2c10f0d3a7e6b088c29d3b219c6234e9b891233844d44e939a4232dc7494e99905a19ac0964e979a822fec160809d144d3a566a08bfb0582271c5134e9391c632b42ef4e9199a6230c6b08c509ac73a146b18c509aff0efc6bf8c509d1f34540964d999b32087a746c9430fdd3a2e14c86969d1306c444689aa9d0f2ee432a815111713a165dd8bbd047d3a0e67f84a518022412740c33114fa2f7273fc19b13ad39f66908bb911720f7c2b34def87662302639c3511be6090c0ca82f9005e18e44868c730f6631ac6f74e4d98063024620c45518820c526dbcdb7118139464c68d21177228ac7268e509cf734845dc8531013a0b042b38a271cf336d40054e778986312c32c4daf9b5e33a273ac91f199e0ed43a0800307760cc44fb82bd132603c410f887b01ae3784053823f1a5e06ac6e84e73805619b45194e2596323892727cd211772148c2528e4e9c7738ec59d8d4c9c8306c47204dd5981a24242e48dd508d537d62408df5075139c61e880c09bab302c6ea4e6f999e247c3454dd59baa2cec59e87af062a3524701c3e105320c226eace031ba939b648f8de49cd7330c5424e69899a1144314888f185d399e3ca81169ccb0c2c0048b469cc7239c2b14e6197e22fd43074e5f97762ef43a74c5580e2315271dce3508d60ff42e489f1121238ec18a4dbb8cda36ea62fcbd11852317a72ecd311509396e2ae81e89cb314443f74c5599a619442cf8c5500ad395e63385629cab350c3cf4e538c3e204c1314dff9bfe2422728ca2b131a14d2727c5351c9b362432a4e4b995236b2724c8d30fee15b2723c0bb08aa308c34b4e4580d60f7c51f4dbb9a0a1c4c6dd4e438eea33a2720c31100c138fe2dc83b3019538f663185629c7729a46048e39899a1ebc71bc88f08a138d62a0829906120f8418a4e25895e30a430583e9179a3892711cd4d0c1612bc1d186bd08f6158c1a888e71c461e0a6e1c5871b85309e613801e98d30a446344df39be60b12614cc290d0131566c682d6985715046154e1d9c3a23fa6eec9f114d20c526cbc2250bfa12841d787df10a2) (ReplayFast.packedGroup 6 0x59a704c1671c4a3822611cc230d1a098a733c2631cce3a9261fc2e5010630fc4c0813298570b943f78c2b1b8537c61728df1026541ee32c811d0e413ade01c865898e731cc75b4e1d9c3a115271bc0bb0f5e38dc4114e8b9d1602ea6f9cdf30bae1432710c7530a193bae0418e211dd538067008908a0f3242402c8096a0ef012425787309cb3012447388b4954b2a9472c4b018f0217cc5804c758f0212c463a50758f0228d2839c78110a541c62f4810b18e941be2f48252a0db17a4379506b8bd20a72607c15510b6303a5eec1550b062f72721c1551c852ede0aa84d1176d41a60aa8a86a0cf0554524506582aa1b9a831c4e903de2f72830c4e9024e2eda663c4e90fa2331a82fc4e90c35417627483d4a0b713a4023505989d20d8282bc4e908bd41562748464a0a70ecc1e18bdc99d30ecc0458ce8a0a30ecc0698cc6a09f0ecc1bc504d876622ba825c3b30fd52b6e06f887515b5412606f8a04a08f037c363504581be06ba821c0df048941064e9893b160140fe4e986c2a07b274c19f503b8b0209bc67450398b02209c5db4b9f8b0215845cf50378b02071c66350358b022082819c581036540c62c082a8a05f16044c1502d8b0228a2786c3d1004a3c32815c3d10be2303a814c3d10fb22e7a551c3d10ffa2a8a813c3d10a7d40961e881baa0470f44078502187a21c4280fc3d109ed40761e88456a0370f445204f5d8d3e17dc7ae50198d3e0a0456d4f238d3e0d7c79150178d3e209455050158d3e107a809c69f0a9532762fa8019193940462fa8699154136a62fa82611b513c262fa89231e11403e2fa88e918e940362fa87e6a0171f74155831ea0131f7423084e6a00f1f744f58c489d97280c36083f502ed3ad650186c11d963ad2802c8291272303a801c82900222f72800c829137233a27ffc8290b6e2eda7fec82905862e7a7fdc8290d72331a7fcc82903953fde41486d69e370a6c78d4ff595163c6a7f9c85f1b513fc60b18da89fdf1d0c6d44b4781e62d1a7f6c57f168d3fae1a28c9c9fd309745804fe782963c227f2c4f31e113f8e4228f089fc317b47844fdf831a2b6a7eec80718e93f6e2ca8c749fb301d463a4fd7896a3c327eac8ed1e193f4e0af8c0e9fa30d246074fcf8a12303a7e6c8d517b93f2e2148ce89f93240c5db4fc7839a2e7a7e2c653173d3f0e4cc8b9e9f8319346634fbf915227c27dec1fd13353eee44d80be9f7312841d74fb7823a0e427dac461027931a65218c689887145c6214fb3929a310e2178c429b5f34c46d781609ac7349c6b14c559a363152727cd3b1c9d3bf668d8efc9ce7349c7394db19a6236c26dcc2171b713be665f8ef89b77349c58f8bff1b753a6668a8e989db7351476d4ae39a222b8a722cd3b1c8939be68a8e6e9cd734c47354fb19a82289a7d7cd410dc93eb66a083fa9f57351c11a4fa99a7601aa7d3cd3b06e534ae69583009f4b34ac2624fa39a5620727d0cd1513c13e7e69a82ba9f3b345c3924f9b9a2226827cccd110cbd3e5e68888bc9f2b34d44aa4f939a6a06127c8cd1d02693e3e688887c9f1b345c01d4f8b9a3a24427c4cd1510593e1e6a2853c9f0b34c42854f839a6221727c0cd3102c13dfe698834a9efb34ec3804f7b9a7622027bccd15014d3dde69d85349eeb34ec51f4f739a6623ba7b8cd330b313dbe69981109edb34cc1024f6b9a4e100a7b4cd2714653d9e693823e9ecb349c0304f639a2a1a2a7b0cd270ba52a8e55184a69ebf35145234f5d96421db27adcba7019d3d6668e81729eaf35143314f559a8a03a27a9cd1714cd3d4668b83949e9f34ec52e4f4d9a2a04b27a5cd15061d3d2669d820a9e8f34ec2d24f459a760f6a7a1cd3103c53d066a283769e7f35143834f3d9a4e028a79dcd27087d3ce669389cc9e6f349c1414f359942229a799cd2b08d13cc669d871a9e5f34ec0194f2d9a220a22795cd270c313ca6693878e9e4f2c7c45d4f259a222582791caa310dd3c86688852e9e3f34443104f1d9a22065a78dcb4b10553c6669589889e2f34ac3e24f1599aa0212789cd270e9d3c466a080569e1f34440eb4f0d9696294a77bccb71ded3b665dc8ed89e172c1c6de4f09961a08f262dcd3118b53af668d8ebc9cbf349c72f4e859a4e3a12743cd211d0d374e6a38dd2988f346c6234de19a62378274dcd451d353b3668a8ecc99a32e4c6684c75990a31d26d4ccb91b5130be6a28c2e9d77345475d4f079a62231c64d85769c472c6c7114c3998721032782cf051e0e1f9449285749e0f3c1c0ef89cb0ae93c1e24781150fc93c167828f07091e23c43f24f0783be02842ba4f058fca05342ba4f039a622c4458a83ab190215da780cbb919ea3b6277fcd4106b93bf657a8cb1148938460b3895f11ed3a0e5a48bbf177635f47418e1108c93bee27486249df334c44cf84b315093bde6908069051a177a631cd3d101d35266678d489d5b30dc2e28b731d5a0bfc0e84df79a3a20da618c6c9172231426abcd1d09bd3b8e6e4877111a608942df85fd1dc6355c3fb82750ada30c42408df703a136166698d1b04e636126aecd5d1181317e62f83a30d7a11ec2b183511baa318a77ac3b30f6d3bce28688f70ea61e526cec107021e04b26e0ccc707a2210a54acd2b023d3aae44c8d4117fe2c7c68481871d553ad633d82ed09523ad454a8a8f1b81))) (q (q (ReplayFast.packedGroup 6 0x38d45088eb31612312c6ec8e490bfa08947dd8ebf1866468c858912b193e32bc6558d531bbe30048d2cd53184a1e24681820721ba15c47aa51a397b2395c6ff859b07062c6c6168e02a3433764842519f957a2b8a8cecbbf17762fec42a883ca3372dc46c08b6718873b2c5488a971536310a8ccc00f2249465e55e8ad515a61d8c79082270492465663c90e4a32742147248dd8a3232f3c88e4ccd9c0a415c5de8bbb16ce3a147b0831d1999315e6ec8fbb18ae39228c7cc6b081231645538e311c2244468888c329853182c8c68bcf1851463662c8aa71d823bbc75f9110a3172f045dd8d0b1f0943962b48fd8a07740ec64490e4a313238c6568c7b1e9944365ec8bcf2219461e58c8dc4a30b0a5c849518397fe01fc8474f6f97822ef47b75181996242f28bfd0fd15ae2b4475b8c48a2fb31ec7c4517b9636393430551799d66182a8bbc35908663ea28baca3d00ce30e481b51738d66166c7f7517199f6424a8b7c531214145b64b79092a2d72b4456b8e0b1889305e5528e48983f307c60b8fa69eb732241d982b71eb531366038fc298433b746108c4d1ff545a67aa8db71dfd459e5db81f0a2cb1af458c8ef11b8a375430551638646353a8b0c6511e21457e3288fb09dd73bac75f86bd186610247718ded1bd1457655c8a7315c5456e7058c44a2b3163449882e31ece37844178e169c53189c67c894b213238a46fd5157a10a31228aac8410472454e7088eeaa2a319d47a2514f995a3d328a6ccab2155452e87080951d9145265d18b6513d21d0484c9093063a332a8a3cd791f9145168428d9aa2873edc2188d9aa28312ac218913f9d6e366a89cd085227144f667d8b78a27739dc8418acb188944e6624912f200d44de67d8d84a26b3ed45318eb7159641fa899ca91152e44c651e9090a25f2b2c7054eef9d823bbc75f912d9f763b8a895ca1116661acc28c8fef192a42c2894cd9518d1449e66290d8a24b2afc6408fd898bf1af462f8eb31c79448e0588f9a9cd3150473451219a962d046a7511f97a2447658c8dc2a2373edc88ccd951b8d43de5b28ee721ee2a4454b9090a22f2f443058c29963230a288acbdb1c9a37fc0138c24a2272f6c5e8910ca2233eec756510d9c024432887cb191b89443658c8dce968b20bc7b950e9a1d22d146ee50f59a1a01fc2c68f8095b32b6456b90f521ee39da756c2251c6617f46ed8eaca21730dc87b900296d32da46a9510995a2311487e8ad915ae3adc6cd8c3721ee37c470591078bfa376a87ccdd91be243e2882cb93172a37ea881cb43167e44067458e4716d3300c6a750f796de43da75aceb516d21b0436f817696d32d8c5b48c4ea1ff3adc62450fd9896206c73f8dd921f7318487cc5fd1c9143de6d18d54a1eb2b447db8d9aa1e733cc84c50f193c6431a877c68308ce30ba876ccf3052e0a2c84c8d5f1d513ab65688eaca1d742146cd50e996862cfc2a08e129a6334c456b8e0a9a632b446224e759a4e34c473a4e0d9a4234ec7064e2b9a36334c7154c719a2a31c2748cd1b1d21394669d8e509c0f2c7c5fb8e069b27344468d8d929f67019c27c892b14060fd47d94c4380ce13e449586c100a2310a73dcd411cf5390628a8d271c81361e5fc8d869e4f321c3c0800d1e4d37f65a4815513be37f2873cc8913a617343754af795ee274c4d28a0aa1cb0f442368f5aa1c7322434f805d0dd5438657b869f0906282a86fcc870bea1cd479350dd969220a42698dfca1b720a43e48f5aa1b3321c0ee8f26a1af322411b86eaa1ab2bdc1688a0aa1a72d240948dfca1a32d241868dfca19f2d2405c8dfca19b2d2434e8dfc9e6b086479a50cb8c8a3d6a76dccb51db53a5642a8e949b1f346c67d8b9119a6344436e850111e6363c16b4e8999a6346c28a8e889c5f2d2433c8e2ea1932e546898316a18f2e546898130a18b2e5468986a4a187350c0d050c19a4a2ef414f50bf9a4a2ef43d550bd95ea346c20a50bb95ea346c3af50b995ea346c5224d399a722f1406350b7956a343c22d50b59a262b1446650b3996e34843ac50b1996e348403450af996e348420750ad95ea346c52250ab95ea346c2f250a9996e348412550a7996e34842ef50a59a8625b2697cd2f178e15f2851cbbd1a4a18c2850cd211772159a84fcd211772267284ecd1f048d426e6878b8b0a6d42666698d1b118536ce68d8db2a12f334c68d89aa96f3346c6698b78a12b346c66982d6a127346c66985729b0734446c14d29977e34a45e487d4961f2c3c6978ac9141d334664183b304d23342848c06709f224ac36f8fb29daf346c76b4d019a462eec6804f15963e05544a08f14a11f2c7c27485fb1e29423658f83b304ce3c52845cb1f10521dbc78a5089963e108c78a5087963e05ac78a4c6791a607ac63386710e75312e4698c671895377e1d48ddf082614e2634c3a918d2038c2f14e0b83a2382c32c4e779cee074273fce7f03a142160e882ff0721420e0e884c30aad420616487dd0c7e139a624c2c90fba1ef4624507f859218fc09e4e039c060c5283ec315072e0c9a614c3e90092201445a4ef187d20d446148ef09b870fa40248c290e6137166e283e89b9f373c1f44c2786a20124613847a9c3f0d442578ef0986730cc1a84eef9dde0cdc1a84e2582ce098c7128e1e9d4b059c1318ea512be045a718ce31050e) (ReplayFast.packedGroup 6 0x2dcc6258e7f1baa31ac2048bbd16e22db45df8fc31d6e3bec26e8e53110a47de3288fa4a3eb2dcc6258e7f14c63ed483f8acb1d6d47ce5e28bbd177e2eec78f8d0f09ba394c5fd83751f4619440ce879d12d240b46bb8de71d9e3ec45d687db013147c65de8bbb23523daa78fcf1f15f63c828eecde11c213dbe7b790c6a3df46348868bd91c6a43a46ff8e491cae17f41128fbb1d7e30cc648cc07181639a2632cfbb1d7e33e42048ded1a6a13541f28de31bf23de46328a1f1921478e55d8f2ca2972c6c5b9914b17b237fc6258e7f1baa31ac2048eb3186e478c6a991c71bb239242fe82251f763afc61991ef22963acc6ea91e3238e376472485fd044a3eec75f8c3316e6312c73f8c37234a47748a58eb31baa2f646ff91e31aa6380c7268d4f238e376472485fd044a3eec75f8c33234631ac2048ded1c6a26b45088d35180247b4708859701de23ac6f48f2f184a14045af8d0321660f5c64f878922d147be60b82b3038646f48c8810f1c2247b669a8b7117822db45dd86791bc22e7c26a4c919bd20dfc71051a59d6637545ec8dff1aa6380c7268d4f238e376472485fd044a3eec75f8c33189638d45088c6b081234d46568ef7160a377c60091eb2322043c04d8e11184a19e467d91a4a3d72dc45b68bbf177635f482a8fc2a31f032c8c78e2d1bc1478e5ec914b1bfe380c6ea8eb31676353c8f491df1bb2471a8efcb73189639fc63584091a6a30dc5b88b6d1c92305c2fe82b3038608947e391bd1f7641a475f8c332322043c528809b1c2238846128d0711f633dc3428ee0a3d32f646ff8e031676353c6258e351baa3acc69a8c3716e647a457e8b050d922fec8ef91e7228a377c8f291e322e5477e5b98c4b1cfe38d461b91c71bb2377c72485fd044a3eec75f8c3323c645cc8ee51e997b237fc71a8a1123d234dc8ef90b1192a2ccc7f751e98d922f646ff8e031676353c5b98c4b1cfe38d45088dd518d6102469a8c3716e22f045b68bbb23d247ac6258c6b081238d45088b7116da166c8588cab238e37646ef8e490bfa08946488fc4a3d7464432191c7205246f46ec83e5082232b47248de1216217f46a382251f523eec1158ebf1c22224471051e99baa3acc6198ebf1f7608942fe8e491bb2471a8f3c64723a547965b88b6d1bb239242fe82251f763afc61991911d2a379c7e351e39c062cec6a78ca1197630944058cfb23c3081c8b451df97b237fc7018b3b1a9e2dcc6258e7f1c6a37547598c370b36477c5b88b6d23c2376472485fd044a3eec75f8c3323223f0c6da8e94a3c330dc5b9914518ee2b047f051dfa38e376472485fd044a3eec75f8c3323bb46448e5c6432379452e69a918d221a30dc5538b7317822eec72b8b1b0d7a37742048ded2296395c35e84091bda2a9c8e58bc32212471c6198dd91d7e3eec11285fd1c91452e61483ad0c86070c88491c71bb247546258c171cfe46f47248cad0bfa08947dd8ebf18662f146038c0b1cd228448eb8d4f1a96476c8588d47004e3ea474585e10eb638146b28de11c22202477583d72295476e5e08bbb15fa46b40658d771c5a1d6c6f08fa91c22351c8ecc46f19863fba8ebcd3517822eec59d91ad019635dc716875b1bc23ea4708887105ea391a8d6cb91235947568e38dd90d7a10246f68aa722122f0c6198ebf1f7608942fe8e48a3a731dc5608fe0a36b2ccc7f74af3942246cc5798eb71b3646d485790b315f643166498fe0a39b42c45828e491be9472e8e582251f763afc72b86bd081237b48c6910d1636377455391091866301c6058e6916e6472c1128fbb1d7e395c35e84091bda2a9c8848c33189639fc6058c07178a47148c6910d1636377469a8c3717822eec5b391cd1b363adc8628b73239608947dd8ebf1cae1af42048ded154e44246198c4b1cfe30dc8e68d9b1d6e2c6c6058c07238e37648c6910d1bba34d45e08bbb1676473c1598c1715e603bc7088b911bc238fc6b450c59a9e352c8e88aa5056646f40878a510136384471090c51d1547466058c070d662bca8e7cb731d7e395c35e84091bda2a9c8848c33189639fc6038bc5231a443458d8ddd1a6a30dc5e08bbb16ce46f40878a51013638447108e47218b378426a83e5206637e47b78c65060a43128e6cb73239608947dd8ebf1cae1af42048ded154e44246198c4b1cfe47148c6910d1636377461b91b7154a0acc8de8c77237146de5088c0b180e46cc8db51cb8bfa47128e4d1bf1aa5471e61b8d5b16e6470a8e2cc371ab62dcc7248dd92387382c5659144a383391c74591bf9676353a8deca63210240248ddcacb1d6d46e656089f31fc146de8da90af21662bec64989f31fc146d68d989ad14222b044f98fe11e5e326c6498b5f2162353c57e91731a952bce8d989ad14223cbc33a8af31a9e42bc8598d4b15fa32547f751b38b360e0c8d8cd4f1a9546be6fc83e499233eec6f68d3517822eec70a8e2d1bc238442cb88eb1bd2324461251ad977e2eec5fd883ca2972ef45dd8f6b09ca3d82648cbbd17761b744798f6a9c1b359c7b34af1957a2b8a821cad5157a2c2465b904315aa2b4c55e8b09196e2bbc5788227215e09240a9833b207e32148708b010d1e46aa821cf250df61d5451d9043207e02ac8588e0d192227048a551ab93823cba8d4ce1b2129384e2a0859b0706384a8d3cbd91bfe)) (q (ReplayFast.packedGroup 6 0x3adc63291d498af46448fc8b711b023adc7da896b1d9547567da919aa3d32c6c8f482250bfa471c7248dd8a3d32f5456891e92296475462b8c290d7a10248ed918d221a37746968d351f763afc6198bc3180e302c73491b917822eec63f91ad1c21315e8f491ff1d7e315c8e351d5a3d21af420491db231a44346ee8bd515a2452c69691d52396471c6ec91ef1c9217f41128fbb1d7e30cc5e28c071816475c6a791e71a9547a68ed8bd517b2395c6ea8dff23d238d48d28d53238e376472485fd044a472c8c891b91f7631ac2048c7f23da38428e5d1f9239630da8edcbd523b6482c8a58f67044a17f48e38e491bb1483669b858d1fc231fc7184fc5844a17f47248dd8a3432dcc7da8e4923413d9e35e8409231a44346ee8acb159a2b4469a91f916e236047dd8ebf18662f0c5e28c0718163adc7348fb51d960a547b78c29036e030c8624f6f957634b45e081fb218a3f846a38c7f1f5236646f2520ba3b647fc75f8fbb044a17f47248dd9238d43165088b091576431485851dba3b6395c5ea8acb23f2482c7dd8dd518d610246f68bd91bfe38d40ae8c4b17aa2b2c566914b1a5a34d48fc8bbd16e22db45dd8d81238e3adc7e18fb51c0a3bec7658b0915763dbc6f48f671ec2287c69e8fc4a4173adc90351db844a17f47248dd9238d482669b858d1fc231fc708520797b237fc71a8a111c062b3461b8b711b023ed48048ecb18ee32b45848abb1fc242c477b8b4f18593f167e28dde9edf2f646ff8e350ec6375463584091a5a2ef45df83031f1e394c68791f697ab47e45318aa720fe2f5458d8f6f240e395c35e84091bda44248a591f914c641fc5ea8c3716e645146ec8b1b1ede481c90491f914c641fc5ea8b1b1ede070c55291daa41330a4904895b240e395c77586bd081246348868c371636377469a91f914c62f045dd91c518662a945e18c0b1dc60acc7dd9081239e043c04d8b3b1c22353c6f08e8b025633dc1b18d0720d20f5c7aa52099d7e3eec11285fd1c91481e61b8b73228a376458d91f914c62f647598dd51bfe39246358e0323be305c2fe84091a9e0acc0e18225167642047dd8d531d7e30cc8c8810f240b47b47084f6f954e3dbc72b86bd081237b488492051ede395c61b8b73228a37646198ebf1f7608942fe8e48a07702c478751db986e2dcc8a28e491bb148167b78e570d7a10248fc8a6320fe2f548a58d2d177a2efc5e18bc51dc63eec9028ee31f7647e461b8c0b180e2f145e18f6f1cae1af42048b73228a37648c6910d1bba47bc5088a6320fe2f548a58d2d1a6a190c8408cad23ae353c5c88d4b23b642c46a3903b1ad148166148b910b5a394c6b480b10d5e35c47d1503b9f5240ce6bb875a9edf47e4531907f17aa30dc5b991451bb2452c6968d35177a2dc45b68bbb1d66375472491e918d617f48d28409044a42046f68fbb0c8604ec75f8fc3186638148c88f6712b637a28d6d1ad1c7f38fc6f04bd5986e2dcc8a58bd5233645147b790331cae34d48e28aa520ce25ac6144f6f844a17f47248dd8a0cf3eec75f86bd081237b46968aa7131a0f7c8848c3317862f147d485e1199a0a547755033986e2dcc8a28dd91d6637547248c170bfa08947dd8ebf186631944b5919098cb31ac2048ded1a5a34d45b88b6d131a3f0c66682951bd12f5658d91f914c641fc8c6910d1bba30dc5b991451bb247bc6cd919b23f247ec75b51dd943e31528fed19b23f247ec75b4fc5995642b28fdca110ec62c2455e8f8f15de47ec853915d2407324c7ec514ba296480c7e292011f8a2b2c8fc8eb71f6948068c6910d163637748cd8b0923c61d8c8f78dd9238d47c65ec8dff231a44346ee8dd923de28448f890b1160a377c67c8a1f240147c664f8caf195630946ef88f3143e47c27e2d14b163647e45319203231a44346ee907f23362c2461b8b73228a37648f78763157a3cb28ffceb31baa30ca8fccb73189639fa8facfbb18663afa901d203238e47d46ec5065a0ca25a28fac2250bfa3922901caa72406471c6ec8c17229646348868b1b1bba37648f78fbb23ea466c72b8dd518d610246258763177a2dc45ec8bbf16ce3c7c6878ab523f22b348f18b071bbe33cc5fd8d7b1f66243c72983750ca239ec7d2879d12d240146f391fea3f3452c8c6910d163637746ec91ef1f7647d48cd8e571baa31ac2048ded17b237fc3b18c371b3647e48c88fc523fa37a2901c6bd240610246f69108a4073eec75f918d221a452c58d8ddd238e37648f78763186e2dcc35e91c5186610245528bc3178a302c6ea8c4b1cfe298c9018b73189639fc5dc84091f764634886914b163637746ec91ef0ec634d461b8bc117762b2c75b8fb52336478c5838ddf19e647745b98c4b1cfe10247dd8d35186e2f545e08bbb16ce46e46418c7f18ee38448de8de1120e135409583e518ca389c81990671bf21c5484c8f6f19a62dc45e08bbb1a0e33ec7c2909909aa0f9414b903a9edf0a5c8528f6ea3bb30a44c688551c8a46f43ad91d31aca1f2c8ee52039b3641fc75b91f3233548062cf91f0a3ff061c7d851fd9e3e343c5b98c4b1cfe375463584091f762ef45b88b6d177e3f0c75b8efb09ba056c8fb8e52a3f72ad45b88b6715a6089c7d94fc596e6312c73f8a6318d6102461b8b7116da27142cb8683210238446128d491c5a3f128fccf1f1a1e) (q (ReplayFast.packedGroup 6 0x486e90d8bd91cae37fc71a89ad04aa2c6c7018dd5242a48148fc8a63186e2dcc5b88b6d1a76070c8a28d9b21023f1c8c88dd91d6e47a472485fd044a3eec5768d4716362f6472b8dff1a6e1acc90e8d5319ce2fe46fe4aed9e922bb475d4d3ba4362f6472b8dd51d66485461b8b7316e22db48a28fc72052086c7ce8d3b23d64794607521d9a8e395c6ea8c6b08122c6c5ec8dff0d6613ac6a98e111a16462c0958bf91bf9486e5ec8e571bfe38d44d68dd518d6102458d8e03242a48148fc8c3716e22db432182b30276471c8c88d9b1f86376475b8ea31c92305c2fe91a3044a3eec5c891e91a5a16b478780b11ca547a67a78f310cea47a2833ce7d1ea5480613f8e20a3e72fec8af520f98fe1f2c7f05215a42a2b2c90791f9231a443461b8d5b16e63adc7058fb51bb2466c58d8ddd1c6247bc8f9921515962dcc61b8d5b1c1637648c6910d163637748f7825523f23adc7da919b241e48149009067052a376458d8e3112d630a48c6910d1bba47bc30e8f6f044a17f47245067a37a31dc8a751f3a38a47cc4b58c29131a46f40fd91d2a3e72b2c5b98c371ab6382c6ec918d221a2c6c6ee91ef04aa1d8c8fc8ac1159e2b3490291e3160e47cc6ec918d221a2c6c6ee91ef135a38c45689205131a33d461491b913e631fc7988b5720ce3eec11285fd1c9147ce8de8c7723a6200c75d8f1f1fb22aa412450679a8e46348868b1b1bba1af42048ebf1c2230cc6038c0b1a9e312c6a58ddf14aa3a2c1038d49028e341c09590691ea93dbe56886bd08123eec75f8c3317862f147b7521389d6397290ad20f23fa466c55e920523f246348868c3716e648544b5921323fa466c8fc918d221a30dc8338b1b1bba47bc6cd91fb1d6d419e61b8b731bb24512909d1c5228a366c6ec8eb716362b4c56a8ddd1c6247bc6148255131a46f475d81cf049231e45398fd8a42f1af42048bbd177e3afc7298c33178a3e8c3818d2aa42b48547dd82250bfa392461b8b731bb2451290ad20f23fa466c90a92170d7a102490291f9231a443461b8ebf24262c6c6ec8ddd23de1d8c4d690671866366c8f98eb6a0cf2c4c5888f48a42f485c90291f9231a443461b91ff24262c6c6148dd91bba26348f791bd1b361d8c12a90671d6d485e75f8fbb044a17f490b52198ec609548335217986e2dcc7248dd9228948568e291fd23362af48fe919b1612463488692151bb22c6c6ee91ef0ec63cb290acc3716e64512909cc3716e645128e2caa5238938c68ff8e311c9147f68fc8a6320fd484672984c91bd136066588f4ca41f483c6968d811cae3754635840917b237fc71a8b1b23f230dc5b88b6d2422466c4b58121232247f44c683df1f863f1c8de8db523a6479c69b87cb1aa6361c5fc8dfd1a163a928fed1fd182e37648e35211959647e475b8fb496cf31dc8dc520f9b0247f49078d81159647e48cd8eb71f693d9e1608faca41f2b2c72b8dd518d610246f68bd91bfe38d44d687631636312c701920523f230dc6ad8b7316e22db475b8e0b1f863f1c7da8dd91b6a35bc8f18e49182e2c1c2fe8ddf044a33cc9078bfb240a47e461b898d07be21548de8eff16ce3d9a907d19113e63cc45ab8d4722de353a7b3c59f1bd1482e0ad8e5ea3db396c85051a9a142357c8c24d819b0246448fc8a63186e366c83f919b12d647e475b91c71cae376472485fd044a3eec6ea8b6d16e23f0c77d91a49cbf167c8d48e5ea34b2f646ff8e350ec637546358409177a2efc78f8d0f09ba394c32883751f49475e84a91ad9c363c4a8edcc7923ab2afc8725195839e3aea5b3cabd04aa1d8c5b88b671e3e3aec55a8ac5155246547d950679e3e2ba475d4d81a3fa2f6472b8dff1c6a095458d8c4b1baa48148fc8a63186e2dc45b68b67238e3f0c6cd907f1bb2389c75b8c1715a62b544c691bd1d76073c2b28fb318ce31e46758f4d196232d46ef8c25199b081c8c251cf839e09225eacc171bb147c67dd91a31cae375463584091bda2c6c6258bd91bfe38d48dc844d18fe37a4708891f23e1481e72b8bd91bfe38d412a8c77229d47f672b8dd518d610245ec8dff1c6a284458d8e0323f230dc6ad8b7316e22db48fe8acb1d6e382c8148fb5240e37641f2919b1c922c2455d85fd229608946128fbb1a92384463f87cb1fc1477e7d78d8d230947a66a786b31c9947f672b8bd91bfe38d48fc8a63186e366c83f91fca29732bc77b90b11a9e009c7265205963648148a591e918ad48168c6910d1bba471c6ec91ef240a477c8a591e917aa2b448fc8c371f763afc8e28c3323fe2a945e18c290566473c8f391bca40b08942fe8e48a3bf452c8f48bd515a247e461b8bd91cae2c6c6ea8dff18d6380c2048c572322471c6ec8e4923be305c2fe8d4f0566089459d91bd1f76354c087920498af070c60b8dd9238d452e58d8bd52296315c66691c71bb22b2c56691f916e2360475b8fb51d96419c11285fd1c9138c675f8c650bf9419e7dd8ebf23fe25ac6144ccd98ae46348868ddd23d22f545658acd15a2452c6968d3523f2316461b8b7117822eec6c091c71d6e37647da91ef1d962aec6669067154a4712666c2251dc63a34619898d237a31dc7f08d37052a3bac66689071bc21f2c7184c659f76089262bcbd515962b348a58c571cae37548f48bd51596452c8fc91c71bb2392460b85fd044a) (ReplayFast.packedGroup 6 0x376472485fd044a3eec90391889d4b26b44f9920f1e5e1fec752523d9afa2f6472b8dff1c6a284458d8e0323f2298c91e9237044a48c46be8e5717b237fc71a87631636380c8fc8a632472376460b91a3247641fc8cd8abd16123cb291cd237044a3eec5fd8d7d17b2395c6ff8e350ec637546358409186e3b745b99085228a3ed491c91b9241e466c8f18c1718ee384458390091a0e37d467e814723c148c66128c2d2462376460b914b24762c248d3d07f233548c65ec8e571bfe2c6c71a8d7d2412354c7dd8dd518d610246f689ad1c0630dc5b99085228a46e44f9920f18ee48c470890090d0638bc6f4523d86ea18246be8e571baa31ac2048bd91bfe38d44d68b1b1c0647e45319237044a3eec729923d1bb2305c8d1923b20fe466c8d38b09225634d490f8e4d1e9e2d7c6a7523d9afa2f6472b8dff1c6a1d8c61b8b73210a45147da8acd159e46e48cd8c7d0492243c78f523b935a27cc72f8f2ea47335f48d18bd91cae37fc71a8c371f6a366c8cd89f3218948466f692111f7548de6be8c59186e2dcc2fe8e8d1c92468c6ec923713e6451291bcbd91cae37fc71a8c59186e2dcc2fe8e8d1c9246846ec919b218a451291ac67921a148ce6b78f00985b29544bb8c2ca4632d5c7988d4f14aa3932917cd371e5d3a9e6858ea70cf24154866522d97f248ae68190dca45335f44bb8e57186e366c5ec8dff1c6a26b48fc8f2f0cea3ada913cce11db1489670892239afa395c6ea8c6b081237b45ec8dff1c6a26b458d8e0317822eec6a48c25241239346a98d4f1a163e0c69a891f16ae11346f4522192d6466a903cfbb1bda47e45318c3701361a0c47590811bd238bc708521f9afa2f6472b8dff1c6a28448d190ae9a773adc7da52098d662ccc52a92089afb2f6472b8dff1636464490e8d7ca41332ec7f74d99981e04aa6b9cd6b09f935f68c88d7d17b2395c6ff8e351ae6483c6ea8c6b081236649048d35232221545fd8d7317b2395c6ff8e3504aa2c6c6ea8b730e9608e46128d3b210a376490f8d7317b2395c6ff8e3514222c6c70191f914c6481c8a5900b1612466a90fcc1715da0c9490f8e971fa136667088fbb044a17f47248dd9238d40ce5c888551ad240cc7d34d3b986e402463b8d3aa413464442a8d731cae48247dd82250bfa39246ec91c6a4132f646ff8e35241e2b046ea8c6b081248145e08bbb24123664708521da43a380a90fc0431a16433a6cccf771b3237826fecf771bfa24b2673c92d17f2340c6fe520f9582483a8f1d1e3233535ce8c88d7d1ae548764ab89c7239135f672b8dd516e22f645b68bbf17763f0c5cf90551b6a35f474a8fd0a34b267c73551e58fc221046b1c3551ac547de8fb80b1033a35ac7cd4d73a32235cc8fc8a63186e366c83f919b23ca395c72485fd044a3eec6ea8c6b08122dc45b68bfb10aa46940908e530ca23ec45cf8324a34b39242fe822523f23adc7dd8e571baa2dc45b68fc31df646928f4d1e91c052bb672b8dd516e22db45cf51e98872148c8e44d3b996a3d328f2cbd91cae37fc71a8a111636380c5158871182e3094584914aa3d724fc79b4d739bb22dcc8a28c36a42b33cc76c4c57986e2dcc8a251cb9c9217f41128fbb1d7e30cc6038c0b236146267a787fb1ca5486e2808f0ea40b481490d918918ee472c8c6910d163637748f7825518ae38c490a91b91852070c8a791c4a39737648e35189a436315c90a91c71bb246248e2918d221a2c6c6ee91cb1c6230a475991ef135a284435e840915a2312c90291b913e6324c79890b11a5a11342d68b051dd6377c5c886dd1ae644b67338e5322593ace56891119c9217f41128fbb1d7e30cc603911098af315c5ec8e571bfe38d490d8eb318ee46e2759cc571cae2f646ff8e35135a2c6c701921b242a48148e38dd92312305c8d189f31e8a397e50891b91936324c85890b315fa2d7c8b98c2ca31347e461b82b32379315e72b8bd91bfe38d412a921b242a48148c891cb18ae31dc6568e8ea437481461b8b73228a37648c6910d163637748f7825523f2366c90a921b2312471475b8a63056642046c086bd081237b455391091896377c72f92011dd5473e04e818706c647026c0cad515a6360475d8c79239d397e2428cf31cbd480656a8ad304aa46548ed8248a31330dc6cd91f923123ada72fc6dd1cbd46266909189242a2dc45b68bbb24023e74092821b20aa2e443648bfb1d9e40a2900d2151722480409d8ad7243630dc5b991451bb22c6c7189189185246348868ddd23de26b435e8409240a39242fe8d73044a3eec75f8e5318660bac2d68c07181646cc7a75111981646ca900c6c92429462690a8c3716e645146ec918d221a2c6c6ee91ef1422472c0e191c523f2366c75b8cad04aa48148c48d4721662bac75d5189986e2dcc8a292152396486c0e191c523f2366c75b8b910d7a10246f68aa722120eb49028dd9231a443458d8ddd23de2fec12a86bd08122eec72485fd044a3eec75f8c3317862f147678d770eb63ea48c48ebb1c2222dc9004e678d7a102462c8aa71cce394c888521b986e2dcc90d91451cae376472485fd044a3eec6968dd518d6102490a8eb30b5a394c5b88b6d1f863bec8fb4eb397b2395c6ea8eb3242a2dc45b691911f8e47ac8f28c0ea3ef2ef45df80b123ed35ce5de8bbf016219447878d731f49))))) (q (q (q (ReplayFast.packedGroup 6 0x3b646798ddf160e467a812ceb71b36478c9068b071bbe33cc76c8e7b00160e9c72d8db5204a13f47d88f771f4e194469c51fd97f621546da8eff1e5a167c5838ddea32f2b2c3b192310d7a10246f68aa7221247448dd919b240a47e45318c37232e420478f8f0109ba002c6da8efb1f62485c3288fbb1dc6399a8ddd1f91f6a46ec8fe519d97862f147d351d1963646348868ddd23a226b45088763233a46348868ddd246247148fc8c3722222b4456591b913e6312c64d8c9318ee479475990b12166471c75b91bd15fa2c147da91731bbe48bc8e58cf910ce2d7c9058f2f089a31628f2cdd9238d47468f78dd9238d410e25e8f30999b371c64f8caf194632ac7458dab199a37d2910cb331fe548be910922ea22347e45318c3716e645146cd907f1bb2467491886bd081248148fc8eb7222234b44b585ad23362e448fb912ca22348c48e2918d221a37748ce8c3723f21af42048ded154e44248888bfb135a48145e08bbb2086466c5c886c923ee463c5e18c0718163b8c8e88ecf15e63eec8e580cb09d6384433a8e2d23ca3d3a8aacb9123ed479669a8de0a31f2e449188bc11776399c1758f2f1e9e34dc2758d35231e35a2768cc311da23bfa8ced18d221a37748ce91ef1bb2471a742d03f1fc546768ce8d2d2462471435e8409240a47e461b81fb238e37647188c291d0a2b2c8e991bd1d6e3ed48f2920f24621af4204829522a947968cd8b9123ca47dc62c821722593a168c6910d246237645fd8a111a5a37748e286bd081237b490291f914c630dc5538bbb1b3641fc74291f914c641fc61b8d9b238a47ec75b4e85a3362e448848eb718963a146a38871138e47dc8a98b051bbe48ec7718ecf1f760abc7298d6b042e30c436e8c589edf351c8585155a2aa3dbc7e2519da31a44346ee919d23de37648e351a19aea3bfa626c9c712ae39a2900c9c712ae46c28c5cd612131467650882550ec646348868ddd2462471435e84091bda48148fc8c37154e2dc45b69109238e312c6ec8e31185221548ce92310d7a10246f68aa72212312c8e3918d221a37745fd88551bb230dc8fc8a110ec647149028a6317762b2c83f918b23362e447428d4710e2271c8a98b051bbe48ec5e18bc51d9e0abc6bb8d6b0eb631447ba88670dba34d4840920118b1467675b8fb51b362b04906922f172247dc8ce82af0f8241546b58de7189a314474a91f11a8e21c48d08ac1192632bc7f086471c8d46868588b051bbe219c36e91bd18b231dc8f3914f086e391a8f8cb91233a35dc3ad86af204a21548198f771a7312dc69c522fa3362c248f1523ba46230cc75f8fbb044a17f47245153a15e42c426091529d0b48147428bc3178a40ca742d2310d7a10246f68aa72212471c6ec8c331d7e3eec11285fd1c91462e8e28b0915e1454e6578d4f1d1548365e18c332419358e6b18c589c9b2ccc8b94c598d7a10246f68c59154e37a47568eea9cbf0bd48a74b699c060e0c2cd8b6898cb2c146558ef6a2973b744338df5160a32ac6de4d7d9c06061c04e91c8a46f0a2c754523197b2395c6ff8b1b246248dc6be918d221a377471a81872296473a911ce030d0a18448e4514ba412354a91bd2371afa395c6ea8c6b0812481461b8b73229634b4436844d0b5a488c5c8859318ca2e449188d471afa2f6472b8dff1c6a0edc4d68a111baa31ac2048b1b1c062ef45dd91b9241e397c64d8c8319263d147f790b31a6a39346a98d4f18261e245ae8d69184a3d7c0658d3d1c2a38b47b0918b22a531966329144a44735f48a5844d10da34b491b8e571baa31ac2048ded17b237fc71a8c59186e2dcc7468c17044a37647dd8de9210a45148dc920f23a6320c7089009123e488c1aa89071c0a3a128a5ce57163630dc5b98bd91bfe38d47018d7d2462351c8a5923b228a376472485fd044a3eec91b8b911b3637546358409240a1b248fb922f1ca5452e60b8dd9238d48de91b82251afa2f6472b8dff1c6a47e45318b73229625ac436919b1f6a41fc8f891a0a29748c46a38d7d17b2395c6ff8e3514222c6c70191f914c6471c6ec8c17247641fc8cd8b09229644ac61287891aa548c66be8e571baa31ac2049205246234b44b585ad2452395c5ec8d7d246221b46ea8c6b081237fc71a91f914c641fc8d091b9241e474c2fe8c83201608945768fbb09aa4892914d19b172231948e351f1a10a474c55291f1201531966ec8e4923ee17f47298c64a3473a9c7085231a40a48c458d8e5715da13541578bd91bfe380c71a8d7d234630949048e4d1a9e354c6168b910d9235a48fb8d37240e48a28d1d1a31cae37549028b7116da33dc76c8ffd0e65468e9188b911afa2f6472b8dff1c6a375463584091636380c9028c370d92471c6ec8e49182e47dc2fe91a3044a48ec7dd8d9b245e394a91ec7fb1a9d48be5c88d7d17b2395c6ff8e35135a37548fc8b7116da3f0c75b905505d648bc6b4523197f635f45ec8e571bfe38d44d68dd518d6102458d8e03186e2dcc57684d5064a48c491e8e571baa2db45b8920519ee3b647fe8732a46330949048c2d1c9a354c6a7923116362f6472b8dff1c0638d46be92091c9a353c6a98c2d17f626b46ea8c6b081230dc5b983750c12433c6858ea5231148c67d886512312481e6be8e571baa31ac2048bd91bfe38d48dc8ea5190619e48c55189a28a) (ReplayFast.packedGroup 6 0x490a5bdcc0d178e2f0c6b2900300fe3782879cd791c1e43cc5bd8b771ee539ce28a8e731c82442a6cfcad91866367c6294e9f84e620645c88d851d3e35e400988fd1e1e0d047ce525591fa29e4833d0671d51494e67f9251980241828c5cb910a021b748c58f0ea49f329c1d28fa0a49b2e8c5b28e2720ae332c879524399e6490a62bca4b18ad3efe71a854107fa37fc6a68fbf180a30245a08e1ca4972964924cb791b7e421a71dc5411c75491e8328a94a487490c8795245a132490e18e9092a483140467986dd1d2143266ab8df7017a43228acc3ff22b148fe1398cf31d3d487e65385651f41462615991891f2d478656591fb1b2a43dc6e3907b1ab548e65c883410c8631428c4cea319ea002c7544ea59a96009c74552078a023142912cbff0cda3c5288dd00b1d7238cc7e2cfc521ee446c8044fc59f8a401a8fdcacb044a17f47248dd91dd238cc8fd51a38db2468a86dcc8921b548be5fd922e954704bc1478aa2a23344648dd4aed9b3e46ea914cd5b1f8b4464841523b9296189c62351539296311a8fdcd9f1ced3e96640911187563f625decbf517de3ffa8b9ca1f21e53ece51e8fb29ccf333c11c8f62a32f06b471c51a386f637da8c7d0470a052f0625290cea46732049194f7b9ef60c847be4c5786222a8a88acbdb1bfe380c6129115035a353a919c3ab201e05646de4d8197f63bfa8ddcc451f6e420c6cd90f6a34f429c3a290a8a3371dec67c8e9ea3f3327c6558d851be944ce8998da29d6b44cc75a4ad99b3e2b626b1cd63204a47e461b919b204a47e45318acb0b22469a8cdceb71f6a366c33e919a9ac740948fc8c371ab62dcc6b191bb233636048dd9233233536066c09025100230a48ff8ebf1f7608942fe8e491bb2471a6c0ceb71c1637647188c290efe366a892c00f224948ce8128d1723f230dc5b88b6d10aa48cc42a90251a2e47e461b8b7116da12ac8e28a2b237a3c043998e5b09fa46747fe52339d6e40246cd8431238a28ac78087331cb613f48ce8ffc9ac740948fc8c371ac648cc6c08d62a4674644400877f1d6e366a6c0d02523f230dc6ad8b731b022c6c5ec8e571bfe48746ea90251a2e47e461b8b7116da46f49198fc69b0336048128acb09562f5462b4d819d6e382c6ec8c170862366a6b1d1f914c6466c7da8eb7159641fa8e8ce272129482e4cf85971e714556418912d96624362812cb1b204947c61948fe0a31b13f47d34ea797b237fc6a98bfb1afa3a9a902c867212948c65989126a04b40949189205231a34b48e38dd91c6247c461485ad22aa44b2737cde31cdd35fe78083551afd46368c6910d1bba482c8f78dd9238d472e3598cbb14aa36a2905d20b204a2dc45b68bbb17222fec8e5800b0e6641547678ffca39740945c8920b239626b48e8918d221a3774918920523f230dc6b18bfb204a2e4490591c71bb248c435e8409189630dc8fc91cb135a09548e8918d221a377490291f71b0248c489682eb17f640945c8918d221a37748e886bd08122f045dd8d47239e463c7978f4f17863b8c76784eb1a6a1a0c0658e2d1bc936067808ed9213e46f46798cf70a62377c7248d810bfa026c08782252382468c7dd4d639d6e366c4f991d3237a3c046a391cf1e6234d43418d62a4171b24812523799d648da8e5d231238e376471891f118512efe65890aa9a733ddc69c8fa6a3e340941a08b9116e22db45dd8bfb23e2002c39990551d9e3ff28f8d20506822e448fb91d114562dc45ec8b6d213e3b642988ce123e23a0c5e18b9f1fa140968128bbf237625ac8cd520d81363d328feced91d0e061c7344aa798fa15a48f1cc751fc92efe8c6910d1bba2efc91891bb23362af4812918d221a37748fc8c370ec6471c62591e323a248c435e84091bda2a9c8848c4b238e46ec8cd876323fa377c6798acb1bb230dc8fc89ad14c648346a391cf2412472c33a8eb31e9e316404d920b143e4202906cbfb23a248c462591c72376466c3b191fd1bbe33cc9028ed9001636d49068bfb0ec648c48dd919b0d7a10248cb8e6706ea3c7c77184dd22e548369178c58a3c73adc6cd91e313e6483458391d31bbe40245de8c59143e482a5dfd1ef1bb2471a90bccf30b3e485c76c4bbd93e647444d68763233648c49028bbd177e444478f8d0f225a19441ba8fa5033a396c76c8d47239e1a0c798512d8d7a1024896522f82b6167c77f51739ca63eea906d1d119e6377c5838f2c9d671a0c4bb8f4ea04b2f648128c291bfe38d475991d11afa4832812d18d221a377481291ef1bb2471a812ceb323a228ac9064eb3a4623acc8e88a2b20493ace6148e311bb2471a8f2c4a521a5485e73c8efea2231d8c8cd8acd159e478c78f8d7b121e0922906cd2d246246ec8cd91d10d7a10246f691f9186e356c5538b73241a48c48e38dd91c6230a456b8d2d246246ec8cd9205024244445e18bc51dc63e9c7dd85e11df6485a888cdd924622b5c6198ebf1f7608942fe8e48a41b3adc7058dd91c6230a48848d9b157648340fd829523a631648048cf5233f210472851fd960e2bc2733d23106ea399a812d18d221a40946ee4e679cce137478f5025a38e37648f792310d7a10246f68aa72212312c8e38bfb10aa47448dd919b240a47e461b8763157a409491891bb233621543b18abd1896471c5fd91d1240a465c62c91fd0016)) (q (ReplayFast.packedGroup 6 0x3eec75f8c3315961af42048ded152637c42fe92591c9237645e18d9f1cee37a48f192790efe3a349308cf5108224c472851e38d7a10246f68de915a23eec75f8c33181a2e745cd9133189e2f1c5e28bc3152637c42fe8e491b3e31f45608acd1c86478c5838b091bea3a343138cf922e62fec2cf815b1d121d046df89070bc211d41928e6d248e4aec7398eff0f9612f49308d3520d542de2fe8e49159639dc5688c33173a2e6c92c9133189e37645678eb5178e2f145e18d9f1b8e31f45468ac10d7a44e433e8e4323c62c1c5848df51d1a189c85b8bfb15a230cc5ce8b9b2266313c3138acf1d6a19f46068ac1159a2ddc92a859f02b61d046df8dad08ea0c946538e731dfe34d45158f4d24c21ea44f98f08a16f3bac2b48aa7201e27cc1b68a3b0f5222743b492611e3e42dc42a90b51a6a0f3c7228e2121e60932836d1fb25414aa68fd8fbb24ae3afa6c4ca2b10aa3622835cd471e6136268ce8d891e0139be73784d4a48f4a948078e111a46247c6f0525599e6490c6bc92549c8731f456091e31e5a28ec80788031e11478e63e8ac103f629cc8f152a1a5423eec75f8e430d7a10246f690c925423eec75f86bd081237b45498df10bfa30cc6038b1b188a39a47248dd91c16491c7dd8ebf18662e7435e84091bda2a4c6f885fd24b22e6c8998c4f1c92314c5e48bc5151e3ad455f8d9f20d63eec75f85fd1c92314c5e38bc517862afc6cf86bd08121d5451d8065255240fc952906d1bea384467c894b0c4e454c3a08dbf1c4e359427e887b1cda15a48388c931cce25ac69d8f39164e3cda733d261047238ac7338de11d1a345c8bb8b091edd41ae8358ebf0d7a10246f68a931be217f47248c531bb22e7492c8b9b2266313c6068bc517862afc5488d9f02ea4ab40ba8c531d7e2afc35e840919ea3a4c9558ae31bea2c2c5bb8dbf17f6167c0ad832518aa3bfc7298a2b09ba49844008f20a55b3a3493c8b09255a3c945718df51ca634b44b58cf91d122a8c93085e1256141ae775829525224aac5848df51d1a33e43139153076a35e46b88a7925663c8468b88011db228ac93052479f763afc6198c450bfa39246ec8e0b181a37747008b9d24b22e6c8998c4f18a6371c5e48bc5151e3ad455f8c851b3e1af4204913918f2164494c8df50c4e491c63c8abf1f763afc7608ded14760194952900f20d6384469185690782487c6f48dcf1b5634345ff802b19da4922923caef1d1a491c63c8abf1d7e3b046798b771b7e35e492a8dad243e18bc3d48c75254a348c1e08e1124be373a923ceeb052a15a478f8c751a1e13743178e53243e0dd43288dad248e270a721d25724e749cc5314f5b99ea48dc7ad8e42991f2c1c55f8a8f0df61d5451d90e1207a323c8078c931e15323e81e8abf190a0bc46479040a57f2afc5468f8f1e5a048453990b720263f6a720ce411b7e2de295ec3830b36399295dc931257321044c68f74a56f286c5a252b5894625d47a452b39a1e1374729837515294ac64208f749d2733d45e18d2d12d63a4c9304e6d9f7638446f68e6d1bd13a4e4208e5095df164465b8b0915c63e3c2c98aef16023a4a92fcd0d17fe497a957ccb11b794a867768da51f7244cc9508ee4a55b2c2465b8abf190a2a3c65592a925563e3c2c98aef1602429a955cabf160e2b8c954cabf0eaa28ec81e92a90eaa40f45838c8f15ed4aa68078c931e15323e6478dbc9c8311d47b28e41254f00ac7e64e899c4e3a245bc802b20c52a8e31391531b7e11d41da87410a762a8c0168e729603054c19d90e116014a9655f800f1902403a951c4ab214d3ee611285fd1f7239fc9148a631c6641fc75c52a1952638cc8dd8d951b8d2bde55f8c85151e0bc48ae875515ee410294fc56918e942d675d8f371e9a099465390b4a53b1d046bc8bbd1fa54a6e7c08f850c2a385a94ccb07196231e455f8591253232c43aa903d1e154a667c7928915d231d43178fa0a52f2a4c7199228a52b0bc480752938ec62b047f088b31e594a4655e829515c53c9609084dd1e4938ee6778e3a9d0f33d4743528f9f1e2bbc85351219a6a1adc72e8cbf23812cf659e9120a51b009c8d84e3b8db237ea7dfcfbf167a38ea6e8cf851ba23e02945cc79157e19f47ec88031fc14a26583915ca50f1c9c6ff528599e62de2578c88925063cb45788abb227d468643891a11f5149fe93f8fb0a50720043bf913ea503171c77f520196862cfc900527f9cf2428293ecb851ed549ee13b82ef22b549e6255843122b549de6918fd8952b194454a527597f611dc7884e2b999e345411c8e2aa4e7312c73f4efb9df63e8a938c8010efe456a864d10921fa44d475c501d9b5636b480e8e71219149be72d84fd14564672936c107012644fa935ceb718ee366a934ceb7137e366a933cc011ffd45f6404917ca4cb32d4931524d9746389c921924ca4c73d344d98fa0a4c3302c6038e691cb33b0472c8c0d1c022c6c6ee525f8056421a69dcd351d7e10241bf85971c42384450d8ccf1ef1495e62586bd081237b492e8c3317362e74772913324ae2b2c92c85fd1be23ae473f8d3aa4af41fc92b8eb91be217f2899d1331536368a92ecad11a62376472485fd1be241fc75c52599ab649645658e491bb2382a92dcb91068239146b98f9aa4b339246ec90eaa4af376c8a24f739bea33b474f4b778c4e) (ReplayFast.packedGroup 6 0x38cc88c4ff19fe21af42048ded152637c42fe9173233a2c6c78492a117222a9c3bd9173159639dc6e38ad11dde3ef435e84091bda2a4c6f885fd18fa2afc8fd8e491b2a3eec75f8819233630cc7cb8df517862f146038c0d1ad641e427e907d1fb62b447778fbd1d7e30cc60690791b121dec5c888191f2e07c46b78f011a8e33d45688ebf186641f40098c6d0e7235c46038c7d157e1af420492611c5627cc7758569089a34ec63a86c9152a0d8c70e8e529fb73a345828cab1fb639246ec8acb1cee27cc93d91e31d0a38da7edd26106823f6c7ba8eeb047248cc708519da3f63eec75f925921e53fc693992571d7e3eec8fd8eed1b4a3ee4821d1331dc93c2655392a10c860acc68b877b22e62b2c73b8dc715a23bbc7de8c7d0d7a10246f68a931be217f455f91fb1c9236547dd8e8d1d7e20646198c07181a498483c89f320fa3c248f184fb1c6e37d467c86271b0a462c7138eeb10f6113469d90429c6f346c65591cc9c3b0bec7a387fb1c3a38dc5998cbb1fe1410e7849042954f45cc56886bd081237b45498df10bfa2b2c73b8c7d25422a9c92c8c3323f6367c7248bc3178a2f1c5e48c0d1bb244e45c88819233a1af42048ded10322e445688c3318fa2afc04989f31fca4a7c6f486030a023c3c53f81f11ad635dc6f390b6a33b49841a0919d068220645c88a911a2e070c7468e9f195a2e4463e84091bda2c1492392631f423d347108d131a6a2c346f48603168a2c047874e9f9bea09cc3138e9f1e1e336c676873914fe004c6eb901f1aee35e484e8db32356270c5f28baf22162f8c41e519d9f3629fc0f88d6b1aee379c27e919d1eea34d45158e8d137e42dc7334aa7a2e63afc7dd91fa961b31f45868abf190a2a3c2b48aa720e2270486a8fe8a2e71af42048ded21924a848b98fbb1d7e2e447b986bd081237b45498df10bfa49648798d9f18662f0c5e28c531c9220648ac877b23363e5c6fa8d6b09fa3fdc1a08f751f4e08e470892a502b228ac7468cab160a36f27fbcf73254245cc7dd8ebf0d7a10246f68a931be217f492c90f31866314c58d8e4910322e448ac877b1f2e07c46f38d6f002635e46368a7f1aee3fdc39c8dd71ad631146ec8e0b181a3b047de907920fa301c5b18d9f24c246246ec927b23f146267468bb919ea462471586c917f63b3c5d48cd517c63ffc0d28f1097533f346808a4b08ee333c21a8f631752097c7ad4e2b90322e443bd8f9703e2379c53f8d771ad6140485bcc0d17f63b3c3368fcd08ee1ec47885159a54245cc7dd8ebf0d7a10246f68a931be217f492c90f31866392440c8c451bb2382c5e28bc317223dcc6cf913918f2456475f8c3318a61af42048ded152637c46068b1b1b3e42dc0838c530bfa39246068ebf1d823ef483c907d180e2e443019207002635e471586031722481c53f8d770a023924629923f1bea32c47408e1105c62fec7674e2b9d1a32b47158b051bea189c7ee50b7a16e3baa8acd26106823e6c6b584fd1eea3e9c69a8a2b1d1a238c73388e3195a34d40098e1514fe359439c902318f23afc6198c530d7a10246f68a931be217f47248b1b181a3b047de907920fa301c7348ddd1c02180c8ac85271c22388400788b718e63d2c6fa862f1b26373a733ceeb253e18bc8a74fdd8b3e36ca7edc77b10823f6a54acbc9178a2a527edc0e71ae73dd46b992a89603383c0094f73a2e63eec75f86bd081237b45498df10bfa49648798d9f1d823ef49508d171ee61dec15990c90c863a348dd8c45186649846038c0d163639246ec90791c16206483e91f91af2004c6c14f73a2e63eec75f86bd081237b45498df10bfa49648798d171b3e3b047de92a1219230cc6038c0d18a62c6c6228dc71c92376483c8e0b227241f463c8f731d7e3b0458d8c0d1f7a41e483e90f318a617f47248819180e2e4468b8d9f15221af420486030a023c3c39c8a7f00263a8c8118d771aca35e470a81251602070c8ac8e8d1c22003c6398df50c4e36cc0d88fda96033afc6298bc917861af420492611f3a2ddc6fa8cb11d0238441718bfb10793dce7758569253e18bc90f8dab216e49840e18e8d18e63dca8fcd1f91c562c146fa8cf91b0938ae7158b011c3942de94f862f18f217f472489c51d3232c485b8df49fb700ac8854c73996e31e455f8c85151e31cc5828fdb1fba38748708b33208143ce35e84091bda43246198b9b173a42d68998c4ea0d73c3c953c0131ad635e46d981b1254d4a7e63c8abf253d491e6588979207a36f26e7cc79157e373c1e08c74a2e72a4c7199118a35720645c88cd304e6189c13d85211bae3ffc39c89511e1d3a0663c8d9d254a1ea2715ccb7157e32145478e2aa16f189c139881917221b246c98d83216e1ce46d982a11d012c0665b8abf190a2a3c77b8675070640fc580868f0b2646aa715cb330b362c048584c73960a32b46398c64a3c70e0c2cd8e1ca16f35e4009906d90323c3a954c8191f3131ce19d90731b794a869508acb18e64aa49508acf0d7a10246f68a931be217f48368fbb1d7e496475a90b70d7a10246f68a931be217f47dd8ebf1c922b2c73b8ad118662e745cd92592266313c6ec8d9f23c638ac68b92790efe3a346c492609c5717f475f8e491b3e2b446198ac10d7a10247218aa7160e2c244f987cb1bea3a349308e110c4e252c71551e395a2))) (q (q (ReplayFast.packedGroup 6 0x3f8633e8c771fc207ec79652939fe231842fe8e4899233fc4777911318ba2c6c6ee8c9118663afc7dd8e3323c3478457650ab914a42aa577c591044e3e3a879cff11dde444c63085fd16d62d9462790f716de43cc5778fbb1d7e367c6198b1b180e302c6ee8e691c92376440d9135237a310c9498fbb1d7e31842fe8c331c92376440d8eef222647fc58d8ddd180e302c7349125178e2f145e18abf21ee1af42048ded257625ac88b898d1b114aee95d9113163637746038c0b1cd21d8c5e48bc521ee2e8c5d292551a1e13749598e53033a19448168434a5773adc6cd8c7d1fb243944018de91cda3f846b292830eb64aea949ce8d2526366c57b8eb6a5272c2455f8c7d08624a4a95dd2bb222d49567908d172506362488b4aef9fe2317471991e115d92bde5088763161232dc55f8af724064a3e58484ab251d4a4e9498fd8a51335d47bb51dd99f24772879cc791a2a2afc6428a8f1fe23bbc8898c610bfa2dac5b28c4f21ee2dbc5d186bd081237b48798fbb1d7e367c6198b1b180e302c6298ddd1b8e39247348dd90ec609548728fd9103637a489a8c432516366c75b859125122bbc90f8df524aa3a32879cff118ba38cc8f08aeca4ab36b492a5295996e31e455f8c85151e2c2494a8aef21e54a6663c8b0719624a6472192be9fe31af42048ded1fe2302c9398c3321fa298c92e4d8598120b0478888990f62400a71dca7f1861466e336883ca4fb36546344fbd85823ec2939cebf1f7649cc5498e3323f644626e6cecd1b9a3dd2913ce5b244e4372721c755207a36f2820cd0921154a5655f8c85151e4a52879ccb7157e32145478c7921e64a5637d87551476438494a90409fb725ac28c8f2ca1e731e430392bea4b3215477f51738e263d527dcc09313e63f9a92bcc791fb13fc67f89273a4e6495c75f8fbb1dda36948fd8ee51f7244ca7f8c6bd081237b45498df10bfa2afc5478ff10d9645cc6cf92591c6643cc7ed8e431d6a1dec5c88fbd18a6371c724881924fa466c7cb8df5002607c46368d6f1c763f6c54791730d7a10246f68a931be217f492c90f31c863ad43bd8fbd10322e4493e8f9703e2379c53f8d771ad6140485b4e3b9bd243946418c8b192638ec6d58d85160a3a3467a8ea91bf6347c6898a1b1d8a06fc7104d85957e4394649815d1b7949f635e84091bda2a4c6f885fd22e649645478e431d6a43cc7f88d9f1fb63ef46298e4910321dec1598e8d24fa37d467c8d851af2004c6c1527d82ba2c146558dbc9f7b1af42048ded219230ca721cfdb152645cc6cf8e331f761af42048ded1be217f492c90f3157e3fc40758e431f7a252c67c927d178a2f243138c47076a389c6b8887b1c523fc435e84091bda2a4c6f885fd22e6367c7198fdb1c863ef492c90f324fa252c5e38bc319f244947374e299bd20a542b490e5190638a47b18a1b16fa2e1469a8e211e6e099472983751f4549f635e84091bda43246194fbda4b243cc55f815d0ec61af42048ded1f7a10246f690c89f7b30cc5e18bc718a639246fa8b07224a3ef47dd8e111a4e05d4171891f1cda39bc48384d5193e38146f190ad1d9a34f493e4fbd9bd243949488c7d1f79390e7dd85fd24b243cc55f87630d7a10246f68d171c86252c67c8f49178a2f243139099076a35c495b8e4319f217f492c90f31296189c84c8dbf064a11d41da8df90e8235946068c07178e2f145e18d171f76367c55f8a91135a0b643f187630d7a10246938aa31cda394c0078c81241e04847de8f2509ba2c24746898d256a39645fd815b0b3e39cc7888a2f224234fc7108997011a3c5a95bcde9052a43947908c7d25663ef27a4c6bd081237b48648c32a56b0bac27592b51e92388469a92b69c87345c7dd85fd24b243cc55f87630d7a10246f68e431bda4322721cc3317862f145e38bc918a639246fa8b07224a390c7c78f2d1f7a343c26e8d2d052a394c6f48e6d025e3bec4834fdba2e61af42048ded152637c42fe925921e6367c7198ff11fb62e448858ff10d7a10246f68a931be245cc6cf8e331fb62e442fe925921e62d1413990c9186630347248dd92272206431391db20d637a2885d10b04e6315c6068e491bb244e440c862723b63e5c9538de898af1af42048ded219230ca885cb9124b243cc55f8a9104aa1af42048ded221637b4864510b98662f0c5e38bc9181a314c7248dd91bea44e440c8cb118f2476c8928fd91bd2348c3018501240e1ce453f8d771aca20f46f28bff1a6a442c7c48d1318ad41ae280906a968b345c2fe925921e6095435e84091bda2d145499108968b30cc5e18bc5178e314c7248dd91bea44e46588c7923b644947d092631e9a37a46898e211a6a2d148d78de49fb72a3c2fe925921e6367c55f82550ec61af42048ded1d6a3f6c2fe9259151e3ad48798d9f157e09543b186bd081237b468b90ed18a6371c7248dd9227231e48ed928b1bd23f647de915d2512487c5848df51b5641f474650ed8d7a10246f690c918653f6e7ed8c3318a6371c7248dd9227231e48ed928b1bd23f647de915d0b224a2490f8b091bea36ac746851521d93f6e6f690c8a0fb189c1459254a51b470465790b11dee4a3283cca5912fa400a7decc451bb6382a737cd271f7638447378e6c954f390c8ad52a189aa378c7bc4f098b9e46766838f7ea2e73afc7dd91fb1526) (ReplayFast.packedGroup 6 0x2c6c6ee4a9b9a4e375471e8c0d178e2f0c6f08e0d120e0c4470390629c1b2f1c5e18e0d1bc12b6667b86e91db13ab6682874b23061cfc7aa4e01a09638b470b8de09d6b3b9c75a4e639c3e37fc30551fba1f644d48fd8eb91c664462782ceed1b4a313c58e91331c6648a2943d287221a3c146ee510d87fa182c58c8ec1221a32447318bcd1b89398e760910d192238047314eefa1f644d273fca6321f7206c6ec90fb189639fa760cec11d7e3eec7778b1d1d5a2b6254bca97152228f454d9090a3eb38f45ed8dfe9c7b2dcc71e8c90a0873bb46d29042a28f423486850f3a11615c2949ccb51f412a5684680caa35b0c4428a9243036246b27f8ca9d159e43e687c90ea9dd32a946ca8e491d1a37647748df09ed73dac49e8f6499231af42048c911fe1444e6679000a31b35ac8c64c919bda43228f0cac118fa43926cfc4a524561d6c7bb5167980233fc5c891671861339e6a38ea519ce3dda7f8cff118c2367c8f08e8d18ba38cc7dd8ebf186632444d6815d1dde444c8ff8b1b1bba302c6038bc717862a549498dd9103643cc87b8ba30d7a10248a390f317223fc46308d9f23c23a3462e8e331f763afc6198c911dde444c8ff8b1b1bba302c6038bc717862a549498dd9103643dc5d186bd0812349c1aa850123ea14041aa8b911422444c58d8ddd18a6302c6038dd910362f448cb9117256217847519206a3eb47d467c8e9d1d22462c3a08d170c86359488b8e6d09d62bcc2d680b11ca5451e775914723ea3a7443387411af235940099239222e11348d9913f236e2bcc6cd84eb0d663adc7088d4b199e353c33a8f4f1d6634d48ce91c0a28f32ac5828dbca32f31842fe90f7236644fc71b52b1978a2f0c9584bd1a2262c6c6ee8c610bfa345c3218e372366445a8f0ca9519ea43cc1598bb91fe22e845d18ba5172247848798b91152a0acc5dc8ff117422e941aa920714fe2fec7ff51e1a3c22e845eb8ba517a2346c3648b9119ea0acc5dc8bfb1ffe29fc39987910b8e3e6c7808ea9021a0d8c6318f10a3c347d474e88671d221d044a88ffea27f0bbc13b913ea3b32ccc8ec4d9f9fe2367c75f8fbb23c13a962a08ea51d16300c8cb514f9d1632fc6a58ea508de4882661ccc3244148f62d689ad1a8e48f48e74d9d889a271475d8ab11e792a569498dd910363fc487b91bd21e62a549498dd910363fc47778c5d0d7a10246488d9d1c663eec75f91ff1866453c5c8825522262c6c6ee8bc717863eec6ec881b21ee31848a38d2724aa371c6ec881b18c217f45d38ba316ca33cc92192410e820ed468b81c31aca445c80e8ca71bca3aec7a683a518f24aea8a3ce8d24d2140436e8c0b180e2e8c2cf8bfb228e36cc66d87411b7e35e47488d77064a23f4767922f1f3a0b8c4388e11238231ec72f514f9dd6302c60390f718c2453c87b8cf320ca345c9369117068249bc5158ed8a0cb33cc8ed92bb21ee419488b81c3068249bc5158ed8a29f3a3493491db2576444c58d8ddd04aa43dc832911717f61b248a7843722ee34d421b8809238247ac708514fa29e46549354d9d9fe249546ca8dc6a2ef33ec8e051eb90e2081c6c5cd0722d148f69048f4f247a352a6f2cd35021e3792934c8e324d1451e5d08ba3174a451a832c255138a465475b8b671b35477e67691dea28f167c5fd91471b652a568fa8a951dd64a4c6ec881b1fe23bbc87990f718c21af42048c91237a057407591db19624aec8f08fbb1d7e47fc6cf8c3317862f248328bfb0d923eec5c88ba1174a2d945dc8bb71b1607c43dd8d23199230c478781c30162445c7299211138a47aa832ce8d160a36f292ad0f724aa356a8fad2931fe231746fa912918a647d471951e198ba38cc8f04a95a526376440d8ff11dde43cc87b8c610d7a102454a8fbb1d7e47fc6cf8c3317862f145e48c53192246f46fa815d1962419487b91bd0a022e44658825517422e945dc8bfb20c22edc6c585e103e20b8c708917718f63a646ce8d351c8a445a8bbceb71b36483c68b926d18a2445c0c78a2b22ed41967468b051b792a567f88c5d1c664782808cc7b02b240f4952901112f2073c7d05255a0f62b2c8dd519f982239a2879c6bd21e610246f690c89f1f2c1c9574fe1901639a2576ccaf1dee42c40138e64a157329485550f3a526376440d90f31fe22dac5b28c4f21ee318462e8b6f0d7a102464891350ec605746218abd25762bb47f08e331f763afc6198c531f1e3afc6198eef23fe2f0c55e8dd9103643dc5d18ba50d7a10248cf92551a1e243c72983750ca22a5483284349f1f3a3458491411f1e3cb4555890f052a067c8a68e531dd62bbc6fa4fe19b3e3afc7dd91e0a33f33d47778d2d12d60a5488b919f1dd52bbe5fd91dc95db3fc487992931bb2206c95d8b6b16ca313c5b791351886324412a876321ee318462e86bd081246f45768e331f763afc6198bc3178e314c6e38aef160e37d47f090f7237a2dac5b28c4f16de44d46218c610bfa493467981250016241c8338dad25660e9455e82270b223c8490f8ebb052a31ec69a8de4a5673adc6cd867d18ee493a7f0cb091d192bb67f88c5d15da3f845b78b6b15da2c1c894924d1f8636546e38c529fc32c246158fbb1b3e3afa577cabd0ec62bbc75b8fe11b354aee87b92bb1d6e366c5668acf0ead4aee5698ad50ead2bb655e876315da)) (q (ReplayFast.packedGroup 6 0x37645e88a971736368c772909102ba35cc5ce925b1bb22f4454b8b9b1b463b946488dd50c162c646e28d050a8e2fdc71f8d35212203ac0ae8afb1cbe439479d8c931cd935ce6de8c9323a9449e6c98df49cdb2cbc85e4dbb98f23f62909c1c31db1465e1918c2ea4b7443472485fd1c7e37546488b1b1bba38f43058c0b180e2e745cd925b20a2032c3648bfb232e484c83b8dbb0e9639b48e04dbba21a32446ea860b242641dc5c886c9173638f45ce925b20a2032c5fd91971b820d3c7fd85c714fe2c7472485fd1be238fc58d8ddd2122302c6038e091b76348c58f8b31224e340469e818f1dfe06646284dbb9b8a2f8c3368eff1a8e28ac6dd89912381484e8868b9b1baa38f45ce925b20a2032c3648bfb232e348c62791331ff6171c7e08b1d1c9217f46f88e3f1a6a2c6c6ee9091076e0b646058c072426443487d8bfb1baa2c7472485fd1be237b42048d351636377471e8c0d1a8a468477f8f111a8e473c60b913f1ae6382403f847717b9484e8e08de51cda382465f921319263682736cd231c7e37546488b1d0c1601fc0b28dc51cda30fa6b9d0fb212226b46058c0709d647649078d4b1b36353c8a88eb6a33713ac704525b8d922c7472485fd1be237b42048add22ca32446ea8b1d1c9217f46f88ded0812182c92d9077233646845fd8a3d2122341454a807f224a382254aca95232d466e8868bfb147a37b42048e3f1a6a2c6c6ee9091076e0b646058c0723824aa46f292091c12352c6a7919b1a1a01fc8cb8323019630bc69e908ca3372b748b251a195ba468292dd10d1baa2c7472485fd1be238fc6488b1b1bba182c6058c0717222fec92d8a3d163a37c471f90910e964494704525ba382496c8868c0b180e2c6c6ee91c1147a2c7472485fd1be237b471f8d3521220edc16c8a111a2e18740e18c17195e4a34582919b0a4e0ffc6f98e09190232fc0078e5d08de352c6a781ad1ae5466e6258a3d192242446ea8b1d1c7a182c61f91db163244e46e28d931bbd496e5ba918d14fe351c5158d77182e465c657925b1bda34d484883b71816301c29383ff1be6382465f91d91e7e352c3588d4ea4b72c646e2807f1b7535ce3588f3ea343151c8b2518d978a2f0c8c68b749d9f39246ec90911422375471e8c531816301c8d98ece95e717f47248dd9212228446ea8e3d1b92314c6a391cf1d1a3b3e93d8e369c7f1b2471f4e5f9baa38f45ce8b9b1a4615a478a8a3d1f8138fe8868e3f1baa324458d8ddd1c7a182c6058c07178a2f0c5ce8b9b1632371472f8ecf15e646848e08d731bb236ec0e18e4524b6178440c8cc69ae73b3c5798e3f173a2e6c5e88a971b46313c7d5877b0c8635ca7d5cb9d17a22a5c5cd8da31dca42446ea8e3d1dc644e489291db248338246f44d73978a2f0c6b94dbba1220edc58e8e49182e17f46578df1187e38242598cbf1b4146865fb8bc51786151c8d04af3992237543058b191b8a22645fb8dd51c7a2f245e18b9d17362e44336883d055e032c81b8e151d5d3b3e88690fb192237543058b191b8a2fdc71f8b1b1bba424458e8e3d1816301c5ce8b9b20ee3b3c6a285471a0a2bcc6488dd50c162c646e28ecf20ee38fc6dd92411c1136ee7718dbb221a375458e8df10bfa39246ec8a3d1a0a151c6a28e5f17ee2c6c6ee9091142238f46298dc723b644e467e9169239e3ba493d8e371b2637d26ddcdbb1bd12bce7fd8c4f1f82171c8998eff17a2473c6ec8e49182e17f489f8df11c1213ac579844d244a30fa767d10d1922375430590771632371472f8e3f1636377484883b705b23b8c6058c07238248246a58d4f06463b3c51e92a91c123eac69e8899185e1a0c6f44faba21a375458e8e3f21220b64648860b20ee302c6038b1b1bba470458c8dc51cbe48246a58d4f06463b3c51e92a91c1237c42fe8e491dc63eec7088bf71f5635dc8cd8dd5163a37c42fe8e491bb23b3c51e9091076e38f47718c53181a326c6498c791daa368489c83e704461c343bd8de91bea37cc67c882f1c81466e55f90911dc62f245e190e51bd22e448cd4fab9bb228f46ea8e3d1816301c0c983330b8e13b477f8fab203a320c63c91390ef60acc67a8f62a0cb33e484a501d947a2afc8488ee31fb243946918eaf1bd14aa6640800f24253b3e6258e3f21220edc6ea8b1d1c7a2e745cd8ffb189e1d048998bd11bb239242fe8df11c1223ac65f8da1185e327c6598d3d07ce377c8ce8c3e9cbf44345fb8dd519222c6c6ee8e3d0c16302c6038bc517862e745cd8d471cbe44346a38bf71c7e37546488b1b1bba2c743058c531b8e302c60392411c1237c42fe8e491bb23b3c51e8bf72122375471e8ee3178a2f0c7d485e11d4636d49548eff2272226480e4ecfa0ee46cc7748de52382151c6828ece9cbf3fec3ad85c71f523bfc83b85471bca4702767ccf722d137968488c0b180e25dc90491b0a03b476c6f45241947a44948485213997e23ac9094dbb8c0636ea8cec6dd21293d961888f6496eb3e6c5ba8c5097cf3b845f38f54a36f476c89c4e6da12232f4418912c9c7f2c6471f4e9183a644b271fcdd51922182c6e286c91c7d3e66159877b1f3138fe5e38bc300fe2ffc71f9196a2c7458c6a552b18126456a88bc54719fa3d52954c77b0c864aa28cbcbc917862e4441e4bd19ab6375471e91c2a12344346058c071cd2) (q (ReplayFast.packedGroup 6 0x2fdc8474d8b978e2f0c6418c811efe3822937d0911baa182c6838d051c12371464081ed1fb14076720901d1c7e3ad4848815d1f1d40767b28e3f1d6a2ae464890911baa2c7471e8c0d178e2f0c89c8dd91c9217f46f88c3f203a2ae46ea90910c1634f49378c9f19263f646918b231b163712937cb07212205746de501da4b6327c6498fd91a46498c7048be79a0e378409590691eaa2f9c3898bdc9b1734145fb92b1a1e63d527b2ce3f1d6a2ae484885bd24b6324c8724e41a1f6424458e8bd11bb239242fe8df11bda102472090fb17a237647b28b1d1c9217f46f88ded0812424463c92b115f62c147ec8c17001e46845fd815b19ee362c7044f659eca46f2720cc3f1f5638247208d07178e2f0c67e8ccf1efe04ac83491a11ea939068ed91bc9b9b37344c68c169ecb2c7472485fd1be237b420491a11ec9397e6828bf722d13d960ad8bfb19fa375471e8c0d173a2e6c77f9169064a171c48d8d05206e400c70a81751ec94ac6658909102ba36f27bec98d1ef93b3e87d8bd11bb22c1c6ea90911422182c6a3836310e2305c83b913f216137965cd8b9d1dca44cc5e88dd9194a32ac6338c171baa2c745cd8b9d1dca44cc5e88dd91c9217f46f88ded081238f451e8ffb0ae23f0460691a11bc945ce68291729bcb0d8c7aa8e9b1a0a207c5ee4af3a21a2c6c6ee8c0b180e2bcc8e08de51d9e43ec6498e3f192242443b18dd5163a182c65892b11bb239242fe8df11cbe46f419781470d6e41dc7048c3f1f562a545838af09cbf2c746f88e3f21222e745cd8a971b463ad47728ab91fb2498c70485cf0ad230fa958ce3f192242446ea8e3d1dc62e745cd8bd1256244e454b8da31d6a051c7728ab9224a43949204ecfa21a312c6058c071636377457991c118a637d46ef8e490bfa2e745e88a971736368c7728dd5163a37c48488e3d1ae644e47678b9d17a22a5c5cd8da31dca46648484ecf9c12173c8ed8c3e9ae72e745e88a971736368c7728b1d1be242440a391251c113eae8929090a4c744948484de5a21a302c6038b1b1bba2bcc8e08de524c643ec71f8fab152a2c7492d8bd11bb239242fe8df12122449470485cf028e30fc8ed91bca4c744346258de51816301c6ea8c911636377457991c11a6a38fc84880eb163a182c6298b9d173637d46ef8e4917a217f454b8da31d6a37c4772912720ee25ac9318c3f0b9e35ca7d5d09102ba2c1c856525ba122057475a8b072159498e2b48f389bcb312c71f8de5221a302c6038dd519222c6c6ee8af32382182c931907709de38fc58e85bd187e17f47248dd917a2496c75a4de59bbe2f4492d8eb4a4c7443462590fb1816301c58d8ddd15e6470471f909104aa2c74931925b189642440ae8ddf160e36f2931ceb517a237646ef8e490bfa37c46f68a950b7a30fc2e786b70dda38248de8df3190249b49314a959dde2e745cd8a3d18863b9292dd10d173a2f4454b8b9b1b463b946058c071baa2c6c6ee8af32382424458e8e3d18a6496c848815d1e15496e6fa8e490bfa37c48928e090b9e051c8dbd1b7187d2bce6258e3f1dde2e745cd8af3189638fc648909105b2375458e8e3d0c16496c72485fd1be22a546498cb3196a377c89c8bd11d6a2ae47d290772552382448f90e5187d2a568868c4b1baa2c7469a925b1c9217f46f88ded1c7e324458d8ddd2122095471e860b152a44346ea8d3524b639242fe8c911636377484883b702ba182c11191631bca41dc7d59091157e2c746f88c9b197e439470483ff187d3eae7a08b2d21792a566ef8bd11d6a449c54a9077193632fc6f28e0922c60f9c61f891f0c2a44e46f9894f24c52a568868dd51a6a324458d8ddd21220edc305912720ee37946d04af3947a3b948998c4317a2377c583918c977f302c603897714aa46c28c6ccb3212205746de4fa595722c746f89091108208e461f8fa51c1147c63bf91f0a24f2c746f89091224e42446ea8e3d23b6449489c82391c11449e61f83ff1ae746647045163a1220edc6058c0722c5496e71f909102ba314c6ec8df517a232cc7858eb49c7f44346488b1b1bba42441db8c531816301c71f8d3524b637646b991c1224e37d465982230d92458c88690911baa2c6c6ee8d35173a2f4454b8b9b1b463b945c88cb3189e095471e860b1a8e379483b918d1a2e187489c8c791e99458e6d08c2f1976458a889cd0d2225443e3058389221d449e6ea8c910c16449c5ce925b1bb22f4454b8b9b1b46364c6275127963237126b9cd731baa324458c91271652182c6e28d050a8e2fdc5ce925b1bb22f4454b8b9b1b463b946278e3f2122057458e8e3d18a637d42de92b1187e2efc88685fd1a8a375458d8ddd0c162bcc6e44bbfa2722efc57d8dbb1a461b2454a5127a21a32446ea860b163635145ce925b1bb22f4454b8b9b1b46313c71f8ddd163a372462991271ae637d49588c3f0bfa2bcc6488e3f24b637646298d731bea4ac46ea860b16323714682854717ee3eac364807f15292bce197877b19fa41dc5798ecf1d1a0acc76c800b1d4630c2958cb9d17a22a5c5cd8da31dca34d484882551baa38f430584ef0d6e41dc89c8c7919623d3474c92b09ae73754648860b163237145ce925b1bb22f4454b8b9b1b46364c6275127992237543058b191b8a2e7492d8dd917a22a5c5cd8da3189e314c8938b9d24b6) (ReplayFast.packedGroup 6 0x1d046b28e73086637848928e089ce732446ea860b1ce636fc19287411baa32445fd9263221e2e745e88a971736368c7728b1d1be2424471e88551e224494704847716f539ce83b896b1b7e0c9423a874117f6498c8878b9d17a22a5c5cd8da31dca313c58e8df121221d8c71e8c0d1ce63c4461f91e11e3e44946228e091c162dec26e80d9184538365bc8e0d19f214548db4e0d9baa3244931910f173a2f4454b8b9b1b463b9455c8c4f163a37c48488e3d20ca36cc89c8b8723b6495c8cc8c3f1a4638240ad8e0c9f57375471e85910cfa456a931cc4b221a302c6038b1b1bba498c8e08b1d18a63eac6fa8e490bfa37c46f684091bbe2f4471f8eb515e62b748d091eb17aa2c2460b8cf7239e397c8b24bd5989647ac9318fab1bbe2f446ea8b1d18a637d472485fd1be238fc75a8af31922182c5ea8c4b221a47ac6488c0b180e2c6c6ee926323822c746298fab1bea39242fe8df11bda10248d08b9d1bbe2f4454b8b9b1b463b9471f8eb51572313c579926f1aba3904848879d0526359470a8d8b24ee3aba720ce4117922f14097828f1f4539060908c2297ab30fc5ea8d5d1c82222483b51eb989632449318fab1bbe2f4458e8c531bea39242fe8df11c7e3ad45798d2d1aba312c8868c0b180e324458d8ddd24c647045ce8fab1bbe2f4454b8b9b1b463b9471f8eb515722c746298df51c9217f46f88af3212203ac5848c1702b60dd467b91cf187e308c8f58db89abb44346058c071baa2c6c6ee91c11bda10248d08b9d17a22a5c5cd8da31dca2ae484887631c7a49bc7968d1724f2305c67b91cf1eaa357476c526398962e747d58ddf17a22a5c5cd8da31dca2c746298df51c9217f46f8909101d6498c8bb8c3f07ce36e41ba8c22a2ef312c9318c911baa182c58c8dc5163a314c7d58df51c9217f46f88ded0812377c5798bc7178624c483b92031c1234344da8de1120e496c8bb5203973a2f4454b8b9b1b463b9484882d92551498e6258c911baa182c58c8dc5163a314c7d58df51c9217f49318c3f240641dc7b28b9d1bbe2f4454b8b9b1b463b9471f8eb51572313c6f88af32122095471e8fd91a462a6c5ce8bd1152e2e6c6d18ee5224a424254dce09153605d489c8cb5129e48327b2cc4b173a3eac6ef8bd1152e2e6c6d18ee5189e375458e8c531bea39242fe8df115e638f463c8c81227238240ba89b51535480e8868c4b1baa2c746298fab1bea39242fe9263187e32443058b191b8a35146f88e3f1bbe2f4475a8af3163637749018f6519262e745e88a971736368c7728ab9189e424450887631baa38f45e28bc318f231f46409139188a38240ba8e0b136a38349478b851b993d966258b9d1f56377c5e88a971736368c7728e3f1d6a2ae48488fd91a46312c5ce8fab1bbe2f4454b8b9b1b463b9458e8c531bea39242fe8df115e642445e38bc30eb635946f091251c11480e8488a111816301c5e28bc31c8a480a931cc4b221a37546488b9d1f56377c5e88a971736368c7728e3f1d6a2ae46298df515e62c6c6ee90910c162f547ec8c9322c6390483b516387ce2efc341916297ab312c5ce8fab1bbe2f4454b8b9b1b4615a47724e41973a2f4454b8b9b1b463b9455c909114221d8c6ea8e3d1786495c7ec9139192631f46228e0b251e305c728ccf51ca1480e7ba8c171a2e4636584928c9f5744345798e3f163637746058c071f562bcc8c68dd51922424490183c102ba39045ea8dbd1956182c6e28d051a46314c6e38bc71786498c5ff854706c6423c77489071ec9463687d8af31c7e42440ae8b9d17363b9454a9133231a43ec5cd8b9d1dca44cc5e88dd91c9217f46ea8e3d147a3fec3ad8e3f152a2c1c648909102ba1d8c58e860b178a2f0c5788b9b173a3b948998bd11bb228f467e8c911c7e2a546f28ecf1baa2c7472485fd1be237b42048e3d1ff615c42e38fc1181a46847aa8e9b1a0a2f745f48bfb02b63c42578cc3f0b7a2bc485690771956305c3748f7ca31b3e3c8de4faba3823eac54a8b0723193eae73f8cb31c7e375484883b702ba2c7471e8eef173a2e6c548918d15f62c1c5828eb51d962f446278dd91c92305c2fe8df11642088c7d58ded0812056c92d8ded0812324484882d91baa38f43058add178a2f0c59091650cda3abc1998e0516f617847048e45255241da7d5cc3f1f5643948f090bd1c120e4c5968b7b18ce3b543998d4723b6420467790f385164282591ccbd06260f0486c525b95ba22648b24f659bc238225eace3f160e2c1475a836317aa2f42901cabf1c8238fc84892031d6a2f446ec8f652122324c7ec4f659eca2c141b18c169ecb42440ae8dbca54333f45e38bc3199e4a84784520382ba480c785501d957e439464d8e909c8338fc6ea8c91212205743058e411d6a2c1c55c901d1eca496c69e8d2316463714682911717ee43ca92dcfd9192636f27b2d01d19fa39047b28e3f1d6a2ae45838b9d15222e6c6d18c4f212205747718bc71786496c85d8c93194a32ac68c8fd91a46498c9358cfd163a3b8c7dd8c531b8e05d48b98dd51c7a30345e38bc317cd45ce7048e111be23ba420485fd1b561b648b98005205e378c7bc8cd7051637da8b9cadd22e64592935cde91bda38242048d071bc204ac83491a11ea947ae69e90911baa182c9378f550e7e15c46b28d8b1fb2348c5918dc522ef)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x38247128de907ce36e285bd10d173a38342fe8e491bb22f4454b8b9b1b46313c931862722a636fc1928e270bc21d046b28bc91baa324458d8ddd0c163b8c5e38bc5178642dc69a8de11c8a41dc5fd8eff239e1a0c4759240a16f2e7470685fd1c9237645e88a971736368c62792630c4e454c6df83250e82375471e8c0d216e44345ce8e0d0bfa39246ec8bd1152e2e6c6d18c4f24c6189c8a98dbf064a0ed4738874119e62c6c6ee9091076e302c6038bff2496422c8e08ca119b2314c6548da11a8e3bfa629cb9d1c9237645e88a971736368c6278c531b8e36b48d18daaa16f49d48014e89a4c637548878c9095b3263456c4bc9a21a498c6798b9d1c1a17f47248dd917a22a5c5cd8da3189e37546488b1b1bba42441db8e3d0c16314c6e38c0d1816301c5e48bc51786145474485e1216e056c76592b920ee189c5bb91ad0e820ed46df90031aee375c23a802b17fe3c4c757883d2496422c5c08d35175a4704650827b177e392c6d04ecb82b642dc6ea8e3d181a498c6798b9d1c1a17f47248dd917a22a5c5cd8da3189e3a2400581251c7e3ad47728ab91922424412a860b18a6371c89c906718f2495c7d583c11b8a00ac5bc8dbf08ea3abc69a8f4d194e36b285bc93d1baa38f470685fd1c9237645e88b9d152e2e6c6d19263189e288c5bb87411b7e35dc19290b69ddf19b48454a95978e2f0c6678d07028e3dfa706d10d21f638fc7068a95157e2e747778b9b15223b2c6278eb51baa2c746f8926319222c6c6ee90910c16302c60391251c1249bc8e08d8b221a43ec6058c071baa324458d8ddd24de470458e8df1212238fc7068a95224a382475a8ded04aa182c70383ff123e185483b91bd1be649b463c92649c0f43ec9318b9d1dde2e6c71f8e0d152a2a447658c4f163a37c484891251c122afc75a8bc71786381c6ea8c91163a37c48488e3f1c1a2a548928e0924c6182c5e38bc31a460f046f08dc5120e00ac68691829c0f3f6463c91bd19f2381c9318dd51c7a30347444e07920e0b8c6f04d8b987e15a48ed90e5237a326c6418c9319f2252c8b191551b8a34347038d8aa2c744346ea8b1b1bba182c11c916320ed48f66869182a4df43ec6ea8b1d1be2424471f8e0d152a44947048abf173a3bbc5cd8a911d96313c75a9263192238f46068bc7178633ec937923d21f633ec55f9091178e2f0c8ed90e5237a320c4a581471c0e3dfa91ecc3f0b9e48f447985cf0a2a33ec5e38bc3199e4a847848b83212e241a91ed1bd18f23f646918de11d12241a84bce27212d381e48384d51c4e378c7bc8b8322a546362fc83e71e79492e67d8d05249538366ea8c9124c638346ec860b231a41dc703923d1a8e41448488a11193e33cc60b85192161414688690fb1baa324458d8bfb0c16463483b896b1c1a48f46a39263221e376458e8df119a6377484883b705b22b745ce8b9b20a229e48d98d17250614644a7877f10023b9c54b8da3182e3adc56d8c4f1dca2ee48e792371fea31245bc92a92412319c0ad87411c4e38245a38ca913de30fc86d8ccf0d063f2c6508f3ea3673754648860b231a41dc4b58abd1c0e42443b18f2ca47b44349318e0719223754305918d20ee38346ec8b1b1bba42445088b1d1816301c91e8c17236614648588c9f20a2246c7d2523da4c633cc8288a79242a345c48d8e07163a3e967d2922f187d381e8868c911baa182c8c690771c1a376458e8df124c6334c58d8ddd1612305c887896b17f62ee4679905114f2246c7fa815b06ea05ec61f8c231f92381c87d8b09182e2bec84883b71816301c5ce8b9b1a8e473c90486831a9648f46a78d17250648dc54b8da318ce3b9465489ef21ca326c79f4e07a14206947d64ff5a21a498c6799051123629e447e8dd51922443c58e8df11bda102471f8b1b1bba42444d68add1816301c77f8f1122c2351c8e78d3f184648246a591651a9e1fec1918ff51a3e419c7548d17247a3acc69a88eb187e382450f8e06a31b38346ec92631baa32448c691411612305c8878bfb10aa33cc77f905112354506886918d228238346ec92631baa324458d8ddd212228446058c07221e4a34931918d22822c74679905112363e949178c3ea51b305c9468cfb20a2246c92ccbfb24b13e9614a90910ec62af479650519baa3244931910f1c7a2e745cd8d7916f241428c6d10d228238346ec8b1b1bba42445088c0b180e28ac438918d182d450687d8e0d1bb2498c6ea8e3d173a2e6c68b914121f6345c7068dd9178a2f0c42a8bfb1f4a43ec6ea8c9124c6443c71e8b9d1736389c6da8cc71dfe2de45158cf921fd3e962f08f751f4e3e9451590fea28328f47728ffb22661ccc8a08c171456485287fcc170c0e12ac21890fe9c1b498c6ea8c911c7a182c5e28bc3173a2e6c5e88a971b46313c772910f1c1a345c7d591391296419471385e124e241dc7d288551ee949c66ea8e3d24e138368868dd51c7a383469a8c910c162e745e88a971736368c772912720ee25ac739913915722c746f88ded1636377484889ad0ec6302c6038d73224a3cb478f91c11c1235ec5df818b188a3d3c6f984a31c1539ce5ce8bd1152e2e6c6d18ee52122375471e928b2432456a706cdd51922498c8878b9d17a22a5c5cd8da31dca313c8488b1d1c7a38345ce8bd1152e2e6c6d18ee5163a37c48488bc71786) (ReplayFast.packedGroup 6 0x4726701880b0f124722591cb31164531668128d1718622dc45b68ea31f8538366148df4986730cc7064edd9a062fe48b44c3398663b741aa8c591cae31ac2048ded23fe37a41128c3716e648a47df815d1dfa471474651ff8b7a471c72b8dd91f7e05748128d1716e22db46148c171e023ff43994c599dba0d5462c8c33163637748ff91ef1bb2471a6eacdd51cc54aee87d92baa4db43ec936529d9baa4a7289ad0fb22693b066f58ec0a23739fc88d4ddf97fe4592613cdd515ae0bbc61351bda1f646f2886cdd50d7a309c8bc90769de3375477850e9a1d24432805ce7f20152e7e6ea8b9e9f8737547e150299baa40a275bd0fb1d6d312e6258dde981f37546074fcf9baa3f3a7e9cdd51fa53f466ea8fd0a057375481550059baa40127e3cdd51f8d41fe73f907e9ffb37547fe4e1f9baa387a840ce7f210137766ee910c98d7375463551c59baa409468b8b7116da3c047fe8732a3ff47fc2de90251a2e05748568cab238a3c046ea873316e22db47fe51ff9baa409468b8b7116da2c148e28f011ffa1cca872cabf21c930a66558b05215930ce76e8355186630a47df815d1c1a47fc6ea8bd9186e2dcc9148fbf02ba37fc63584091bda2c6c90e91911dfa305c7468dd9044a3eec6f491450b7a37545678acd01d60574635840917b24784226920b049238445598c250f12202c6cc8d48a3ff47148ff8ebf1f7608942fe8e4922952ace6598683217a2acc79e4efd99562c146de4c29a21a30cc76e8355204a30dc5b98b1b1cae377470691c518b232ac58285bd215a05748f78dd921d609dc6268c2898673b741aa8c33238d30b60c38e68967b44348e78ddc9afb35f40c3809d167930ce5ec8b1b186635f46ff4c33989644347608dd9163637748f783b702ba377c6a38bcf1cae31642de8a2b239e37ac6598683217a2cb46174edd9896409468b8edd186e2dcc5ec8c331636395c6ff8e03185a37d46ef8e49210a17f480482251dfa3eec60b8d7d1d0648dc76c909f18ce338464f8cf70a6230947538d4e9dfb409461b8b73137e43aa616cc331cae3efc0ae8c2d21f630cc61b8e83237a32c45ec8e571bfe2c6c6be8e03204a345c76c909f19c233dc6758c251dfa392463385fd044a3eec75385311a9d30b66169091182e2c1495750919bb2471a616ce57186e2dcc7df815d201242146ec8c1719562c146de4e839baa2dc45b69029074d3a9e6ea8bd91cae37fc58d8d7d1722380c7df83b718d6102459d89ef1aa63a9c7418e1123220bd465f8c2d1e7d3bf66ec91c6986730cc8e34e0d9896377c8e34c339bb2375463584091bda43246198ebf1f7608942fe8e48a4d343ec8129269186d375687d8dd51c1a409461b8efd189637547069091238e395c6b18add1ada219c1aa8f9b1bbd3bf68de926d1dfa302c6145091989643ec70691c71ac630dc8488ddf178a46f44338d6c978b43ec7068dd5204a30dc9368c291dfa2f148e24efda1f638348129269186d424687d8e0d1baa409461b909102ba3bf471f8ee31ad13bf68de926d18523bf45828c0b978a47126b4ce0d212205746b482af215a396c6558c0b23893b8e7608d2d1baa383472b86bd0812409468b8d63179e3b8c58291c5172236246b691f71bd60d549084e3f98963b0487d8dd51c1a395c35e8409204a345c8e38d63186e2f3c84880eb1dc63eec56e8e3f1bbe40cc6f5926d227e46f48e28c071ada35a41aa82af01963bac72d8e2d24163c047088d471775301e7068d631baa395c56e85bd1dd60d546b6523194f648c2605d10d1c1a2c6c6ee90251a2e42440ae8f01239e32cc8564bbba21a383458d8ddd177642441db8c0b180e2f1c5e18d49199e37847c291c11a6a32846598f869ad338346b18bc3172235a2819ce0d2066312c70691c71c7e377c6558b05212205746de5033a38a2f1670690251a2e358c5e28bc3145640ca7cdc5bd1dd535b670690251a2e358c5e18b911ad235b46184e3f9c7e43ec70690251a2e37546b18c37178a2f0c5c88d69055e36fc74e91bd24da30a48198a2b24d2471271fce0d1ac6409468b8bc31c7e2e446b48bfb055e1f046b58de71f3630c424582011e2138fe70686c91ac538366ea8e3d1c1a17f47248dd9212238fc5e88eb5173a2a5c5cd8da31dca37246068e8d24f22c2455c87631e5a4a3c6498a731fb14a3e71f8e0d0bfa39246ec8bd11d6a37246068e8d1612375471e9279173a2a5c5cd8da31dca2ae48488a110ec64a3c5534c0d9c1a17f47248dd917a238fc75a8dd5192238f43058c0d1a2e3eac93891391b1241da606d10d181a2e7470685fd1c9237645e88a971736368c7728e3f1d6a34b42198bc924c633cc55c8c4f1baa324458d8ddd21221d8c71e8ee31f76302c6038bc717863c7c79691251af63114705910f06ea13745bc8c231c4a1d046f48d6523b643946f091391926458c54a91c0981b44349318e3f1c1a17f47248dd917a23ad45ce8a971736368c7728ab9189e37546488b1b1bba424412a87631c7a182c6058c07181a44e463c92571f56348c53983c125163c7c6e28c4517fe492c70591c115d24a4a606d10d1792498c5ce8e0d0bfa39246ec8bd1152e2e6c6d18ee5189e37546488b1b1bba42440758e3d0c163b8c7dd8c0d0c4e454c3a08dbf064a3a2485b86e11dfe458493a91cf1456400c83b807f2406)) (q (ReplayFast.packedGroup 6 0x47d45468a3d1e0a3eec54c926921d2375420490730c5e339c56a8ad32021339e7d08e1119064a9259bcd631922057471a8b1b23ea2a3451e8f051f7624bc8718ec7109632b46ee92691bfe43a47328ff320ee38e45818dd5081241cc317904702b232dc8588cc315f2384464e8c831d76358c69a8e35163647d45468a3d1e0a3eec87492691baa10246f68a991be217f46ee8541189a21542c692a51d1610dc1018de91de608ac7d485e11b6a48bc5bf4aa18c562a82548c15d15fe43a4839892f158e435c1079018990b321463c8c9c9fe72ccc0ae8b1b1bba411c70986b31fe54a9664892691c6a37fc58c8dc50a8e43d491e8906960705745818aff9ac638d487492691baa10246f691f51fe23b9a581c15d24d22c0a547c32f222d49a658d8ddd180a30247344b039ac62c745828ec721aa056465b8af516063b24560815d1c6a47d48748dd5081237b46f885fd1c9237648758d631922057471a8dff160a3b1c86a8159196e2bd45818ec915822c6c58e90e91baa10246f68df10bfa39246ec926920ee2c646e28bff11ca19fc55e8a8f1956377482384051a422a5c82191311d6a2bfc1a08d471d4a151c6828eff0b8e422c3368de90b7a218479452699956057471a8b1b1bba47d48748d211c262bfc7f6d0eb152d2c0e6b18c9119562c140ae8e35163647d4763884b21d241cc4978b0316662cc47f690f124d23bdc60284091bfe37b46e28b1d1be217f47248dd9254a34246558b051d8e212c77b8d1710aa255c25290dd0eb6171c7bb8d351522151c77f4a9182ba2c6c6ee9073126615047528e8b0446465a952d07705de09dc8758a9720312a3e5828af516363b1c65b8a8f21aa2afc7f482f1254a2a445478b0515ea057471a8ec721d241cc0ac892f196e435455f8fe9166643c47329269180a10246ff8ddd1bda2cdc6488d6319562c14763884b1dee345c0ae88e309820bbc85490771d4a21542528ce709de0cbc6f4911a966f3f7c63e900e9a5331f464e51879bfe461a7cacc031c723772952ca91151e32ac5828af5208e1014839805b1d8e212c0ae90e902b224bc65b90d5157e15a49528fe9201e2ccc2c98c7d18f216f47328f391e52406477b84c110660bbc8548f9521d2009c0d68e64971f2cfc9048e351ba92ce659f8b4323613abe69a88eb1d5e0b8c704506d8c0641b26bbcbf9030e3bfa7fccff91aee2fcc41e529b920e0b7c94d51f196262c447a34ed3984a440c6ea4c7f8f9631fc72e4bd399222f4c5e58dc51de235446ff508f913219b48474ae197a611dc8028bf9030e3eb257fcaff15f62b82688cd111a823b4a7edcb09157a3f6a8f9c37523e544ae584859b2255455665e81d322a92aee55d91f09f732b0463b8fb8a40b33e49024fb398723eca644d0f722d5432e64490caa1cf2ce487350d79672435a871cac721c5436e5cb90da97e72fcc5c78d28961f2c5459b8b0e9bff37fc3054ccd9c92333273acd151ce93b763c48edc9cbf151c72f4ec38bce3b0a638cd1118e13b463648ed0a227335488951179a0a445a903cb91240d35fe1598d7ea433164490c50ef87ce43ba8f8cc7f23e1431621890c4998711bc661501d8d4640726becd7d0e4d38f688a8e3ca45b1e24916513ba4aa44ea619cc33152d44c6773913099c736dc74d4ea197462e9475051c3a386356a84dcb95172e37da620cb1b1c3e45943058bcd188143c62a08d4b1bb949a62a090e91c452dfe5b691bb1c9237d25b6cacb1c9237d473b4c47971633e46238d6316da33e46698b8b17462dfc14b87a524d22e546638ffb1f8218dc43d85e100da43c4863909b1ec60fc44428ce31eea0fdc0298bb6a4d3358c5c58b7f174633e49348d63192233e45278b7f17462db45c5901b204235c46fc90271b82426c5cc8b93172e37ec43d819306e2389c6b790651d52378c8878ba316fe30846e38db51a6a08e41978d631f7e0edc9438d3d110a3a546c391f32382351c6178b350646353c61b8d4c9bc733e46fd887b1c4e41946f184fd06e241a482d9055032622143d28201052e25bc5bf8ba319a638ec93688f314b234045d983f700a612b47ff8ce51a5624541f882111dc134ae4428f7b1a5617ac8e34bb39eee3dd42828a6520022ed45d9883ca4db334c5d1896f19f237ec43d81931c76389c8328de320b636d482a888504020a5c5bf926d00a612b46a08e9523ba47cc85282111ee24304695526d99a633e4442926d09fa2ecc1fb90011eee2f846088f34a4db13f44b78ba31eea29949368be317fe20f2936cd631f9a2fbc41e8c591a0149a64ae8dfb1726331c7e14c47988e0ed4713887b24d22e2c5ca9028a4d337ec5c990289dc3395477051c79ee2430262ccd4123b938ee6b18d6521ea16347bf8de119ca288c5de9062986f32ec8ec8f871c1232bc7744b6d9ac633e45c5881916da2e8c91c873900263704636910496db33e474e83b51c4e21ec88290289923358c6484b718b3e395a812c27702f24202619cacd2101461667691849ac7358c61990251a2e2dc45b68c371ffa219c71d4c37986e31648e391bd1bb249a460b4c599ac630cc8128d1716e22db462c8867238e49b46ec8bcf145648547fe873298b331646b151a588de46925e7cbcf1d824644718526da04a30dc93691bc9caf287c8324c339ac61b246194ed197f63b42619cc3318b1) (ReplayFast.packedGroup 6 0x43547f44ac39922057471a8b1b1bba2b0c5a58e69180243a49348dff125e313c6db8d47257a3a9483b8d03094a215486e85c71dfd36de6b18c91189e36dc0ae8e35163637745618b4b1cd2300487492691baa10246f68b1d1be217f45818dff15fe47d4763884b0a8205644978cb71fc632446278db7158605749348e351bfe3b1c425903d1fe641dc7dc8c9f19262b046b1815d1c6a2c6c6ee8b4b1cd21e246818c0124d247d480c84330c1248b486885c70ae242347d68f5717d2414a80ccafb02ba2c6c6ee8b4b1cd21e246818ec7102a3bfc76e85c71a6a437469b91511fce4062560d0af098240645608ade9f73358c648815d24d238d46ff8ff320ee2c6c6ee8ac3169639a43c48d03189e36dc60090e91baa10246f68b1d1be217f47248b0323ea3b1c40a884b216613045af90191f7227cc8998f451e5e34d469691689fc73a2c6578aed1fc642cc57c8afb161213042d48b5f2032438c6948acd102a40548098fb913e63f9c7a28f2f18fa1c342d690171e462b1468984949e473c8c55a8d0f0f693c8e5948b271e4534a683b84a512ae215477f85c71842437451e8ca11a513f8e6488c4f1b6e057471a8b1b1bba2b0c5a58e69180249a46ff907312663b1c42590e9207a24bc6578aed21662bec2608b5d20323d7c76a8ca11fc634dc4f9907712ae215486e92809843392419285c71b7e30846e38df5230a36aa56fc9f31fc53fce0ae8b1b1bba2b0c5a58e690f12313c60084a510aa48b42e38efe989f358c6488db702ba38d458d8ddd158643a49348dd5081237b458e8df10bfa2c0c6ff91f520e624cc763884b0a8234f47e28ea51d1632bc85984c116ba40647af8cbd1b8a0e245b64db79922057471a8b1b1bba2b0c5a58e69180249a46ff90731266150468b8db720ee12946278d3d12ae3f1442a8ea51d1632bc1918dfc989f32440ae92691c6a37fc6db9077163637745618b4b1cd2255c648815d1c6a2c6c6ee926915862d2c7348dff1b6e41dc2528c01189e358c6488ff315be2b340ae85411c6a2c6c6ee91f5160643a49348dd5081237b458e8df10bfa39245618b4b1cd23f7c6ff8db720ee40347458caf1d4a129468b90731266056465b8ca11a1237146438c9d21ae27bc7af8f3f10aa3fb469a9288989f43742e388551dfd37f67af8c2f194234d46fe4ff39922358c0ae85411c6a2c6c6ee91f5160643a49348dd5081237b458e8df10bfa39245618b4b1cd23f7c6ff8db720ee40347458caf1d4a129468b8c0120e624cc4ab88551dfe171c6da90dd0bc232846848f771fe6371469a88411f0e47ec4188de89b6f0bbc13b9018a01b44cc6818c0104fa12949158741111615c47ab8f55065e21cc80390831bea45b48c28e549fe737648428c48a22f2fdc88b4fc5992249a471a8dff0a8e2c646e24ed190ce3b4280ccd6302ba38d487492691baa10246f68b1d1be217f47248dd915fe24bc87c901895873244561815d1c6a2c6c874892f1cca377471c8f9524d237546ff8541208e3f147dd8ff31ac632447e28fbb1586057471a8b1b21d224bc73291f524d237542048ded163a37c42fe8e491bb242146ff8159201a36dc69a8c4f19864af45a6907709de1d2c6f48e11133e31fc6244cc39ac632440ae8e35163643a44978e651f8a3eec6db8c4f1a6a2b0c9348dd5081237b458e8df10bfa39246ec8dff23ea3b1c40a9047198638443a585cf20ee37a422686b31e6209dc8ab4ff39d4a3a2c8a78caf19763fcc91090771a6e365c5758f9300463bcc1158c4d10aa3ea42f08db51d293e4e648815d1c6a43a49348dd508123eec7088dff20ee2bac6cb8ded20e624cc02d8de91f2624c41718d330d3638047af891b1fdb34f40ae8b1b1bba2fec6268efe95d741cc4998da096a3385470084db1ec1365e83989331a6a3682627cc9102ba49a471a8dff21d237542048b1b1bba411c197814720ee38447098cc29b6f358c0ae8e3521d249a46ea84091bda2c746f885fd1c92358c0ae8e3523ea2c0c56191331636377471c92691b6e2fec405820705823eb419285c7123636fc6f7916d1eaa34148014db782ba38d45618b0323ea37d484190071922057471a8b1b1bba38e49348dff17f6202c16091171632371288bc547222e36dc7d6513399fa33ec8038df521053f166b1815d1c6a2b0c58191f51dda369458e8e3324523f1493e9133189e189c6cb8ffd0e812b0e6b1815d1c6a2c6c874892f1cca49a457f8dd5081237b4839862f1d8e212c81e8cad1fbe2b0c64d8b4d16a242c48598afb163a3f8c6f885fd1c92376487c901915d63e82561c15d163643a44978e651d8e2b0c63b864715823f9a561cc911ac6057471a8ec7109632b458d8ddd21d224bc73292691bfe2bfc6ea840923ea056465b8ff320ee2b0c6b1815d1c6a43a49348dd5081237b48fa8b1d1be217f47248dd91fda2c7465b8159195a2a44642815d15fe43a481e8aa1125d2b0e85390b315f23a945619019243e320c63d8c79147a3c147dd8e110e964a9290fc159158641cc3178c9d243e435a87cce3523ea3fb27efcd6302ba2bfc71a90e924d237542048ded23ea41cc47189bf1fbe2a7c87c8a9695872b0c5638c9c95434064575820f154232440ae92691c6a37fc58d90e9125e39947f99077195a3774839862f166e3a9454c8d3523292a666b1815d1c6a))) (q (q (ReplayFast.packedGroup 6 0x38d46ff907320ee11343418b4107ce325c3b08c911b8a24cc83a92290ad23ce2914cd09180238d48fa8b1d1d9210246f68ac50bfa39246ec90851f6a2bfc9148db71f763ecc4308f2b133e327491a8e109d6710cc846506fa4d238d46ff907320ee113464b906f102a140c8248b1d1d9210246f68ac50bfa39246ec91f51d660bbc13b915a9d6732bc4bb8eb316be42ca839cb4124d238d46ff83e7192e1d846488dc51a1224cc8398c0116362c7476484091bda2b142fe8e491bba47d46268855094a405c2e390d7156a32bc64c8b6c956b2d046008e3524d237fc1f38c970ec232446e28b1b1bba313442a8d09094a405c2e390d721a23274499907520e62ad46a08b41180238d49348dff07ce325c3b08c911b8a2c6c6ee8c4d10aa342425290170b8e435c58e8ec9081237b456285fd1c9247d46598b6c9a8339b471a8b1d1d9210246f68ac50bfa39248fa8b6c99332c146de4e6d9cda3cea64bce3524d237fc58d8ddd192e0f9c3418977064630ba64bd077189a325c64c8e35168230041f38b1b1bba49a42528ab516a6327c65a8d411a2647f439990dd1a12461a6a0cc971e452ad65a084a510aa300476484091bda34d421b84b3156a344c7748dc722752ad676484091636377458e8f7709fa1d6c72d8ab521ba38446708fbb23fa30aa64bcc9907ce351458d8ddd1d4a32bc1918f5e993338d45a08c0107ce47d458d8b1d1d9210246f68ac50bfa49a46ff8ddd192a328465e8dc5064632643418437089641dc6268855094a405c6fe85c71a26435c7918ac316fe2c1485c4c99997a0c8c9348e351bfe37146508c9b1932325c64a8d41168230041f38d4516363b242048ddd23ea30bc6a38ea516aa25dc83b8855094a433c86890171ad6171c64e8f5d052a085c5818593052a239457f900f02b20db479d8b2f20e242f486a83650a492c0e9148f2316063eec0e18b912246394a7aec8551eba403c1b68f389ebb38d458e8ec9081237b456285fd1c9247d48ba8f2310c235dc89d8f2b071237d443b87231eb9435e1c48efe993b348c7f1908c990f0a8423b8fac99232cc4648500d8ec22d4a791cec9081237b47748f2296a73e1c5a98f40a01f2afc2b4900e9fbf2e345c49060956b342c46e90dc9a2738d458e8ec9081237b456285fd1c9237648fa898d2271324665e81d321bd4a9e6b192a69fe3358c7f851fb9ac647ea774cd631dd141e66b190789a5f358c5cc8d2ea2eb358c8ba4dc39b86324281bcd63206d37066b18dc0a0ef41dc648511fa23e3242562cd631be13f366b18fcca007358c80150639ac6418a5eecd6317b93f066b18fc09b8b37146484cc79ac6331a61fcd63187d3fee6b18ffa9c67358c7194c2b9ac630aa7c0cccf247a01fc4838f809e47371c89d501798024372809cb2b185d400686d9000a02b49a471a8899230d34a64758f3ea1c7171c8b04e65909641bc0a98b1b21d232bc6178f8719760c8c7324af98a2a36ca56fc9b521154106600866d20813f9e0ad8bfb05823c427f0cb1b1fc23772829cd63163a3b242048ded1be217f47248dc71bea36542de8de91c65467e0ad8bfb1c6a2c6c6ee92691b6a3c4477f91870582467c84751978136465a80cccd520312fa65fd8c2d1cf13bbe5ff8d051ddd39e6160916f1cf23eb280cc7331b4e2b065c98b9720013ee65ff8d0d210d3fce6b18e3523ea2c7476484091bda37c42fe8e491bb244e2728cd631c6a2c7476484091bda37c42fe8e491bb247d4255911988623112581cd63163a3b242048ded1be217f47248dd91aa9411e0159186a16b0e248c34e13992249a471a8dff163637746a38e131d4a41dc5fd88551f8a3bfa94bcd63163a3b242048ded1be217f47248dd91aa936963648b91224602c47ce813b1b053bb66b18e3523ea3bb46d29229252e42d27f0c7891fc130b658d8ddd013a30b27f1cd630a8238d458d8ddd1f8a3a2c1c488991a7a3b242048ded23ea3f8c2b48de923f53f8e6b18c911fc62b2c5698a731c6a47d458e8ec9081237b46f885fd1c9237648428fb524d237fc57f92291f662db47dd8de910c21c8c659899f217a38448238b03080a3cf469a8683086e41dc89788550b1a394488c4fe39ac632445398e3523ea2c7476484091bda37c42fe8e491bb242147da92691bfe2bfc7f18d631d9210246f68e3523ea2c742b48de91c6636546e38e769fc748a46db8b6d1f7637a47d98cb3133e21843918e11217a411c58184051e7a34d4341843720ee44bc42a858d1ca244ec6218dc6a1c32b0c6144ec9a4d23b1a65bcdb51d29440e8218ad7220645ac75b82231bb23124633839323013b1e71a90e91ba943c621c90f10a623b1c0e1909f001636d474a50f199e62dfa763ccf71d8e2c6c8218c0315ea3e3c2a08aff21e23a2c65c8b33044635545838abd196e24bc0ac90e11d913e3e67a815d1f1d32de6758ec719ea44ec89c8dc71b560e4c8c04f8f9f1e3552763ce491bb13e3e7c7913896db37d45b691baa25f4214803912f189136de5668ad31889410e58d8ddc9887358c77451199d1a446288ed11d192135466a88b191de1355675a91c3226a2d965b28b6f188635526edcddb238548a66b18b1d1c6648a48215187a30e32425a0cb41169639a67348ddc9c1b2b0c4338e0c988b382c6224c4f900629cc7974fe996822cec6028d52a1ab) (ReplayFast.packedGroup 6 0x2d4a861d1e91db137de65991f51c6a05745838dbc9d0f371c89d5067963638f462f84091bda419c58d8bfb23ea30946a98a55223e380c59d8d4f1a8e2dbc5d08b6b174a3a1a833cee91b8e44ea743cbb91d0e41847e14e8790aa2fec5b78b6b17223f0c7fe8db50b621ccc7d88e87183a47a48334e87931a3a1a6abcd571bee02f486151e9963633848fa91e917722dbc5d08bdb16d62e947fe90291f8e3f0c2e38bfb1d2a418460783f721a539f658d8d4718c217f48fa8e491bb238d487b8b6f16d6484c76c8e7d1a2e347c5e0913b1ffa46f46aa8c251b8e45246d68df525320e9468d8ca91dbd4a6694c92ba97832dbc5ed8b6b22de3f1c5cf8c0f1802340c5e04ddd96363772734cb1b1cd13db655e896b1e592e365c68b8b04f53e1603f8f849ee336fc23a8f68a14b01fc8454ce9a476389c59f4ae595ca42c2697ccfd028e3d52572cae5215146a614591a8a047485484a86dd1ea541761598ed8a20f2f7c80c4d7f8a0235fa8d8c09d030e46c2769ccf102463d5a7ffcb8d17123ffa821cb191aa22f3458d8ed320852b5e6a28ad115ae316c75b82f518913dee764825518be44e417a8cb518f63a3a878c531213d45ee44c8efe9faf3f5c58c917b1bda10248788e091ef643c46f68409163235448bd8d0917fa148c8838523163235445fe8d09180635145dc8cd516424174252902d21a64344343888b20463f7c6978b6317262e545cb8ce919d642947b88f6d07e2428a883c4a521993dee8df8c41045610e47bd8ad11a8a410c58e8c5f18b612cc17a8c3f220e455a59fcb6116c63f0a878cded08122c646a88cd522f634348788fd722f637b42048c03188237b42048b191aa201fc5ff8d0d17722cfc3998d651f22369c5b08ffca1e346fc5fe852311ba433486990d11c5a01fc7c88fdf97723f7c8144b3f95a2317c8b5843922de2cfc6b18c09163a43c42fe8df11bda1024763843919d63e3c6b18c9f18122c7487885fd1be237b42048ec719ee33ac67a815d22062c6c6ea8c2504460e4c85e4f8f98ce37647c785310386427c65b800a967f33cc6254fd79bda102458c917b169246fc7eb8b19169246fc1158b1b1aa22f3459f8dd523d22c7462f8f7b197212cc17a8c3f0bfa39246ec913899732c646a88bcd1d922d248df822b16362cfc6ea91e9197632e469983b705b230cc66c908318f63d0c6688ac9161e076457a8c1b07ce3d046a182c10a623f546da8e94a10734cc58c8b49237e08ac6198cd91aa22f347648bf716362cfc6ea91e9197632e46a28bb9076e2c7462f9083190228f48978dd91c9217f461f83e71e82350c2338c6719d6258c8508a791b4e383c5cc8b951ee13f5e704822b1fad3e465cc8b931f053f5e2c68d749e1b33cc73c4f7b931a3c046b7892d1ef5336658c8d51169246fc65c8d45192632d48414c3396322d248df8d371ae945ee6f6840920863b241db8d3506ce21cc25b827f0a4e382462d8b191aa22c6c5e68dd5184a32fc8bd8cb9169246fc4e38bf7186633645a78da1193e0b042988e7922de34f41d38c2f1a863c3266ccbb917ee271c58d88731a6a0d9c8218c5b179a37546128cbf0a4e34cc76483b7163a317c66c8bf7138e2c6c4398d3506ce410c62d8bcd1baa309465f8527096e34cc76483b705b232d463d8f4315922c3c0ec8cd115ea306c1f38f411a860b042988fd51fae36d472d8fb112ca427a66cd0831926320451e912f1bb239242fe8c3f07ce3d046a1846718ce33ac4b190a114f240646d38ef519b22e547c84c339d920edc58d904318b62f346ea8c25197e3ab412a8b1d18be30cc5a78feb182e376462f8cb5225d3fae7f58c7b1d320b6477c4e99987e3a346ca8dc71d3239da7f5cc171bb2317c8974c33a3b23b228bdce091bda102458d8d352086316c5e68dd5184a380c70f8c4122f6353c90e8cbf1a6a3b241db8c5f250234f41c48b53196a32cc625912ea107317c803908318662c6c8218c5b179a37546128cbf1d920b6458e8f4319a22c3c0ec8feb1d920b6477c4feb987e17f47248df519662bd61db8af504463fac7a0846721cd306e58e8c3f0bfa392462f8b6c99a32fdc4e3838919e639e2756ccaf004e3682940cbfd10aa40b4940517f9632354262dcc5b18f645fa7d4cccf189135d64e388551d2a35d47d4502d9a12129486e504f9632354286ad0d522db081c67d8bfb10aa3bfc1928dbf22da42548c28db50bc2246c6f7904f206240b42e38cd31a0a3ab472f8a8f21163d5c4398cd119960d6472a90010582306c60c8bab0132213c7d351bf9aa2410c5e68b1b1672375462091bf1c05354658d8d511de237748c38b3f1686301460491b0a2471c4c86acd51163637748c38c0518122c6459c8ef0a547328c10792a2a0e310cc77f500fa4d238d485a4fb980fe3ee2581cf4116563cea8e5cb3323953d764c68cca9abf33cc8b78d5f22d92d566798bf71cf135066858bf902b619e46bb8db521992ad6846891a9a272c6c6ee8d1323f948d668490189b5332ec6d44c9d9bd231a47198d9495cf3cc45738f46a1f32c7476484091bda2b142fe8e491bb22b3487c522985823eba648c6431aa9325e19788551cbd2d0667d916ca0e733dc8b750138a822c6c6ee906f1f2a352c65d8b3307ce2954341844d0d6636a41b6876120263caa837d06f20e630b47915073a4d2)) (q (ReplayFast.packedGroup 6 0x181c21885191676420488f8d5310aa0cbc6cf4b65a26a2d92894cdf522523edc71991f31f6a3eec5b28e5316122af48a181211e592dbe9298b6f205236d47138ba723ea317c2048ded21ee356c6308c5d1dd230ac7468dc71f7630f45b28abd23923b5c8f98c691ca62c1c09091bd20f5494e5c890291b6a2e9c8fa8e0324a6354c59d8d4f17422ed48e486c91f792e865c8902917422e945fd9060a36346c46ee4ad795ae377262dcc5b1bb92ce659c8ddc9f2b2c6c7ca51c996364722752cea51bb92cf658d8b3ca40348046ee52bd96364af25b4cb1b16d147068e08ddc999b33346ee51fda3fa3772626cc4d1bb9473e8e78ddca43b2c6c90e4d539636354a723ce471bb9352e6a58ddc9c072c6c7014e399c723772880d1011bb93a2e7458ddc984b2c6c6125253a0522e845d2925296df40a45b78ba117b62dac5d28bb923d23ff47e3873320ce2e449288c0ea3d340a47138ba71dae2c6c8f48d17174e47d49118cf718c217f47248dd91c6a1d8c5b78b6b1aaa3ff489d87331bea2f045838f6d223d355e4068f9ea3d32c6c5d391f5244633dc76c8733177240a46da8ba117b62e945fd906107ee05ec9158e97200946f68fa8e350ec62b8a814cb6f16d63f0a5b3c09316cd2d4e6818c01094a4332833cb1b174e47d4911907297af18448504ba7963631842fe91f51c6a284462f84091bda380c5d38bd7174630948338b532052345c8de8ee9195e42cc68f91e9223e44ec8e68d57163647d48f4911f243a2d4c62f84091bda46f47748c25195e40a468b8e351422419c5fd88551b6a3ec469f8eff20b242cc68f8c5d1b2a38cc7dd8c610bfa1f8c7018ba3174a47342cf8dcb04f6457c6f48d4f1a1e394c10b8b5f0bf23cca6abcdcb054a1c246a785a91b5633b46ab51e996362d4c62f84091bda47d48de8ee9184a40a468b8e351422419c5fd8daf18c217f47248dd917422e949048d5319fe47a48308b911aa947a65b78b6b1f8546f658d91f51afa40a46128c610bfa39246ec8e3502ba43dc5b78b6b17f646f458d91f51afa40a468b9067184a38d44d68e0321ee48246a98c031a9e47a458d91f51c6a30949048d5317f640a468b8c5d16a636547198fbb18be10246f690f71a6a026c34188eb1bd238447178d0b2102320c8dc51e9a3d2454475b8d9aa37b447c0e1898d10aa2e7c7e1913b1aaa46f4192924d196a3bfc6fa8d3d1cf93a8667590f2a0532c6c8fa8b5318be10246f68bdb2052447c90e8ea11dd2307c861800b0e6636d42528e952009307e814911f10aa2c6c5a98c5f081237b48fa8ea11dd240a488f921d183e13f472d90c2983f2c6c5a98c5f081237b48fa8ea11dd240a488f921d1c06307c58d8c5f18ba47d45a98d951c663eec814911f243a3ddc7d384b71de634d42048ded1d423ba48338c251c6a0edc59d86b11aa630bc5fc8d3d1dfe0c9491385c6983f353c60f909f001636d474a4ea1963647d4814911f243a380c7508d4f1676354c25288551a722c6c814911f23ea309471a8e031d42353c42a8b3b1aa612945fc8caf243a419c1db90dd194235dc2f08db51dfe34f41918dfc9aef2c6c814911f23ea309471a8e031d42353c42a8b3b1aa61294657921d18ba2d4c6ca8e331f76419c1db8c5f1eee3e9c69a84b71e7e1ac47794d398aa61d6c2e391f31a713a86814911f16de2dac74a8b9f0649372e74a8dcb1d4140a658d91f516a6317c2048ded20523ba46be8e031c6a30949048d531806353c5fc8c5d1b2a38cc7dd9067076e31842fe8d771db2337c6858c9f19d638446d589ef1a51342e67f8ba1174a342c33c90cf21a240e48258e2d14463742694ccbf1a5135de58d8ba523ea38d461292091aa62fe45d08cff001641846da87331afa380c6018d4f18ba2d4c6ca8e331f76419c1db8c5f08120fdc0bd90dd1aee342c69e8e1111d63a1a814cb1b205247d471a8c252412354c87b82770a3205e48dd908120fe2c6c8fa8c2518ba2d4c6ca8e3318c217f47248c5f081237b45d08ba522ce38341aa83e71bd141fe83f8b64a0532c6c8fa8e35184a48246a98bf919fe31745a98d951c663eec8338c610bfa39245088c5f081237b487b8ba117462e948148d3501361a0c4758de91c22342c33c8e2f2012402c7db8d61163643dc8048fb702b62fe45a9906723ea309463085fd1c9238d45088c5f081237b46d78ee91afa485c6fb8df49ac32d945c88d6120c237d48668e371afa3ba26d7ccaf161242c2717cb1b05c619e468591f51c06300c6a78cff16a6419c71a8a1118be10246f68c610bfa2e9c5d08e2f199e35f46d78ee9193e33bc85985a91b5540a658d91f5184a38d44d690671c0648246a98c031a9e454487b91e91d6e366a8f4c3b7135a27cc8dc8f451936324c5ad8f3ea2a319d48a8886d1e9d39f658390ac96a7371c89d4e87864630ba71ec647236b32ec8da4d618dba167c6d98d611861419e58d91f5184a380c8338c031a9e25dc88f8855163644ec71e8c5f081237b48fa8e871dd2309470190671806353c4bb911f17f2351c63085fd1c9238d41db84a516a62c6c6a3906723ea30947018c031a9e25dc88f8e3d18be10246f68e871dd22dbc5b58cf31ffa1ccc90a898d1cf92d4e6fa8cb316a62dbc5b5898d1ffa47a43998e7c96a7430c00587331ade36d486e892d1dfe32847bb8d3d1a6a) (q (ReplayFast.packedGroup 6 0x36547f3925296db2db4364815b0a8240547f08e8b185a351c9348e351bfe313483b8b1d1d9210246f68ac50bfa39246ec8e331d1a37a41f386831cca44646aa4b6d9b2a371c89d5015a02a2db49348e351bfe313483b8f231d9210246f68b1d201e3f1464e4f23a4d238d46ff8f2320ee31366268d15064a2fec9348e351d2a39a42528b9e9e473b242048ded163a3c8c80a8b6d1f8a37a47198d951b8e44ea7e2cfc524d238d46ff901303a63f8c6e24b6d9a2a0c945fd92691c6a3bfc7d68609058239a45cfd1871a12433a80acd15064a2fec80a815b1dfd3c8e6168ec9081237b479185411fc23a2c11190e09e473ba46e3913a9fcf34541928bfb24d238d480a8fe71cd2461c608866d210d34565b78b1d1d9210246f68ac50bfa392468a8f23173e2db45618ba4973f2c7476484091bda2b142fe8b9f227636fc2a08d151e4633347868eed24d238d46ff90e9201e2dc49028cf91bd24a5c8c38295157a39445848f2d0df61d5481f92bd16362bb295ed0b11d16351c95e8c9720ed34565b78f0d1a2a2c7476484091bda2b142fe8e49173e44ec6e38eed1cb636fc9348e351bfe15046168cf51e02344c82e90a122de345c83b92971b5a38e488b8b6f163a3b242048ded158a17f47248dd9210a3ed487c8aff160e3db43aa8c8f207a42ac7d9511796da403c5b89095212637a44088021230e41bc88b8e8a9e1b49a471a8f0d163e461a786cb6f1e1a3b242048ded1fe62c7456285fd1c922db465892af16de49a471a8dff1b8a33545cf913b1e1a467c829903119923b242048ded1dda37a458e8ac50bfa39245b68ff31b8e40d472d8d6b17f615045dc8c2d1a963e548378e8b19ee3f146cf8bd725023d4c5c886c91e1e25cc81c4d4b99622c7476484091bda2b142fe85411cd2352c8b7907319d63a2c6d5843708ce32ec1c98f41231e42f2957cf23158632628cfcb1d1d9210246f68ac52276371c6ca8bfb24d238d46ff901502b6467c9578e8d185a3bfc2e38be916de405458e8ec9081237b456285fd1c922e7c89d815b17f6371c6ca92af1d1a30b477f85c722862ee48cf89071fe63c345b68cb11dda3eec72d92691c6a37fc2a091fd19ba337c6708ceb19ee3ffc6d58e8b206e088c65e8b9921e232f48a18c2d202a2fec76484091a8243347088d3718f629ec17a8fb6a1e33f3c6a590f1253632f463d846f14f60bd47938e6aa5373844171929b1f0618540578d351de641dc3e191cb0ec23d028fecb6f163a3b242048ded158a2e7c89d8dc71b2a4abc7469143185a056c80a8ff30bfa39247868b6d19623bb47dd8e5b17f6150473d91fd214238e47348d171b5a35047088cc514f6437c63d8eff0b8e3b749158d350dda34dc7798e5d14ee01ec8228f4aa1bf3a2c11182f521be4032957cb6f163a3b242048ded158a17f47248ff31e1a2db45618b05255d3c365cf8ff3163a3b242048ded158a17f489d8dc71b7e150480791851b563c346ad8f231c26338467d8e8b1d4a056c653900f1d9210247768fbb17f649a471a8dff230e119c336908b0b8e45849178fe71e22394c6268e391a7e41dc2d481790ff642cc8248f1a9c272e7c6ad8f2302b644ec6e38b1d1d9210246f68ac50bfa36fc80791851b56329c7768fbb17f649a471a90950dba461c94b8abd0c0e2c24709866d1dda3eec58e8ec9081237b456285fd1c9237642a090411dde422c7458ea51a1a44647089049229e3772709c5c71c2645848588e53067604847588f2c9e1b2e7c7f9913b1b8e2c7476484091bda2b142fe8dbf201e46146d58ca71b2a3bb45fd85411bd23c346df9031173e403c7c386c917f649a471a8fe119f63bfc8c385c71236397c682916d1f3d3e1e76484091bda3bb46f48ff3163a2b142fe8e491bb2150494b8ccb212a33cc67d8f231d163a941f39119086e3992786ce8b1e1a15047458ea507ce41bc21b8f951a962ccc65d8f8712661d8483a8da903f6200c79c4f0da0de3a3471c8c2d1e19356e8078bfb24d238d46168cf31cf239a475591869f3f41346f78f572116203403f8f9e973f2d8c5b08b9e97d337143368eab21163f3c6708be8a28749a471a8dff0a822cc45998dc51d56352a836cb9120d92be63138af89f6f3974793cf270ccd467e80a919e9b3f33dc3088ed8a02715048098e8aa23f2c646a850819c4e002c3a08d0317ae0a2c80050a79456484a60ec58d1ff1363e5b78cfb11e6363c84a8b8b1ff61d025d2ccab160a36f2687c7a51e1d2ae639185bd2179490e7139242a5472c24951511199022ae48884ba3a39e3c0282eccf520b930a61f383b701d6267c65f84b316052d961f38cb30e4642f288ccb6f195e2c246d78ae5223144a65b78d5524f236ba76bced717263d8a76bcb6f1d46331c7cbcb8917163e5a62ecb6f17de2ff48314fc396c62d847e150f7980a30246a78d4a98bf41dc6e18bcd1bfd405e1ac9016a3eb2b142fe4c619806354a5d3ce09158940a65fd86c91dfd494e6f48e3296df2dbc92990291b6a389c5d38c610bfa47d47248e350ec6317c20490f718ba472476b912917f647d45d391c916de40a46da8e3502ba2d946968eff1a7a30a25b2d25316ca47d45b78b051c6a1d8c55e8ba31a1e3c725d1cb6f19562c145fd91f5174e472481490591c6a284470190f717462e9413d84351a3e30748538d4f1a2e) (ReplayFast.packedGroup 6 0x46fa7ebc28b0ca249fa61cc56907ce475464d8b029bd337b46938de89c9f45446938b1d1c9e39242fe8ac51bda30e480e8d510b7a15a48ea8c93217a39b41c98b2f1a6a319c7948ceb1a5a113472f910d20863f5c0118df29873393c8a88bb9147a30e464f8cb3194a410c63390f3210e317261cce4f22a216f455c8c39001642f41c98c6719d643ca843cbf71c2141c65fb832520e2421a727cdd91c9e2de48978cb11572470c8984b799bb2393c51e8b7922a22ee478c8c951966410c5d186a31d212e8e6a88bf71c222e8c82e8ad91a2e3554886896b157a2c1c7964f19a2a2376472785bd19022ae45838c391aaa002c82e4e4f9bb22de4842901d1aa22fdc2de91db0ad247848ea8c93217a39b45978d351e5234b42268e7b221a46fc727898d18912de664f8cf719ea410c89787ad086e42f47368b2f09363cf26f4c0230d0637cc7eb910c9c23341480c4f2b87ce1a0c9048f2b1fce2cac6cec977185d361661f85fca553151c62e4f6d8f12202c8df51238a8e3bbc2e3912295bf343456f4fefa3e6308a71cc89918b945468078d7d030e027459c8dd4a25b0f048964e8b92964194934c38918b93f860c3809d200945fe015917ea497354492590429def3bdc7f34c7d947a14545498c3f0bfa39246ec8abf1fb328f44a58fd918f231f48ab4cc79cb64852891cbfb02b6448c77f4c39947a019c61c8cc6974b0a848494c4d989a2e9255ccc4d15714a8e7f092a2a22344449344c29985249a25b2cc4d16c944667f09118a2533f848944e6d989a3a2c736506fa0de4542573d06f15cd2b967f08ae49a5338e46944ec99d923fbc6a380271cf23a32856cc4d215932666268c98a36b46d49344e3d9c7a49a25b3cb6724d138d671a8f6c960738e47458b0296ff2dbc5bf51c396de470a610cb6f184136de5b78db6a32f38e48cb4c4596de31128adcb6f22b544ce5b79132989f41bc627512f96de44ba8ecd1d924d136ee6dd92689f8b3f14954501da03a49a2896d12d24d12c8e5919268a46348c49345155a2aa49a28f0d1e124d12aee55d9268a54f2dbc95351a59f8a46926b1cb6f1ac636128c9cb6f23254636745918c9d233a449344d159a2a3a2c6ce507996de41e293dcb6f24f543968729268a49f34549274fdb9c6a3f6a93ccb6f24f14a4671a9290a2732dbc89c51d5a3aa49a28edd1db24d145f668a917c98cb3f84632517596de45d28e6cfe1239939367269268a413482493451b9a37249a2862d0c524d1483e9079268a30331348c051959a2a465290cd21924d146668cc9268a3cf479c93451d3a3a649a2877ce3921dd37065b78dc09fb33f649345125a24a49a286cd0d924d144ae89592689f7738447dd4ef79fc23bda698cb6f1a613f365b78fcca0072dbc801506396de418a5eecb6f17b93f065b78fc0998f2dbc6634e539ca63eea8fdcde923f53fee5b78ffa9c172dbc705508596de42128abcb6f22ad3b6e71c8eda986b3fbc9344e8f9a2a3a3a571ce3515c536f66268dbc9e1731347854da19c72368276ace391da93af66268ebc9cd73f147355015a02a30d25abd06f16ad3e8668a8fa0a17b313485e50bb989a42ea85ccc4d217142ce7f090b2a1633f8485850af9fc242ba640cc4d21593e2668a8f88a1533f848544b6d96da147261dd01518753b1680a8ec4985f38e46174f5f9c723d7a7acd0151eb13d3e8378f4e9d77345475d4f4d9a2a3d327a3d06f1e8d3d168378f449e873f147a14f079f8a3c1a7a0ce391e813cfe71c8f3e9e7b3a2c79e4f3b9d163cea79cce8b1e713cde7458f369e6341bc7984f2fa0de3cba796ce351e593cae7458f2a9e533a2c7944f1f9c6a3c7a78ece351e393c0e7e28a93158a30fc7048f0319020eac6208b4f1cd532265fe8c5c95a32b446444c5d9632354291ac00b18ba48d27e9cbf105823f4a789c02b1e262de41998f8599c2422a789c5151e25385e70b8f849cbb3f1464a8c931cb9388e9348cb3185134fe3898eee951f21c4547527d9d1a49f2601ce39197e12cc1f38f409eff16347bf4fbb9f7647ea7f3d0f71fce37fa8d3cfe1234d423e6be8efea4a7317c5158efe9ccb435c8c351fb96de47ea875cc2521d630945a48e65238143ae7238c051bfd2b465b78ad121d5305644c8bfb0cda422c2e38ded08122c7c0ad8c1520de494c6118899244a0e845fd866d2116171c06b87c1211e241c8448ded0812056c6a38c0316921e244ab8c13208644342d68f111a7e388c5b7815b064645847888bf3184634fc41e87fb17123c6469a88eb1d5e38247c88dc09e3338e483792530b5a30bc7a38b27132e3c62711cd4f1c462c4c58b91f11e3234d46928f60982b46fc60a8f10970f38e434183e7185d3ab671c8cbb1d593c4e6d98b871e2532761c483251b7e189c6d9500f979a447a6d7cfe10a3236ba791cb19237d3e166868f849ccb30246ff4e339c7232bc0138f3e985b47849344fe79c0631866308d4e9bb72dbc6ed516b96de387c7248dd922d538e61db9268a0df26b49344fc585b249a2929c7e324d12db624692689d1703ac9344fe1942249a280ac6cb24d131360ae92689a2b09549344e358ec649a27bccb93172a3de2836c50120d949a69348e351bfe15045fd8d15064a313483b90151fc23a2c5b692531f8a41bc7888c151c71494e89d9015163a3b242048ded1b8e))))) (q (q (q (ReplayFast.packedGroup 6 0x4aa46ef8ed30b8e01fc8455165a0e2300c9548ddf1bd240748f98e4f182e2da48aa8b491e4645946828ed30b8e2a3c03f908a9da7300c9548f5d1bbe0b047d64a8f963a407472485fd158a38246018b4922ca34147918de923e6393c60b8b69221a4aa47ae8ded064a246c6f78a8f1da6319c6518b4f1a6a069c74d88fb1be52d3e58e901d1c9217f45628e09133e2d3c5a491f31a4e3c0c735917518f62ae4625912ea2ab44348388c0318824aa47ae928122c9300e70f901d23e6393c60b90431806410c8aa901d23e6393c60b8e1f163a39242fe8ac51bda4a148868e2d169246d475691bf1a6e34d40118df3045635d2716ce1f20864a14886904f163a407472485fd158a47cc7278c17195e4a9c7048d0d07ce3d746ef8fe718820c8c46e8c2f21a2326469a84371c5a312c87a8ccf2271300e0d68c02a50b403c5c792849ebb387c6f4900f1a8e472490e9043221a2e3c942cfe7219f0c8c5c35071a03a47cc7278c171a62313462551f398ba2c7c8f9907120862c7c9348b1d203a39242fe8ac5182e32bc6148e09219e0f9c34184b91e762cac61750cfa21a433c55a50a799e6429c94292151eba4252867c957138e46fa55acbf71a1a01fc55a9258a0e3296467d8b1f1eda41c45fb8d0517962c7480e8e490bfa2b146f691851ece422c69190cf17ee2c7c1608db6a19f3eb4192891b1bde3d5c7aa880d1a6a37cc8678d27151a218451e8f37089a435488650cf82d245d479b9125089a433c7044db7a02e46fa7b3c5c71ece3952838cd051b7e41c280ed13b203a37648428fb51b6e2b3c7d98861215a34d45938dc7215a39b469a901d1bb242147da8db7159e3ecc698886116ca31746828de915c229648e490711b7e36745b28dd9203a34c46f491c9147a349c86a4d9da21a11348998f37225e267c9028e091aaa3f6c7744b279bea16f479d50ada27637646988b6518ba34146f490ad16ca31746828dd9203a34c48428fb51b6e2b3c7d98de91572327c59350ad9bea33c667d8b27a39245a2899d0851f6a36dc56791331f6539b669a901d1bb242147da8db7159e3ecc5b2874b028e4434897913396ce456c0839194a03b44ec5b2901d1bea49a48ed91330ad2349c62e8b1f1a0a3db4736907122d22c9c6df8d35227a4354886844d1e6d39b69348d271aa23db4682907122d236fc69a913d21aa44342268f38a03b371c2b48ae1203a43946a88c93189a16f46828aa5217a39b47b683931a6a36ac678916896cb44ec6e39043209e0f9c5b28569215a371c6ec8b6523b6401c5688de91b3a44342b4904322aa0f9c8278389243a47846228c91052a444494891d51e722c246418d3524b247cc2e38d6521ea382462150ad9c9e37d48728cb3215a388c6418c39160a42f469a86831dd22cb4597910d1c123b5479490f51a8e085c7f78906992335546488ed0a00f421462490071596382a6cec56920860f9c341844d1e712d9689d904307ce37648428fb5201e34c46db8e1f159e3ecc5b28df51b3a37646e3904322aa47cc82783891a6237a490e8ddf07ce365458e8855250249648df8c41064a171c1608cbb166636fc8ba91df10c2470c8fa8c29160610dc89c8cf9240a3ad414a8f291a46200c8458ec91a1a2e9a6ced10d0d062e3c7f383231b392b3e5678ad522b53b164308f3b9e7a126c79d4b0387ce2c0c5398f3ca19f1d2c88651f59b8e32bc6548aa51b554a9e65f84b31b4148b63a08dbf1af248b419292a69f8f2d847e34bdf99aa35bc3998bdf220e3ffc7e3cb631f8d3e261d28f88a20f2f848834a93952647d48424b59963a2b142fe8e491bb2421261accf312de49126eacbff201e37546be8eab1cf23c8a8fad1f51bb12f76807917f244a2f7290dcddb1d692e265c58b8924353dae7bc8fc69c37287c72b8e1b1ed545a69548bfb22d23d5421985712116317270bc9771fcd3dc67b89094a53b2ef483150819772420494e4dc79b8e44ea8fad1f51c912dd65c886c916e92d360838b4c9d672ffc7594f81999e342433c923d1f020b7c483818b1c2d33067e28e0896632cc466086b318692d368078b8f01363f9c4bb906ea25b32f48964e7585c6056c73a518b9032462a953cfd31f59462e3138b912316336c139862720da334c53f8bbd254d3c4e3368f129807009c7f34de9a01e375293eccb3195e49f2570cc5d163e47ca6afcb411abe1d046df832515c147ce6a88bf71c9e33cc93491511cf246fc6849071202e36fc72d85c7212642845bcc0211f59393e58c8d5117ee2f4c7278c4b16f234c470f8a3d163a44ec6fa8e490bfa2b148a8900f23e6410c6f483e721e6319c6548467185e3d046018b4d191a32847048c411fce19e45ac90cf18763b145579174a1e72fdc5dc8ceb21e61ccc80c9235200a2f8473c51eda37e0c944b191eca3e72c6467b91f296f32de464991d4a3e7421c8f94b79a276393c6fa8b7919ee410c58e8e490bfa2b146f48c3896f32de458f8c5c96f32c7489d8e4f1bea39242fe8ac516f247cc8218de918713fbe6da8feea3e735445fb8bd322a24aa46828e79237e405c72ac88b0ae23d547ab880d1ca9405e80b908a96f32de46a88bf7163a44ec7278df51c9217f456291511bd243cc00587331b6a47cc611918d1a5a13248164b79a086421e6a88d05255245448798e5b20e140b673d910d205a) (ReplayFast.packedGroup 6 0x38248644b5b9aa233cc8b28b1d16b617f461f917f16712d6e6e38d5117fe2f4c8218cf3240245948078e491bb22d6c3138d5119e60e246468cc096b72b446f48e1f1c060e2473c90f31baa46fc6a78dab23f64a041918ca9221a2d6c4bb90071a523e047044b3997fe480473c8eab1672375272fce57200d45864df8c44a25f45848974f6796ce44ba866cd0921994ac69588cfb1a0a2fdc8c290951ece063c84552b199f634145fb8f552562397c39f861723a131f66828bff0cda13bc9584f139aa23c4c63e8d511e262bec9008d6b071235426b5cd6b09722ad48864d6b995e48048588d171f722ad46df8d6b221a3a2c5ba8daf204a3ad263ed04314b244f46a88dbf1f713c4e6a883891aa22fdc8b28cc11b7e44f48218f13147a48048b2800f1f8a31f48868c9d24b13c4e70491fb02b63c4a57dcdc71aa248046ca9165163a2bec1c48bf72496434486b85c7123641346f78fd91b8e2fdc90090d70b8e492c1c48b1d0cda448c5b88adf2082422c8218ce1212a1b747198ad7188247640138aa5182e376c6ec8eb5200e3dec3cb82f524323aca719ce09158a3ba42fe8b0924353f668fd8c3f0bfa3a347248b091bb242947048f57147a32740078fd89eaf371c8b28b1d187e17f46a883891c9246146d58dd91aaa45ac9029165163a30fc2fe8e491bb2401c5688de923f635441c492011c123d5c6518cbf08ce0bd47198f3f035a3f9a7abcc251a0a33ec7ab8cf121aa355a759c67d188943466a8838921a2246c6e38d9522ca2c7442a815b1d66443461f8ca11a123a347268c15188143466a88bf7071248047d692011aa22fdc1c482c1237e3424219908d0c124342925cbf70712389c6df8d79064a3eb486b8fd31a1218248664cc1947a35445fb9201064a435c1c4916510aa3ee49178433221a47ec660924aa2b736546e34ad395a6403c2048ded163a2b12569c5fd1c912a7e5668ded0812459454f8d8515a52b3656985fd153e2b12569cad31c923762569cad3159a456a567cacf0bfa2a747738ded0812459461f4acf959e39246ec4ee79dce2dbc7f84c8d9b7e424a7afc4671ebe323461d52019a8e4804886927d162a2c448e48f6d163e447a8e4d0432392438c7048cbf11d63d0c6498da0a1c72c7456285fd1c9237645684c15a2ca2c7461f85fd1c92376469851c9a2ca2c748e48e490bfa30fc71c8ac518ba056c5fd8d0d15be438c60a51c9a4fa3764698527da4fa49a46698de9201e47248219201221a2e3c6208e1f1fce48946088c8919fe45446a39165163a304c6ec8e49182e17f46578ac5187e056c7a38e0905c6313c93482ef1d6d313e85985a916be319c7a78c4f19da461469a8db10e823dc47ff8c7d1ff5304e93e92691bd2403c8e49043240244345c78c411c3e3f9c9128c1322a2351c8b28b1d1e5e2b1461f8d911d86403c8868b8f1fce2d345b38abb1cea44ba5a6cc45169a41bc80388eb1ce92d6e5a68b6718893d1e27588eb1a522d6c7a34e759c12287c72b8cf91ce93cbe6e390431b2a3a346578e35216613045af8f2f13e6311271ac2ef04ee311293ed13b1b8e37a48e49043240244348a88d471b2a49f48078de92392410c900910d171e310470f8fe722a2351c8b28b1d158a30fc71c8e351bb2312c60b8cb3160a31948d38ae516ba34a475b8e089c6b44ec6f491c92086480488691511a8e36446d78c171bea3b0c71a527d8bfa3a3493e8e49239a3764177827718893ade0bc82771d6e31247c08c5c9d871dfc4008c449c6b2c1c71a4d919bd247248219201221a387c6c88b4d16ce31126c8d165163a30fc0ad8e39158a37a480791c9208648048868b8f1882387c7f39225182630446448d47200e35541aa8d911c1213ac4758b571e8e345c3fd8ec3184536461718d91123e359c7b4516196ce456a912cc13182232248e49043240244348a88d471a5a16b44b59225221a16b48b285c722c2410c53985930b8e0c946df910d12d6459458e8bf31bb2392460b85fd195e30fc80e8e3920823ad46a88cbd21b20c4c6258b71230a409463385a921652fce886896b203a35528b0cc2323f638e48208c5ca44b48948b08dc7227645946ca8b1d1a7a49a471c8c3f0bfa3a3493e8e49239a37d42a78b05185e2d748d35225a2ca2c746118ac523f617f471c8e491bb2317433692250f820e845f9883d1722355280ed0351ad63692900d201243a37a28b2d165089a443480e92011eb9407680e91f31c9e305c7d792a92086300c6578c9918962b427d7cb1d203a39242fe8ac522ca085c6118d2d1f5e2fec2e39071214a413a7d7c6511f5d429668690a4a0e34594226910d20e23d746018b4916963c8c6ef8db516a5377e58e901d1c9217f4562907118064aa46ef9165042e308c696916096932c7480e8e490bfa2b148388de91c062d2460192a91eba377c70f9165042e308c7f38d4f151e1f5c7d64b49a0e22c7480e8e490bfa2b1470491d922ca11348868d2d1bbe3d746018c4125522d4c6da8efea2cb40748f98e4f182e2c7472485fd158a41c470f916516923f9c8aa8e5d20e2300c5a48c411a064aa47ae8ddf0cf2433491e8c5c9cbb38244cf859709d639747838b571e8e2b9c564827716be03fc8548b0f15fa2bec2b78b6d156e2b6a5a4cc5d20e2300c58e901d1c9217f4562916523b238246838b491e46)) (q (ReplayFast.packedGroup 6 0x2ffc8208e79200930fe6da906317e22fbc7d65085a10a2cf461f5085963a2cf48424c3f9bda44d475c8ac50bfa30fc7248dd8987f37b451e8b3f1f8e3a8c6b7906d20ba47ec804d1db227142166f691351d722b142fe90851c923762842cded1b8e44d475c8ac50bfa42147e38d551ade3c2c8508ca51b5942166f68dc7226a421475c8ac50bfa327c6758cf51e163ad48048dab0726460262ecbef20c52c766f68a3d226a3ae456285fd163a44ec6f691351d722b142fe8e491be92c766798627167e464c713923b248a47ec8f0d1db23c2312263ec71318f92b366f68acc9dcf3b9c6f6cded22cb10248b28b1d18ba30fc2fe926922f245aa934cdc72276459462e9269163a30fc2fe8e491bea2da46ca8e1f21c23a325b4d13b24d2459458e8c5d187e17f47248df516d2088c8214e1f9c3e44ec62e8a9f22ca2c7461f85fd1c9237648428fb5159e48047d992691bea2da48218cb30e4642f2900d13b1b8e459458e8c5d187e17f472492691bea2da48218cb32402403c8968bd31aa243cc6d583932179387e70f8bfb16d248048218b63147a44b46a88cd51bd24aa488688551f8636d477f8e9717c23c8c7ef91e49bd32da48219165163a317461f85fd1c9237a47018dd91c721b2440c8b3f1d4636d45ba8f991d2e070c89c8d4f232e443271cd13b24d2459458e8c5d187e17f47248df516d2410c6598f0b1bb2355262ecc5d1b8e38e40ad8bfb16d24804821866d189644ec58f815b17f62da4900904324d2327c6578ca9196637d460b8c671d5647b48bd4c4b9896088c62690bd0e4645ec19285c722ea429484591251c12338459c8ee8989738e40ad8bfb24023bfc89d8b1d24d237d472485fd158a312c33692811c72056c5fd8b692086171c48d90a5208238547048f6915a231048948e390cda2fec2e3908b19c22ce2894cc17004e3ab489482f506aa401a940d13b1c722da4821926918ba4a0464f8caf196637d459c8c16a50344ec940910d18ba34d45b4904324d2368462e866d1c72056c5fd92011e82328484585c71dfd3d065b49043044634d47a08b2d217936866fa8c4b1b4231743368e3902b62fec9008ca12116171c77f4da19b4229546989016a503371c89d8c5d163e19b469a8e3917f62da4900904324d2365458e928122760ffc420852718ba19b469a8e3902b62fec5b4904324d237b47048df3197e316c0668de9224636847a082231bea405c0138c17211e171c8458ce11ba94a0656285fd1c9237d4659822324b24a042e391bf211632846708f411cf22cb47468b051d79405e70f8b69208631047f38eab035a305a891cb69208649a46598cb51896401a954cb692086295470b4b699b8e31748b28b1d16d236549548e8d187e480489152a998ba2fec9008cf7255239e45e58b1f1a0a46fc80b8e549957341472ac73319ee3a848398e5496d3313489d8b69255248049349165163a37d472492590bfa171c61f8eef18b92da65b49269189632ac5828dbc96d344ec886920124d2459458e8ad11bd2387c5b48c2715a237a45b48e1f25522d9c13b89f3200e46e48628cfd1936324c6aa8e4d21661b247f38c4116be3b7469a8f44984f31146138b4b1fce39345988c951aa247348918d84969737a45b49201169613048378f23216634d46818c9f22d144ae2558431188949a69349201225649641928dbf22fe44f48268b1f18b941366e39269240244ac92c891b1bde41341928dbf22ca2c748bf8c3f0bfa39246ec8b5b1b2a3a346a88f13156a4a045688f571882009c88c513da08644f486a517fa25645fc90092591b1a2f748bf909519c231748bf8bff0cda422c2e38e6497bb2f746df83251cc92f766e38a1f17ba410c900917f22562d6c62e90c9182e2a947748dd9200e461465a8dab24b22ad41928e0923320bd463d8f8922e9432636e8a1f17ba410c900912b126245fc5ad9259156a4a041928db52192310481a85e11f1a009c75691b51a6a34dc7bb4bdda40244ac8bf8cfb18fa317256bc59118892d4649883ff0b1a2d42864cad721913996900922ea25749a4900912b1b7e0c949178dc7221a2d6c6ca9165163a30fc7468e6517ba14646e39165163a30fc2fe8e491bb22d6c6ca8e8d23f644348958dbf064a3604713873f24022f745848daf2162410c64f8c93195a36dc8dc91571a6a051c8cd8f309ccb44ac6df83252402443480784b916d22fec73290430c1248b25eecbdd225636fc192920120512f762fe8e491bb23552895cdc7221a2d6c6ca9165163a4614895920517ba30fc2fe8e8d1c9236ac6ec8e3519462b447b38de9188a2da4628512ba30a44345ad9165163a44ac6ec8e49182e319c2fe8ca3187e395c8129165163a39242fe8c3f2402448c62e5025a08612e46d78eb5204a31748588b1f15f544ae6e39185221a2d6c6ca9165163a44ac8868b5b1cbe355455e894f12d62c6457d8f2ca25730fc2fe8e8d1b56328c6aa8ad1161214648958ef71c3d314610790b297bb48145c88b5b0dba140484a8db319c225bc5ee81f109963e746284d81a40234b46c04db79eaa341462e4c8d99163d625adcb5b191a33cc9008bb919a646a46db92011772403c3a08e27001641cc8028c891a062b026dbcb41227a317458f8d0517fe38448398db71ca92b067ff8ac11ff9323652c8c5c96b72d6c58f8c5ca193) (ReplayFast.packedGroup 6 0x3ae456285fd1c9237646029147210a2ee464090f320ba33d400591071b6a40a2879cb21226a3ae456285fd163a46041c990f31b55320659091351d722b142fe8d55160e320465290f31b5533de59e8cf7228e421489a90bb1a7a36f470886a323f63b5c58e8ed9001636d48144ed99db2428468b8d1f19263b9c6468fa09c2342148a390bb1c2236f48429147217644d475c8ac50bfa3b5c58e8d3d195632c467b8b2116522c949348f0b187e347c6d68ed924261cfc61d8d171b86322c8038f4c9c2316f48fd4c8d9962229492783a51919324e55f8c929b7b451c89a8eb9158a17f48428ddb21763ae456285fd1b7a32946d692689b7b3ad45838dbc99270f046dd50bba17647ec89a8c9319ee2ee47088cb123b62ae47734e11963a4174708800b1b6a2e44590929d20c62ec45f886c91f6142ee89a8c931dae2c7465883d7164244d475c8ac50bfa3c2c7508dab072642f2655cbcb19553b5e67b905d05660d5435b800b14f231b476b4c93a26a3ae456285fd1bb63ad45838c81192642ec8ea91351d722b142fe8cf71bb63ad45838c8119622c7465290bb1a322ee435b8dad1dea42845ef86350016418c82c8bf517e21e1a8ead1fb157a475414a8ee715563c7277accf71b5a36ac850800b0e6629e482c8ef51bde426c6818ffb17163982899d1db138a44ca6f6cded15252d666f68b589b8f37b47748dc6a2cb45947dd4ac59bda2b1289dcdf52275394e8b28e52a3f737b48fd4ee79dce2b347d94dab9b56371a6d6cdad1b8d2fde6f6913b1d722b142fe8e491be9451e89d8ded226a3ae456285fd228e2fdc8a39085167a37b489a8eb9158a17f45bf8b191c352fde7248df5167a30146128bf7163e461a5fbd08519e6334c8758d3d177237145908bf71cf247046849235158242843a085c716f2424a56bcded1b8e3ae456285fd1b56493c33e8ad69c3737b489a8d3d1c36363c8fd8ded214e3ae456285fd19ee2ee45c88f5320ba2c7472489c523b637648994e1b9bda2b347738dc71a7a33dc8d48cd3226a3ae456285fd2326376c5dc8eb51c3647ec14a90011f6634146d58d5f187e002c5948b25242a428468b8d1f1e3e2aa480a50a799ee2ee45c88d051ea6484c6e15031a4b20c946df9031214d34166698cf7177234145ff8ac10e822d0472a4d8f99ee2ee46c78b911ea641ca8a3cb3d227637b484291351d722b142fe91471bda44d475c8ac50bfa2dfc1038ded159a3b9c6e38cf723522ab489a8eb9158a17f45dc8c9522ca2ab458f8cf71772341c9188fba992b47ec64a8b911ea64854850905d1a2e2c748ed8e911f66326c5584c959bda45945668ee719a644d475c8ac50bfa33dc8c98ddb17723ad49188e9103a60a548008fbb192a326c6508fb31a5e3ce458e51479c9237d46128c05216a2c646f691351d722b142fe908519e6376c66990eb177237148a38c091bda47ec59090eb1b8a33cc8d48c251772002c39992351c4e36d482b90db1c8e42548899205163a45945ff90a51f76202463d91a4a22745945668ee71bda47ec5dc8eb51996444c7dd91111f6621847948d2d11122ffc9294c09a2de42848e08d0917fa2b043a085c7212600847d64c05980a30248e04f299e521fc479e5147a1d637146798cd31772451c59090eb1b8a42146798bb9246a2d548e05147a2de47046848bfd158216c43a08e572046129433691469f4337b46e38eb9158a17f46d64ab1a49e36b279ccf291e722ac469a8fa11eaa345c66380049a0f334c68385cf1eaa1cfc2b88e2715822d0462e4aada26a2ab41038ded159a3b9c5c88cd319ee2ee47a9921520e641749098d171b1e47ec58e91db1f6634546e18bcb1a0a2ffc5608e54955b081c6f68acd1dce459470d91fb226a3ae456285fd19ee376c75a8cd323262ee48d4829520023ecc5568ded22ca47ec14a8cd31c4e415c84a8ccb1a5e3eec4cf88611e512ab6005873f242a345c78f8aad1e7a3ca469a899f16a5401e8b28d35021e2d4a94ec00b253a1cca58ecded1d722b142fe8b1d200d363e5c88cd319ee1b7484a8d8f172642027a9ccd300161ccc7088e27177a2d048314b539eaa341c7dd5001a2ca44448ed8c2d1f7634bc6244e1197fe3842697cd07199e34bc80085709c3737b45668ee71b8e33dc89a8eb9158a17f447991a91c362d4c4798f531c4e2d048b28cd319ee2ee48928fbb247a341c8318e5517de2b027a9d16519ee386c479812500161cfc90a8f5309de3d5468391991f752d4e7d98b5311e6389c5a08cab187d2d4e092800b0e7e485483990a11ea6347c2778b531d363f3c6a18ad31b56376410a9015074a401a655cd3f1955386e4798cd319ee2ee472b86b7143e1d047138e191c3621ec0058f6b15b23ffc5f78bff1802473c6008bff17de287c0f88b8916c2132c1b8897f2006401426d81b117d62fb472b83b51bae356429886fd1ea2431c76651cf8e82395c479911d230e354c9048c24963b39246ec5085a10a473c58e4fe99c0630247f48d4e9e17002c3998d3f187d473e59e91cf167e36d469e9028a39f3f1c6b791cf1b8e37b489a8eb9158a17f46ed8eb51d4236ac6528f0aa4d337b469e8b190b7a2cf48fd926919c233dc8758dc517fe19b40ad908d123645ea681cf551d36340c68290050b5e418a934cded0b7a47ec5908d3d2142002c3998c3f179a))) (q (q (ReplayFast.packedGroup 6 0x380c90a90a122de353c4c68dad1e1e370a8d4cbfb19e64a5489a8eb9158a17f48d48dab21261d046df8325190e3eb45f89002a12732a46e291fb19e62e948498c3f1a320f9c00590a12062347c6e18f5f2412385a867cd47252a28ac86792951a8e28ac63c90770d060f9c5c38b2b1e75433e6e19209219e46c25e5c6dd0a022e445e5802b0cda46748eb8f71076a35e444a9021002640ec85f4e5f99c6397c6718bcd005628ac63c90771cae3f843a04e5f9456370c5fd859f02b6061c72b8dbf1af20c947e9cfd31e21395e4b592951cae397c04d9219225d3c3e4bb90ee97fb2f345dc8bfca48733cc66992430a021b74787859f2129490e9218cf3226a3ae456285fd1c9237645dc8cd319c640d49218cf3177244d45e68bff005619b46f68a1f163a31ec8b28d0d247a429480c9089024a45bc81590cd0e821294811503597f6167c91783250b8e36fc72d90351aca3ffc61a8e571cbe408c7fd900318f62e645de916507ee288c1ff8de09e1f2e445dc87411c4e36fc6bc8bbd0016004c850916f1e1e3f444b9926698f731ec8cc8ad71dcd37b66798bb919a62f34015909517fb2ff43a04de7947a37b46f3519d80564672560d0a522c931b6679905d0566219c0058a791ade3a8c6368f969d8b4a541f3913523b610dc7628ee697fb389c005916f200a2ff46848ac098233ffc5608ffb18223de448f8f3498f32f346be8dfe974b25bc5d24cb598f232d259ecbb919e63a8488391a8a4873a8414b92430015475e336802b0a021b748eb4f4d82f63ec26f3ccf31bcd32d665a84371e994a5689a92951d722b1459e915b189a3a3294ad135167a4a549148bf71612334c75c8ac522b63a346a385fd1c9237648758eb9158a456c7468cfb22e21d041da8e271b7e35e47388dd710f6004c5c68b1d10ce309414b8c05172a2e5c7bc89351f1530167fd8b8b1b05309667d8eb9158a456c74691710e8236fc1da8e711bae351c5c68b1d10ce493c68b8d790026389c43d85fd1c9237646d58c8b22ca051c7bc8ffb1716360a875d0eb184a301485a8bfb0d9232b43a08dbf1af20c9478891871fa633fc608895720822b0483b91fb19f244cc58e4cad984a301485a9079180a309475c8ac50bfa39246ec8cad22c242cc85a91851b56083c2d48c4523ce4402584d1351d722b1459e922922b63a345fb92951a8e338c90d8b091d722b142fe8e491bb244ac57190b1215e47ec64f8ca31a3e36ac14b92450e822d8c1da5079a40a2c725c6ccfb1d722b142fe8e491bb2351c65691612166347c5c68cad1d722b142fe8e491bb24584859829712de36ac645820f0b52459462291e721ee41e47dc9002971b2e347fd909b1b56083c2d48c4523ce43dc6105171814a45c25b1ce711bae426c5c68ffaa49f389c6bc8e1910f6004c7cb5229a26a48a49278c2516b230145b18b6124763ff43a0523b947a48ec61691fb208e2be2927cb6116c633ec51e8ded1bce3ff43a04c218f12202c8024de78c4e28f491d9245185a47ea914ceb9158a17f4724913aa52b2cf489a8eb9158a4a548ad8bf71d1a48a46f38207226a3ae45628b3d22b63a348b88dbf064a40a26f3cc25180a42d475c8ac50bfa39246ec8c05184a379c6df83252051379e5fb8cd31d722b142fe9205163a32b48b08b9120522fec19285c71bce30846b2924f19b6337c67090391ffe3f045cc8d110dba47ec8ed91331dce317c1d2917d1d76459469a8f7ea49f425436e918723f642948ed91651dce31ec9274d119b661e946884c8b9946483c628cc51188945c675c8ac50bfa39246ec8cfb240a45c484a9185163a346436e8dab195a45848fd91db1dce0e949278c8b18ee44747ac516191c64582882cc7718893e5e7cb91051f8144761078c4498bf317c58f911ca45344d45fb9229184a301485a91351d722b142fe8e491bb22cf494a915b1d1a338c584921b15c647ec59d92791e5948a667191351d722b1459e915b1d1a2fdc2fe921b245239246ec8ae323f623cc89a8eb9158a2fdc59e915b1d1a2c6489a8eb9158a17f47248dd91fb634b44b5812103f6394c7778edd1b562fec62c91d2a45344d45fb8207252a44d490d8eb9158a2cf48ad8e8d0bfa48a489a8bf719f63ae45628b3d22b63a346aa8dd915a6461c89a8eb9158a17f463e8ddb1d69355694a913524363ae45628b3d22b63a346aa8b3b1fb548a68fd92291c923762914cbf71d722b142fe8d5516120a549148bfb1a3a4614610922d0c123bfa914cdab254648a46224ae396120a545718295161248a2571cae318893bbe5e58eef0e824ac2671d1351d722b142fe8ddb1d6948a62188f2c96772fdc75c8ac50bfa04840fd8e5317f648bc62c8c2123a72c74951860723a631127edcb0924f23cb263ecb1f18fa3f6c62f4edd9c0633ec6e184ef1dba354c59d8d4f0246338c914521ba26a3ae456285fd157a486a94ad295163244d475c8ac50bfa31248758e491b8a364c89d529596c62d8459e929519ee48ec7fe874098932d8c5b08c49226e3ff43a04c49a26a3ae456285fd1c9244ea616d1db185a312267bd1351d722b142fe8e4922754a5651e91351d722b142fe8e491b8e37646aa929522712cf659e8cf7180a30948a38b1f230d35fe5c88d7ea28f33dc87591471b8a42142de91fb24d23aac29891c0a10b33dc8758dc5226a) (ReplayFast.packedGroup 5 0x2e4466986dd0a0200ac5e5866d1b66336c6708f15211a3f240f88d0e96b344d490d929516b2351c25c8027035a317c87b90d7212a47ec85a8ec520f12d6689a8ce92436348475c8ac50bfa39246ec8b5918be34441da8e271af221ec092801324f6369472985ad1f3a33e44338d83171637047bc8d351e9e3cc417589f31889344694a8b5918be482490d9135195e344468c90f69a233ae456285fd1c9237646888dab16ce2c7443390b520c93e7689a8b1d1f3a44cc61886dd23f52d9e8b08b6718a12d6690d8ce917f61b2489a8b9119a62d643a08dbf064a3a547e88bf1177a3c4466d859f23f63b1458e88670c86493a7e8cdbf21ae255c7e84b59a26a486c75c8ac50bfa39246ec8b5917224a546ff8bcd1b8a34647f38ead1c7a476469a8c4522ca3ea489a8eb9158a17f47248dd9252a32bc8b08ec5216647ec107918a9f532c747d488670c86311c6384dffa43644d475c8ac50bfa39246ec8d111b5637fc1c49205163a45846459165156a48f44e389571f9d37fe6ff8dc49a334a5465791351d722b142fe8d19226a3ae456285fd1c92376494a8caf22c23b1485991fb0b52462a68ccb1d10ce3a748328d19052e34f46d585a91ebd462e2cf91851b5533a690d91351d722b142fe8e491bb233a451e918b23f6476c89c5119804e06b4701521ba52a44d490d8ce32232351c25c8027035a43dc7018c5f21ae344475c8ac50bfa39246d58dd9254631148958ae3241e47ec8b2859f245e2ad417185c712362d448015041a43a435a852cbfb1b860e24852904122ca4a9c8fd4ab587122ad2688d0b5230942565fd8b9119a61b742cf922f212a34441928cdb2071435e42a8bfb0e8236fc19290d724b23ec45f29002a2334a5489a8eb9158a17f488c8e491bb1490e58c92429afb28ac6be8c5e9c0731847015243a26a490c89d8dc7167e389c6f3513ba26a3ae456285fd1c9244ea921cbf7226a3ae4562915b1d1a490c86791351d722b142fe8e491bb233cc5dc8cd31cbe2e4436e8bcb1b8a35f42cf90950e822ef46ff50cfa19e47ea921d1351d722b148ad8e8d248647ec8d48c6d1d8a2c728d4d1351d722b148ad8e8d248647ec5dc8cd3252a338c14a91a9226a3ae4562915b1d1a490c2fe8e491bb24a5459e8dab19520e246698cf317fa425459e8bcd19c647ec6798bb919a644d46659215252a48f46149164a42b002c90a916f11ea3f3c6848fcb172e432a665cbff163a332c63d8ac113d146a66e291a905423b1458e8fcd17ea2fc47958bfb1b6a3d348304f2b8016485468b898d1b8648243418f2b1fce200c5ab4fcd99e64a5489a8eb9158a17f47e691871cb6)) (q (ReplayFast.packedGroup 4 0x3ae456285fd090a2e445fd8b23157e2ffc6bf8b1d23023b6c6dd8b2d072645946918c2f1b56026c6758ea11fae370c60e8732a1cb47ec3d690e5217a2cb476a4bff97fe4a5458c8223226a2ee475c8ac50bfa35fc58e91811db60e4c8b28dab1a1a33ac80c8ea0a32720643648a3d226a3ae456285fd167e464c751906d1f3247848fd50b999c62c1e58c8b07252a32cc11190b896332c6494a9243195e34846a28bf7243633a45ac911916e21d041da8e271b7e35e470c887b024a0cac0098da51fd241026d2cda51f3a394c67c88671f2e360c68b8b8b216637047bc8d35214a219c67c832517f61b24669922f1796358c6e98c10a14b47ec10b90a524123d3c5af8e02a14b446465790a51d5a354a7cecb711af2004c6df83251c4e04943a0929516b244645fd921b0d9244d475c8ac50bfa39246ec8caf1a423e746e190a507123f4a5fbd13517ed2dc694a8b5922323fa489a921b1d722b142fe8b71252a2d6489a8eb9158a17f47248dd9243632bc8b08ec5243a42548fd8cb5086e3b9c8ca91051d1d3b1694a8b59223244d4674921b195e3b1475c8ac50bfa39246ec859f1b6646146e18b671b553b1676291fa96e32c7467c886716e23a748328ba523f60a5c1c490031b5629fc87792391b852f2e5ff802b179619b47c24db397fe) (q (ReplayFast.packedGroup 3 0x33d46bf905d001636d482f9029220e318a5c8d1351d722b142fe8b0722b63a3458c929517221b241118abf2172351c58e91811b7644941c98d2322ca2fec6d58dad19d63a847eb927f1cf61ccc7fc8bf10cf24012659d295163232cc11187232179371e6e391351d722b142fe8a3d160e39246ec90b91a8e2cfc7e38ea31ade41b482e900923f52c1e5838ce2a17344d475c8ac52172439485c91931b8d43968ad8e8d226a43947739295163232cc11187232179439694a8b191966439459192951632088c89a8d7d24123f148d891650646465c6178b1d1a6a33d41598355199e3d8c637920696474a5458c8223226a) (ReplayFast.packedGroup 1 0x58c8c4d226a2c1c6598ee6960f2c1c89a8eb9158a371c8ad8e8d177242e46a38b191a364a546a28b211722)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x6000000002000040180005000000000000480000020000400400400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x6000000002000040180005000000000000480000020000400400400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have b78 : plus l z d 78 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 78 = true ↔ _s 13 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 13 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j12.mp) (eq.mp a))
  have b79 : plus l z d 79 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 79 = true ↔ _s 14 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 14 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j14.mp) (eq.mp a))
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
  exact peel_all [8,34,46,58,77,103,106,156,158,175,176,186,205,241,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b23,b29,b38,b51,b53,b78,b79,b87,b88,b93,b102,b120,b121]) rfl
