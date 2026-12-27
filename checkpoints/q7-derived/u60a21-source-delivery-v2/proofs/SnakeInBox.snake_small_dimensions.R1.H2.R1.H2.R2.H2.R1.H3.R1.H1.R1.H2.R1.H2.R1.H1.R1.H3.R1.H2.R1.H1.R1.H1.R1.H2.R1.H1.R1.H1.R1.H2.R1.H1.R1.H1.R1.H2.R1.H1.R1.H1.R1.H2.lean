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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 58384719)) (leaf 1228113899115955198964373258352)) (.fork (.fork (leaf 56122029) (leaf 812149115899509319876720754696)) (leaf 463241732871))) (.fork (.fork (.fork (leaf 601) (leaf 55237185)) (leaf 136904835801289)) (.fork (leaf 124805644050563) (leaf 110512261177481)))) (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 4391293)) (leaf 99509627953173)) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 56515293)) (leaf 56859399))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 67627817787491)) (leaf 4596271)) (.fork (leaf 140204578824383) (leaf 792339658304644129070137147424))))) (.fork (.fork (.fork (.fork (.fork (leaf 56630687883271) (leaf 4571565)) (leaf 132507192074449)) (.fork (.fork (leaf 4489697) (leaf 4374849)) (leaf 141304224751809))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 4292897)) (leaf 752720740753933180650568089616)) (.fork (leaf 4588027) (leaf 44025258081)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 16084238292916330507)) (leaf 4588031)) (.fork (.fork (leaf 99515801968661) (leaf 4407779)) (leaf 681))) (.fork (.fork (.fork (leaf 112707257344075) (leaf 99509359386645)) (leaf 132506789159081)) (.fork (leaf 55530505150469) (leaf 1242968575345848894931856703606))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 19 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(monoC true 23 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [43, 51, 3] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 24 [23, 20, 32, 8, 56, 88] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 54, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 4342021)) (leaf 72019286728707)) (.fork (.fork (leaf 970605443289473469417939566600) (leaf 66524279119897)) (leaf 56630151028807))) (.fork (.fork (.fork (leaf 4522401) (leaf 45099130993)) (leaf 51944013910)) (.fork (leaf 4588017) (leaf 133)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 138004750229731)) (leaf 98)) (.fork (.fork (leaf 4522423) (leaf 106115288703129)) (leaf 14844413698051))) (.fork (.fork (.fork (leaf 48934106603593) (leaf 58219437)) (leaf 4325755)) (.fork (leaf 4538827) (leaf 4334095))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 123709622395033)) (leaf 53331750395977)) (.fork (.fork (leaf 42334217707533) (leaf 110512261243017)) (leaf 4325657))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 123709085556937)) (leaf 66526426882133)) (.fork (leaf 4292913) (leaf 4522489)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 881482221023039860632889884708)) (leaf 4587989)) (.fork (leaf 14844279480323) (leaf 99513654485043))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 48934106112023)) (leaf 1084509830362490931463398277174)) (.fork (leaf 473846227747) (leaf 4538829))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 23 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 116008879808643)) (leaf 132507057627309)) (.fork (.fork (leaf 139105067245789) (leaf 53331750412305)) (leaf 132505178595473))) (.fork (.fork (.fork (leaf 16404050496141025379) (leaf 57072417)) (leaf 114912724066449)) (.fork (leaf 53823291506) (leaf 80823165411331)))) (.fork (.fork (.fork (.fork (leaf 112706183602189) (leaf 53332555735117)) (leaf 129208120270947)) (.fork (.fork (leaf 44535388905489) (leaf 127005338427527)) (leaf 58384727))) (.fork (.fork (.fork (leaf 4325695) (leaf 461630923525)) (leaf 4391251)) (.fork (leaf 53959077) (leaf 4440549))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522399) (leaf 1084492905179650891422031331382)) (leaf 1010224360840251973481320841240)) (.fork (.fork (leaf 4292909) (leaf 130304812884013)) (leaf 124801348558915))) (.fork (.fork (.fork (leaf 4563499) (leaf 123709622460617)) (leaf 124802288115811)) (.fork (leaf 121509793800269) (leaf 466194883345)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 57809787)) (leaf 87420906365063)) (.fork (leaf 58384725) (leaf 57731139051561))) (.fork (.fork (.fork (leaf 4342099) (leaf 55040553)) (leaf 140204444672231)) (.fork (leaf 48934106505241) (leaf 54628696190))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 57 49 113 (by decide) true) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(endC h 42 true (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 3 (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 33, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 108, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 679)) (leaf 4424165)) (.fork (.fork (leaf 107211712913411) (leaf 99509896421429)) (leaf 110510650499207))) (.fork (.fork (.fork (leaf 42817151055) (leaf 4522453)) (leaf 53330676293649)) (.fork (leaf 464449839883) (leaf 66526963769431)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 53331750363153)) (leaf 134705812644067)) (.fork (.fork (leaf 106113677861009) (leaf 585)) (leaf 467805692693))) (.fork (.fork (.fork (leaf 43756789853) (leaf 44535522664463)) (leaf 91819355463811)) (.fork (leaf 4497955) (leaf 950815326183454880137596502112))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 88520417992841)) (leaf 4505993)) (.fork (.fork (leaf 21441483431939) (leaf 141303419248833)) (leaf 827006209390692394298373619726))) (.fork (.fork (.fork (leaf 435992208065) (leaf 454113813233)) (leaf 653)) (.fork (leaf 105015642808479) (leaf 470624609051)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 119311441764563)) (leaf 114912455172233)) (.fork (leaf 141304358969569) (leaf 4374825))) (.fork (.fork (.fork (leaf 134702591025205) (leaf 112707257475149)) (leaf 67626341195803)) (.fork (leaf 4391263) (leaf 4505987))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 4473299)) (leaf 123709622493385)) (.fork (.fork (leaf 35738356211743) (leaf 4366867)) (leaf 792339655980340863884071403552))) (.fork (.fork (.fork (leaf 467537224469) (leaf 139103322218709)) (leaf 46843117578)) (.fork (leaf 4489725) (leaf 1228113899115955196763739390064)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 4440541)) (leaf 4587977)) (.fork (.fork (leaf 70927023349823) (leaf 1188490447982663666200514658400)) (leaf 990414902064898750246649135120))) (.fork (.fork (.fork (leaf 4456857) (leaf 141304224686305)) (leaf 42336097181701)) (.fork (leaf 132506789388457) (leaf 58384657))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 118210990497927)) (leaf 141304358772929)) (.fork (.fork (leaf 58384665) (leaf 132506252353737)) (leaf 4506089))) (.fork (.fork (.fork (leaf 56679153) (leaf 4374835)) (leaf 4473241)) (.fork (leaf 118208171548823) (leaf 134702322573365)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 101717107974297)) (leaf 56171187)) (.fork (.fork (leaf 4292907) (leaf 4555257)) (leaf 66528440164439))) (.fork (.fork (.fork (leaf 129207851573347) (leaf 56875785)) (leaf 671)) (.fork (leaf 101716973494325) (leaf 141304358985967))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 11 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 22 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 85218258280459)) (leaf 134705007239381)) (.fork (.fork (leaf 57465681) (leaf 4440525)) (leaf 24740957888517))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 57990033)) (leaf 454248047345)) (.fork (leaf 136904298930329) (leaf 931005867666333557036501631032)))) (.fork (.fork (.fork (.fork (leaf 141303956250857) (leaf 124801482776643)) (leaf 688339999733990172990170652690)) (.fork (.fork (leaf 55528894341157) (leaf 53975463)) (leaf 53002939))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 4342041)) (leaf 452368769771)) (.fork (leaf 48856629288) (leaf 1064700371882249584611865968686))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 56695539)) (leaf 54494462076)) (.fork (.fork (leaf 92918464454791) (leaf 66528305913909)) (leaf 43488321625))) (.fork (.fork (.fork (leaf 55450203) (leaf 4358445)) (leaf 55958169)) (.fork (leaf 4260169) (leaf 64328208916533)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 1049828770395719859609753681960)) (leaf 1084509830362490931464203714614)) (.fork (leaf 112707257344069) (leaf 56711925))) (.fork (.fork (.fork (leaf 55531042021381) (leaf 5021876)) (leaf 53582199)) (.fork (leaf 66527500755017) (leaf 4440499))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 122] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 26 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 33, 113] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 27, 43, 75] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(incC true 2 4 1 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 54, 102] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 4407687)) (leaf 792339658304644129070137081888)) (.fork (.fork (leaf 118208171532423) (leaf 4555261)) (leaf 4407803))) (.fork (.fork (.fork (leaf 673) (leaf 1163730740281207899548793618518)) (leaf 4522491)) (.fork (leaf 128106594902153) (leaf 4571545)))) (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 70926620958809)) (leaf 137997233119347)) (.fork (.fork (leaf 141304358985951) (leaf 70926889590881)) (leaf 18144022437911))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 445120127705)) (leaf 841863303177095435342177665044)) (.fork (leaf 99517816021045) (leaf 41743278143))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 1138976170883411369896697168012)) (leaf 96217938911367)) (.fork (.fork (leaf 47834058006599) (leaf 135805726941411)) (leaf 4506063))) (.fork (.fork (.fork (leaf 4358521) (leaf 127008827564131)) (leaf 931005867666333555936184696888)) (.fork (leaf 57416523) (leaf 1193447346517305449837751713954)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 78624276406403)) (leaf 58006419)) (.fork (leaf 4522451) (leaf 140202699579551))) (.fork (.fork (.fork (leaf 122) (leaf 1049843277800703140339202981928)) (leaf 4473301)) (.fork (leaf 101716973658265) (leaf 4473271))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 107] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 70926621139033)) (leaf 615)) (.fork (.fork (leaf 56548065) (leaf 140203907735783)) (leaf 122606218076311))) (.fork (.fork (.fork (leaf 4506097) (leaf 66524279136309)) (leaf 39035280089091)) (.fork (leaf 4358441) (leaf 55990941)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 48934106603545)) (leaf 52822711)) (.fork (.fork (leaf 99509896388629) (leaf 56924943)) (leaf 698225385127853240133640929290))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 827006209981051255601953849414)) (leaf 4227333)) (.fork (leaf 4555177) (leaf 56335047))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 137997233135739)) (leaf 66528440279095)) (.fork (.fork (leaf 4227457) (leaf 51129505521691)) (leaf 38655893521))) (.fork (.fork (.fork (leaf 57285435) (leaf 92919001325703)) (leaf 134705544077493)) (.fork (leaf 4473335) (leaf 139104127590573)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 65427989127267)) (leaf 53332555767885)) (.fork (leaf 45636067449) (leaf 141304224768245))) (.fork (.fork (.fork (leaf 57056031) (leaf 53332287234073)) (leaf 4227357)) (.fork (leaf 970605443289509498214958530568) (leaf 140203907735759))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 44] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 4243797)) (leaf 57449295)) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 56302275)) (leaf 125909315919971))) (.fork (.fork (.fork (leaf 52828443) (leaf 40266702889)) (leaf 464315605771)) (.fork (leaf 4235779) (leaf 130305886822477)))) (.fork (.fork (.fork (.fork (leaf 55384659) (leaf 100615985504407)) (leaf 4497955)) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 140200551833759)) (leaf 54431396159491))) (.fork (.fork (.fork (leaf 4325659) (leaf 21442020302851)) (leaf 30238650343447)) (.fork (leaf 85214097530891) (leaf 732911281978507899821858521096))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 4465183)) (leaf 1064700371365736244199323451438)) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 54843921)) (leaf 119311441764553))) (.fork (.fork (.fork (leaf 4292893) (leaf 123705863954585)) (leaf 4342043)) (.fork (leaf 70927023825015) (leaf 56627600613383)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 55974555)) (leaf 70926620958785)) (.fork (.fork (leaf 127008828317795) (leaf 140204577906811)) (leaf 124805778268291))) (.fork (.fork (.fork (leaf 48453926946) (leaf 34636696870927)) (leaf 136901614280857)) (.fork (leaf 4506001) (leaf 476665144109))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩,(monoC true 26 8 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(monoC true 20 4 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 1 1 (by decide)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(incC true 22 44 5 (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 15 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 3, 51] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 141304358969585)) (leaf 138004481663099)) (.fork (.fork (leaf 4424177) (leaf 4456841)) (leaf 4522389))) (.fork (.fork (.fork (leaf 4506029) (leaf 140204444672215)) (leaf 131407277777123)) (.fork (leaf 53332555767837) (leaf 1188499817268455153417690808416)))) (.fork (.fork (.fork (.fork (leaf 16512136888808595571) (leaf 673482904471784551806394269704)) (leaf 4440531)) (.fork (.fork (leaf 4571529) (leaf 657)) (leaf 5021748))) (.fork (.fork (.fork (leaf 118211661586583) (leaf 140204578889967)) (leaf 4555235)) (.fork (leaf 30238247673863) (leaf 57252663))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 4342045)) (leaf 58186665)) (.fork (.fork (leaf 623) (leaf 713101823203226734181224775704)) (leaf 55827081))) (.fork (.fork (.fork (leaf 56630687899719) (leaf 72019286745091)) (leaf 85214231765019)) (.fork (leaf 76425118900227) (leaf 58384765)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 451026428647)) (leaf 693292364427837485998026178568)) (.fork (leaf 53008689) (leaf 4440451))) (.fork (.fork (.fork (leaf 4391269) (leaf 65427854876743)) (leaf 123710025162911)) (.fork (leaf 4424149) (leaf 827006209981051255601953849358))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 57 61 125 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 99, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 32, 48, 80] (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 134702322327605)) (leaf 4309265)) (.fork (.fork (leaf 69827243728991) (leaf 58039191)) (leaf 58384669))) (.fork (.fork (.fork (leaf 26940249612303) (leaf 66526963769429)) (leaf 58384685)) (.fork (leaf 641) (leaf 4276553)))) (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 648721082183211673325238550535)) (leaf 4210987)) (.fork (.fork (leaf 58203051) (leaf 53332287348761)) (leaf 4325717))) (.fork (.fork (.fork (leaf 4587983) (leaf 2163392811492445440261135065858036871672676356)) (leaf 1049843277800734667185996464168)) (.fork (leaf 4211023) (leaf 24740957921293))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325721) (leaf 66524816023605)) (leaf 124801482793059)) (.fork (.fork (leaf 4276503) (leaf 1158785629363652716749034913876)) (leaf 113811198828687))) (.fork (.fork (.fork (leaf 4260137) (leaf 87421577420827)) (leaf 1188499817268446144018875940960)) (.fork (leaf 1228113899115946189564484649072) (leaf 4243813)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 762606125262424593148619816980)) (leaf 1143928535060736335292688089166)) (.fork (leaf 140204578660475) (leaf 43085619283))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 137996964618331)) (leaf 74225826193411)) (.fork (leaf 48933703852101) (leaf 55810695))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(endC h 13 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 24] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72022508068867) (leaf 54155709)) (leaf 24740152582149)) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 18144022454287)) (leaf 35736342700049))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 55630449)) (leaf 822024830477183337389646970892)) (.fork (leaf 4325697) (leaf 4407751)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 127004935774343)) (leaf 139103322218701)) (.fork (.fork (leaf 68725718556701) (leaf 109410601984131)) (leaf 141304358969537))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 649)) (leaf 112707257376845)) (.fork (leaf 58384761) (leaf 812149115899473287231209766920))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 4309289)) (leaf 29140078370853)) (.fork (.fork (leaf 141304224751841) (leaf 119311441666201)) (leaf 123705863905425))) (.fork (.fork (.fork (leaf 114912723574861) (leaf 625)) (leaf 53942691)) (.fork (leaf 132505178595533) (leaf 89619526868995)))) (.fork (.fork (.fork (.fork (leaf 57731273482311) (leaf 688339999733990172990103502854)) (leaf 4530727)) (.fork (leaf 56187573) (leaf 58384695))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 57219891)) (leaf 136903762026697)) (.fork (leaf 35737953558581) (leaf 1134023806189564056888371396682))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [9, 33, 65] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(endC h 26 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(monoC true 25 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 124808731320451)) (leaf 1129071441495703231432567619656)) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 113810124972175)) (leaf 54680061))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 35736342749209)) (leaf 4588001)) (.fork (leaf 127007083520135) (leaf 141303956119745)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 53385567)) (leaf 464718308107)) (.fork (.fork (leaf 444985893593) (leaf 732911281978543932467369508872)) (leaf 4309291))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 53332287299657)) (leaf 990414901474535384244131266576)) (.fork (leaf 655) (leaf 4243757))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 48934106505287)) (leaf 68726792233005)) (.fork (.fork (leaf 130303739125805) (leaf 836910939368709853920291733522)) (leaf 673482905652448238364382052360))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 107212249784323)) (leaf 673482905652376172523805573128)) (.fork (leaf 110511187435657) (leaf 134702322065461)))) (.fork (.fork (.fork (.fork (leaf 66528440279127) (leaf 43891023967)) (leaf 45501833335)) (.fork (leaf 1247920940039705221736103870584) (leaf 4235779))) (.fork (.fork (.fork (leaf 450892194535) (leaf 46734412161093)) (leaf 54122937)) (.fork (leaf 138003407855771) (leaf 1124119076801887445271303995462))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(monoC true 4 2 (by decide))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨⟨(incC true 9 19 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(monoC true 8 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 460154348287)) (leaf 4210967)) (.fork (.fork (leaf 4325683) (leaf 57629541)) (leaf 767577834835439091427274276886))) (.fork (.fork (.fork (leaf 455724622579) (leaf 4489645)) (leaf 110512261111943)) (.fork (leaf 4374813) (leaf 4522487)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 123709085573325)) (leaf 57731273482279)) (.fork (.fork (leaf 827006209980988204657079271438) (leaf 473711993635)) (leaf 112705109794829))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 136904835915945)) (leaf 599)) (.fork (leaf 55073325) (leaf 26941055115281))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 4292929)) (leaf 668530540958600925356459376646)) (.fork (.fork (leaf 53330676293661) (leaf 57432909)) (leaf 85221614641283))) (.fork (.fork (.fork (leaf 42145980485) (leaf 43435608825863)) (leaf 101717107974313)) (.fork (leaf 56482521) (leaf 1228113899115955198964373520496)))) (.fork (.fork (.fork (.fork (leaf 53332555800661) (leaf 841863304062557166928214507588)) (leaf 35737953542169)) (.fork (leaf 4374789) (leaf 47245819920))) (.fork (.fork (.fork (leaf 4538769) (leaf 53025075)) (leaf 106113677910169)) (.fork (leaf 100615985488007) (leaf 38521659407))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 112706183602245)) (leaf 54532587)) (.fork (.fork (leaf 31339772813353) (leaf 693292363247137775041065943048)) (leaf 4268551))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 136904835670185)) (leaf 4358525)) (.fork (leaf 123709890896077) (leaf 4227345)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 136904298930391)) (leaf 128104447402121)) (.fork (.fork (leaf 132506789404841) (leaf 136904835899561)) (leaf 117110136316053))) (.fork (.fork (.fork (leaf 476933612333) (leaf 53331750395921)) (leaf 95115071070253)) (.fork (leaf 101716972740661) (leaf 53188935))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342089) (leaf 123708011454623)) (leaf 4407759)) (.fork (.fork (leaf 4473237) (leaf 455321920243)) (leaf 476799378221))) (.fork (.fork (.fork (leaf 58384681) (leaf 4538849)) (leaf 58383297)) (.fork (leaf 4506031) (leaf 451160662759)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 466060649233)) (leaf 4555181)) (.fork (leaf 117111747322053) (leaf 69827109511255))) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 72018481422339)) (leaf 57731273269289)) (.fork (leaf 665) (leaf 440556167885))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩,(monoC true 10 6 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)) (by decide +kernel)),(incC true 16 32 4 (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70927023824959) (leaf 475188568873)) (leaf 35736342732817)) (.fork (.fork (leaf 7194383321030331514884) (leaf 29139004465157)) (leaf 39033669476355))) (.fork (.fork (.fork (leaf 470893077275) (leaf 970595771292620742025836265480)) (leaf 851768033450251791294591041608)) (.fork (leaf 137997098901619) (leaf 106115288703145)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 85214097530899)) (leaf 4309253)) (.fork (.fork (leaf 140203907735727) (leaf 4489665)) (leaf 460288582399))) (.fork (.fork (.fork (leaf 4571523) (leaf 123708011454617)) (leaf 70926889394241)) (.fork (leaf 4243835) (leaf 54319569))))) (.fork (.fork (.fork (.fork (.fork (leaf 65427854876711) (leaf 4555259)) (leaf 57645927)) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 4309321)) (leaf 4538755))) (.fork (.fork (.fork (leaf 4407727) (leaf 53328528744465)) (leaf 473443525411)) (.fork (leaf 58399683) (leaf 4342033)))) (.fork (.fork (.fork (.fork (leaf 99516876496949) (leaf 4588003)) (leaf 955748349207967563039883952259)) (.fork (leaf 1143928535577249675705230868558) (leaf 100615582834823))) (.fork (.fork (.fork (leaf 66526426882073) (leaf 4473303)) (leaf 139104127393965)) (.fork (leaf 121509793341517) (leaf 54893079))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 60, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(incC true 19 38 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(incC true 28 56 7 (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 70, 38] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 226)) (leaf 4538783)) (.fork (.fork (leaf 136901614280873) (leaf 1010224360840251973481320742936)) (leaf 14844816416771))) (.fork (.fork (.fork (leaf 109412615250051) (leaf 53332690001999)) (leaf 120407194820635)) (.fork (leaf 58022805) (leaf 53401953)))) (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 56629748359175)) (leaf 1168690358493065901385463300184)) (.fork (.fork (leaf 461496689413) (leaf 4260113)) (leaf 1109271653573446052925511303232))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 105014032031887)) (leaf 56892171)) (.fork (leaf 70927023611969) (leaf 4456929))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 846815668756404478836625522758)) (leaf 122606352326811)) (.fork (.fork (leaf 54663675) (leaf 125909316690019)) (leaf 35737416605713))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 4489713)) (leaf 123709622509769)) (.fork (leaf 1158785629363652716749034520660) (leaf 35738221977645)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 132506789388489)) (leaf 123710025179351)) (.fork (.fork (leaf 48051224604) (leaf 4456849)) (leaf 96217938927759))) (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 4563499)) (leaf 56138415)) (.fork (leaf 4473315) (leaf 125906229502117))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(monoC true 4 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 51, 3] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100, 124, 76, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 48933972287513)) (leaf 103915460059181)) (.fork (.fork (leaf 53565813) (leaf 140202699514015)) (leaf 4506085))) (.fork (.fork (.fork (leaf 475054334761) (leaf 443375084243)) (leaf 47833655336967)) (.fork (leaf 57613155) (leaf 70922862583841)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 4522393)) (leaf 95111849811981)) (.fork (.fork (leaf 647) (leaf 871577492225609516479219892256)) (leaf 69825498701855))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 53332287348821)) (leaf 4596271)) (.fork (leaf 56908557) (leaf 87421577519247))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 4407683)) (leaf 99517413531813)) (.fork (.fork (leaf 866625127531762202371785605150) (leaf 437468783299)) (leaf 15976151900248694787))) (.fork (.fork (.fork (leaf 51809779796) (leaf 4325753)) (leaf 140204578889919)) (.fork (leaf 123709622509721) (leaf 4456873)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 990405230067978467210733617168)) (leaf 69827243532351)) (.fork (leaf 1079557465668652625655670014100) (leaf 136903761928345))) (.fork (.fork (.fork (leaf 4571585) (leaf 125908377215173)) (leaf 31339772813337)) (.fork (leaf 1059748007188411278803332268172) (leaf 66528440148023))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 29 59 8 (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39, 63, 15, 111] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 452637237995)) (leaf 56531679)) (.fork (.fork (leaf 4440533) (leaf 124806046703747)) (leaf 4301323))) (.fork (.fork (.fork (leaf 460020114175) (leaf 4243717)) (leaf 4391289)) (.fork (leaf 55761537) (leaf 18143888236557)))) (.fork (.fork (.fork (.fork (leaf 141303419363561) (leaf 1025081454921766890906921844766)) (leaf 54876693)) (.fork (.fork (leaf 100617059377319) (leaf 7129)) (leaf 172))) (.fork (.fork (.fork (leaf 54352341) (leaf 140200686117047)) (leaf 4456953)) (.fork (leaf 56628540153895) (leaf 55417431))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 42951385169)) (leaf 139100905971885)) (.fork (.fork (leaf 4243837) (leaf 141304224768237)) (leaf 4211007))) (.fork (.fork (.fork (leaf 54696447) (leaf 16516702610843853027)) (leaf 4358463)) (.fork (leaf 68727597867061) (leaf 4456897)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 39058595863)) (leaf 443509318355)) (.fork (leaf 44) (leaf 55777923))) (.fork (.fork (.fork (leaf 4424185) (leaf 4358443)) (leaf 473980461859)) (.fork (leaf 4432411) (leaf 132506789404873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩,(monoC true 21 7 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 17 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (Higher.Glued.phaseV h.ord t d 113 117 125 (by decide) false) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 96216999387271)) (leaf 55401045)) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 4465183)) (leaf 435857973953))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 53286355050)) (leaf 67627683438675)) (.fork (leaf 29138736029701) (leaf 140204578693311)))) (.fork (.fork (.fork (.fork (leaf 787387293610796814962434359326) (leaf 4456951)) (leaf 98416693764227)) (.fork (.fork (leaf 57662313) (leaf 138003542139035)) (leaf 66526963769417))) (.fork (.fork (.fork (leaf 4407775) (leaf 4571575)) (leaf 18144022437905)) (.fork (leaf 4424105) (leaf 120406925860891))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 54712833)) (leaf 53778831)) (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 99517815234611)) (leaf 136905641074869))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 42334217674757)) (leaf 111610833232003)) (.fork (leaf 1188499817268455153417153937504) (leaf 136904298930389)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 4358523)) (leaf 439079592649)) (.fork (leaf 4407767) (leaf 132505178579089))) (.fork (.fork (.fork (leaf 40132468775) (leaf 88521357615247)) (leaf 4358451)) (.fork (leaf 635) (leaf 17044242358287))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩,(monoC true 15 4 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(monoC true 11 6 (by decide))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 70926889607277)) (leaf 80823433846787)) (.fork (.fork (leaf 44535523156041) (leaf 46173003905)) (leaf 4522465))) (.fork (.fork (.fork (leaf 4276485) (leaf 52642485)) (leaf 4260161)) (.fork (leaf 693292364427837485998026178580) (leaf 470356140827)))) (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 92919001391241)) (leaf 132507192058031)) (.fork (.fork (leaf 113811198697607) (leaf 54499815)) (leaf 55024167))) (.fork (.fork (.fork (leaf 56367819) (leaf 16084304263614980227)) (leaf 129207851311203)) (.fork (leaf 136901614297269) (leaf 95119232573485))))) (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 66527500738633)) (leaf 35737416605737)) (.fork (.fork (leaf 72022507954179) (leaf 137997098901595)) (leaf 56351433))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 119311307448473)) (leaf 461765157637)) (.fork (leaf 631) (leaf 39192829977)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 70925010280481)) (leaf 4260193)) (.fork (.fork (leaf 137997233119323) (leaf 4473257)) (leaf 4522493))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 1109271653573455062323789299776)) (leaf 69823350956087)) (.fork (leaf 593) (leaf 4260121))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(incC true 26 52 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(monoC true 13 3 (by decide))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 64, 16] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 1208304440340565946931072008296)) (leaf 940910596906454227163330347068)) (.fork (.fork (leaf 67626206978075) (leaf 69827109511223)) (leaf 41877512257))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 76424849481731)) (leaf 629)) (.fork (leaf 4432411) (leaf 62128917192721)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 1188499817268455151218130681952)) (leaf 124808194449539)) (.fork (.fork (leaf 4587981) (leaf 4309327)) (leaf 18143888220177))) (.fork (.fork (.fork (leaf 55941783) (leaf 15971647750865510403)) (leaf 103915996749877)) (.fork (leaf 46734143692805) (leaf 141304224751857))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 29139004497941)) (leaf 457066963705)) (.fork (.fork (leaf 53205321) (leaf 1228113899115955198962762645616)) (leaf 1183547452611514839356069757022))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 4292989)) (leaf 4210959)) (.fork (leaf 138004481728715) (leaf 4391245)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 26)) (leaf 639)) (.fork (leaf 57105189) (leaf 46732801155093))) (.fork (.fork (.fork (leaf 4506083) (leaf 34638307581975)) (leaf 4456945)) (.fork (leaf 52883652708) (leaf 51132995575837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 18 4 (by decide)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 127, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 11] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 432904823479)) (leaf 4424161)) (.fork (.fork (leaf 55614063) (leaf 135804250415303)) (leaf 4309293))) (.fork (.fork (.fork (leaf 54139323) (leaf 16408554645524209763)) (leaf 1158785629363639204299945443412)) (.fork (leaf 439213826761) (leaf 56498907)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 141303956250849)) (leaf 1247920940039705215139034103928)) (.fork (.fork (leaf 4276505) (leaf 85218258296859)) (leaf 125907840344261))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 4538831)) (leaf 139105067163771)) (.fork (leaf 583) (leaf 84122371432583))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 4555249)) (leaf 54303183)) (.fork (.fork (leaf 4473317) (leaf 118207768879239)) (leaf 96218610196615))) (.fork (.fork (.fork (leaf 136905775456473) (leaf 46574649350)) (leaf 4407799)) (.fork (leaf 4210951) (leaf 4424081)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 51132727140421)) (leaf 107211175518211)) (.fork (leaf 70926889607261) (leaf 53746059))) (.fork (.fork (.fork (leaf 4571561) (leaf 58384737)) (leaf 69827243728959)) (.fork (leaf 871577492225609516479488393248) (leaf 43354087511))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 123] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (Higher.Glued.phaseV h.ord t d 57 49 113 (by decide) false) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 108] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 33, 65, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709890961621) (leaf 4571553)) (leaf 434515632827)) (.fork (.fork (leaf 4374801) (leaf 464584073995)) (leaf 57269049))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 140202833862863)) (leaf 4456879)) (.fork (leaf 123709085556881) (leaf 4309263)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 140204578824415)) (leaf 57088803)) (.fork (.fork (leaf 4530727) (leaf 47832447000599)) (leaf 1010224360840251973481186525208))) (.fork (.fork (.fork (leaf 99513654485029) (leaf 139104664461493)) (leaf 53332287332425)) (.fork (leaf 140204713140347) (leaf 5014111))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 72019286777859)) (leaf 827006209981051255601953816590)) (.fork (.fork (leaf 4210971) (leaf 1129071441495734758279226654792)) (leaf 99513654550581))) (.fork (.fork (.fork (leaf 39034206347267) (leaf 53221707)) (leaf 1030033819615609697566438064160)) (.fork (leaf 100617059360903) (leaf 463107498759)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 50064736314)) (leaf 136904298930377)) (.fork (leaf 443643552467) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 643768717489364360317315907589) (leaf 141304358904033)) (leaf 1129071441495734758279361364040)) (.fork (leaf 437603017411) (leaf 47782756376))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)) (by decide +kernel))⟩,(incC true 2 4 3 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 58, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 140204578791547)) (leaf 4342105)) (.fork (.fork (leaf 44964896879) (leaf 106115557138605)) (leaf 46440415236))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 4374837)) (leaf 45631544647683)) (.fork (leaf 53332690018391) (leaf 66528306044981)))) (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 42280214599)) (leaf 52229017165851)) (.fork (.fork (leaf 106115691372719) (leaf 1105924)) (leaf 127008828055651))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 851768033450251791294591041560)) (leaf 1109271653573455062324326301760)) (.fork (leaf 16079734143533146123) (leaf 4260217))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 693292364427837482149534138376)) (leaf 66526426767385)) (.fork (.fork (leaf 4276601) (leaf 737863646672391243276268879882)) (leaf 812149115899509319876720771140))) (.fork (.fork (.fork (leaf 16512198461460668643) (leaf 67626072694811)) (leaf 138004616012003)) (.fork (leaf 52212482138) (leaf 57826173)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 4260111)) (leaf 57730333810761)) (.fork (.fork (leaf 990414902064898750246514917392) (leaf 841863304062557166928214392852)) (leaf 475322802985))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 112706183602251)) (leaf 871577492225609516479488393296)) (.fork (leaf 55204413) (leaf 96218744414351))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 60, 12, 108] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 113 117 125 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 52] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(monoC true 14 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 136905775325399)) (leaf 4227373)) (.fork (.fork (leaf 88521357598865) (leaf 53762445)) (leaf 55433817))) (.fork (.fork (.fork (leaf 4538837) (leaf 4489633)) (leaf 87421443301511)) (.fork (leaf 99509359501333) (leaf 54483429)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 140200686117023)) (leaf 70926889607285)) (.fork (.fork (leaf 53795217) (leaf 33538661785629)) (leaf 139103053717709))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 70927023808609)) (leaf 4571537)) (.fork (leaf 4424129) (leaf 12645390409731))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 4424137)) (leaf 4301323)) (.fork (.fork (leaf 767577834835412069279418597398) (leaf 112713163448397)) (leaf 668530539777937239348428750854))) (.fork (.fork (.fork (leaf 4588005) (leaf 4440571)) (leaf 136905372803301)) (.fork (leaf 18143888236565) (leaf 70925010083873)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 4473337)) (leaf 127008023060679)) (.fork (leaf 53330676293663) (leaf 4473289))) (.fork (.fork (.fork (leaf 49796268086) (leaf 4440501)) (leaf 970605442699177659059233914888)) (.fork (leaf 69827243729007) (leaf 139104933028021))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(monoC true 15 6 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 6 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 23, 71] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 69825498701903)) (leaf 80814775779332)) (.fork (.fork (leaf 66527500754985) (leaf 4268551)) (leaf 72018749874179))) (.fork (.fork (.fork (leaf 4227425) (leaf 4522495)) (leaf 72022507970563)) (.fork (leaf 31339638497305) (leaf 138004481728683)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 4489647)) (leaf 132505178546321)) (.fork (.fork (leaf 131403384971431) (leaf 1262776220732490710621275799678)) (leaf 742796666782183246296282071052))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 123709622460577)) (leaf 250)) (.fork (leaf 473577759523) (leaf 4555189))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 119310501748873)) (leaf 5014110)) (.fork (.fork (leaf 51407077454) (leaf 70927023824991)) (leaf 54335955))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 14844950634499)) (leaf 445254361817)) (.fork (leaf 4407711) (leaf 55530236715013)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 4473305)) (leaf 53331750412361)) (.fork (leaf 95115071037453) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 58384741) (leaf 1247920940039705221737177874552)) (leaf 4440493)) (.fork (leaf 136905372803273) (leaf 668530540958600925356526526474))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩,(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 119] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [108, 104, 80] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 100, 108] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 15, 23, 39, 71] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 1143923699357457876775989264462)) (leaf 4522421)) (.fork (.fork (leaf 130307497500845) (leaf 4506057)) (leaf 121510062301261))) (.fork (.fork (.fork (leaf 53598585) (leaf 43431850270727)) (leaf 122608365592731)) (.fork (leaf 129207986053219) (leaf 136904835899593)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 478275953455)) (leaf 965653078595662189055595044870)) (.fork (.fork (leaf 575) (leaf 112705378295877)) (leaf 4456919))) (.fork (.fork (.fork (leaf 53926305) (leaf 85221748859011)) (leaf 467402990357)) (.fork (leaf 130) (leaf 1010224359954776731096469012504))))) (.fork (.fork (.fork (.fork (.fork (leaf 4391253) (leaf 132506252353741)) (leaf 4506061)) (.fork (.fork (leaf 123709622509781) (leaf 89619258433539)) (leaf 68725718491165))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 767577834835439091427274276902)) (leaf 53332689952847)) (.fork (leaf 931005867408065628105368862776) (leaf 1129071441200555326253214793800)))) (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 124807791796355)) (leaf 123705863954577)) (.fork (leaf 4325729) (leaf 72022508003331))) (.fork (.fork (.fork (leaf 112706183635021) (leaf 1064700371882249584611597336622)) (leaf 89620063739907)) (.fork (leaf 123710025162959) (leaf 112705109844037))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(incC true 24 49 6 (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 33, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 50467438656)) (leaf 4391241)) (.fork (.fork (leaf 4424109) (leaf 443777786579)) (leaf 732911280207620468745741565960))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 112705378295821)) (leaf 4276521)) (.fork (leaf 66527500738601) (leaf 757673105447744466510940487698)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 67627683438643)) (leaf 46732801122309)) (.fork (.fork (leaf 4489679) (leaf 931005867666333557036501762104)) (leaf 1247920940039705221737177612408))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 4555241)) (leaf 55056939)) (.fork (leaf 112711552868493) (leaf 4227453))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 455858856691)) (leaf 812149115899509316028228730888)) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 58384705)) (leaf 106115691372703))) (.fork (.fork (.fork (leaf 4227393) (leaf 4243741)) (leaf 140200686117039)) (.fork (leaf 437334549187) (leaf 91818415939715)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 30239321546759)) (leaf 69823350956063)) (.fork (leaf 1049843277800734667185862017064) (leaf 693292364427729395758477246472))) (.fork (.fork (.fork (leaf 4374827) (leaf 990414902064898750246649167888)) (leaf 53331750412365)) (.fork (leaf 57039645) (leaf 66527500509225))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 4292961)) (leaf 56631493189671)) (.fork (.fork (leaf 123709622493337) (leaf 53332555702301)) (leaf 1178595087991454503742496538716))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 1257824460501553204927940493436)) (leaf 436126442177)) (.fork (leaf 4456905) (leaf 478410187567)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 931005867666333557035696324664)) (leaf 44535388905541)) (.fork (.fork (leaf 136905641205941) (leaf 103916265447477)) (leaf 88521357615255))) (.fork (.fork (.fork (leaf 70925010280529) (leaf 457335431929)) (leaf 123709890928845)) (.fork (leaf 935920755438411884356153589818) (leaf 4587991))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 127008962797667)) (leaf 645)) (.fork (.fork (leaf 105014032031895) (leaf 4571567)) (leaf 440690401997))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 4555237)) (leaf 53332287299617)) (.fork (leaf 53331750035473) (leaf 4571551)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 139105067032699)) (leaf 140202833862815)) (.fork (leaf 66526426865689) (leaf 4358465))) (.fork (.fork (.fork (leaf 55220799) (leaf 35736342732825)) (leaf 470758843163)) (.fork (leaf 455456154355) (leaf 99513654517813))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 14 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131404458746023) (leaf 467671458581)) (leaf 732911281978543928618877485064)) (.fork (.fork (leaf 140202833862871) (leaf 643)) (leaf 4325655))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 56154801)) (leaf 121510330736837)) (.fork (leaf 69827109511271) (leaf 140200551833775)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 4374811)) (leaf 58384717)) (.fork (.fork (leaf 457201197817) (leaf 4342031)) (leaf 452771472107))) (.fork (.fork (.fork (leaf 131404458746027) (leaf 127005338443943)) (leaf 1153833264669796396540917596242)) (.fork (leaf 83022322917507) (leaf 53328528777233))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 57596769)) (leaf 70926621122649)) (.fork (.fork (leaf 453979579121) (leaf 633)) (leaf 141304358985919))) (.fork (.fork (.fork (leaf 4489723) (leaf 4227369)) (leaf 4399639)) (.fork (leaf 141303956250817) (leaf 139105066262651)))) (.fork (.fork (.fork (.fork (leaf 125909316427875) (leaf 1109252612881106658073752371264)) (leaf 4440573)) (.fork (leaf 50601672770) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 4587987)) (leaf 455590388467)) (.fork (leaf 141302345244833) (leaf 29140078338053))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 119] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨⟨(incC true 17 35 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 4 (by decide)) (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 119] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(monoC true 27 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 5 (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 4210947)) (leaf 114912724033613)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 47380054034)) (leaf 1064700371882249584611865968782))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 438945358537)) (leaf 141304224555201)) (.fork (leaf 58384693) (leaf 871577492225609515379708264480)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 119311441666247)) (leaf 66526426865737)) (.fork (.fork (leaf 464852542219) (leaf 55531042086981)) (leaf 4342113))) (.fork (.fork (.fork (leaf 4440523) (leaf 577)) (leaf 85218258313243)) (.fork (leaf 4555201) (leaf 4456911))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 1158785629216065251710269030484)) (leaf 68725718556749)) (.fork (.fork (leaf 4473321) (leaf 132507057823917)) (leaf 132507191861423))) (.fork (.fork (.fork (leaf 851768032564776548909739212824) (leaf 130306155323469)) (leaf 99513654485013)) (.fork (leaf 53332287348809) (leaf 734096635537178628)))) (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 85222151577731)) (leaf 4325661)) (.fork (leaf 44535523123217) (leaf 42414448713))) (.fork (.fork (.fork (leaf 136905372803241) (leaf 16516641038191779955)) (leaf 87421577486363)) (.fork (leaf 68727329169461) (leaf 132506252353681))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 22 44 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 57 61 125 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11ac03f4c87990e04da659c84f16ba0b7a658cc7d11160f6447186bb195f004c655c3b10a9131c66388c6d152600cc2e9830306220a540ce872f18ed31ee6478575144e03242f48a6318f532b660f89330dd2160c65485ef08fa32b46368a9318e2305414a819d19361cbc1a38c77091a0c441d185d3056604f40bc8caa995b0c0c1f08b5b062132ae3588ca09953305431d8ca2994f0a8c3ed8c03180e2462652c63b182e328e40f8ca196ae0faa64fcad315b22b7456f877e993731b45498b8116fa0a540ce872f18e9327658c8c9d162a326c1614c9d97a228fa64dc3910fba17a45318bd304d6320264cc9bf0cf20b1a640c9ed19022b34567895b0a12023425c4c8198d6242c082881b011a256c56a8508992f323c64b8575144e17a40648c80992f323c2ba80c916260b0a64ac6db191f088c649c88d04d627b46488c93159e2b546474c9399260b943ce888d069e09ac51f808d174e1422649c1050972242c6358acd12b62e7c5d08509147e1aa41a7879c99232b4456b8c8f950e31ac4ad8c8d9036242a645c30307c211f2644cad315b21dfc0e24c8788e60e4408d87bd1516183407089d101f623ea642cad315b22a1c635895b00ce242c40d8c8388761422640cc7b17a6298c284826b011931f64f48c7c98ff1a9463ec7bb08ad31ee5e882c3162228fa63cc46916f21f4263bcb7b16fe31d62348c430fa131ce1888b7b126631142344c71942a31be4d08c6d95260df2635c7210c0d31a6399859698cf0e042cb4c659176165a631c5630b2d31860d1859698bf26942cb4c5d8cbe165a62dc2990b2d31663e4859698af08442cb4c558072165a629ca530b2d314637c8596989f093c2cb4c4d8b2e10940ec4c4b8b2e0b540ec4c498b2e201c0ec4c478b2e23bc0ec4c458b2e166c0ec4c438b2e0eec0ec4c418bfa1a4a61fc2370d2530f63bc8692987710443494c3980be1a4a61bca7f0d2530d640187170b2d30ce401836b0b2d30c640188a10b2d30be40185470b2d30b60218802985729644014c298a4a200a613c4b11005309607b880298471d644014c219006162c2504c1f900607242504c1d90061a1c2504c1b90060b142504c19900612442504c179006037c2504c159006290c2504c1390060cdc2504c11900621bc2504c0f8b2e07d40754c0d8b2e0f340754c0b8b2e006c0754c098b2e2acc0754c07900620341db4c05900612ac1db4c03900603cc1db4c01900623dc1db4bff940e1a4a5fec3e30d252fee349803705a52fe63498a5105a52fde349824d05a52fd6349878b05a52fce349842305a52fc61db80b710052fbe1db8a1310052fb61db86c510052fae1db830110052fa629b80ea97cf05dc0754be5930603aa5f1c63901d52f8613780ea97bf1e8c0754bdd888603aa5edc09501d52f664f980ea97af1abc0754bd581d6140c4754bd381d625544754bd181d617fc4754bcf81d620441db4bcd81d612cc1db4bcb81d603e41db4bc981d623fc1db4bc7871e1a4a5e2c3b70ae603aa5e1c3b7036a03aa5e0c3b7136e03aa5dfc3b70cda03aa5dec103076d2eee2d883b697732ad41db4bb78e9e0eda5dac39f076d2ece46c83b697630edc0a18000975f0edc4a68000975b0edc2fb800097570edc118800097530edc3ba8000974f0edc2058000974b0edc02d800097470edc53b800097430edc3888000973f0edc1b28000973b138c0ec4b9b8bb607625ccc21503b12e5e1f381d8972b00f40ec4b9394ae07625c8c34503b12e3e16d81d8971b202c0ec4b8b894e07625c4c1d9158a165a5c3c1d90ebe165a5c2c3af03b12e0e0ec89d50b2d2e060ec82cb0b2d2dfe0ec84990b2d2df60ec8a4b0b2d2dee0ec833d0b2d2de60ec88790b2d2dde0ec888f09412dd60ec853309412dce0ec898109412dc622682d296df028c1694b6d885e12825b5c07d09412da64f284a096cf12b42504b6581ea12825b1c8f909412d86250895910052d7e250860510052d7625088a910052d6e250855110052d66250865110052d5e250845510052d560ec813f11d52d4e0ec894711d52d460ec85f111d52d3e0ec822b11d52d36250868500012d2e55382d29693190c1694b478f5a0b4a5a2c44b05a52d0e16980790d252d0634b82d2967f0b4c16b8692967b0b4c251869296770b4c2ce869296730b4c0ef8692966f0b4c0048692966b0b4c0718692966711d41694b31938a23aa597c7f311d52cb624388ea965703544754b29946a23aa593ca7911d52c9638988ea96470d9c4754b2191d61ecc0754b1f91d602840754b1d8d7223aa58dc8eb105203aa58cc8eb021e03aa58bc8eb0b7e03aa58ac8eb153603aa589c8eb070a03aa588c8eb117a03aa587c8eb0aca03aa586c8eb0a0e0002585c8eb02960002584c8eb12ae0002583c8eb0c060002582c16b05a52c0e4b982d2960318a41694aff84c20b4a57ec79505a52bee21a82d295f3000404388ea95ef000435088ea95eb000417088ea95e714e40004af182f60002577c98500012bb631e800095d709c40004ae98f4e0002573c00109b60eda572c00112560eda571c0010baa0eda570c20d00012b7e0008035076d2b7600086f7076d2b6e000887b076d2b660008517076d2b5e0008965076d2b560008617076d2b4e000824b076d2b460008421076d2b3e0008075076d2b3600089dd076d) (ReplayFast.packedGroup 6 0x31342348311126619743b884d9155a28b271fc4131c7d39ee51982131bad39e6462846a9c9b39343c84e778fa239d645b87c49ce72dcc5ba80049ce3035c737c151077139b66b78e1c9cd70ec43734e5596fe311c6258c4d08d21f4472a893298ef1574232865d116e31da734c4d918eb119432e88b718e9399e15d86ca9bf7346c6fd4e5d93c63972732c3b113f9363e6c783109cc7363c1884e6182c601fc2a5829f09921ce270fce1f0621397e2a584c89cbb346c63e88c31bf5396e42287829cb31ce47184e57857628da72acd8b0bde197423e84d90e8d394e3b887a49ca311f42f74dd99bb22742727cd43125d393642285ea990734646414e4b9b4e1d8a724c41b1c8f0f4c1794e4582a601b44cc4e4394762a02720cab918e30bac639c17918e631c41594e2d81822314716891e9c7f192c09684c91c7b1ce43ea4e259c4a195a71dc739082638e632584c89c6f37dc3734e358e720f5c7184e339946237401f4e31853e01fa637c3e118de02f2717c9c310b538b632589910992058c39c8e29053e0b7403f4e2b8b021c62714ca5518fe1bea713c7fd10e5389603688fb02a6204c2c784929c47124c0a9806c9c430f4c0be4e1f988e31342348c8b926631b464585ee9c3b2f3c6038c0d03c1386e08489c89c3332ac1204e1782fa0f4c1124e1593a2384e3de80e10c1a2a2a708c81f0b0531ce114813d18e611f2707c20f17f937ee0408a7b1bf61e42706c085078e382e3458e09948a090c393845b1b31381e543895a9c0b058c03f899108d6380e48f88c49c0316040ed4dff998e356c6788dfd951a2d9c3074dfb908a0cba6fccd670b1218843da4df78762250a6fac4f5027137265e38dc89be734640ea4df197922f345e78d2d10fe37be3cb8151024d37b61438deb91f6079c40988e49bc7378c566895b0972325c26987bd1516183407089d101f623ea6f4cb870855379e68d8c17182a0e9c3a9832b1466218c2eb8d0d177e2f0c5fe4de58b2a2edc1674b29831a2ca41424de398d6242c0828c9709a61ef4545860d01c2274407d88fa9bc3325451f4ddf8f7a23ec54580fb0c1a27440704ddd973e14226edc5e90fba0b0a6ecc0fb11f5375641982690cb62f1c68d83890de637540ea4da39b462b2a6ebcd7105ba252c68a81609bab0ee46e281ca9ba736f44a14dd19692354421e82849b9f0efc0a8895c9b9b36044c4867f14d5320e69e88e899232b6c6418c909b73358409d8db89b97196c4744dc98de6072a6e3cba5175632026e2c9c303d936be5e3833b1b8236bc4e74dc3978e13dc19d8dc11b5e0b1a6e0cbc7188212d419d88589b7f32fc59b8b051696185403981150466207465b4dbd87622b2a6ddc845145136e60c788de9b6f04e427a860a9b6b1d6c6d9c3d308b936c64e183be9b5f28a44228ac29b5b16042d34dab8de621626d4c32f1b4f21141094da58dce368e1d880129b430f1427a800c9b3f2b2c6cec3b11579366e51385e8992b298c1354d998b9a366449181b71929366663d81c504d6365e5d18ba91901328e31d8ca298e724cc6228c4918e6362c3e88b7916fe3652639c74709b20a5432e830307c231ca6cac469062231b46c9c30307c136466c587d09b1f0a5418183e108fa10142f78a2d12662ab46228d8d89b219742344d8b95261cba636cc6d033931be63780b8991f03246474c93927e324a6c4c7211329361e0588a0a9b0b1b0417c4d83906213326c0c119124135fe2e482069afb0f740174d7b954a1d026bcc38d119935de2b881b09aeb26d43344d7385461f6a6b8c46f018d35be50f86d49adb0c544294d6b89d604c26b4c3f3008d359e52f86fe9acb0d2c4434d638a5605b26b0c9750c55357e13287989abb10e40444d5b820224126acc5ad03e5355e1e580169aab2ac43a54d538736234a6a8c9bf0cf1353e15b87ec98fb15e463e4d4d837231f26a5c9bb18f935263398c7c9a8f0abc63e4d458fce31f26a1cc7d08a61a4a5ffcbff18f935062e28c7c9a7f080c63e4d3d87b231f269dc02b18f934e65508c7c9a6f1cf463e4d35871631f2699c8c918f934c62b68c7c9a5f06b463e4d2d85c631f263fcc7d102a31fa695cc7d01fa31fa694cc7d0b5631fa693cc7d03e231fa692cc7d079231fa691cc7d002a31fa690cc7d155e31fa68fcc7d0e9231fa68ecc7d073231fa68dcc7d0f861a4a68ccc7d08c61a4a68bc7210105345634e8c7c9a271c8449e4d118e42179a687c72107f1343639084fd076d342e3b48c7e9a130ffc63f4d07809a31fa682ca6918fd340e3838c7e9a030d4c63f4cff98fe00c41694b4b969631fa67ecc7f0e860b4a67dca2118fd33e636b8c7e99ef0c5c63f4cf590aa31fa679c4ed18fd33c60998c7e99df24e463f4ced8bc631fa675c21d18fd33a61fa8c7e99cf31f43a68c7e99cb31f41ce8c7e99c7235463f4ce198fe15fc63e4cdf98fe06ec63e4cdd98fe270463e4cdb98fe19ec63e4cd998fe0ae463e4cd798fe1fbc63e4cd598fa120463f4cd398fe034c63e4cd198fe28c463e4ccf98fe1b8463e4ccd98fe0c9c63e4ccb98fe29cc63e4cc998fe0aa41694cc798fe1f7c1694b33966631fa662cc7f058231f2661c48f18fd330606d8c7e997f28f463f4cbd8dd631fa65dc33318fd32e64358c7e996f1c840fd4cb58da615a42e187b90506247c0b188c51296)) (q (ReplayFast.packedGroup 6 0x28fa7b7ca8719013c6e5d88f1a990b32147b780eb13160eda7b7cf6f11d623040754f6f800226ac1db4c85990a3dbc0008663076d3dbe475838701d532160758187076d3cde56e8adf1e6e3212644cadd15be32227b6cd85059932466e3826b175e2eac3818a6312f6324451f4f6b974a3ccc64b8bb109a607127b4cd0505de15627b3cd610d0536ae6028c011b553d966b88c07180205046a4887e9ec720cc32d8f0e9d032d6c7404f0f9ab634646a88f0f11c53d866c08d510cfe02d40278f590d11398e34f83ac967f32ec59f8b3b198e33dc65b8913142e05546fe4d8b967e2cec0ae8073198e37f466a8cb69e632e0c5c08b7d1e613d1e6ae89769e6b361c3d84c8f991e0b0a726cd5505013d465af8cc719ae3d42791c1571e4639341aa4b639b0a15645b1872899472ec464f82df194604b45be8b810faa3cd46528f470fa2362c5ad8e629e6b3cd439c4f5f97da2fac0ff8d3f0b29382607d8e089ebb36146708cd5151d38766b788f11c393d6e5e38c3b0de6072c1aa8f599c5e07b27abc7b71a4a280a654cb5d19513d5653186329ea70cbc5dc4f5191c233540f28cb70abe0bb27a7ca170f1a2d02595c95f0a1e0c14233827b10da08fc0348b2b164a2c727a6c6130a1d3d2e287861310d93d266ae862c9e6f3cdc4bd4f47994a2d6c7704f4590d22a0270acc9d11f6385408d4f438f72247a7a0cb3304893cb667c8cf50752203c4b88f2c98df31bc1884f3f8e420882701c0c10f72380a794c6e90826192c26487390faa312c56c8ae305be04b40e286271bc61e4c2ef80c1118a247c3dc8a8114760d1c64e8f2911f53cf66b58c03180a0bf279dc4e519aa1b3a786cd5b1e1936ae61d8daa9e732c4c793811b0f7a2a2c30680e113a203ec47d4f3787f628fa654c63b09760e8c06c823903160bd40148665126a213c3ea82df0e7232a479ac4c90b06192c37484129e67041425c890b12b62b346354f319b1e3a5e7708d9099472ec460b8c9f19420b7c1d1812d0faa1ce4264864b08261ba42468583068e31346514c7798ee3a5a797c7a108293cb66cc8a8b0c1a03844e880fb11f53cae2ef825e98eb2d7c6ad8cc7151a055450b89130eaa32dc67088e0993713645a78b5316fa2e0464d8c750d8e0b4405e8d0503b93ca640982fb0b1e388e71186569773359c53d8bb90bf53c9e1c887dd058537f66ad8b331bf93c966ad8b33042e33e41224f239a361a6c0404f2197fe358446f4f1f980a300462086a710b1364e5c18c9b1b260c4278ec21b0c4d3c6e5d28de303893c665ff8d610276272a63cc07119ae22ba636cc4b188e0a546368d8b18f1385607d8e149e2f382c47d4f1589ea0f12789c2bd0f513c4657e86ab11493c3e6d188e89e1b222c6414f0b8936349c4eb4f039ac233f47814f09908e1a640944f079b0230ec15e809d14d53c166c08c3b057a27ec5354f03921a33cc3044f019a3223a46d18c989dff3bbc6d28c989b8b0efc6e28c989dfb35540944efb9aa21c042888bc70d86359c7778da503953be66b88c07180238a45448e5b9cb6084a77bc971101d3bd614a86c69de706a445a89d89de32ffc341814d11bd3bbe6008c0304693bb64b08eaa9dd7350c25a8c41125d3ba61958ac118453b9e5ff8449114e070a772c193141d3b8e6b08bff11be0f7c2c34e3b8762239a659c3471c8208e40c582f50052199449a8cb30faa32b471d4ee198863124645c46919160c426fbcdf711cd3b7e1e983569dbb063c75e4edb9ac22ffc2a7809d057a161c5358ed99bea00326f7cdef1a593b5e1408ed599562af2769c94b1a2a0ecc3b1800307720cac51982bb138603bc10988a301ae38a405582351ade069470e4e8196ae3a02755cd6117fe14fc25a8eaa9d3b3a745bc8d8e9cab2f445e9818f1d7a0e9c55e832b090a218c5658d0d0cb6320a626cc4d126617bc72a847c9c8b124c72283a89d7f357475f4ed187a6030a72acc4b1ca93b3e68a894b0d75395672a8b7916f61f441888d8b1c3f0f8414a83029cab395470f4ecd9a122b1a765c4d908ca197445b8c789d9325144308a029d8f1ee40894ec5860a002c5c24ec39222160a75ecbff1d793b066188c350c7d3afe44288509d7b35842f688de9d77300460187769d2b01bc74a4e9d9d2e11f420285ef145a24cc74e83109d4b1a6c7524ca1982e31cc6504eb99ae22b1a75bc58103c53ad6294880e9d671af441687390c961f54209812d195a0b7a74acd190cfe170474a804e9d6332a42c14e3f8c7612ec3a888dd0dd232a471f82de9d5f360c3e04ead8c9620b412b4e519ca224ca755c5551b9e1a0a754c8fb1026163a753c0bd08d231b43634ea59a8e1cdc6fd4ea38f2e34b2750c5d90762032a74fcca50b053a765568c491d3713643e88e99916e119274bc55d052a0c0c1f083109d0312ec639863b07d6304c7404e7d9b1e18ec25d83a30dd212342c18347122239f43d24e739ae239ca705c5a91c1538260e68e0898e331c400e4d99851a3662720ce41057d31ce63986b09d2b374c1674c758aba31d273bce7712513a4e5168aad062139fe73f8a7a9d23039c00184f50ec13a3e16f8e8d8bbe1e4a745cd43188235344978dd706123a261d885d89d0f228c742c4f5000538c639c84fb1c613a0e6bd873f17260812740c31112660f847284e7f891238044ec4e7d988e) (q (ReplayFast.packedGroup 6 0x1b3421650a38d9a15aa850c61d077a2e1284fc61d0032338a84ec61d04a637a284dc61d129e3e4284cc61d122632da84bc61d100942563fd82a70635424e3fd847309e542463fd8a2719253cce51f86ed07f605c27aaca3f0dda3d54799508f908a259c627508d908a00446114d2d908a279c696508b908a175c5fe5089908a1b946865087908a2222842c8450949420e42281bea10322046f4507f92d637a283ec78f1bd141ee3b28de8a0f303c45c250778b422e1283ac33f19c541ce1288b40a0e3109c5a0506f8a2a2d02836c1451f2141ae27f8f90a0d321947c850678bf23e42832c6151f21418e0c28b1ca0c3151458e505f904232da82ec5b9196d416e0398cb6a0b313047ca5057922e3e5282ac15f189d414e1a08c4ea0a31464627504f91fa308a826c4371a59412e4968bfca093100c805504780a2402a822c08b15c5410e33e8d0ca0832344516503f94da1e9281ec1f9139140ee46280c0a07324042c7503782360e4281ac473026d36665458d98991b14bc6464ed792f6323621d8c8c98eb35443738485002613dc2c64def9ae237bc0b04eff9ace3bfa7a8cf5118e93a566ad8e949ddb35ec7764eab9af63aaa6d7cd511b5d370e6a88dc29f03356c7c04ef99af63be2764cd551d9137c66b88df09bf3082c6fc4f7b9a0a3dea76ecd5518fe349c76e85ed1dad3a966b38b5f187e3a92784cd551e113da66c28f689e2335447884b299aa22ca2767cd551d9d3b366b88ecca06735cc42150319ae20012817cd75090540b66c08a6aa05736043b650299b021c22813cd81080140966bd806aa04735ec1b94d6b9ad60bf2810cd6b09a9407e6b58836a03b355450e501b9aa2163280ccd51139d405e6a88688a02b354447150139aae2992808cd750a79403e6ba8986a01b35d40bf4d5d9aba04ba805cb1f112540266a888a4a00f355c2bd50059aba1782801cd55108d40066c285589fff35c428d4ffd9ae221fa7fdcd7102c13fe66b883429fef35ec3924ff59af622aa7f9cd5508a13fc66aa80aa9fdf35ec2aa4fed9af62a227f5cd7312313fa66b3840c9fcf359c53d4fe59ace08d27f1cd550d753f866b385fa95c72b8c25b4fdf9b0a2a3a7eecbf1019d3f6e6ae82669fb336143474fd79b0a039a7eacd7b15453f4e6aa81289fa335541854fcf9af608127e6cd7b0b8d3f2e6bd83da9f9335c40ee4fc79b0a0dda7e2cd850e513f0e6b380a69f83359c2274fbf9ace28027decd6704f93eee6b5847a9f7335ec39f4fb79af600b27dacd5105093ece6b386469f63359c3da4faf96be23827d6cae311293eae6a8854c9f5335443264fa79aa206327d2cd6b0ce13e8e6b589b89f4335ac1564f9f9ad61f927cecd1b01013e6e6b387769f3336040274f979aa2072a7cacb89152d3de667e8f789dbf2c7c2938d3908b2063c2f68edd11263b7c1d34f6797fe3d9a796cca31e593e4e5a38dfc9f232d2c1194c9b9ae2326a7a0cd5b1e813af669c8ebc9d77359c75d4eef9ace3bba778cd611de137fe5a38dfe9907356c6414e299ae238a2785cd851e153e3e6aa8f569a2f2f2468b4cb7998e32da6f4ccff1bd131e66c28c789e77355479d4f8d9ae223b467085989b732ffc6dc4f8b9a723b7273ecb5b1cf9321664284169f133e247c5880312a6165a7c5cf8b03b227fc2cb4f8b894204444014f899f123e2c250891b10053e2e0ec80a50b2d3e2640181470b2d3e1e6b88b4f16a60eac66185989f0b2ffc69c8f669f0736041aa4f81966633dc5464e6789ee35446028c010d8636ba775c1631322247a6e0cb87180a30046e08eeb1cce11da7bfc4f50cb13df66aa868900260f141d884f50a92182c5018be311553dee6b889cd097e2b1a7bccd6100d20a243044f779afa20aa7b2cd151ec93c9e64885e917623c9c17d81c49eeb306c7574b9f9aba21427b9c6f3178e3262652cd5d09d1372e68c8d5b04d2372a6cecd9d11cd328665083a30dd212342c18347189a32926eec3b10fb1381e290891f0ef61ee256acd0d07a6218a791c8c31b0230fc5af8d4b03023c8a799c6a905ca12e47998ad5159e381a799cddd1e653b963fe8873083a3b92706c02905ea31b60c58e818472390672080d907463a041818c6d0976383431d4e0b9c1623ea746c3a3091931ee5ab8c7b18260d6404b8e8d0b6e0faa63dcc7b0e1624ca63dc9f518f5325e38d8c95815a32ce2e18f178ad21b4c56ccad908663c5a654c169193b32746548f31196538367988346993b31346544c7b879e3a363408e8d02921c6c05685c30ad21b4c63d8ba315b210cc0f789d101c2183454587bd02363272746cbd5068e052438d80ad0b8615a436980450f263a34706831303560804502850506d9383652e8e0c98f7071456c843303de2744070860d15161ef42698c7b04d6325447d8e0b07de10ca56cc0450f260fbc7464de39bc61e4c2ef8baf15b20b7a644cc891742325a6f1cc891742378a644cbad03893a367468c8915a62a1c6f14e8d9e360b7a63bc74718ee136264acdc705be2b4c5438c9519012eae5d58e8d1ee52eae5d58c9505bd31ae6358b9f192f3ccc2698c969ee731ac5cf8de298d72ea40e24c8d991a31aa572cf37026e11cc1c882fb19113cde79b8ad995a62b6456e8416992b2b4c56c80669e733dc479c85e89ee33dc464a8ae5159e3dba7b8cadb190a) (ReplayFast.packedGroup 6 0x36428dbd1a7235a46d47988e42a36b305c8d9cb57221146c681b91af9bb2384a5d3cba31ee22e9c5688ad7224546b660b863b18e72d5c63951ab98423b84728802518dd46a66108c17233d469e64f8ba31e8a325c7a18e15234b40ec8cb519f9ca6467a8d1ca4f0aba43446c68ef5004a340484051a1982e40fc8cfcb571c353fae4248feaa33b38f4648918915522c54886503f9d222e0c5c08b7d207e394c8858c45189239da748ce9117063a4a8cdd18915522c6458a919b221a2e9a8cdd113162a324a8cccc7d00f616bc7fd517b969e2d447e787671f9945e658a8c8f17a22c64888917922f5465e10d8e8f0c4e38967128f26a32b32445d3908ca317462c6ca51938c4e38928c2ce231c7a46128c8cbc9179639328c7cb8116fa463677a8ea72317310c6c84ba7975a45ea5d0cc9d1d52388c58a91791c26376477b8ca322dd3d567aa8ba10dda1c0c0b84ba197422e9c64051899cc620d47728e23230f328c8c2c6271d51460e7129112a3033e3472f517f96322c546518d970c4e3ccc7548c7b1c4620d4554517d89a2149c80a8caf1c9945ee6f08d96a2f32c5481b8ddaa2ef34dc89351758d6645ce23c8c78a2e3449c6cf8f209e4f2c54793516fa226376a8b6c6b3169e2d447e686bf05ee432487d8c7916d23eca6c4cb1b163232143bf823d1b113a465c08b7d0aba39a26b8cb19162a444c5e98bd11ede376c6f04f7d9af625147be4ed39ace35c47694e7f9ace346473f4dfb96be359c6fd4d89950e019c6c44cb19aaa32c2780cd5b1e013d7e6c28d3f1a8a26240ff8e911ebd45ae6c08e949cab356c69b8e549cbb2d7c61b8e5c9bab35446ad8dd49daf019c284895b147e0fec76b4c8d80ce14244ad86ed0092323276dcd811db5374657e8dd09b9b30e46e65169966a1e843468a469c9f2e1c0a88a191c9d459e66580dd12921c3a8b2cb3501ba073c5235163999628242f9870ea2c32cd450489d3148d457e66586cd00ae1c3a8aecb350d9a12545234faf999218743aa8faea2b72e1c42284df1c9d3f7642287e91fb9456666481d71f5d455e665822d0e1d455659a82c9148d454e5c383091c9d45465c380bb1c9d453e5c386cb1c9d3d5e1138d550f36149c7ab4f6999f63da2782c8771e093bce68c8d5b0a5a3bca773cd6110ba3b9a745cb870d4e3a2a8a6cd830331452e6b28c030f9945265998d5b083d451e5998d5b0f0945165998d5b1519450e57b8d4f08d9450657b8d4f0ccd44fe6af80b2a27b35dc604862ea277354c58488f4a27333f46b08780a26f33f46b08068a26b33f46b08418a2672ccc6ad8a8ca2632ccc6ad860ea25f33f46b0823e981b33f46b086089adf35bc606859ea25b35845ff8586a25735845ff89caa25335845ff81c2981735e4605866aa24f34646ad88e89be7356c6f94de59ab634646f251259ab634641674c0f9ab634642ca4dc99aa237226b4cc051ad2303c3fa4b4d969a35bc5868a4c9a2f33141d8825d1a2d448e033850912b61c0c76b5121998a189468b511f9ab63d7a7cecb5f02a225bc7ce511d96be13d43118f9ca2372d7c1d8825b1f3944665af88450f223e7288bcb5f08623e7288acb5f02ce3e72654c8fb03ce32a434f875c9c1323ec70481e69cc723ec6548e629c4f0ea4713841d0aad36661d48d9901c21832772cee50389444e0e282fb072144460e284d30ae9443e0f3890111c9443616187fb0cde13ca649c2c30ff61f746494c7b858619bc09b4e75862211a405e87d11cea31ec091857c98f7217c63d4e1f9c3e0c42885c311072e0c8a639c3eb007e207c46e4e8d87d60d1c6398e8ca2130fac01f8c730ea1384670883ea9c37386c1f54c95868e148464a8a3b00c131c61a3803f18e21232705c34709763a32721ce43068d325e64b8331068d3c5e0b182571e2e26440894cb399660a0c0b14e5f82c63a0472f4c6d98da1af412b4ec784ae3b1c78b4e0d85be01fc70689af02593cae16f880f1e56382a71ec2df1c7a04b2883c469017a197441e4e779cee11a274cc0bd0fa23a6441e4ef59dea02f2720ce410c021482882c77b0a4139e603f8e7915b1394e7298932a20724cc0298096a20300fc25d87509d6b00fc48888dc993b327475a4b418f42186c5a04cb78f4212f465b50ff8f422aaa87ec7a10e7543ee3d08a7ca1f31e8443a50f78c26042c65b50f58c26091a879c6130e2943c6309829aa1df184c12a4c4f82a221f46274c2382a216946114ea382a23a8a5fec15109ba2ff2876c151159143ae0a8898ea1d313d40f58c22a1cf13d40928bfc9a1b13d43f88d0ca1cb13d432450e389ea0d72870c4f508e1437e27a8476a1bb0ec41e18c22a1b70ec41bc50d9876209fa86bc3b111ad43561d8880899c703744838ce2963b037444f8b1c9f2303741968f90a1a703741768cb6a1a3037452050cf81ba1bc2866c0dd04752e1650488f31709432e5048969168137a6504851d1bd143265048158a18f282437750c594120ce2861c5a310822ff2805c5a30ede402a860c5a3037a343285fc5a3107542f62d182a4a177168c4d950b98b4629ba7cac3d300463e5285bc3d30c32313a85ac3d306ae402a571c3d310322b8a859c3d30ab542c61e981b2a15f0f4c07750ad87a61cd2855c6cd04f62c727d6c6cd06b63eb2570c6cd107e2b82854c6cd0729429e3668652a14b)))) (q (q (ReplayFast.packedGroup 6 0x3bac6a6898924ed49f65ea8f1b1922307c6038c011c863d0c81d821b1dee17b442e909318e649949388e511aee1fac6ca8c3b245a35340c092779c523a248a9524795fa3ed2935cb5b24d6307c7288e1f248e3b846c892771c4649f49358f31189a307c72892471c3e3b846c892771c463aa4313821b20763d0c721918324d63cc46268c1f1ca2491c6ca8e1f1dc2364493b8e231d52189c10d903b1e86390c91e8cad082638e463b89db149e35d4620927b1dd616ec07689151cb23edc6378511173a351489c83d719ca1eac901527d8276481293dcbc720763d0c65684131c7235d46038c010d4e38a449883e521be391c78f8bd717ba144465392799cb20dfc882523f9e62313460f8e511b2a387c7708d9124ee388c7548627043640ec7a18e431cc631dc5278cad082635d46798f79168a389c62084f7245e043404d8eeb18de1a9c69f923ea4ef307c7288c77149e31346ba8c911762301c60091d3249e32e427b813b24ee33cc7bc8b3920ca35dc3f58bc7145e1bcc924922f019648b47448e28a4ef32e478d8c9d1dee086c81d8f431c4a49549175247983e49ac7288c7724e649bc7118c911762474c938924ea4df04ec9025275994e4412939cc1f1ca2398c63b8c4d1e6235d46488bb124e62cec5a286f3187649d493891d31c4e49bc923920ea4eb398c63b924f1c46389c7548627043640ec7a18e43248e483c8c15273983e394493992751762398c7728aa918ee293c64885bd226e3354679822724aa443293ac4f7245d49ce60f8e5118ee293c6268f3119222ec47218f432076086c3138ea91c46444c8e98227212633cc65c9137171e2c1483252718cee4992937ce231d52189c10d903b1e86390c27b922ea48f387c5bc8d9119ce3404637882524db34fc926c1ff2405460e27b922ea49f32445d89113044e424a935d26b249e302478d8c9117622f5c1138bdd0276460c75886e9082638e4915919f16b63a4c6ba8f1b15ce38947218627232e46744fc8a9501363964882918f194e493404f51839e8640ec10d86271dee460c81d8ae71e36465c915919f16b63a4c7588d7519e627e454a809b23ee3254653809f1cae49b481d821b0c4e48ac8cf8e931ed6293c923926f0e02497c2de8383231949be6018c010a223f92936c55d248e3bd2935c4f718e549a623f8d0920f5499e5e39248a4cb32e45829064a4c72dc483d526199aa4192923c3d7248d497e89b8b451d523912926ce5707ae491a927ceb10dd2104c71c8d7515ce301c600924f043640ec7a18bd517ae089c5ee8e43233a043454a922d249a441292ecc4b188e496c70f524f9d62189c7128f432076189c5d88eb119222f5c1138bdd249e460a92dd2571b2938965ea8e251c8549667538ef524af2de46c85255960a28bc83252538b7a0e0c928cd911b19460e8c19092a49f2b9c78d919717aa35d46038c01021a2a549168c95249b38a4925cca71c8e0f92924cc05180230ec42c5247980630047f484f11fc149160ae8f4d1cd221b489b51d993e24762921ce71224939a62ae85bd070639a2920cc1f1ca231dc5278f311692398c7118ea90c4e086c81d8f431c8648f489b91c719ca33d46788d951c4e310491fcd9518de1eac6a281ff22b6164c7eb523d983e3ac472885bd07062d6c74b8e1ea477189c7218e039c06086a91cce23222548de5d78dc7174a32367998ad115ae2b6c64652359976489a919c9611ddd48c677585bb1cb136768898ea91c453db669d89250d6a3db46ce920aa45f30548d94eef9cae43846018c01174a3bbc689cfe10632344a78ece2320763c74754522d995a104c78d8ae719663bac8d2d1a51c8531ce31d922b182a31ca915cf1b15ce3d1464b8f43234948a66038c011a9a3ffa913c58920b5467e60f8c15233d48965ab8e10a4470a4c6075221987e01ec88e521f99ee452290ec5af115a409290dcbd317a2422290cd18915522c6458a8bd317a23dbc8868de0a42f32f4801521596b63b8431d52139e6218ea908ca8700ce3214860520f8dbe16f483d520d8d864052905c54f225948264cf8c0ea40f20946375205993a3aa262ecc5918ca408a634cc6918ba408a644cbd5216d31ae7b58c6b19124222901cfd71bee3e0a900cd43178e0cec62086c320322ff65fe81eca3ff40dc8ff8ba7212627bc6ed51ffa22242444f78c8ea3fb1ba45ab8e8d1c22313431d51fb8cfe3e628fcc67f205947de73c8f4317aa390a8facafb156e2ca2702c5af12c20b747f28e29109239b2730d111191d3a0674081e90eae398256ccad9001e16247024cb5996a2b628f9ca1b229947be37e819b12f234f48f5837123dd47c61b88b9ea3df320c68e83b323db3b445cf51eb8cb634f44bc91271d0e39328f4d113192547868f08c82a3cf3a4c72951e58d463f2a8f1ccf31fa5478657183b2a3bf33c489851dd928a218469e8a61224e3804742850d11463fb45f18ec8a3b735f460751d9a2ba02447a751d797da2e8c5128763224e303c18c8d10a3ab40e471191d3a226376a8e8d037087a376a8e7cd3f1bc9473669f8dcaa3972b4456b91c9950e448a64bcbd5192d471e5278b710dbe14c483d8cd7226d471633b8de8a38737646cc51c19a1645628dfcb031986416a650c6e919423cc474f51bd816a40628ddcbf117da047c6524ecb8aba3b2a8dccd8d16fe) (ReplayFast.packedGroup 6 0x369c2d78e28a2d739647778931013e329c882916b246e425445c928f1dd53bee10d86271d52388c88989451d4145ae7588c4d195a104c9358d75249549be6bb85af20ca33047754ea1983e394463b8a4f1c3e2c446488baf1b8e40d48498f33197233cc5a48afd20ca44dc7bc8b8f1d2d4a6693b8aa918f64a645ad8ea119222ec48e9926f1c453a8693b8aa918f64a646488bb123a6388c935922b233e3c6c5738e9324fe293c7508eb10dd2104c71c8bd522d6465c11384f71cc644346398cf3021a026c4c681af226e48b48c78e59168a389c2fa8efaa2d72f547508eb119222ec48e98e231c863d0c81d821b0c4e3aa28cec0b51f2d49b66dd87829d4349dc5548c7b25323244939923f044e4432933d2671d4238a294ccc91176249ac94c923723a649b48ce8eb120763d0c7128c9d10ba2674639526d8436189c7548e22a33b32445d891d31c463cc46268ea9240a189c10d903b1e86390c42e899d245d4a5660f8e511e6235b46ba8c03180e3004148899d245e3db48fb8eef12621d847148cb305de22e46378c951a760d7c1eb8fe11e163f5c19789251a8a423a94ccb5b24ee2aa463d8c911762474c71192991cc64a5475886e9082638e4935923720763d0c5ea8e431c4a189c915919f1d2632445d891d31c4649fc5278b4915ce467494a8eb10dd2104c71c8d7524d648dc5ee8bd717aa40ec7a1922b233e3a4c6488bb123a6388c93f8a4f169249dc5548d6d128a443467991371b0e49b472c9233013e182c6539025220a16bc45c8eeaa33b31cc4588a11035e39647569137187633946788cf31c4e4674530916aa533086c3138ea8a52f298474a527597b22f7481d8eb10dd2104c71c8d6d180630146008ba50522267408e8e5924ea31ca94ad237189a3cc46488bb123a6388c7548627043640ec7a18e43195a104c9358d7524972f645ee903b1c7235b46018c0518022e94148899d023a396491792759d5a344e4a2901f032a0a3c85e8e6b1a263f92946ce4519e244ca945ccd520b549b6915919f20763d0c7218e9102ba3c9c6b68d75098e208c2238f81245a463c7138c3b1a9249b2935d26b25164a349498e63176240d48898e2317aa3aa465686270826086c71c903b1e8649d460f8b5b24ee4a345ea8b1520763d0c7218eb11ca232b42098bdd17ae2aa46ba924b20763d0c93b8bd5195a104c5ee8bd7155235d46038c01128a425441183d11dd6441465386b71b4e4a3a925d22f13f216ec1bf86b3212a3bac8828c6f24963d9293ace5924ea49ac5ad9277251a40d45ea922b233e3a4c5d891131c4649fc1248cad17ba2f5c554928b1aea251484a8cb919e640744f09105194e48cc04f5275a4d62d6c93b928d206a2f5458a8e431d6232b45ee8bd71762444c554928b1ac235d4917923d2522401c84a8927152a399493a5293a456467c5ad8e9319222ec460f923716922bf492387890efa2a0c63b927f218e394471191132512424c4a28c731cd244dc66a8a2f21354a268638b15197233cc84d91371ef22e3c5c25291983e3944915919f1d26388c93f8a4f252244dc5a28e271a7a2984944529199ca33d46788c6f1c4e24745308fe8a51f16bc714528da4d62d6c93b8aa9251648ac8cf8e9318f648dc5a48c911762474c711927f0f122bfc7da52879fe231fc7eb4f6d9e623134721528396922bfc7da52779762398c772528ba51649dc711821b0c4e3aa2945d22b233e2d6c74992771c4649fc4ed8d75192240ec7a1928b24ee388c902926b2456467c5ad8e931c4649fc81d9283246e3ac46268cad0826398c3c48c03175e307c6028ba51f52353c57b8f6d1622491c5a38e271a6e30ec6df8ed7126e3ab41ba867f1db640843df899b211e38bc9434f6d96b640ec5d88eb11cc63b945548c4d183e3944648885d1eda48ba945c6e91c4a4a2c64e8b51162a2d3c798918915522f6c5eb8bdd0bda21748868c73152a026c7db9105231e361c6538d3b0f5e3adc896528ba0763d0c5ea8e42a51317047f45287830240b27b6c5ed1eda443469d809b18dd3db65d88e631dca2aa465684131e8635d46488c0718022f6c5eb8bdd0bda44340868a9501363bac8828c6f194e35243d786b71d6e369c7148f6d18aa44b27b6cc1f1eda423a942c67f20414a0e5d88b5b1d62398c7728aa9189a32b42098c1f1ca23d0c6ba8c0718022f6c5eb8bdd0bda217484a922f021a2a5404d8eeb220a31bc6538d3b1a923db43d786b71d6e369c847912d18aa38a27f4cc031802490c7f44fa99f522ce47d552819c523baa93fd22b233e307c63b8e911ca23aa475886270436460e81d8f431c86311c6258ecaa4ef48ac8cf8b5b1d2635d478d8c911762307c793911317aa2f6c5eb8bdd24ee2f54656841324d62ec48899035246e2f745eb8c9123a63c9c5ad8d751e363dac60f8c0718021e249238b3b168e49f492a8a2f19c233146608cb9212617b49028c9d1dee391410d903b1e863bac7128eb11ca249e47b28e2918de1a9c44c907b1b2949de2ae8c771ca23ac47218f432076086c77b85ed10ba424c6398a950136325477a8ca71a761ebc75b835f225949e681d8f431a7a104c71c8d7509c20f947158e471fe2329c5309278a4fb2f5465684131e36324460f8c07180249f4758922f1ca221744a28c3b1dee424c10d926524e240ec6bb87eb1b2a)) (q (ReplayFast.packedGroup 6 0x394463b89db0f123134656841316b6398c70f929919222ec45ed927d24aa28bc6608cb91f723a0c6c38d911dc22a6463792af0bda34ec849912d248e444c0068b471bea389c0ff8c3b25614abe78d8c911ed62ec477b92050436388c923903b22262d1c77590931c8a3d940ff8c3b057a24c46fa9026a4fb3ac46268cad082638e460f8e5118ee2d6c79892991e3632445d8922f10ba251464e8ef7240a48e410d8e232076444c8498d6b24ca49f472c87eb255d4ab694a926b1d62307c7288c7704922d6c94c927715522ec491b90352472444c64e8bdb0bda425465c92ad1fa54ac615e9026a55f102477552ad983e39447118e6319ca33dc67d8ced1c4e31bc9548ca8a557454475b912ca5530d7c0ff8d9fa25a367c9115295a4d64a6493b8aa919222ec494a922f23a631ec7119237240a17b4886899d1d62313465684131c722d6c7118ea90c4e086c60f8e5118ee35ac72c8aff13b609243c48e631c3e3ea47da8f3b15ee2d1c5848ae91c4e08f469b8157187632ec76d905b1b2220747414ebb8b82490e9218ebaa54f19fc1ba90209ce344947388f9aa54b32ec951cb03244d35ae57f82490f122ebc5d28fa91e762bdc5848ae9246a3b5a94fc50106be3e0a94ad26b1d293bee0ff92229c63092465e8efc9d2b32445d8885d23a64a0e9028e22a4d73ac46268cad0826307c7288c7713b64a645d88c03180a35845ee8bd924d648bc91e9283145e3ee47e592611ada15dc91b90352472444c313821b20763ab480f8195217e4a448035283a4d648bc91e8eb1189a32b42098e39183e394463b8a4f1cc649dc5548c911762474c63d8e23246e3aa45a48627226e086c6728cf119e640ec713910d250622c4508872b1cb23a5475652839d62307c7288c770f124a0a948d03b247a3ac46268cad082638e45ad8e63183e394463b925508c2330472c8eeb12964a4274aca6118763a52935ceb1183e394463b8a4f16b6387c94c927715522ec44a2926b1d42444c7118ea90c4e086c9479095252648dc5a4926718de3ac46268cad082638e4718526b9d62313465684131c72307c7288c77149e1e245ad8e1f24ee2aa46488bb123a631ec71192371d522d243139267043631bc7189282a51f3ac460f8e5118ee092465c91e29c63492c1488e30a4cf33d47bc91371b22009477052999e364a6458a9267251e49ac701cbd50276380a935d28f24ce49ac711813b240949ae9359299251e3ac427b922f018a307c7288c7724ca493a947cb5b25322c549478efb2536388a77dcefb251e499c94c8b1524d635b46ba8f1b19222ec4889903517aa2f5c5ee8e431e8640ec10d8ef70bda424c94a8c73131a2a548fb8c951dde027c653529b97aa3c767218ea9247f3d0c732d2730c4d4a5665c8b111b8e2ebc7998afd183e394463b90651aee4a5277dd28f24ce4a6458a8f1b17aa2174701ce431c063bda939d03b04354a3e9339299162249ac6b68d7524ee2aa45d78c1f180e30046e38eb1189a39446568c77082638e4947926724e6388c42e9204a4e73ac46268cad0826499c94c8b1124d635d478d8bb1175e371c889903510ba3ccc77b924b04354a3e917898d018a4a3c7118ea9240a189c10d903b1cb23d0c5eb8bdd0bda3bbc498809f194e441439889a3152a31bc77590951a923ccc7fe8afd198a4192947d26b25322c445d88baf1b8e444c81a899d1e65499e5ad9266a4f704747635267a4ce086c3139299162a49ec5ea8e4324d64a3c9398c731df635b42e78ec71cca3aa47114e659aea300c602924f17ae2f745ec8a95203e32541478e65194d499e94c8b1524f649ac947927318e61ba42098efb2456467c7498d6d1aea40ec7a18e431812311c6258ecb24aa301c6008cc124ce3baa939d27b1df649cc7b6923f1e863c74927528f89ee3bea93dcefb2532307c7588c4d1ca249cc63b923f1b2a493c7118ea90c4e086c27b922f24aa40ec6568413198249ec7754efba456467c749929916222c549358d6d1aea300c5d78c051802371c77d928f2536086c5ea86271c8648e4799929f23ee35ac94c8b151df649ac94d8bd51c86086c3139239253e47dc5888dc7175e3ccc6b68d75023a344c7634d6b98e606bc0628a1124c23b1c2ae867f17ae2f746b5828f1cd639947f08ca707ae32543988ef4a54335dc2d79065198232ca689cc03180a30045d28bdd17b2344a94fd299162249ac5d78dc705223cca91ccbb1206a3aa491c529d9c5e40b294dcb1520763d0c5ea8e42a51f3bec94c8b11162a49ac6b68d751762300c5d78c1f180a371c7288f6d18ee3d0c3c4815d2076086c3138ea91c46444c81a8ea117ba2f647998b4915fa0a448fb928d10ce36cc80f8ec713624022946cf6b180630047f28fe114c235f49464efba53249ac5d88c1f1d6231347288cad18ee104c71c8efb245e26340d780c524c248dc81a91131c463aa4313916b17624a6460f8eb11ca231dc9358efb245e06bc0629261246e40d48898e631ac235b46ba9291200e3bbc090516b9cb2086a930ca4f16922bf493091369df73ac494c8bb11df63ac46268cad082638e49358d6d1aea49dc5548c07180240ec7a1894517ae2f748b58bdd17ae40ec7a18eb1189a32b42098d7524ee2aa46038c01251e3ac46268cad082649ac6ba924aa51f48dc84a882307a23bac8828ca70d6e) (q (ReplayFast.packedGroup 6 0x380e9178e0324ee2aa49688c7b246e4ae491b8d551d622d6c7548627043640ec6268cad082638e460f8e5118ee092494a88771b6a3d0c6268cad0826307c7288c77252a0a446b58d7510460f4477591050b5e179477c4db59cb236d491b8d55183e3ac47288c77149e2d6c70f9295169233cc9338f7918de364427d84ef24664afa6dad2051b6a35d420484fb1dd631bc65e92c09b6b48cc006860b22562fa47fa52d1a45e380c93b8aa9192231ec886923725723ac47548627043640ec6268cad0826300c6028c3b10ee4b4408e8ead0cfe40b41128db3256d4b467588ea90c4e086c57f8c4d195a104c71c8c1f1ca231dc3c4929525a221dc61d8aff1d623aa4313821b20763d0c60f8e5118ee03a46268cad08264a546da92051f1634e4929800d074e3b6c6ba8363045e37d464491051dd63e0c6e689cd1afa3ab412c8fb2a5a339644309253240a2d247da52c3a586387a967c4b520a54b3675b818f22554b2e1948c6ea5930f5c963cf831c6e3f82962cf8524094b0e224853f24b54b0667d8fd2a57f182c7fa52bd95fe0a447da52bba466182c7f752b9983e3ac47288c77149e2d6c70f8a71113648146378b4924cd4ade32a90209d6738dc7c14db5983e3ac47288c770f122d247da525390ee30ec60f8f8b1a723aac1d38edb1911380e7118bb123a6324294ccd371ecd4ab610d8ef69fd317044308fe89c63441436e8c78a49f3f5440b8eaca52b4a549278e31255a2c5494c922b233e3c6c60f84f71c06494c94a8b151c62493c78d92ad1c0632e494c824923c5494e63b8e5116b631cc7498e69161f33cc65c8b0f145e2c148348f912136431c9298a090aa5494e05783f10f9644e47dc8fcb1fa22e742e79253157644fa929cd7916a2098a927d2951c624ab49278e2302763894915919f16b63a4c27b92af18e6494c93f89db149e2c54731929924aa28bc66a8fb9226e35b423085cf168a47dc7138bc70e0236d4623cbd52349494e58a8ea90c4e086c81d8f431c86311c9294e319c62307c7588e5118ee4a547598cb924a93ace7188eb1183e394463b89db16b6387c94a92ad2532493c711813b240a48f45178fcb1c7f293c92a8ce119aa44dc89c8b3b173a483c74b4e31a55a13dc91750bf9a02400294ad2ad252a42fc09d8e249a2702740c0835f24b13aee24b8d371d7542fe94a8c911762474c7118b5b255e42fc639922b233e3a4c93f89db25322f546898c3b255a1bcc6488bb123a64a547118b5b255e42fc639922b233e3a4c93f89db25323c6c5738d871c62465c8bd8ea92076189c71f867f253a4a1271fcf310c7612ec1d180d90472062c5908e3f1d6600fc2e782569c634a546488bb123a6388c5ea8e431e8640ec10d86271d51344e7548627043640ec7a18e4316a22d3c7e54ebb8e023aea929cc4b24a5497692e8f1ca17f13dc95651a58dd2104c78d8ae71d8e3ab48d25295a4ee2aa46488bb1252a42fc8e9910d1d62388c7548627043640ec6b68c4d195a104c71c8c1f1ca231dc5278e63255a300c6028d130b9e11847568e5917ba2f6409d901f240a065491e8cf31b5a44dc5a28e270e023722689d2ad09ee48ba942cc03180a02d49424db59806301405a867f1f2e36d481050bfa52a307c7588e5118ee276c5278b5b1c3e4ab494c9277155232445d8813b09ee474c886922f1c464814679923d1faa3ee489c86df173a3a5a94ac22725594aa60c0908ea52732fc832529da53a266a74acc3b23f14ab695692991ed6384c6488bb11806307c6028e95162a2f545ee8bd91c863d0c81d821b0c4e48e475492371c46444c949885d0bda424c65c92a91ada267408e829118e63b1c8fb8e51203e31dc0ca82491c024a547e98e4519ca33b42e092231bd54aa674a8b15255a2f547218f432076086c3139239246e32445d88ea91c46444c94985ed212632e442e8bdb160a4a64915919f1ed6384c60f8b5b1d264ad42ae8c771ca231cc517906d21e24a547e98e4519ca33ec6768ef5255237aa95acb1316221e2412492471f523cec6df92b4a5272ec474a8b15255a2f547218f432076086c3138ea91c46444c91c923717b22f7458292991922300c6028e2525262d246b6899d023a0a4476391f7203e065414790bf1cd6344c7a1903b0436189c7548b05183e25146398e5118ee057494692751969344e80390931a2632e467984091fa632cc3e587eb213549d666087eb20c94ad6574823ca1db352409390ed1fad3a5695692992456467c6488bb124d648dc5ea91d31c462d6c74992af24fe276c74a8c911762474c711922b233e2d6c749927f255a4abc93592370dd2104c71c929924ee2aa495a899d052231cc4a2910d19e63aa4313821b2076396493a84091c623baa95acb4919222ec48e98e232456467c5ad8e9324fe1e2457f8fb49d2b3a54639899d2496390c7a1903b0436189c75452b389f23ae2925cb51169e3f3a712cf1b193a3bdc10d903b1c4a3d0a957cf6d247e3aa2935d277155231ea94accf71fa54ab6956929524d64abc91b899d245e2174956926b252a4abc91b899d245e0a447588c4d195a104c71c8c1f1ca231dc78d8c9117623bdc902821b1c4640ec72c91132496251420490931dd61fac93252af983e3ac47288c7724ee2aa491c8c9d10ba17b4917909524fb32e492a52ada52a49ac9568c1f1d62) (ReplayFast.packedGroup 6 0x2b0c0f68dbb1c5e36ac8168d77057a380c7db4f1799222ec48898c1f1d62394463b92d923a628bc932909324ea4c243798c3b178e35ec6268cad08262d6c70f92951e364b443619019158607b46dd8da7210e38bc6d58f65205a44f477582bd2076364410d924d247a3bda701c8171b214c2661d92d9183e3ac47288c7713b63134656841316b6387c94a8c9117624c2496684e10642380c94a9309259a0c8461d92d91d62313465684131c72307c7288c7713b62d6c70f8ba51a763d9c0068753157a43846558f1726123ac46268b5b252a34ec7b38753031e2af4655800d21c20e9c966832109c230ec96c8cad082638e460f8e5118ee276c70f8c0718022e940ab863725ee365482986df057a409c0ff8f3f2462388c7548627043640ec72c8fcf0b7635d49405231a5b2307c7588e5118ee4a546488bb12226474c92a9271198a424c7268fe317c6056c82c4f179db63e0c6c8908f07ae07fc97b8f3f1aee1a9c7418d751e2e388c7548627043648c481d4f17a5b2307c7588e5118ee4a546488bb12226474c92a9265198a3f8c8494e0398de4a3c74b8ee11b2a36447018b5b183e3ac47288e1f18ee4b649478ee11b22365474b8c3b13b63134656841319222ec41ba863722a2353478b924e9c0740b433f924f249b4b647588c4d195a104c60f8e5118ee495478b8cc524831a9c914524fa3a6388c7548627043640ec95a924e9e2f276c51792751f6e205c78b5309a5b2307c7588e5118ee293c5ad8e1f24ee2aa498493030436490496c8eb1183e394463b878916b6387c93b8aa9249a388c902923d260e31ec91b8aff16923ed2926d303043640ec61d92d9183e3ac47288c770f123134656841319223dac5d8911323a640d4982925524ea48dc923920519723bac5a390931a9239146a08141249949066378e9725f6388c9029267260e2d2463d9236a5f7307c7588e5116b631dc96c928f1b2a40ec6268cad082638e44ed8e1f19222ec488991d324aa28bc93a8cb925f63bac84986b31d163962984c3750c6e4b647588c4d195a104c60f8e5118ee276c5ad8e1f24ee2aa4981821b20763ab49848e23240a48f49838c7b246e49045a491c71aea380c7708fd5173a3642984d2d9183e3ac47288c770f1232445d8911323a640d45888b1324aa48dc65f823d126e3ea2983c9db145e38fc7db5305a5b248f460f8eb11ca231dc64890351bb648dc5179260a56f19fc95b5303a5b23c6c6488bb10c4e3bdc754923d1c464c0c51791d2a607307c7588e5118ee3c6c6488bb10c4e3bdc75492391c4648dc93091d2a593300c6008c3b25914c0678a9014a5ff1a9c8a952fd9d5a39e2974cc9113f216ec97590929d2f2a644d38e969f9f34ec61d8f4308263a0c7e78d911af20af476d8f9506ea24949748eaca5f73a0c7dc8d9115323b8297ccd4d1e3e1a9c86f914ea5ef30e497acd4522b54bce96c89a71d6232445d891d31c463aa4313821b20763d0c60f8e5118ee276c6268cad252a49dc5548e831f6e026c3988d79221a44147c28349031e1b0c978d0b5074d4bbe6938f66a5db3acc77552eb9eca3baa974c90322094a369688eac9d674b647588c4d195a104c71c8c1f1ca231dc4ed8b5b1c3e301c6008f6518de4a3c7708d951b2235347fe8d7512963a0c2308e589d43267491b52b5a07638e493b8aa91922026c3598915221a39647458eea9c074b6460f8eb11ca231dc527923d22694a3e36f8b7115324a3a96ccc1f1d6239445ad922f25ba4b62973d2e71c3d4a3e680907aa597313c0934dcd8d8613bc80c8ff525c736b428652db9a9a393a96cd22f252a4b6460f8eb11ca231dc96d927525c635d49178877187631346568413252a3c6c6488f6b176237349718d75245e21dc61d92db183e3ac47288c7704922d6c626929517621dcc1178c6f2582444c71192cb25b6307c7588e5118ee293c5ad8e1f24ee2aa49479267212a2d2491b52cba40a4b3419092e51e0e414a6e6ceeb2076086c31392391d5248dc71191131b9a2d249654dcd9dee4b340c782ab0a1a0c846e6912b1e0e3e0c78b8e03001a2af4829811d168e438c65584b522a24ad472292492046349c63f909317ea2f8c5f38e4d093a09ca929c22f1dd549b65e388771b5649b481152c19922424c65c92c0a5c748bc43b8c3b25b6307c7588e5118ee4a5478d8c9117624b8c81d821b0c4e3aa4711911325b2494c81d821b0c4e48e491b8bb116b63ac47548e232226307c7288c77149e05743c48e1f1d422d249239267052231bc7598e78a4a73bdc96692530a1a424c7f78d7724c93ace1eb8eb325194b8e60f8e5118ee49d45828c4d195a104c94a8c07180249bc9718eeaa5cf0bc413a925aa5bb4b7470f52e5807635348a852e39fde396c71452e19fde393c4ae52cba5b648bc60f8eb11ca231dc5278b5b1c3e499c9658ea0a5bf257461c8d451c9d380e60f8e5118ee49d43c48c4d195a104c91b9247023a0a447568f17081239e26e6c321032a3ac46268c1f0cfe373479e893b20a549d65829274a48f491c91b52dba45e4b6c70152dd931227ec92d52dba52a4b665e387ff1d62313460f86c31cce40643ad81ed216e4b5e7178f04a5ab3ddc7c14f7d8ffe35443618f7ca5a7273476652bf939a3efa6b5cc611fe936d63ff886125730d3477f52d1a50a02d40ca8dad2031))))) (q (q (q (ReplayFast.packedGroup 6 0x3b2c15e902d1f3220942e08ef51e363404359909d25ad38fe6c68c430d4e3a6c9168b9d198238fc7db5267a0d245848654e3f9f2202ba96bc4cb1f713bee7098ce519ea33a46788ef51bd63bec72252a1a54248dc5a492d69df32dc484052d78efa2a0c86392d72135317674480129e7b35444ed8a4f1f72497c6ba8cb09d433a8495052eda5723c5c94a9277155231ec5ea92ed1ada26742e79237253a4692976cf1719222ec48e98e2317aa49dc5548c7b13b61e2495c922b233e3a4c712929525da3c5c7128aff16923ed2976d237178e1bcc3619019158636ec6d38dab1aee4a6c5a8917b1f6e35d444c8d87231e4b249768f1aa53b2f1c96852eda4ee2aa464889f90b7644347b2922c9eb33dcc7ac8f8296332c6494d52b9a456467c74992b924fe388c5ea8bb1222640d460f8c771ca231cc9768d6d1e2e4a549468c3b1b5e48dc08e91a5026a19fc94e8f3c9e3f431c83452d799aa44da95cd2ed1e2e4ae471192af18e64b5c58a929aa5af49dc5548c7b25ae30ec5278d6d1e2e38946018c0516920a4408e8f1b17aa469473181351e3e195433f9137203e361c94e52d7a5ae48da95cd2ed03ee05746b68f171c4a4a546488bb118063004793911323a640d493a926517aa3c748498e43257232445d891d324ea3c5c5ea922d222607dc93290931e3a40d4793890f1ada4a5462e8c09045e48dc77c811d1c7d4ae663992b9183e394470f927503ee293c6b68f1716920a4493092671e3632d46c392c918dd4ae691b8bc70d864a449689019234a004c1058e6b1e3632d47f24e3f826a469278fd277155232446728cf119e6389c7f4910ca38b47148344e4b99e6303278ecbd51e394bb6915919f1d263c5c712929519222ec460f92ed1e2e4a546488bb1183e2f547258bc725ae31cc72892af1c4630ec37991d30d862c1493a9019245a1d6c56181ed1b7638bc78f8dab1b2a32246bb8b71057a41948168ce11b0e41ea725cf1717aa48ec3c48e25246e2bfc5a48fb4a5db157463b8e9124fe39447118c732226474c81a8b0517aa390c7a1903b0436189c43b8daf246e4a845a4871d0efa2a0c86392892126392c976523d8fd6330484d528d93f6262476552ed97aa2c14915919f1d2215747498f17252a44dc7bc8e9b1d8a13bc33b802521363bd46608329245a16bc77c4e4b960a3c5c7b58e13180e30046728cd519ea33a4678909b1dea37ac7228d770fd60ca40ff922d1c52392c91152d7a52a36ba78ecf271e3936be19d8bc7183e301460086c31b5e40643ad81ed25ae322262ec33b178e3c5c94a8c911762307c6028c011c463c9c8e986c3160a30246d790190eb62b0c6d68e21191236ec286806510b231745fb8098a4e727ec4c492509d67300c6008eb2a4bb364c92e53099b46449a91dd277155231ec91c8b1524754a8691b8b49248d30266048e432541483e5b8920ea4f31c0477f4eb390c23f92743ce8719052b9e3fc902c9e371ba42098e391e362b9c72c919723ed468e5b891a29fd329847f4518b9c3e0e0c2de918aa60f2d146788f78a5233dac4458e45168a33c46fe52d99c3e060404e925aa6070a1c7904f17983e3ac47288b5b1e2e4c0c96c922b233e3a4c63b8181240e344a982ce1f0d6a190492d5207a51e3652981ceb116b6307c7288c7725b23c5c9818bc7189a4a5437986c320321d6c5618dbb1b5631546ca90b7251e481a981d30304364b6460f8eb11ca231dc93b8aa917624c144ce8891246e40d463d929124714c1678b8d8725b2307c7588e5118ee293c5ad8e1f24ee2aa49828e23240a4c1c63d92371692499c8e38c6f0f563652982d303043640ec7a18f171b0e4b6460f8eb11ca231dc4ed8789189a32b42098c911ed62ec488991d3206a4c1492a8a2f24ea49949239237240a33147dc8fb71dd6424c5a38d79060e3acc7229105069249e278bd2d91d6231346568413252a3c5c6b6899d112211842e7930924e63ac460f92d91e2e4c244488c4d195a104c7288c77252a49dc5548c7b2472495493a92650c4e331484a821b259a40ec27092eca4e748dc5e39273178e31346568413183e394463b929519222ec488991d324ca424c7c2800d1e2a3dcc80c834d141a4bf2984ceb125b23c5c2e78d6d189a32b4209929526122f1c93992d9252a3c5c6b685cf1d62307c9848bc7251a48f461d85b508c222447288c7713b63134656841316b6387c6488bb12226474c92a927524ca38fc67090931f96483c6ba8d9525f23bac95c8e78a6134b6478b8891133a307c7588e5118ee49dc5548bb1246e4c0c81a8c7b2472086c948d11324ca32749489094a4e7388c75492d10c4e3ab4939528d9d62313465684131e363bdc10d928d20753c5e94a8f1726122d6c75892cd09c20aac60f8e511c3e31dc96c92fb18de4a3c7708d911b2a3a5c5e386f31b564b446bb924d25e54bee9848f17252a34ec7b3800d1e2a2f1c94a86c30de6406278bd2d9183e3ac47288c7713b6293c6268cad08262d6c70f8f1718de4a3c74b8ee11b2a364497d8e231d5248143138cf5260e086c89c92b5173a3f5297dceb116b6307c7288e1f25b23c5c6378e9718ee3c6c6488bb123a64bec98392ac9e2f4c245e392d9183e3ac47288c7713b63134656841316b6387c94a8c3b0de63c5c7118ea9240a4b44313923d043640ec75686c32032) (ReplayFast.packedGroup 6 0x3cdc7475311a3122aa458a910ca61f307c7588e5116b6300c6008a4926163f82986c6ab246d46fe00791bea61731dc0ae8d7d07ae44cc67c8c6ea54f1704530924295cf27342dd8fbea49b212c97dcb6f22b14b061178e28a5d74bac63752bf96b64afa925c32520c94a565f08ff29e2f1b0c69b87011b72368480b52b997be3fca95fd2bf25723c5c94a8c1f178e063c36190190eb607b46d88e2f1e323c1c0c08c88a4ef1b0c7c58da1203148c65e3818f0d8640640f68db11c5e3c6478392309d4334745cf52f9983e39446ca8c3b25b24be2767cd391f163b547674c5d911644928e0cb6f23814afe3798f169b8b3e141a68dc4a48f1b7c6808a9921394a067df8fc30b12220c11e4f518da23d42927ceeb20754c0e6979302a47733dc8984edd99f21f3c8994f179e2e3b7491d926b133a48da935cbb1206a49ac8898b152536388a915c09b1fa548ee78b8bd5247648dc76e922b233e3a4c95c8c9117622bfc9278789150643342ae927f1c46444c8e98a2f247a426c9168ce1198a32e4849928109c23adc7c5524f9e2e2f5491d92371dba48ac8cf8e9325724a546488f6b1762493c78b8edd2456467c74992471e3a2c6477d8f1717aa48ec91b8aff1cc64ae494a8c1f18764afc61d92b91e2e2f5491d923715fe398c94a8c1f1f6a3ea40c78b471c4e34dc7908c5d001a1d4c1d38df51b4e3a844ed80e915fe3c5c93b8aa91922301c600863706ea469449b823d0b12416c8df8cbb245a44347148d750306492c9604ea19db63224750858920b646fc662924124593a860c0823d205a24dc75052bf9e36055c0c792bf168e4bec7138181013a34dc644924ca48f3c5c5ea923b246e3b74915919f1d264ae46488f6b1762307c711911323a6491c93a8a2f24aa2d1c9169265198a39148498d371f161d4c1d38da72482322495c8f17187631745738edaa49f49fc71191d3248e28bc5a3818f1876391469b8f21001a3dfc9278b1316222bfc78b8c03180a3ea46a78e03047a24dc9538c46a49f3c6c0ab90211db648c2940cf6524823bd46c68a991df13f3e7b38ef1246306047654e03997e1624956ccb720d549361d38f20a57f3ed491b4ea18cfe311a960cfbd04b2325279ecf3d1fc1408669b85c11c7e3d9a62eca2f2572276c3c492371e2e4a546018c0518ba3ea46a78c470cfe0dd481081951d6e3d9c6c38d130d663ee2604c1570b823e0a573c1571e354a7635989a71fa93b7678b8edd17aa48ec91b929d1e2e2f5491d92371dba4ae45388ae6a53b31cc60f8e5125724b645734dbf8a7e423a76ed22b233e3a4c95c8c1f1dba3c5c5ea923b246e4ae494a8c911ed62ec460f87891b7e4a7495c8a7118114a766398e51255e388c8e9924724ea2d1c916818f25b230ec722912b1a6e1d4c76d929d211d3b7663b8e5118e63b74224853f1d952b9e6b68bd525723c5c94a8c911762307c0fb8291023a3c6c8d28ae7026a2f5494a92c11d412b9e6398e51255e31dc7118c3b2226474c93a9265245a424c7c28e8b001a1d4c6fa8ae7211d4b6e58a929aa58330ec60f800d0ea63adc6fa850d205a408c3fc84b5211d3a8695c9295031e44aa76ecf1717aa48ec91b8c91176249fc71191d315fa444c2ae9295180e300476e8a8300c63a8491e90f1245a4b0471481271b4e1e0c7f78ff712fe13bc96d8eca9dbb32445d8927f1c46474c78b8bd5247648dc95c92951ed6491c5a3818f1c8a21dc61d912b1a6e3b6c0068753157a3adc76590df1bea438c86b850d096a3aac97b915b1f06408c92492e50b8217945f38be317ea40bc139849d1db94b066ba8773045e4b0477a529d8d4e35348ad4c099e2e2f5491d923715fe03a43c492b9252a30ec6048f1d253a30ec95c8aff1cc62f5478b9295183e3ed45a38e27031e34dc8958edb001a0e9c75b8c891bea3aac7c18d7525ca35f495f922ca53b3c6c97d8fb4981330ec95c8f1717aa48ec91b8aff0f124a546488f6b1762307c6038c011c463c9c8e99247181249d40c78b47245a44ac7228753074e3adc69b8da71db64a7471452f397c23b2297dce63168e389c0c785c1225638fe76c8f829df72c6c94d529da5ca32226dfc7891e2e2f5491d923719222ec443b837518e646949578e231b7e474a62ec789246e36fe5888b13248e3ea46df893704793cf672b800c99a7334c668906e9d433c5c6bb85af2136330491652ed99e244da787c88b1e1d4ae65ad92b8a54338ac7f952b99e2e389494a922b233e32445d88e9325724a8478b92ed162a4a6c97692b924aa32e466a8cc524ea28bc58a8a4f0f123c5c712929519223dac5d88e23222640d48498bd51c8648b47a1903b0436189c7508d51178e1b0c79e8bc72456467c74983830b7a1314379918d203231747b24f3da4be3cf4658846119694a8693f8e232226474c81a8bd5254235b44ce85cf246e4a748d252a197aa28bc5828bb12456467c749927f1c46444c81a8e691d2215749508bd5145e2c1478b8c91180e300428590c721a2426c35f8ce1198a330465c8fb71f7248b48498d79060e35d464a83491df2329c6c686b71a9a369c7fe52a1a5421b0c7348bb124fe388c889903525422f1c915919f1d223c5c7218f432076086c313855d252a3dac61d86f320322b0c00981ed1b7636f47178dab1df644dc89c925f167638fc2ae8f17170e)) (q (ReplayFast.packedGroup 6 0x3cc46268e431e8640ec10d86271bc62eac7548e2315ca3a3c79c8dd91c2644446cd91cb1ede320499193a71eaa2f1c11393a91e6231347218f432076086c3138ea91c462b947478dd9044e1e6c5e38459202a07b46d88f8b1e564c6c7099323197e2d2c6638d8f16f64cac5a293a3275634548df8cb2a75735d456182270f362f1c65f8b4b1606331c6c782d122fa34846918d271a824eac58182e920b54eae8378b3521161c140258c41273e49646598d050fd6003c75c53a9a63e36629d3ccbf16063cc46268e431e8640ec8df905b244e20748fb8cb520ca05bc6ab843d274b4e0479553a39d2610125bdc21b0c4e3aa47118ae51d1e33ac6788e091e56193c75e51b996f646e274ec6fd1c99363e6c78b7b1d392dce7988c4d1c863d0c81d821b0c4e378c5d58b7318923aa47118ae51d1e3ce46ec8e132222366c84891cb1ede32045818cbb1ca231dc95291f708b24c8c9ce8f55178e18c42888f970eb607b478a8e211b624e8c03284591aae27bc7958f1918b631649cd9046a747419440e905aa7372eec4fb4b739e6231347218f432076086c3138de317563aa47118ae51d1e3ce46ec8e132222366c84891cb1ede32045b9932327364a949ce91f727423d525b9cf31189a390c7a1903b1756378c10d86271d52388c5728e8f1bb2384c8888d9b23963dbc65d8cc7190210149ca8c3518623a4c5b98b7716f6363c95291f708b24c8c5a5907519e633dc7958d992662196c9cc8444a74311643188511178e3e5c0f68db115861d6c7a1903b0436189c7548e2315ca3a3c6ec8e13264632ec58191bf20b632cc6b1881d24ca27bc7958bff1b72348c6928d27267a4e7c35390b6a73f2b0c6d3875b215e38767ff8e1d1ff54e7665d8b030d56416c40e9064a3eb2d1c8fa539b9d962e1c6c753999c420eca9cbc13b1a6e3bc29cac7471ca14e4e69b8de4a7234e4481653278bd63e0a939cb8116fa49ca8eeca6126c621843b183b31c023a14710850d11463e3c8ee8be317c22f7c25a8ff7264e18fa9c8ced922594e3e86880aea71b30ec2458f98a717336484c4e3f9c7e44b29c4cbeb17de350c620908aa42f208c90b538790463e1a8bfcbad22fd36fe6a88ca31842355c31a897d1dee46dc69b91d7208200347b38ef11b7d41065f68e8526c24102685cfd313c24072818d03119ce342c70d8c3f0d36009c88a4e9997063a6488553859dba1f3c862805d02ca3f0a716ccc31c594e0e1ea905aa703149c7c58ed51f1d378637484131c724dfc5ea8e42a397472c56d8de0a6ff2c546b88e231d52189c71e8c7b1e6d4df69bd8b1517aa390a883cb571c353a662ae8b8116fa3a646219106a6f73aa49bcce2322dd4dde5e3833b26e61d6c80c537597a62f448e58c80a663196c9b04d6f9a6e2f4c5e8818f23963c84640800d0cb63a149b04e759e8a0f444fc91051d6a08649b74e2d87563e1c805d0d300ed3fae81d8f43082638e472c8feb082638e472c903b1e8635d480591051c5a07f43a9912b089214fc73a4feba0062aec8828543201708642f28bd110ba4dcc805841b13be1ebc7f68feb0b5e35ba9b8c4591e422af46ee800d21c60e9c3a991791c2640ec7a18f45207e3ad49b991051c5a400c6a98abb1bd64dc49988c410a7e12d468f915aa6e708642f290b49c5b35d46d3908520763d0c20991051cda22e477585af1c594dc622c83ed06f642d476084ef211d4dbe2f292f190ba4bc4771536da62a2f54721536b9a8631048735369a6d21f2a984cbc70a221c049848f96a6d327bc4d48b5b25114d9e67683a5203941065f68ba31d0a43846889176a6c334dc9b05173888e45ca996ca91265936965e385110c62212480c8da51fc9363e63b855d080a39446c79041188a31245bf8e76a6cb2a746f28e0122293a762ae8e9ca6c34d848bb51f197e22fb48f85363a24e4d8618c8c0ea6bf32cc702c4091c094b8e2f28f9725c63fb29aec65b1a322f1c28886311f2e2b0c00981ed1b7a372c6f98d21267a06a40138c22a6b7347499853599ff623c47ff535782ba44ca9a9c2b126a640529aacbc7067619d464c53539e2a34e40068f20a6a336340128ef4a69f144464c5301a60200329a6cc3f0d363e728d8d0951e6e3a3c8d7d1af174e46c484951afa35e42429a5c3b31c4218fa9a4c6fd26613f7676a8e4c9997332c7ee4c09987630229a3c12b05162b8a9a2cddf26454d0e6cd91afa35e4442641c9790cb6320a9a0c97919054cfe1d5905aa67b30d4617908aa6772a1c76b53399a2a08bc7f1533798760dd47c1533586e23afa999c1a71d354cc61bd8b9e9d7f2fc45f68ebe9cab2e8c4bc8e54a65f057482d91331ac635f47f34e8792f2149c32d8e871f1d3fde7fa831d1fed3e9612c8fa49ce731dc1688e731d723414637532d861a2b8a995cb7316ee41d28d5cc211ca2387c63791ab2653069c6c8532798b2423a967cc3b1f0537363618bc7067640646d6850d1b9a4b3c7f75325a21a2e9c8f45323991e40dc8888ddb174d3c3e69e8f0ea64330343b3912ea63f1e6c69e8f62a63b422c3a951cba396378298dc2270f363d5c6579014a63331ec96d8c871c462b9474753179bc62eac79b8e8f1e723d5498b8d9b162237647998e1319022e8c88853179e6e3a3c79c8f551bb640dc9898e129eab472c7aa53159bbe45e2989cdd918f6) (q (ReplayFast.packedGroup 6 0x4c5464b8bd519ee4ab489d833b26ee406464a81ed07a236c480193031576382289dc13b28161bcc918540fa62e4ebc5698e8f178e4e946ec8e1322222f4c5e891cb19024db47a1940f262e4ebc5698e8f178e4e946ec8e1322222f4c5e891cb1902134498a936d16e618c42888f970eb6004c0f68e211b7a44ec5e98bd1239632042688631178e14447cb81ed1b62004c7358ac31b4e1d6c8578cbf262a325c9b68b0317aa063c09d93011f1636e4704909119ca3694858935f1c0a4ddc65b8cb3192a198445c91e6a163144409d8bd528164e84918513b9e5644ec2688631178e14447cb81ed1c5e004c7358cab1586369c3ad90b11ace32fc64b8b03163e2f5467890ef0a4e089c98d8cb514ea4f243f593d104da48f478f850b1abe44dc85a8d871d2a302a9e8d3d11c66423c6a588c3269943be8578cbf192e2c0c84891ff27da43bc7a5935f1c0a43dc65987eb20d93d2e678940b1d3637f47a59306a277366432d8df327ba06a40138c22a81f39e4a078bc709a2063c8b88d9922764aaaa07cf2b281e3664a0091ff27cd503e2c48cbf160633c482f90c51bf94aae9fb9090a2772c0c2c48cbf20be431467b8dfca1df33c465f8b03159a28bc9568f1f21de43c47a6901d1a164f6c4f5913aa3cf2aec8014da5997e2c0c956808f21e243dc7e98d0b1ac635d46d28c949e3f3c7c606536f960609b45178e0299db35f47a0540ba7a2502a695c2271a4634ac8be5171831e04ec8b852ad811e28bc8365407a7a2394c75a53a595a63a3c9918dd91c254fde3cd9352a803089c98f535f8b12003c9af91f6a62f2f4c5e893af239632045698e8f26da4c547318ee515524c64581931728024fdc65f939d1bb2489c8df905b1c2647dc40e911120ca42446ab843d196a05bc9d253f795a63a3c9918dd91c2550069d78ad31d1e2f4c5e891cb1902398c7728aa926324c5c2ae94011bb24fdca068b471692501c6cc53f795a63a3ca008dd91c2644447318ee515524c6498b8cbf17a62f449d791cb190211649b68f43262a325c5818acd163e2f545b993f721224f1c9568b47169236647958d37031e33b40c78d3717a62f448e58c810cb611645ea93610ec60ecc6de8e21157a4f748968181211d33b673c85892766380c84c861f0cc235dc51787eb06d22a0c4638cb31f56450c67683d1088e325410c936f16b64f448f38ecb1a2630ec6a692aaa81b149c5698e8f1bb232fc22c936d1e862c0c5668b1f278e355c3cf843d1e5634e472a8f8b031e36640068abd21c632ac9ef93fd02aa0da454188c7281a3e2c55e8ddd1956063c69c8527262a325c0b793c91c9a4e045ad8d1d0dc6479c9a48dfd28123bd2a06ce79052216247d391430c4217747d8540b96b6479aa04ccef1c11501e72a8f2aa80b2b341b488c71bf2450aa01c0cd1f8d50065698e8f2646376470953ff9976416a9fecb03276e426465985891a2a32d47f953cd96064f329fdcb651f794fe65b68fb0977734dc79092f1001a2eec7429176a7ef444499186ab21214fc658193f0a7c714449f153f582ba2d1c9df53f3953a26b484653f185223ed29f7c16f268e0ecc9a053ed99e632ec1248b4523c635d499753eba3963dba9f4cd5b19e2497a96bd09b25ad4f9e65f8b4b1606331c56785891c0643dc4f8915520e545c6134865b1a6e45c29e5d099279546566798cbb207a440c5688b4527c23f4c80e8d750136354c74c932d1d4a46529f2d1cb19014f8e7cb93bb802636b46de8df303524eea9d9ccbb16064eca9f0ccf7135243146fe5107a07e304c88353df986a30c404c53dd986a30c422253db99e62d1489853d9986230d468c865b267a14ec22253d78cb609a44198bc70de637546e493d50eb637cc14e8ee8a2cb375471950799606331c5678ec520f241dc82e916505d22d028f3d1e71d693bce69b8ef2a7ab36f400993d390663e5a9e8cc131c654f3e4199016a60320cc9809302a79b162495e90f700c54f2e0aa8dfca79305bc4308f8ea78f32fc58292ad1f6a2a0c84c881d21354ab665f8b0503ee2adc95650cda19a02bc7db8d8718114f169db81551f254ef65a38b03159e1c743be8a8322ba43149de909919aa3e4a9ded0c51606331c17493bd21954f0e7168eeaa7832c0c56690091f6a047455b914321464172781c3830b7a3b12598c5b319fa2d2459490090b6a2cc49dc8f02a77f33dc6fe53bd99a237f29ddc027209d3bce790800d157a3a147798de5004e43727a8c58916062dbc7a853b9829e0cd48ae8b40a76f2c0c0078cc321314ed603190f31f794ece2c48cb699db3cec7de8fd304b233b489d53b1966a09ca597cffb1ffe191473651f5968e33dc65d8b030b6647d467b877d218a3e4a8fad00923ea2cbc65b866120394ebe5698e8f26854eb61749098a75741cc7a68dfca747089c293806508b234f498f865b1b962fd41d98e21216a319431f53a78f122c1483288db1f694ea657f829116512dce7988c4d1c863d0c81d821b0c4e378c5d58b7327523aa47118ae51d1e3ce46ec8e132222366c8e58f6f1902331c5818d8f0a4e4c8c5a58cbf274e3d545e3879b09a2089c98f8065202a36649a9875b1e56388485a8b4519e2319499580991dc22cd45b8906ea74f3cc46268e431e8640ec7099323175632049d38f6e9d3b34cc74e4b7b9a723bc29d4cd8f16e6) (ReplayFast.packedGroup 6 0x3b945548b03274a1ba42098e3915a638f4313931720763d0c9be8acf19b23d545e98bd12396320422c8631178e14447cb80131cd61d6c5618bd51c862e046c88ea922f24db47a28b7321962f4c5e891cb190211643188bc70a223e5c0098e6b1b7a1d6c7108ac3170236443138ea922f2355c27b8bdb02764f7c77b8cf31c364654722865b0b8237ca865d0cb26ba32ec0f68db10eb6388422c917916062f540c791711b724f7c7228d251a4e33949f681ed1ac6003c775939f0d4e313a9f6d05f218a37f29aecef726ba05cc58193ed220e46529aed35d1c89432e65d84590c622f1c2888f97002639ac5618da70eb642bc6d686e9082638e45698e3d0c4e2f5481d8f431c863aa48bc8b4f16a64db47a28b03198e2b3c8658cbb08b218c45e385111f2e07b46d880131cd62b0c6d3875b215e1ba42098e3915a638f43138bd520763d0c7218ea922f23d148b88db91c8a33949f0940f1c0a35bc9b850cb9dee33f46798e1b1c0a3bac00791bf21a643dc82f903f00ee45548659031167e39129d2d325263635d44a58eeb001e4e92716ce591c5a16248bc8b03197648d482f9107218a4f5c7228cf71bf938b69928527044e1e6c98d8d2b280240546ba8e451586004c0f68e2d195636c47758f8b1a2a060c0a0822f1dee39348828cf11a424cf4881934708c245ec9c289db1d314d1ea038e9102ba37f26b7d1bf1dd5465658193ed2329386e8bc8b7d1c36503c7224fdd831e3af469c8fdca7571df48628dfc99b31ba42098e3915a638f43138bd5262e40ec7a18e431d52388c5c08d9117a62f449be91cb190245e45be8b55169e2c545a8936d1cc63b945548b03159e2dcc66c8b3b168e2d247228ef71caa4c9465d93ab031e34dc5e98bd12396320432d84591e863d14209852d266235bc3b183b31b7a355c5eb885d1c422b8c9a38abd1c3627dc6b288491d5a44b44ce8d7f220a361c7d18a951faa43fc17b53aba2ca396266ccbd5262e40ec7a18e4322f21ba42098e3915a638f43138ea916e6398c7728aa917a62f449be91cb1902388c9b68cd91dee4eac722865b19fa116458a8b1f1cea4c9429389791a7a4d041d98e8515c6228c6b293c517aa4c5c81d8f431c863d145b98e631dca2aa437484131c722b4c71e862726fa45e47548bd317a2472c6408e2326da336477b93ab1c8a196c58f8b151cea4c949a08e8511463804190852712f21d8c69e8b811b222df45a78b5116064fbc7648ead023a386c29890cd1fd54f1672c82910b124f1466291eb1fe2355c6ba93b527e14596148858921a61dac29a53c58b120a4422c85270cb625e49a083b315c6359458193ad21a63ed42078d571f7a35d47434e1ba81638cc6c68c3f0d36009c7a8cd4b22314eb65818cc7159e4eb273accfd1606331c5678cbb1cea4eb638e877d150645749d690caa7572c5481d8f431e8a2c0c58f84131c724ef46788e75264a4eac6628cc31dd63fac7a88f431e8a386c4a293c49c37501c748815d1bf93d4672c8f511bfe08bc70d815d1bf9386e2d78b8317022df481e903f220e386c881910b187e466463e8e77024e26247274dffa80e3a440ae8dfe9fd726742988fb4a75733c49de903b1e863d145818b1f1c724f046ab8531281e4f1472c8291280a3e9a9e2c52702de4f2445181891cae42146d38e05278a3baa73accbb0c6a4f0266ccbd317a2472c64084590dd2104c71c8ad31c7a189c5ea903b1e86390c7548e2322f22d3c58a8b531e8a40f45818cc7163e063c66c818f17a62f448e58c8108b21ba42098e3915a638f43138bd520763d0c7218ea922f22d545a78b511e8a2c0c65d93cb1c8a34dc73a8bd317a2472c640865b031e11645678b1f0a5a4cc46b783b31cde355c5eb8e21208a4f049a389f71aca1c747568d7f215204747d14e759cb20a442c49235279a434c748903f1aae25f4207876b1cea3c84a0385351f7e00345388b431afa37d49fa4cd9a64a149c72a85ed1a723e2c722800d157a4ef48718cab27be440c8058e59052216247d3940519b2331466a8cc31c9a3fcc7758bb71aea060c0a08273220a2cd49c293ab1b163a62a02c589160642642ee9404a0173e2c55e8cab1a7217b42938b0302de3b3c9c08e4d1dd635d4662800f20154fd643b8f82a79732ec5ea903b1e86390c7a28b03163e1ba42098e39277a33dc9f093c11aae25f4a0793cb19ee32ec5ea903b1e86390c37484131c722b4c71e862727ea4dc29e5ce590b124f2a9b8c9611ace063c22c91791c262e0c5c08b7d17aa4dc469d8d2f1fd637aaa07d4071d2205746fe53a59986402e8058f8ca62f2c0c5698bd117a62f545b98e8f262a4db464b8f43275e472c640931709a24e9465f8dd91c2644445e3940f22ca503c98b93af15a63a3c5e393a51bb2384c8888bd317a2472c64084d1262a4db45b986310a223e5c3ad801303da38846de92ab17a62f448e58c8109a218c45e385111f2e07b46d8875b1c42325c5ea818f027649dc6dc93df1e3242446728da5274214fc62753a1827614445ea940b274248c2955cf2b168a366432d93dd1be606a40138c22a2cb39e48b28589178e32fc2688b03031e489c87b8cb70cc244ec95551659e562d146cc8269280242448ff8cf32766380c9b786611aee478c6858d75192a459427b833b25c544ee6ec91711b3204ec0c78bc709a2)))) (q (q (ReplayFast.packedGroup 6 0x356432d93db1c8931968cd85270f364e8c98d9353202a39146ba8ef70eb6388485a84ef1446319475689f71ab233c45a291df268e43142e786bf22f540fe37484131c7238b462591d51c864624554937f15a638f49b68b150c4e4dec58d8f291eaa04ec77b8ea91c46089c8cd84f71aae45e45e3937509a23a3c7a28c4916e640fc72c86310a223e5c3ad8ac3002639ac8ca8de11c8946566798b45232a503a81fccbb160648d49d9903f0cc23ad280dcbc70a22406a794ce2d1896475472186e9082638e48c48aa926fe2b4c71e86271d5245e40328b1b162a4dec711937508b24db458b8f4516e63ca49a08f291c5a312c8ea8e430dd2104c71c918915524dfc5698e3d0c4e3aa48bc806516362c549bd8e2326ea11649b68e8f20762c0c5a78b1716a640f47228b47277a4f2c8cd852716f63b7c805800d18ca3964871829113ee3e9c5db9405198a3f729a0cef7169239d48cd85272682149c5a4806508b22c0c9de8feb1bfe13bc85a82251e094d06722865b26820ecc71090b518ca27da794ce2d1896475472186e9082638e48c48aa926fe2b4c71e86271d5245e40328b1b162a4dec711937508b22c0c6638f45162e4db47948b731aae501c7168c4b23aa390c58d86e9082638e48c48aa926fe2c545698e3d0c4e4dec7548e2326ea45e422c936d1d1e2c0c5aa8b4f0bda466c65d93cb1c8a3fb49fb8e5916764592a03cef7169239d48cd8945057a501c9de8e450cb6440c9a05407969233f458d8b171fd63ed48049407023a16d48b08e90a2074e644fb53cb9c5a312c8ea8e430dd2104c71c918915524dfc5698e3d0c4e2c6c58a937b26ea4db47478b73168e4f2a81ece2d189647547218b1b0dd2104c71c918915524dfc58a8ad31c7a189c9bd8ea91c464dd49b68e8f20762c0c6248f45207a440c4538ef31a6e39647788291001a1d4c55e8e85195637946be93f31d32466c29389791c9a3e3c68a8d7527853a662c48b03197648d484c8e9906d2111c7df53f79aae1ba42098e391c5a312c8ea8e4323122aa49bf8ad31c7a189c7548e2316362c549bd937526da3a3c2f68d37233632ec9e693f71cb14176419865b2776405289dd3b702aa4efa8b0d14320de458454f51d59c5a3ca47a1903b04362eac6f1862723aa38b47a1903b275e2b4c7478acf22763d545e3905d1e5633f40328bab1bc6472c6408459262a2c0c6638b1f1e52312c8548e2d1e8640ec9d78ad31d1e2b3c89d8f55178e417479580651756378c8e58c8108b24c5464b8b0315a22c7c5c48c431892312c5b98cbb19e64dbc65d8d5519fa4c545a28dd91c264c8c8ff8b03198e2b3c5ad907916e219dc933536fa74a09a432d93e31cf248d49d9855d0cc2418c4f7936f1c06342c33b8c951b1a502c27b9376a15346bc29382270f364e8c98d9015274a1d6c5a28e21216a35e436c8a2318ca3254763809913ee2cd46ac91df12be055485190a9276e3d3c8a08cb50b6a07047d251d59ede472c8ea8e8f15ca3aa471151d5950e3ce48ea8b11190e3b5a75acd5709ee478c4fc8eb4a2773d0c81d8ad320ba3cac5a48e631dca2aa461193232626384a82ece2d1e8640ec9d78ad31d1e2eac6f191cb1902116498a8b0315a22b3c58f8b7320ba38b47a1903b275e2b4c74780651756378c8e58c8108b22c0c5b9913b197e5034032903b1756378c8e58c8108b24c5464b8b0318864e74355855d278e2d1c9d28d371fda39e47018a2f0cee3634a0584ef177550368d785ed1caa3e2c76f93a5001a31945a390e3281a27dc2ae8bb7237e489c65a9380a2773d0c81d8e631dca2aa499193131c2541767aa8bc702764e6c80a879b0c6246bc73c8cbb0b1248d49d990f720ba198489d90aaa73704ec03284590eb607b47108db11e32316c62c939b21692eee42e8bbb176a4bc29fbcc3b02ae17046f28e010642302462c8f98984710f49e353a59bb2366266cc2bd2059378632d93e29fdb196c2a793311a6e0ecc6de8e21157a27dc62c912c9c5b38b47f6903b1e8637848c48aa89fdb2f445e98e2d1ede472c7318ee515524c6479b8e8f268538667c78e191fd94df66208d390a7e12d47c28753157a456c655931798fe3932977ceb725de456a716ce2d0dd2104c71c8ad31c7a189c98b903b1e864df45678cd91eaa2f1c5ea8e431d52388c5e98bd1239632048bc8b151e8a4db47318ee515522c0c5b993a51c5a1ba42098e3915a638f4313931720763d0c9be8acf19b23d545e98bd1239632045ea8e431d5245e49b68c231c8a11643188bc70a223e5c0f68db10eb638845a28ef70276063c89593df030232229d2ce59274a2cec5e384590c4e3aa47118b15168a3bdc0c793f7027616245e38b8317022df45aa8b4f1e863d1481e8b0317aa32ec91a93b321a63a4488386950ed6440c9c3853522163bac6b684611cee30ec80c9407030236b49728dcca7ef4fdc99253a59c8a50049929235220e4f5a611c4590c622f1c2888f97002636f43ad8e2103da196c6f993dd0352009c6114e2d8dd2104c71c8ad31c7a189c98b903b1e864df45678cd91eaa2f1c5e98bd12396320422c8bd51c863aa47119179162a3d1481e936d1cc63b945548b0316e638b437484131c722b4c71e8627262e40ec7a1937d159e33647aa8bc717a62f448e58c8108b22f547218ea91c462d3c58a8b531cc6) (q (ReplayFast.packedGroup 6 0x3a3c64b91a917d630845f68bef0f121df42ae8d8f21922d6c74990f3168e470c0c78f8b187600343a98abd1d6e439c74290e31bba14341fe8175181e447c3d48273266a3b6c6be80931dea2f9c704908f1d3633bc811915b145646b467389a71fbd43ce58f8b73193e2f547218f4320763a3c9d5871d1e721e24855806321e61df48628d8f150638b469c92350efe2ea45d18c81175a308c711883515524c646468aff192e2fb45f78fab247a1e7c8d6818f1f16003455e8e8521c6377413993350caa3824763811d19ba470c9798c0f23ee35f44e6896d1f613eae64b91a90f122d6c7498d3917fe2f547218bf117d62fb45f78cb31a2a063c7c5800d0ea6438c69687a91a9a0af4765527ba4f62d1c8e18fab1bb2384a7d5d323031e3e2c00687531d6e3a14871850d26c6303c3d4827323ee35f46bf8d4f17ce19541488ec71f5625b43cf8fa11b1e46b40498441057a2cc293dcb7317aa390c5f68bef15fe063c7c5800d21c609cc6a7865524f63e9a804cf2b20122d2457f8f39192e46a45f88beb0f121c743be8a830aba429c86290c716b642ac749843d247a4ff46598ef51a2a35040a08d491e22470c88f81ff0ec6380469680071a864af47eb50099bb22bfc5a48feb192e2e9c5f68e13264647446e890091ada0a4408e8d4f15d63b1c9cc815d24ea477c8e18d3d1cfd4a564a291bf244e3bac662822f0b5e4a52666cb4919e237f2574cf8b031e003487182730f52353c32a8d7f1d5a04747cf4cd3974233f46798e75169218d47f58c0d226e36247da900919a6065c5758ae922ba45a480e8f3b04f206446668f35227e20e47ed52a9968e4efa8ebc99d236d4e668d48bed17de363c5ad91ad187619fc749928d088a385c8fc52bd904a3b2a788ccf1260e337489f8c0ca7fb33d47bc9137004a3b127d0c0e910023ec43fb8fa09d7b34e43278ebf1da20e9c75e4cdd99d63372979cd3926c629846de8e85157a228c9798ebc9c5b48d45b98c9f17aa390c7a1903b1d1e3ce49d5877f17522e8c6408bad1846388c41a8aa92632323457f8b1f174e4f347168b73174e327c5ea8e431e8640ec74793cd246a3ce49d5877f17522e8c6408bad1846388c41a8aa92632323464b93fd1e22092495e8b472386410469b82a1001a4e643558cb926ce38248f88bd726054e66711883515524c8c9898e12a57b2dcc64f8bd51c863d0c81d8e8f1846388c41a8aa9257a1aac99193131c254af60ae8aff17da2fbc80492bd1a9e2bac8fb923b23864d840c793989e232e9c9e68bd51842363c6ec8e132646063c7888b472386410469b91d7001a4aa48964f118d562bfc5f68bef1f6a3c446b6899d023a353c8d68ec704e629c470b8e949c5b3cac5a486351c5a3ce438e877d15062d6c94490aa9c5b40245748e2d26464c4c7094e2d99e632e49b4901ca7334e6413952a9813a4aa29d5cb1126894ae67099322a7fb2e9c9e68aff1e7246a43c48a8300c63cbc2ae8d8f21e22d6c6ec8e931c264c8c58886ab19721dfc91e936720d632cc7048d77145e19dc697864f235a363442e853f1a9a44a43a98c4122b5308e5b98ca30c4e3aa266ec8cf2261334e124878915fe40247da8ae90b6a41bc6698cdd203948d691a903b1e862f547215235a46a2dcc64b8ba9174632045d38c9f175a2f547478e432072388c41a8aa9263232349e68c2317da2fbc9fe8dd9237e32cc68a8d390bda2c0c7099323031e3e2c65f800d157a489c8718cab196a4ae413953fd9a7217b458191a918422fb45f78d8f16b637647498e132646063c7c58cbf001a1d4c55e8eb71bea438c655850d04e6353c5ef8be70caa4ff47638a83023a3eac3cf91ad1e0a4a3443b8b3098473cac5a48c232646376470953a796922c0c65f843d274d4a567f7860b0a1a438c715929504e52cc68479183896a408a6e7cdcf20454f368498ddf206d39fe65991f7196a0b7453085c102ae39fa9d3d3a720b54f066db8feea52f34f494b5235a46a40ec7a18bd51c8548d691a8d5516e6325c8d48ba91746320464f8bad1d1e40e4711883515524c646468e751e564f046ec8e12a7834c8c9ce86ab1bb24f046cc8b5b1a6e4104749800d1f9d48d665d8b0316e6325c8d48ba9174632045d68d57246a4f3481d8f4317aa390a9e6cd5716e62ea45d18c81193e2eb45f68bef1d1e40e4711883515522f6c5ec9319191a4f0473a8f2b23864d841d98e2104e548d68fb8589246a43dc6c78b5b1d264f345b98c9f190e3a3c81d8f4317aa390a9e6cc8d279a2d248c18b73193e3a3c7958dd91c264c8c42e92ad235939d667e8cbb1606331c5678b49275a2cc473a53c199762d1c67b91f527564f025b9c6e9082638e45b98e2d189647547a2936d1c862c5458d918922f22aa49bf8ad31c7a3a3c313903b26f63aa471193751e523d542688bc700ca40fc63286e9082638e47168c4b23aa390c8c48aa926fe32ec81f8b1515a638f4313937b16363ca47aa8ea922f201945e3937509a24db47478b0327b61ba42098e391c5a312c8ea8e4323122aa49bf903f162a2b4c71e862726f62c6c7948f55178e3aa48bc937509a24db4747903b1e8a31245b986310a22406c82e875b1586004c9cd8e45215e369c7358ef7168a33c489d8eeb1c0a503c0b99194a7b739642c4909902aa0af437990190eb64e6c7108ef713ee) (ReplayFast.packedGroup 6 0x2f1c8bd8ca30c4e3aa48bc8b2117d630845f68bef0d864efc722870117fa49128bdce5922f646dc3618b0f0eb62b0c7109389235a423a8bdc46113f245ea5fecbfd0eb638848d690b6a21f2fac6108bed17de314a9dfcb21234e46840ae8b45277d47165828cbf244d426e3798bc727122b0c3619018a35b01941394cd389de3fda726cd33150a3afa8d4c4b525ea1e0c7f74bfd9882350c5e38bfd24894c765b98c9f17aa390c7a1903b1d1e40445d48227192e2fac5f68bef178e4c746948dd91c264c8c5828b4b23522d6c749855d1e722ccc5a2939712be05547a6886d1c9a2f1c8d48d8f16b63a4c62193891d362b0c3c1930719a646b2726cd8d16e245747a7531d96e6325c8d48bd51c863d0c81d8c9f1e562ffc5ad8e9317522f1c80882271a724c72694d1c31a7a3c344458f0f1e021d8c7428bdf12fe422c4518d291c9946b613691aca3af31046a18bc717fa3dca96fcd8726664b7c7f7526996e249a29cbccf1168a37f2999c55d26a23bd4621933298473bd46828d8d26a211fc77c4d0f9a123be2808d01123ee2dcc64f8bd51c863d0c81d8e8f27562e9c9e68f391752343c6118e23106a2aa464b91a9272e3cac8eb909b1a6234fc5ad8e93238a4a943bf910f13de47fc9898e12a21f092488784471d4e49c49a2509ba3ae2f547218f4320762dcc64f8ba91a1e3a3c5d393cd20224e5c79591f71846388c41a8aa9192e426c5d393cd17aa30845f693951b1e477491e8dd9049235f47098c0f264647fc3b183b3197249c48478ed123c62e2454291bb088e463284dd09b257227bc8ff93131c254ae65b98c9f17aa390c7a1903b1d1e4eac79c91f7254a1dfc4ed80e904922ea464b8c2117da1bcc95c8c3b08c227e49008f3b1afa2bc46078fbd1c022074190917f1f714ae68d692b906423c14829509ba3522d6c7498ba7279a15746c68dd91c264c8c8ff8b05197219dc84d87cb23c635d4223882313f230ec3798ef519664da48d651c5a79a15746c693511dea37645b88d011c264c8c8ff8b05197219dc8e252b99b5a1b0c587cbc709ee0cec80c51d797aa390c7a1903b16e6327c5d48d0f1d1e2e9c9e69011272e3cac5e391f727563ce464b938915861d8c3c191d71a6248f45878249254a1dfc95c8b73193e2f547218f4320763a3c80891f7174e4f345d48c971a1e4e5c7958bc72712475c698923d1586355c0b991ad06761b0c80c52b999a646b44fc910f9e76478c1d28cb9221e4ae291ed3ab174e4f3479c8d8f1bb209249528e130efe4c8c65c923ca3af2f1c9c487830ec62b0c9d58ba7279a3ce45f68c0f1afa4774587824901d24a943bf8cd3235a05cc9004cd38de62f1c27b84b5131240646c4cbe72045480623089f91e762bc47e14b0fa3522d6c7498c43174e4f345f58bef0aba3a6c6ec8e13264647fc88f8ef5088e069c58791ad09ee48028eecba7279a33cc9d58f391b1e376412480e9254a384c3bf932323fe32e4932901d03ee20745788fb0a72f2f1c5f58c2117de2ffc09d8d37199a2ba49cb800d1876439a666cd3727121d4c0c08f6695d304ec5ff8bc717aa423c6448ac30ea6383c790897f17ca4062808cd0f17521c045b98bed248a004c6de85c11be548f66ec8e091c2647fc9b352458a222f1c9a78bd91f2d4da644d81ff1a92480a687cba916e62e9c64f8beb18422fb45f78bd51c863d0c81d8e8f279a470c67b8d0f02ba314c7958b451bf9314e3618bc717fe063c629827312fe38847074d0f96e6327c5ea8e431e8640ec74791c3174e4f3467b8c9723522ea45d18d8f16b637647498e1326462c1465c8d0f16e62e9c64f8bd51c863d0c81d8e8f279a3764709932319722c1464b91a916b63a4c8e18cf71752359c9b48c97027646a45ad8e930a2248c29b4cf2b168a47fc9b48d0b1fa637f4582895f02aa43147a69245247a101c43693fd2021343e8fb8d0f17d630845f68bef178e1bcc6294d0f9e562d148ff93691a163f4c64a8d7513f246b427b85e50ffe4a347fa860b1e2a43846878b178d86405a629c6c3031e04ec5ff8bd520321d6c56181ed1c42422c6d8863f1e323164629908ea2ff361c7c1531d97d62fbc7e78c3b26392e0e6288eca97532dcc6518627174e327c6108bed17de2e8c37484131c722ea45908b5116aa2e0c79891791c2a465c8d3903b23524684749878902ba2004754917f15fe2c5c5748ba116923fac8d68945199a391469e927310ee477472c82911f4e353c94a8d89126e3ab433f8e951c2e111258bcca30c4e3aa4711917f15fe2c848d391a1149e1bd4124878917022df458d8b17174e327c8cd8cd31946189c7548e23233645fc59091a72342276c5d18e15193e465c81d8f4322f22d3c5a8818f23ae2d1c7228d37208236fc0068ee3225a46dc6c3899d1f6d475e65186271d52388c8cd917f15fe2c848d391a102ba1e245d18e15193e465c81d8f4322f24aa47228d37208236fc0068fb51dc6475a5d4cb7317522e8c6408c9f175a48d46118e23106a2aa45ea8b1f1c863d0c81d8e8f26323ce464693ab0efe38b48048e2d246a2dcc64f8bd51c863d0c81d8e8f1e724eac3bf8ba9174632045d68c231c4620d45549319191a2bfc64b8c2117da2fbc2f68d3924f638b469c85ed17fe2dcc5d48ba319022eb46118e23106a2aa45ea8e431e8640ec98c8c8d193e))) (q (ReplayFast.packedGroup 6 0x441468a84e106924a827a2c5dd1d62363c0ae929119222ec49a183b5183e39445ad922f1966500c81d821b25723bda8c3cfc31f7e220c2c48e4299674afc6ab8c1f1b99500e7a18cad082635d4194822f06c631bc775910519f23414a0152779d62388c5e38d8f02ba4afc6ab929124ee4812721d2cb26d208f25eacd59228d36fe8ee834d1e3636fc5ea8d931c863d0c81d821b0c4e3aa46594dbf96b63a4c6df927f1c46307c72892bf1aae32445d88c15257238948e98daf04da38ca8fbcbd523ed4c968c393249c6738cc7a24dcd97aa37328d8d18723614c4e8c39312a42730fc8fe522d97aa48b2638cbd50dd231c490991009d1b2f547464e919d22467a84ad1872129398e7318e26989f2f54627505197aa414282acbd520a9414e5ea9052a16f2f5485b508f97aa423a63dd18718f532565ea8c949c172f54705510da30e4432749ce93233d3b8e5ea8e42995b2f546564dbf9b7e17740ae913319e2389495f8d57178e49da6dfcb45257238929b4cc9117622c448b752cb99222ec4589916ea44f2c0c913529199e22d148994cb398ee32cc0ae92909967389495cd2bf1aae2f1c93b51e3a3ba0d3460f91e32572363c728815d15e232cc5ea8c1f19222ec49a18d8f02ba394465684131c722d6c96e922f22fe481477b8e23043640ec72c91d30bba2f545898b1101d205746568413183e47142308ae7047a3bac5798c6f0f5620949658f64996738947b68f432076086c3138ea925212bce67c86b322922bcc7e1517f99e22d146fe4af19cc632445d892bf1ed639147138f1d16b6481496e922f240309b48b752b9a33e478c8ee834d257e32445d88b5b1d623a4c78e8e251e3633c45a285dd2266057493f8e2322de09b49468c72a3c7477495f8d57178e49da97cc1811d954c0e8cf8d131d2546e696c8181013a46e26e0cc1f16b6370496c8e509b83398c8cf8f451c462d6c749927f076a05747138d87182a3ac478d85dd14e2344c7198cf90d6645245b58c789b3b32448498bb11b394cae95f8c911762023c8b751dd9cc64afc6ab8f6b19222ec460f91dd16b63ac47288e1f265639147138ea92226189c849821b247a40ec90292d91b824c0c7b3912b1952349c6728d3b0a9e31bc97c8d90a47b4afc6488bb113de45ba583cb07161641d2995d1dd2656307c8ee8eb11ca22d6c95f8d5725b237040c7912aa6574cac9bc922f257e355c6d7532b9d6232445d88d8f02ba424c8898e23240a33c45a28dfca6f332445d892bf02e6023c90293789b832f1c95f8d57001a3c543619018a5f32f5460f8eb11ca22d6c96c8bc71c3e363c1da8cad08262de45158d9525f23704775922f05de341474b8fc4a3bb4afc6ab8c911762307c78e8b3323ba363c7b68e511e8640ec10d86271d52388c889909319ee474c5a58b2313de4cac71292d9178e48f495f8d571e2a1b0c80c523d801a063c89551dd99222ec48ee911321264afc8e9808f247a31ca78ece631ed639147138f1ca47b4afc6ab8daea3bb461c7a28bd51c464afc6ab8c91183e30545e392db0d8636bc88690191c662b0c0f681731b6238bc7128f07031e423c0c08f18a3832afc8e05345902e3f329ffcb4915f61e249ff8ab71f69394e4de8e52a35b1a6c88c522198fa48828dbc62107d23f0a9b2cd3f1a8e4d929facc3b27e92ff667d897d24554efe143912ca2f7340c18783c122b14a2e0ae928b1f252dee581922719c22b6a887d10f1fad2ba66a38c3724053dbe6468f6ea4971e7c9254d2996da4522808ccbb20b54e5e18f8c789743252c72f4e1589f2397a8d0cd3d22494ace661800f1a0a245495951238e0244925d9d0191766326256dc1c725f54c562b38d411fad325e134865b1be53b963cd8675279d394e69d870d1ecd3b0e61c902c9f13328c3138ba719d233cc6f590931c2640da7f2cd470ee648843b08fd6a34b43547448e6d1c513d567b88f54989b366c5728e1322213b3e91c9236a3ef382c728863aa6c32d6c9178c731e624d848fb926b257e355c69b8d6d031e3c840068f151bea3b3c6268c1f1ca235b417f91a525b23a52767d2370d862f1c80c53619eda3d0c81d821b0c4e2ec49578e232226363c1da8c4d1e6249ac95f8d571ed6384c60f8e511922300c6008d371ada474c0c78f171e4248dc00686ab1d0a395c849936114c23b3c14992431fca48b46f58d7d123a35d453a8c6f192a341467787e31f8d4e569ca919f1f123a4a8cfc4050c762d5c7a2919f16e63b0c6098e109d873d148cf8b731ca63b0a8c3caa9106a388c8c38e631dc93d167a28f432076325c8cbcb5d232e4c52935d26b16e52b5e56b8ad1150e2b6c89151a79d3e30847284e9f97623a7c5b94ba9987619fc5d44b219756378c9f5510fa232164a98ecadd162646168c2916e95cb32746ec8ea91dee388c5728e3c9753344c9c85039a0722d747474b738dd2104c5b98ba9263a2e9c8879311044e328c3138ea91642469c8d0815d22f22fb45e38e1517421b0c78793971c894c7698e8b73193e2f547218f4320763a3c8088ba9044e2fac5f68bef178e34a469c8bff178e089c5f58c2117de2ba49c487531f152ba65748b7b001a439c4bf92769a533cac694815d272d38565f58c2117da2fbc629510f974e443c5d08b21234e46844ed8ba31c2a327c8cb903b1e8630845f68bef1c72) (q (ReplayFast.packedGroup 6 0x478c5d88c9126ae388c8e98b2328063c749359237168e0a4457f85dd20be500c78e91e324d648dc5d88c9126ae388c8e985dd15ce15746d58c731e4e3b8c7a1903b0436189c5798e2516964c349658b4705222bfc5998edd12be05547a690cf00c6103c7d38aed22ba3ec41748f4e9dbb2d6c74985dd1a724afc6ab8f6b1c263b7466e8ef51bd637b47c58329233d417e721858920be4264862836927f2451a573cb4705222bfc3c4815d15ce3aca9abd4031e3a478c9359237168e0a4457f8d6716b64d5c77d8b191d26335493f85dd244e1e240ae9147047a2bac7d35403a8063aa47328eb11b1e05743c491e319223df49868e630bba36d48f192eb240a3ac46c78f7d261a398c2ee815d0492359c6568413257e355c63d909516463acc67b808f243e37049178aef10ee4b3480192170a1a35d479f8eea9b6b48dc57f8291168e3e9c899914719ee2bac759910ca8073ac46c7815d0f12478c95f8f6b19222ec47118e452226474c2ee9035164a3acc91b8291168e2b9e7d38aeb228d3cfe2d78feea61b4afc6488bb12226474c81a930d21253df67be8f3f245d4bae7588d8f02ba478c5798e630bba4a42579d2bf19222ec488991d3206a10f491b4f7d9d62363c074815d183e39445ad91e3195a104c95f8d571b56118473185dd252248140c78d391e421d4c6d38f7d0bba11847588d8f01d2057460f8e5116b632b42098af315ce4baa7beceb318f648dc5a38ae71dba4baa759d2bf1646489c7594f3f9d62363c0ae8c1f1ca22d6c6b38bb11e7e444c73185dd252248149618dc29e7f3ac46c782d1183e39445ad8d671922478c6568413257e355c5d290351bb648dc5918b27087a48140c792c31a723c84966800d157a14348708cab1e7e4ce47758f7b1efa31ba6e1ceb11b1e0ed460f8e5116b6478c95f8d57174a063c69c8f21259a003455e850d21c232ac79f94031b853df61948dc39fee2f8c7c753118a1a34e495f8d57183e25844308eab26213ace5888b130479467e55e8bd59bba32ac5ea4daba57e32445d8911323a640d46d54bd5910a2f52900d2bf1922443484a8dab8f3e48da988ccd320a5306e4b08b5b183e394410b8c6f25ce13ec9644bd59fe634745ea8b9e9967273477551e38de632448f18cb318363c749888cb318363c745a28cf123c64afc6ab8c1f180a30046d58b4519e2300c6009201168a33c495f8d57180630045ad8e9324fe05747b980131cd63e6c6be9132a403388c900919f002639ac7598f9b18e635f46c7815d228936ae9ab8e23240236ac7b98dc30eb632244fd8f7d1b694c4691e8e2326222d6c749927f02ba33c45a29357257e355c6018c011f0235f47cd84891b5a2c5a988d3111dc63d0c81d821b0c4e367291ecc911762444c91e9092a6af3c6c5ad8e930bba4d5c93f4dab98e6363c0ae8dfc9837307c7588e511b1e2d6c8f192bf1aae306c96e925b245e31bc5e38f73158636ec6d58c55240d306e6598c1b23c62d6c60f8eb11ca22bc45bc8d951872363c0ae8f651c5e3e0c6be929095e32d6c60f8eb11ca2387c6c7815d1b222bc46be929095e33d9415e8e2f20513d6661d8f589837307c7588e51196635848f18c911762306c60a8e6315e24774889923d245e424c7be8f65233e43ac717875b002639ac7598f771f0640a461c82bd216d36d68f192bf1aae306c60a8bc718763dcc6da801303da436471792d49efb35041948f7c9967478c7b58cb323c64afc6488bb1183e4a848f18f44a543389464e8b5b1d62394475493431c463bdc10d903b23a62c9c950932b23c64a845ad8c1f1d62394470f8d8f13b636046a88cad08264afc6ab8c1b182a36145e38c3b1eca4b446d786c321d638bc756922f1eb640b42e78e971eee0af477f8d911aea4d12995cc6f1762388c8898d811aa24afc6ab8c911b5e1b0c9178f5b26560f5c93b9092996739147a29204a543307c7588e511b1e2d6c95f8d5725ba48bc92d8c6f251e36545e38f7318aa2b0c6dd9248a4b7387c41287ab24b545ee5b7917a9e8b3d946d892bf1aae461c7b94f65a57e355c0f686c3202d461e95f8d570eb64ba40c7912aa5d3307c0c0809d1911467e95f8d570d86405a6dfd2911c8947767b58e451cc6480490251e3a3c647741a68cad082638e495f8d571ed62ec460f8dbf1c8a398c78e8b5b22263ac46c78e511d5203a4313821b207639647a1919f25d23ac46c780e90d660fa42309186a5d331bc6a09201240a3e143a98abd074e369c71d92e91eca3bac23089cd237e3d147de8e431afa148c88280591e163f5c49292a0a33f36fc5ad8f1d1d62307c728919f1b7e3c7491791dd23c60ca4659519f98de3c749178f6b1c8a3ac47548627043640ec7a18cad082638e48ee834d1cb2363c0748e6323c632cc6ba822f06c63bac88289cd237e390c29183e91f814a866a290b69e8b11845735201a57e32445d892009c93392465350ed9a8243b47b252b99c3e4afc6ab917f1b2a2de46c88d6b057a40a26b5c9431bea38ec3058d6b1e1545fe6a28c39240536fe8f191dd069a36fc93bceb1195a104c71c92771cb2086c6488bb12686363c0ae917f25723bda93bc5dd1d62363c0ae929124ee2ec48898c91268603a460f8e5116b632b420992bf1aae3d142308ae7230e35d4359837f18de350495c8ef7043640ec7a18eeb25d2) (ReplayFast.packedGroup 6 0x2214327894b1a2a4c0c8948ed51fe53cc679893579ed63ac48f18b5b1d26057493f8e23261a2bcc7128d3928063c6c6d58c7310c24afc6ab8fcf251a292475b93369e633dac7588f1d042e33e48f1926b246e2d1c8994f6ba806478c7b58e13183e3cc46c78e5102ba4d5c7b68d8f13b6307c728940323c632b42098e39257e355c5d78dc7174a2d6c70f8dc3245e36ac8b58e231cc63aa49028627043640ec72c92d925fa480469c8f85001a1d4c7bf930b168e4b246018c0500de4ada964d2c9191a3ab461d815718de31ec2e78edb1d2e2c9c6c8908f102e3a2c94f8fcca617478c6e1922f22d636ac7119205183e2d6c7288e1f257e355c96c92fd24023e140068df5195a104c71c94031d52189c10d8e5920764b240ab8e9518de3ab474b85cf23c6370c917916b1b56388c9028c1f16b6394473192d9195a104c71c94031d52189c10d8e59257e355c5d78dc7174a4c2c8f18dc3245e45ac6d58e23240a307c5ad8e511c3e4afc6ab92d912fa48047c2800d1bea1d4c69c879f195a104c71c94031d52189c10d8e592076363c4ed8c3b02ae3a5476d8f831d5a364484783d7102e3a2c6378eeb256a2ea2985cc8d18f6023c84a8f85001a37d461d815726163e0a7b6d26b1e3a3c6c7b6929b246e3d0c7118b4720762bcc986821b1c4a189c8998cf919d637ac5ad864f1a724afc6ab8c6f260a1b8c5ea8abd22514a7e48a8eeaa5fb4afc5d78dc7174a4bf2964d2bf1aae34ec7b3800d1bea30ec0ab929f25912ea627c8fcca5b3307c96c8e509b872d6c60f8e5125ba370c8f18f6b1752370c5ad93571b1e0ed460f8e51195a104c65a8ea90c4e086c81d8f43183635d427d84090a8631bc775910519f234140668fc69837306c6e191e325752ea67228e6315e62ea490252bba57e355c60f8961257648cc25a860b19a6414260dcb5b196a370c4308c1f1ca2387c9ab8d8f02ba4afc6ab8961266e3adc60d886112c24cdc75b9291240a34e47734c1b9b222de46ca8c1b168a4b125eacd3317a932d66e18c1f1ca22d6c70f8bb123c64afc6ab8e2322264c3481a8861246e2d1c60d8d9516f236442778ff70c1637d47824c1b92c24afc6ab8c03180212d47f7860b1cae4c2c7f05337a57e355c60f850d1fea3fbc27784b520a5370e5ad9357183e3944a018c911762478c9a18cad082638e47b58e591cf2086c3138ea91c463914579930d1dee4b0c6e15357983e39446c7940323c632b42098e391ed635f49ab933726ae35f460f8e511b1e500c6488bb123c64d0c7b58c1b2076086c3138ea91c463914579930d1c863bdc8df8cb5183640ec10d8c911762478c9a186271d52388c5798ef7261a34e46d58d7d20be48bc4308f3c996b3db49168cb516b6085c637930321d94cde72c8f1b1cf2086c5ad86271d52388c722905f1b564c347218217245e46fc6378329266d306e79891e31e863b8c5ad8c1b20be3aa491c922f1b5645ac7318c9d042e4c0a60dcf311e863b8c5ad93571afa307c7288d8f23c632b42098f6b18363bbc7988f431dc62d6c6be8c1f1ca2478c7ba8f311e863b8c5ad8d7d183e39448f192bf1aae300c6008d3915ce34e46be88611e792b9e9178dab1cc6085c63786e31ece003472b81571fc13dd664e8af31cc6085c6378d410dc645ac9178a4925713bbe7548e231c8a36ac7218217245e31bc8df8861266d306e5ad8d7d183e39448f192bf175e371c5d2930d1cc6085c6378c1b257e355c6018c1f1802292427d8fe11dde219c305872d0ec23fd478585e509de42dc7ba8d451a6a3f5a60dd22f25fa480291ccb5b183e4b74728505f96b6307c72891e31c4636ac96e922ea66f43b477552fd811e25f497e516ba57e2ebc6e38ba50a6209b497e5357983e3944a0191e3195a104c71c8f6b26ae35f46c7815d183e3944592940323c632b42098e391ed6384c95f916b266e33746b6905f2806478c65684131c722ec481a923918f6444c313821b1836396282fd23706de047482f8d7d183e39449ca8c9117624d0c95f8d571ed6384c6018c0115ce307c7288f31195a104c95f8d571e863ab47718b5b042e48bc63792e709f64c3c09a8e570c163fda573d03b0436189c7548deb1c462bcc9868ef71a6646e47b3800d1cae3f8442b8f9aa0bf396478d821b16b6085c917862718de4b9c7548deb1a6a388c986832925714d5e7228e631e3a2d6c7548dab15e648bc3138c9d04364b0c72c8ba9a3c6398c6d58f1d245e4c3495f8d57259a4c4279ed2bf1aae300c6008a491e7a3d9a8b5d40323c632b42098e3917622ebc6e38ba5168e3234767903518f6189c8898c1b22d52c968f192bf175e371c5d28aff164a4bf663d8c8ca66f363c0ae8cdd183e3944a0191e3195a104c71c8baf1b8e2e9499b8e2316b63aa465482170c4e31bc10d8d352076396497e8d8f02ba33747118ca90f124e547d3893715d63ab48ef815706e22ea490252fd991a306c63d53379b1e05743c491e31762444c6d58af3261a40d491b8fa7126e2bac8988ce519f235f460f8e5128062d6c637925b195a104c95f8d57266e0c8475b8f671c4a48bc19488772571306e7118b5b183e394492e821718de496c95f815718364b2491786e3011e480299bcc3b1f064cdc0ab92fca807478c6488bb1280649ac78e923726ae388c8e9905f1b1e1774573505fa57e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x409a920cf6b18123c6c6d38c3b1a7a307c76d8f83211e07fc6378f7b245a34549204c05857a423a95cc1ff06524ae2601d2dd10ee30ec95f8b2716463dac6568413183e182c3c18df51e0a3e0c84781ff096a456c6378d4d1ef63baaa01d02317ea2f9c139523d9c4648f27cfcc1f0a7e11246444b199ed64afc6ab8d37031e3c829b4d3691632388a91ed23d1c494bf614988852009480697e9200a41b2f1c9065283831e2f1c3619352a6f332445d892bf26f2424c886911304da4a0a7bfca2b18f12bd69578e2315e64c347c58e249df729848d052cb995a104c9658e2316b63bec7588ea90c4e086c81d8af51d5a3dfc7cf916b245e04d4a018c1f1ca2300c6028655203e266c71792dd1d293e7e9658e23240a3dac65684132596388c5ad8efb1d623aa4313821b20762bd47569403183e394474992bf1aae46e494c800d1bea3a5257ad403162631ec7bf92372596388c5ad8c911df63ac475486270436307c7288f6b195a104c71c92bf1aae2bd417f836f1cb248bc61d92a725ba4434810863519392bd6a018b1318f63dfc91b8c1f2596388c77d8eb11ca22d6c749927f10022be457b8f6b257e355c61d8af512fa18d4917920525ba34dc9668edb031e14348299391096a35fc8118d791f3d2bd660f8c912596388c77d8eb118763daca018b1318f63dfc91b8b5b1ca2387c749927f10021e2457c8af715ea4afc6ab910d1a7a3e9c5a492051db6063c7c591b91b224e443a98db11afe423c4ae8f9f1af2205c8c1922ea54f3dac69e92a6a807055c9658e231df6500c65684131c724b2c7118ea90c4e086c72c8cad08264b2c7118b5b1df63ac47548627043640ec1ba8ead18763dac95f8d57183e39447498f7f22d648148dc9299001a37d43a98d6d24fe18dc5cb8b87251e423c63782bd03fe409a5cbcf6b257e355c60f92cb1c463bec7588e5116b63a4c7bf916b240a46e494c87531c3e49fc1da880115f22bdc7708d951b224bdc40b8c6f1f3e0fa43598e97172e31e2a01c877245d3dfe3798f6b2596388c5ad8efb1d623aa4313821b183e394470f8e9324fe32b42098e391efe500c72c8701262231bc78b8d911dc2340493c92cb1c462d6c77d8eb1183e394470f8f171b223b8465684131c723aa4313821b280639649888c6f1ed6009475d9204a4f349e46ba92cb1c462d6c6488ea90c4e086c81d8f431d2649fc1da8b131ed632b420988610812150c8868eeb220a33ec7b48fc51afa1f8c9218d31195149e6947922e9e2f32b420992cb1c462d6c6488efb1d623aa4313821b2076307c7288f7f1c72500c72c931118de3dac3808d751e863a4c93f83b516264afc6ab8f171ed649e42e092429e2f48bc43084090a864434775910519f63c5c68286dd193a069c7e2527999222c4c7b58d371a7a4de48865403a596388c5ad8efb1d623dfc7b58c1f1ca24afc6ab8bc71876500c61d8bc71ed64b2c7118b5b1df63ac460f8e51257e355c6c392792596388c5ad8c1f1df63ac47288e1f257e355c74b8daf245d49e663781ff1f060c846d686c32031500ea018c6f03fe496c7c183211b5a1b0c80c4f7f9ed64b2c7118b5b19223aa4313821b20763d0c749927f01d22c4c65684131c724afc6ab8c03180a3dfc8868d3d11162f1c93c8c991cb21d6c0098db3195636f47f18f8f234234541a48be317be35f47759105203e06847568259139a082c7d94f7f9efe4b2c7118efb26f248bc9658e2316b6307c77d8eb11ca24b747548627043640ec749927f093e2be457a8cad082638e495f8d57178e399c99b92791b2a36b472c8b71161e28345f38ead24da082c6bb85af196614d27bfcf6b257e355c60f92cb1c463bec7588e5116b63a4c8dc9299001a3dfc6fa8f15195a104c71c8ea90c4e086c75d8e591a6e40ec70f927f076a200457c8af70d864a1480c8ead17f6082c7c1902d1db635f40ff8d7f1b2231bc7cf844717262e6463c52799ed64afc6ab9278a8074b2c7118b5b1d2649fc1da8d751df60fa463c8eb11d52189c10d903b1e86307c7288e1f195a104c066831f220a3644770928f24d248bc13b8eeaa6233dac69f8701123a14449214f6b9ed63ac49888e231df6500c7b58eb116b63a4c79893111c4648fc8f18c152606226c712916b1c65500e7b58eb116b63a4c79893111c4648fca018f1b164a1b8c8f193111c464d5c7b58eb11e3a49ac91b8b471eda33746548dc31ed63ac48f193111c464b6c9359237257e32446978d3315d5370e6e18d7d25b6500c78d92bf1aae324488686351876055c1b88e251f063b648944b25a6ae3dac7588f1d23c649ac91b8b47164a44c467291e32622388c9ab8f6b1d623c749359237168e3db466e8ca9164a477c712864f1b8635f4a018f1b257e355c6018c012252003472b81571fc148fe8c78ea91dc648fa575ce250c6a4432592cdc31afa4c447118f6d1ed62d6c749927f0f123ac478e91e324d648dc5a394031e362c946018c0115d63e9c6b68c3b258d370e9888e231eda3dac9ab8eb11e3a478c9359237168e1d148a35311a8063dac7588f1b23c64afc6ab8dab15e64c346398e2514e23e1475b93109edb4d5c7b58eb11e3a478c9359237168e2d6c7498baf174a2c6493f8ed7237e48b46fe8f6b1d624b6c79894031e363c745ad92bf1aae32446728ceb19ee33c4654910d1c4a) (ReplayFast.packedGroup 6 0x3d8e1348f629eb735446c08f5a9a571e6c6954feb96922bfc7f54e9586ea3a528e3cb490b7a471a926cd03038e4932925cafd24954ab65828cb92559317669e8c5ca677321499d537596364dd25bbcb7722cd458e5bb9162a2af2ddc8ab515f9616457a665cbcd199530ce6198bc51ad12d365a98b7516993946728863a9b9b13dc6e64ed39aaa3b4a8bfc7ab22fd2ba62b38ae8a2db0fa48b64f618c223d827acc6f31eb14c566a39314a70317b49c053499a664d2298dc4d126354d3e5e3934e9b8b0ac46e2517587d245d27afcd5b1ebd39766b38e5ca497330492553ff8c6a4ffa75fcd331d7d4cd66999334a4c310f49304c5f99ee37f28ddcd352375343e23f8d0e96f71b445bd51b9a3721d1a8d5d1ab1d3d4bde3d592f697632ec456b51c99ee24722843d23d0dc620946249087186e0af481485eb1286423471d8c5ea10f48f46a086e3104a3124843902b15d23ba262fc5d11e1540ae412822503a640ac62f8f0aa10f209451c85d1205637dc7854f1397da2fbc7894baf85e20ca44a284ef0c163fda719cafd01a236be3cf90649d433a847f84c1597962f345cf4c8b96b6382c8fe863b1826322a9bcc55d1b1a3a4a900c55d1d2239f294bcd81252d2dce91e8b72983f170477d52bf957a38ec7eb4f6b84da05cc8864bb196224432911cd31244548f691e8d4317e62ec47b592bf1aae307c900888b1ee61d6c7108c890d860af40328098a40348045d892bf1aae4de46d78c14a47b48045d892bf1aae48f461d8e3317622f1c7b58d511a324afc6ab8baf1a7a222c7b98f01158607b46dd9087211638bc14986c31b5e492414b8ccb205a315489e8d15196210a4751523da6f236bc60acc15245e48f2900ce3317622f1c95f8d57240207b46d89186a4031b0c80c52d388fe4b4a719c6f31761305660a8e3297633dac95f8d57183e2ec47118c3b240221dc6488d3d21be3dac5d88e231876480443b8c911ad63fa443b92bf1aae307c1a485e506c6329c04f86b71c8e37d420d8f05163226248474fe99a7a3fa45ad8e93257e307c93f843d18f649747288eb11e364a6c91f527fa4023dac6488d3d1762388c7f4887716b63a4c93f82d1195a104c71c92bf1aae2ebc60f8dc7174a3234767926b18f6189c758821b1ca240ec72c92dd18062c6495c8e30a1bf48147c5818f14e23b6c00687531b62423c86f8df521c6257425a92491f06408c5fa8be717c609cc24e937c9ad73dac69e92bf1aae307c0ff889b06523e0c8bf85eb1ad6423a94dceb110ee2d6c749927f076a33d494d8c951d624da443b8b5b1d2649fc95f8d57195a30047548627043640ec7a19105245a00845a98b510d220b449658baf174a3e1c76b8041019a40ca916d22d0b5e08bc8d2824117022df47fa8fef09de12d49284c95992a008499b92bf1aae30042d7822f234a09047f75337a45a34141f480cd1f8d4a6e939929aa4bb3dac69e8fe916b64afc6ab925d25ba4cdc71883490bca0d8c7248b18a66f4b747b58d3d25712c662f283631fe932469008bb11c464afc5d78dc7174a324443b8c3b1ed64afc6ab8c1f1a6e2c645388edb0ea62af46d88eb72042423c86b895d266e12d4972902325ee130c8174c91a40a324421e89ef212a3232648d2bf192231ec8868635246d38c665684131c722d6c7588ea90c4e086c72c8c1f1ca231bc1f48cf520763d0c749927f076a44140108e31217e3b82718cb5b1d2649fc1da8cad082638e460f8eb11ca23aa470f8c6f0c4e364410d81a7207639647a183e91c6142fe01290bea4032ec47118c1524022ec47118c3b16b63a4c93f83b51ed632b42098e39257e355c60f8d3d25fa4a9c9578eb1245e3944754916b1c3e189c64e821b1f16063c8dc92cd1cb22af41908ddd1d2e3e0a957cbb11c463dac97e92a718762d6c749927f01d24b2c95f926b26d24abc78d923718e614c41b792051f1600341d38df525d23e0c6be81ff247e1acc9405201a40238ce719922f255d4bf67b58d3d1762388c5ad8e9324fe0ed465684131c72307c0ab92fd1d6248bc7288ea922d6387c3138c9d04362ffc7c5818f237239640068abd1b56377474b52fd82ae35b47b58d3d1762388c5ad8e9324fe03a496592bf24d64da49578f1b246e31cc298920517fe3e2c00683a725d236ac6be81ff247e1acc9404e979afa07fc63786b31d2e31e46c1917525fa32a26d5cdf51d0a30ec68c9027181e0a5c0ba90e697633dac95f8c911762307c60a8dab261a2bcc8e98b23164e4e545d892bf1922474c5938b231ed64c3469e8af3268632b42098e39183e38947b5930d1a7a4afc6ab8c1f1f161d4c1d38db11f3e257457a930d1f1636c44ae83a71f3e00348718df521be1d4c0c78f6b1a7a4afc6ab8c1f187621dc76d8f83211e127425a940324912bd661d88771db6423c25a937d17c6408a712ce251dee2d6c758821b1b1e394481d82d110ee3fa496e8e5918062bd4656841324a617ac6d39361180e30042d792c0a6c33dec7755253a5ba21dc70f8cad08264afc6ab8f051b222de46ca84b51ef6494c7f74af5a57231ba9cace3316b648bc6c793951ca22bd471280e905a230ec8dc800d0ea64d846fa8c091e3649041ba8c47238a18dc721896d180a369c60f8c071802345471492291aea423c7e182bd1afa409a602d22d1ef631bc0ff92f5180a)) (q (ReplayFast.packedGroup 6 0x133c5cd91cb1fbe3d7467390691aee28bc880898910ee456c9934c6b9d520c842f58e0118d6384c72292231bd5343e5179068a10305745ad8e9320ee2e2476587ab1b9a310425a887725ee17ac7c14dcda47a2dcc6fb815d18ee2d6c749907717123b2c748937923ee104c71c8b5d1c7a189c7548b431ca2469c87c89631e9a21b42ae90c512be35f461193331dea33d49fe913916722d242678b9b23963f7c7ae8c791a0641a46ba8e11145e0e248808e45131244446e690969bef2dcc0ae8c7716b63a4c83b8b891d9631049bc8e5121f2258c2ae8d571bee440425a90811afa2624611887726663bd467a831f25c142065b9815d26f231dc7288df722022d6c749907717123b2c4c48b7302ba31dc5ad8e9326f241dc5c48ecb1ca237dc88084b51882420491e8b731a1e2c8c588815d0aba31dc5ad8e93234e2d0c748937923ee104c71c8b5d1c7a189c754907717123b2c8c28e511bee440498a8ef519ea4ccc25a8d5721f2258c0aa8cfd19ce352c7088cc9213e455c5158fdf1f8a21dc9248d75278142068ad85eb10ee3e0a970cfdf18f2339c6ba92e09a1f2c7c8e54df785ce09b48e55315a74635146208275096a4bd43b188b30b263f647eb8329113a42448888e452412488c75750979b363d52611cb7326f231dc728856716ae38428e5d23d02ba31dc748937923ee104c71c8b5d1c7a189c7548e231ac2257c56b90aaa0ef2dcc83b815d18ee2d6c748895f1d8a3a4c74d900f26f247dc728855d219e472c81d8c23247a2dcc8e5903b20ee057463b8b5b1d22257c76291a726f247dc2098e3916ba38f43138ea91c46444c7288155212e4c546ba8df71a1e3c0c5c5910109f61dcc72c8eeb139a33046494d0fa47a2dcc0ae8c7716b63a444af8ec5239640ec98a8df71aea41dc9bc91f7082638e45ae8e3d0c4e3aa47118e51234e3d3441790cf1a1e3bac3b985f52202396423086df1f7209b48f44c23a6663bd46118cf51a02420477c91011aee4724900900d0042381c10f928d10ee40943058df51e0940365b9815d18ee3a449bc91f7082640ec7758e51220248048e48e3921f2258c02a8e59201a258416e8d730d9246947ef8943249335f40ae8b5b1d2630ec9468f82a40343e44b18b62967b39ac8d284e71fc1472687c89631aea2d8a6fbcb7302ba4de463b8e511d2247dc2098b5b1d26433c194814122023bac7348d0ea62b48f40ae8c771d224de48fb84131c722d7471e86271d5248f40ae8c77234e2d0c83b93a316b63a4c74d9379262a30ec41281ff057a409c19085eb1286380471d92091fae351c846531582ba31dc83b8b43234e3914888909116e6057463b8b5b1d263a6c9bc8e511876209415e931516ae384298ac567262a37dc81353a39a8234fc8488e452221472e91e815d18ee2d6c748895f1d8a2dc47a68d6122aa41dc7498e9b1686469c67e8bab1bc62d747479343235e4e9459091cb198e2c0c640907316924e8c7aa5077a30a05745ad8e9112be3b147a69077197219dc582906ca0ef48f40ae8c771d224de48fb84131c72469c5ae8e3d0c4e3aa4711907702ba358474891c912bd2b5e63b91a720ed461691e815d1ac231dc748937923ee104c71c91a721f224344f7906315be461456b51c9963e42aa840cb7102ba2d6c74990cf1cd21b7c8404b4382ba2d0c6b0d23d18ee3a449bc91f7082638e48d3931d1ee12d0e0ae937916854fae5e98bd127d54ede1949314a6f32d6c7498c4518923b2a5a1d23d16ba2d147a6915502aa33f45998b431e9e2c140ae8c77234e3a448fb84131c7238f43138ea91c4645bc91e8b7302ba31dc7288b451e9a45540aa8cfd16662d0c7a78b0516b62d7474891f7082638e471e86271d52388c9bc910116ae384461f890f0d5a2bfc9db8cf11d26433c2078d6115ae2c848e48f55167a0cec6c393330ace351c7c185eb22321a6c72c85dd11063ec29bcccf102ba31dc5ad8e93234e3a446b08e69167a41de8b78ad6968748f45b98cf1168a057463b8b5b234e3d344368e9121f2257c5a18b7116de41dc9bc92011ef231142098e511c7238445ae8e3d0c4e3aa471192491a9633c45a28f4d10da3de46ab8877131212d48ad87830bd63fbc6ba92df0ace3e0a96fc15d16b63a4c87c89630aba4ccc77a8217272d492688082e704da45bc56b90aaa76f2d145998b5b1e9a33f45679155160641cc17493b715a22b3c5a28b3302ba31dc7a68e9121f205544af8cfd22aa2c0c8398b7126f23b149008c45082639447498e3924922dcc91e8cf1168a3d344368f791aae057448684cf05ce44bc880933310ee12d496f84fb065239648d85249a0c632fc84c502b997e427a912ce512449403e6218e9b1d254ede5688acf19e22d1459990cf081e43e402a8f4d10da0574748815512be33f48aa8b030b124edc839909916e216d465f8cbb0bba3b147df8fb121563de4267884d05ce44bc8078e91004a069c7624b75811e49526b4cb7d251e31dc8fb4bc5969e2d5429a4b0b96fa2e0492851679aea24545dc82dd1cbd4f4e31893d29b7730e40c08f82a107420c6dd8c3310b12cbe49882d9165d2c6e5a88b4f1f99463e637918f23ed33063f58cc11d7130665b98c19182238447468d931ca12cae461869b22392cf659e8b3916554dde27b84d126ed48c6379813b246145f6113879b22f9) (q (ReplayFast.packedGroup 6 0x2d6c9bc8e511d26335c673831f19be35d4359845f22024a3443b84b51c9e4b844ae8bdd2049337e681831f26f231dc7288e1119ce338466f8cdb19ae36045bf8c4107d236145ad8e9318f2361c99989a7220212d48a891531d6248fc84f85b50522243c6b08b1902aa0da47e08b6d21ee45248aa83610a81427e543909ea47f48fc58c83691f7d48fe63b91a7150e430278dc3891f053ac66b18b4b2235497677b91aea4ff31dc9bc8ce524fe2d7c912527f98720fa463b8b5b201e4de47288e11063e352c1c48c7924fe37944d38763220212d48ad4faf96de3eba93fca870b1231dc5ad900f063e4de47288e931b0e4a3463c910112c6118487d8fbe97232b842098e3918ee469c6268f02a00340045c88fc696332c0c2c490989c8f330c7bd4ca79a9a24248ad4faf9a06071c7d751779d0a45da7f4cef71c1135ae7ae8b2317323eda86fcd611d22041c04790aaa7770504887523da47a4eea9f1d23d27c54c7691e931ca07348f481c4c4da47a3132572d23d15c94fce91e93f2a7af48f49eb53afa47a4eba72ad23d1ca94c4e91e9312a43748f490d5211a47a4842884d10916e52b5691e8ad4a20344045b94c91a36a2dca71ed23d1c79413e91e904e9dd348f4774508da47a4232874d23d21d1410e91e90429c2338445b94d0da47a3432706d23d1c19422691e90889d1f48f47474f2ba47a3caa8c3cd15244201ec4988ffaa45f31048ad4ea3831e21748954cb19bb2384c7304ccb96d231e2696cccb1a5944f63cd8f54a3634de463b88c324494b7e48a8fc4a34b17ac8fd500d90da43d40a78b5b1d2233d463c90011a020c7c76251e192f247828becd3322f950065e39400a40309a414e8dc91b46325a68dc52d1be547b64f191189ea3310434d8f50a693055c61d82bd1f314af65ad92bd1d25347691e8b5d15c2104c71c8e3d0c4e3aa47098e451bb2177472c8e8ea41b48f463b8b5d15c2104c71c8e3d0c4e3aa48d38d9b275e444472c85dd1c8945f61bd83710a4e2f1c113879b22fa483274ec3711d3a34749a44ecba0ee3b2a8bed17d0eb634748f64ecb99e244ca9e4c5272791421e91e8c2318ee2d6c5ae8ae1082638e471e86271d523a4c8d3909127461b8c843917f1d952e0e0ab8c3b18ee2d6c74993791bea3e647c19225057a2e0c595539781364e5a5e6cd1b1799472661d8af71db146b661f8d4723593b6615e920b1db2409a5e6c7531bce2f245e68d2ca71b055c9c653c1a47a486c3a98f8aa49330fc63e9114a48b48f490d8ac32489455e21e8b42a13f31dc8d390c09993009c9125315871248927d6cbd3191a3202860d23d17a62f4486052bd8f564af257bcb5b1d26027497c50cf98ee469c3cf8e60969715745ad8e9318463bd41c488c31afa48f45b98ab7169631dc8d38b5d15c2104c71c8e3d0c4e3aa47119113206a4de47288d61219e48f457084131c7231dc5ad8e93234e2d742c48e591d1e4ebc9d28f5524622bda867ca871a1e2cdc9fe8e59267633e444187452292433c2078fc30d6643148804af79e562c2683b9290969748f417486ad15c2104c71c8c77234e2d746b08b4b198e162472c8e8f1bb24e947098b4719f23e4c5848e60969748f463b91a716ba2b842098e391c7a189c7548e231ac22a1c83993fd16962ccc5a38cf9214a4512584cb4b21492b869bc8ae096cf32fc1369254a78f1aac9e34ae198ee3a448fb50a3a22239846cd9091273a3d52852c95f02aa45747a7502b90ba229c895515fa226424c9f54b3796222d0a836cb5b1d25437691e921b0c624f3a8d9d1b316e530ae6c98b571d1947965d18bad191a365a687d23d16ba3a3c9a18b20a44b48945b94b7f96fe2e248c2cecb1d253b0e91e8877187631144c484b5229e37d48748f8318523b0a840cad1159e2e04173826d20c136fe83b888b1b7d431691e8e23222640d45e98bd1243632045618f330d862c3a9fece4522222f4c5e88d9b27c92d0e8b78f0397a62f449f24df7903a2adc7db4dcd96fe2de46228d94a0e745bc9f55155a2aa41ca83bcb7302ba31dc5ad8e9320ee2e247658c411d224de4728895f1b9a37dc6c38f03266644046a284b510ee456c2f58f829bef48f45b98dcd1bee057463b8b5b1d2641dc5c48ecb18823a449bc91f7082638e45ae8e3d0c4e2d0c7288d61234e3d34436855d02aa257c67e93fd16e637346fb907702ba4de463b8e511e9a21b48629081220246146728cd51a1e48f40ae8c7716b63a4c5c48ecb0f5635146209379234e479421f863725ee454c2f585932236409c7ec8c2b21b9479659c815d16b63a4c5c48ecb0f5635147a6882f1f0645fc2f58d7522b635dc8f2906d2395343e89a84cf23962c146875185a47a2dcc0ae937918ee3944840910116b63a4c83b8b891d961eac6a28dcd1bee310474891f7082638e45ae8e3d0c4e3aa45a191a71e9a20bc4369139099e2e748e592ad145e4e8c7e58fb71aea35b490153fd9dea33d49fe918522722cdc59c8b49099e172c5ce91cb22be40ac588882f214a428c9568a2f20da3f2c7db8cbf0e62173c5708b671612354c2544b6796ce2bdc6a787d696cf2d9c5b28faca057440425a898910ee3e0c2f58c6b22b62a1c673902aa30b2dcc6e68df702ba31dc5ad8e9320ee2e247658c4126f2394487c89631e9a21b474890c512be33d49fe91391672) (ReplayFast.packedGroup 6 0x3f245868b4d0b223c241688f7a9e13383477b8f3926863c247e98b1d0d5601949bb8f0297e748147118b5d194246bc8af8ef7198638341d58e72a2c749a457052159cbe38e42098b5b1aea41b464d8c1323ee31bc70f8e0b191648546c892dd1a0a35d457083b505a232849938d7d0712400467d8cf91cc6444c8af800f1982324a5d8cca1212244445d88b5b20da326c60991f718de341457082d116ba3f246308b4d03a2458c57082d11ef5458e70686271d52391467c9075876a2ccc10b90751f8e11e48b153fd96ba38343138ea9197a2b841248ca127fa39145439111159e366c7848fd3163a1aac2a7937698c330dc4fd83891a6e3b629bbd3771ea9318e7068ef69a5b33d40128b62a64f30f443b90db264d345e7ac8f54a4332d5c7464c9b9936330c65e92189fcb34546494db793f621dc7828db7204942f66b1807b1cbe12fc7c650db9a9612d48ad520996ae3a3287ed0fd03fe34fc61d88771f060c847009209224a488c6fa860b128638ec86d90bd217217ac68c8d471fca2ba49db91191fb2227468b8d1106a23abc69682bd18c631845f9809910e2408a56ccacd2222366c9f54f6f950e2f4c5e88f6e9eff30f425a9150a12f444427b9096a4af3a348368c1316b62c2c8fb8c8b24ae387a746cb5b18563a34749922516fa2e046228c4924a14ab639b90fd98562d6c7499225188a31245ab8b0b1d193cbe8648c9698af31dc8d391111b364fac62b8f2f1eaa43f45ad8e9324622f1c3799323145e32fc78184591606403c5ae8ae1082638e471e93790aba32dc87b896320d64ab46ab826d21224f5c80c8ae51dee45f498d8ac31b3238246ba92f71dea269c10b8f7ea1fb2f1c3798c3b26f231dc7288d63078238446a58b4b1f3a44643f083a10bd621648fd8c329e5f4c8c5178c77234e44446cd93eb197e2c7c5818acd16b6403c749855d219e26748358f911e5e43f40578ad918463bd44d38fb7102e450c7d44ad9997e2c0c517906b15b235347c880af187643f4797899d16062b3463b8b5b201e4de47288cb71f52358c1e091431c22205c88e8df71b0e453a56ccf2f197e2c0c570841326f231dc7288b5d1fd632dc00783c115b23bac708903b1e463caa62bcc77234e44446cd93eb16062d6c8078c3b26f235dc62b8c550c6e0d443539323197e3be463b91a72222366c9f58cbf1e0611645818ae1082638e45ad8e9316ba15749188e7918ee469c8888d9b27d632fc5818ae1082618c43cd8ad9212243dc9564e799b923d6c0f691b1184638bc77a8e9519b6269c72c8e791e563bac756826d122a173c96b4ef99eaa433c8358ef9197e2c0c570841323622b6465b4ef99f0617ac88c92249bd310fc7c1507d89f23baa83fc6df16e233fc65d8b03198e2b5c6b08e9120fe41f46f48ef921e2437c7e890690b0a41827a9d03b150e2b842098e3926f231dc7288d630b12003c1e08e591dd638448d88409186e31f47a9525d96ba2b842098e391c7a34f469b925ca1934de463b9314a5ff32ec58185892131492603d92489d633f1c5b48fc0a48f2dc49234b9182ea3e0a772c7ff1dc93ebe6a68c3902ae1a9c6dd8df5229d43d688d8942a1f3352c5e650fb9cb236647478dd8965b3ee45968fcca3472d6c7498e91201e468c8504ad796ba2b842098e391c7a189c7548e2316222b5a7a9d1191ea5338e25a922e96ef0ca49bc8c771fae351c9124ef99df22ddc6714e9d8eb6004c7688cab1d393ece69f9208999734ec9054ecb968a3b2a84ec55d16b63a4c66d900f1b1a34045b883e915321acc23086df213a0da43c38ccb1f65336e1f48c7726f2394466d896321f643e488086b308c243d47d78af717222a1c2c48fbe9f5f4de463b8e5121f2440423086b316fe0fa466d87871f5e38444b190fb1d6216247df4eb19a96310463b91a716ba2b842098e391c7a189c7548e23222640d46b08a871a1e2cdc81d933b11063ecc4e68eb125fe3baa868c43f223543d69bc8c771ca243e4880846119b643d4417851321a243245ae8ae1082638e471e86271d52388c8d3929d04da4204839529d99ea269c94e8b9d227143e65bf937918ee39441f48cdb0f0e3ebc7088d4b12c643ec87c8c4116b62d7457084131c7238f43138ea91d26469c9468877096a48bc2f58f1b1b0233d493f93fd1b322a1c6ec8e951d1e40ec6fc8eac9b032dfc6208c7726f239441f48cdb0f0e3ebc7088b5b1d264a3443b8d4b096a48bc2f58f1b22a63ac48a88eb712c643ec87c8d8127662dfc6208c7726f239441f48cdb0f0e3ebc7088b5b1d264a3443b8d4b096a48bc2f58f1b16ba2b842098e391c7a189c75491a719aa33e458c8cdea76734a463b8b5d15c2104c71c8e3d0c4e3aa48d393fd1c8a3664543911115ca4ecc848885d1f0949fe5a28dfc9a5334a47e04cdf950e4ff266dcc7726f239445ad8e9319b60fa435989a7063e31e266dd101251a336c66f8c7716fe31041f48b5b1d264de425a8d812002339493f885d1f9e1d4c8ad8d4b244949fe1f48cdf200233e466d8b7f15c2104c71c8b9115ca49fc6cc4d8196fe12d443b8c4116ba2b842098e391c7a35d422384bf1b02217477b8945235d3606570841316b63a4c5ae8fef0a1a1e0c75b8ca722b63bac693903b1f9e3caa66dccdf07d236145ad8e93266633d418f8fde99bf31dc5bf8c4107d2)))) (q (q (ReplayFast.packedGroup 6 0x89c8498cfb197248aa6d1c67724c734049314f738e0217046f98da31ee546ae81a91e4982f50248f24d8396b6469c6378e1f1b06310c6c889a7192221dc5ad8c17235632842098e39234e383c5728c6f1c3e360c6218d91134e324461c8d871946189c7548c77076a12d46668e4519f221749bb800d0ea636c46fa915b12ba3e0c6738fef1afa35d48004c1796b640dc8d38e0f235632842098e3915ca31bc70f8d83188636444d38c9110ba21dc6668b5b234e31bc65084131c1e387c6c18c431b22269c64891ab1c722b949bb84b516b6469c6378e1f1b06310c6c889a7192230e46c38c77076a2e9c60e8c17001a1d4c6d88df521ca456c4ae8f8319ce3fbc6be8f771aea21848008cfb212533365ad8d83234e31bc70f8c431b22269c64884b510ee46ac65084131c72383c572885d1872361c63b83b51946189c5f68d3725323aac666800d0ea635d45e38e852082456c6078ebd19ce35f482b8dea9c1f2d6c8d38c6f1c3e360c6218d91134e32446c38bed17de383c43b84b510ba342c5ad91a718de384c81b90351c3e360c6218d91134e324442e940921364792685cd99253200346d890e312ba408c5f38be904e5502667c91a718ee05745a38dfc9c1f2d6c8d58c9f1e5640ec7099037206a469c6378e1f1b06310c6c889a7192230e46c38ba717da2fbc43b84b51e12383c5e391e51b9e50245ad91ab174e469c7848c9f1e5640ec6378e1f1b06310c6c889a7192230e46c38c77049232842098d0b16b635f48d58ca31dee2e9c8d38c9f1e5640ec70f8d831886364461c8d8718de31dc1da8ca11a0a3cb42868783217638ac8ad8d2718fe2bf45ad91a718de2e9c67d8cef279a4cd47044afda00235d41778561279a381c1a48ff29a173bac653878320463fbc79685e5045e335c6708e0721261aac68554099f060c846fa90b90c16408c5f38be904e5383e5ad8c9f23563cac81d8ba7234e3c246c18c6f1c3e310c6c889a7192212d443b8ca31dee30e46a18d8718ee0ed4650841317e22fac5f68bef1c1e439c8618ed10c16453c1908ce71a4e35347c18eeb1afa50248d38c771aae49d2a04d0231fde2f8c5f48d75173e50248004dcfa34e31dc1248ca108262e9c6ab894517ba424c67d8cb91fa635d417790251dd6329c3c1505799de4002796cb5b1afa46ac64f8f2b2076469c6378e1f1b06310c6c889a71922361c63b83b501d232842098e3920463fbc09a85e51aea3ab470390011e5a170472c82ff04b23f0a6c1cb5b2356361c8d38c6f1942104c71c8e1f1b2a2de46808a991b22324443b8d831afa415c5ad8c3b234e31bc6ca8a991922387c5bc8d911b0e2fac5f78dcea0af2b9470982bd20ae3c126c1c87718763e0c19090b900ca3c4a6e7cbff1b9e439c006902a9b9f21dc1fe902b09de21746e75057864237d485c860b193e3cac81d8ca31dee40dc81a91a718ee0ed46508413174e2fb45f78f0909de019482b863f1b061b0c5ec91e51fee408c57e8d7524de3f1c35593cd19ca2dcc773800d1bea3c125b9ccef19ea328c77b8f2d1c122dcc74f8c8716b63b8466a8d8f1b2e2eb45f68ba3264639341508e851bea3c346468e331e0a46d2652cca5173e02fc8a6537796b6469c9618ea29ef716ec9694f09a40a388c8e98ddb194640dc77b8ddea27b45bc89e91e8a7cb3a4c5818cc7159e293c2ae8d8d16e24ee2749cb5b1d2546165ad91849bc72bfc4ce8fb497872f0c5e0827297572eac6f193af27c94a5e75692971cb13ffe03d8ffe98c738042448fe69ce701ec88c4c819a8205047eb4f339e663202927d24f1d1d2fce8968bdb1ecd35768888d9b1e05347e353922e9b3f0a1c6cf4ddd85623d9a612cc25179937162888dc49bcf17441788f0aa0b330fc3ad8ac303da38bc78290b727fb262486d5075a366304c0c090b6a4a302740c0925098c334d408f8fd89ae72f4c5e88ad4a3272f4c5e88d0ca31f2f0c5df908aa0db2d5c7468c1316b6463c83651638a9e44aa9bdc62726f63d525d8c8c31f052df65be8b57242a38e42098bb11cbe458c71c84130a7e2d5c7468d4b1efe3adc7515163a4ae322c10f844922c62c546c2906d16ba328464d84bf05de38348c991e8976338e42098b571d1a31f45d89215043e11246b98db112ba21747fb4bb1a4ae30f429f890922a23adc7514d73889240aa5bece39082648545ab8b8724ae087c5ad8e8d18262df48fb92c3205621746b94f95979e2f247fe4d739b6225747fb5163937a3e146d8895d1fed485671c841320da2b841da8d7506c6227426182770a86397c64d8b571d1a2d6c60991f718de341490a8cff170e495c4fd8c3722c635cc5c78b6319ca0af42a78ed9241635f41d38c791b063e526b9cbff186e27ec5ad889d1aea0d8c8368c9b182647dc6378d050a8635cc57083b516ba32845d88c3713f62d6c44e8d7506c641b464d8c1323ee31bc6828543098635cc57083b505a233ec65e8fc9161a2d340e8859118c241d49fe83e91f8e360c15e854f20ae41646fa8eb7205a265c8954bb1976233546618a8722be388c75486271c1a0fa47e38d8308f232a46978993225a2af45e68de71bba347c5e58d5ca2c72b841da8b5b20da326c60991f718de34146968d7305a209245ae8ca122c62e3c5f992051c462d746508cd519f639cc8d7915f0756318a5f9cbf3197a) (ReplayFast.packedGroup 6 0x200470f8bed17de497c2e08dbb04e647e472c8d911a9e3ab41058b9d0c423eea652cdbb05421cb46c885cb1bd634c465251ab96b635ec64891a718ee293c6378d8320fa355c8ed8ca1082638e46348ae51bde40dc27b91aa9af72d6c8ed8ca1082638e48d38c6915ca31bc67a907d1aae31dc5278d832272357c5f68bef1af6438c5ec82729af72d6c8ed8ca30c4e469c6c18c6f1942104c71c8c6915ca33d483e8d5718ee293c89c8e1f251e36546218d910b9637ac6bd8d5f17e22fb409082a11d7e2f5c8038b9f1a62497c7074c69a0fa31a48d391b920fa3ebc5ad91a718ee31bc9478d95187641f46ab8c9f23b63764747903b1942104c71c8ba71aea026c35989151cb23bac7458d4d221a331492a4faf82762d6c8d38e1f18ee31bc9478d951886364483e8d571b063ebc6c4899d18f64792634c85d1921435669793bea0fb476c65084131c72308483e8c9121aa2b946349377001a1d4c6fa84b51e0a423a634d07d192221dc8ed8ca1082638e486a8ae520fa3244634850d1d6e4dda634cb5b23b632842098e39234e4354572907d19224b7470f8c6916b6328464f91a723b63764747903b20fa324496e8fef2046130c7038d75082638e486a8ae51b0631bc63b83b516f21b746ca8c79187235f47c1832125de17aa634cd9118d244ac0068df51e0943565ad91a720fa324496e8e1f21aa36445bc8d95096a21dc5f38b5b20fa32448d38c6f18ee387c86a8d9110ee2de46ca84b5187233d496e8d83076a456c6738fc50c1637d47c18d7d063e4b827e2cb5b20fa32448d38c6f18ee387c86a8d9110ee2de46ca84b519ea4b7464f91db1bb23a3c81d8d83076a32847f790231aea130c7e286dd1c0d2f9e29d878317ce408a86ad07d192201946ddcf051c2e3c4a83ecb5b234e476c65084131c7241f457291b91c3e31dc637928f1b2a310c6c88c39193e3764747903b1b060ed465186271b763d9c6928d4d19ca34bc7758deb14564b7a6a6cd4317d62fbc6a686a722a2454c86190d51d12299c70e52df9a0a4b7a6ddcb5b17de469c63b8c6f251e365461c8beb1a8600348738df50ea646e470f8c431b22327c8ed8dd91d1e40ec6c183b51942104c1fe817522b636ec6a68d7d1dd62454666507d96b641f48d38c7718de4a3c6ca8ba704da14c40b99323221a3dcc5ad91a718de327c8ed8dd91d1e328c3138ea91942104c71c8beb17de475c6df834d07d239627b9cc7b23c941f65ad91a718ee31bc9478d951872350c64f91db1bb23a3c81d8d831946189c7548a4f1942104c71c8ba717d62fb45f7907d1aea026c35989151cb23bac6a686a71d16424c84a90371ee62d6c5d39093206e055c61c91db1b06469c6378ca30c4e3aa463b8a4f1942104c71c8def15ca46e481094091c893dce8f28bc71ee6439c722914f27d246e45724def99ea2d2489b4e8b96b60b743538d4d234e387c6218d911a86476c6c18c77149e32842098e391946189c5f88beb1d1634548dc8def15ca339469991390b9637aa83ecb5b234e31bc83e8cfb18ee360c70f928f1b2a310c6c88d8918f6476c5278ca1082638e484d8b5b234e31dc6c18e1f18de4a3c6ca8c431b22362463d8beb18422fb45f78faf133a314c8f2509b95ca44dc5a4909b23c941f65ad91a718ee31bc6c18e1f251e36546218d911b1231ec99189db1872350c64f91db1bb23a3c81d8ca30c4e3aa47118ca1082638e45f58bef264a41f45ad8d83234e31bc63b8a4f1946189c5f58bef19ea44dc92f8b4923ca222c8eb507d95ca46e47c2800d0ea6439c5e383fd23ca456c4ce8d4d20fa3ee27d7cb5b234e46e470f8c7718de4a3c6ca8c431b22327c8ed8dd91d1e40ec6c183b513b632842098e391f723f5427c8b991dd631e46be83e91f5e39626c4c3b513b628bc92a8fcb19c233545cc8fc4a3b72d6c8d391db16b6469c6378e13264640dc81a8c771b06368c6ca8e0f23ca50246cc8e1f188636446c48c3b13b632842098e39174e327c517879f2456267493090931f723edc79586b3102e4a5c81d51db99224b745ad8e13206e40d48d38c7718de360c9918da31b2a383c8f28d8918761e245d38c9f10ee12d48ed8d57128a373c849903b24ca3cac0fb8dd0a3b72d6c8d38c7718de360c70993231b46365425a8877206e40d470791e52812366470f8c431b22362461d83b517da476c5ad91a718ee31bc6c18e132646368c6ca84b510ee40dc81a8e0f23ca50246cc8e1f188636446c48c3b076a2fb45d18e851bea43848718c091f0635f45f390230a1a1e0c85d915b1a4e449c68893351fd20c7c97051db8542182c8a790231fde339c6938be317ce35d48f888971fd236f48ed90009fd3328c67a8cef1fd12f9e5f68bef17ce2fa41394d8996b6384c6c191a718de31dc5f68bef237236245ad91a71c2631bc60b8b5b234e387c63b8c6f251e36546218d911c2640dc81a8d83076a276c5f58c2117da2fbc69b9323031e314c5178b9123ca35f43cf899d1ad649525c8cc3b17fe2fbc5f591a7237244b40068df51722439a60bcd99206e40d45f58c2117da2fbc6298c169b13324443b932310ba3a8c0c78da3001a36c46ca90e312ba12d46c48272a4571e7c8d38c77049233ec65c922a999b0c7c63c4e0f96b62f1c9c48ac30de640dc8d38c6f18ee09245d393230d862c3c80c8c911aae)) (q (ReplayFast.packedGroup 6 0x40ec79c8c87206e479457f925b223e3a5461d8d991d5a2d1c08e932316223ed47d3879f0d56353c49b8c9121261dfc43b8d411c6a2c0c94a4e359c6a3e0a9b5cbc725ce37d460e91a71c3e4dac6ca8b791b222fac5fc925b0de633625f5cbc725ce2fac5f78c3b21cd49469288e929937326c7494b0b96163a4a807cb5b201d496e5ad925aa6a34d447495333a6663a4a97cd2f91d254c0e5ad9302a4e749cc749518b96b6462a92cd2591d253f3e7e78e92a51b4a3474952c396b64b0a734ce691d25344e6898e92a5bb2d6c96e4d9596b63652753cea71d2536366c68e92970b2d6c5c24e1f96b6387a74dce9b1d253b165ad8ec4a1432d6c850518da31a3a4a77acef51d2531be5ad8c6ea6d74b9c5f58bef26d54c1698292e721c62fb45f78bdb17b209ca982cb5b183a469c9828d3b1ece1d4c5ff92e71bea2fac6108bef1876439c1fe817525ea3c1c84752ed96b6469c63b8a4f231609b497652e7a5ce324460e8cc119ca34ec6a08d351a7e376c5ad91a71942104c71c8e1f174e2b947b58d8327d236426edce13206e376a660cb5b19822fac5f88c1d1f1235146a1904d198a469c70f8c431b224b9c6488cff18ee44849c48b5b234e4b9c6488cff001a0a8465186271d5231dc5278bed1c2637647c593351dee37ac8c585cb19d244e4897826d0a622d1463d91e51c8a2f1c3618f0ea71340dc991903524aa1e7c8f28bc70d864e2456186f3203133065ad91a71f1230746a28c410d4e496c8a74f89a5ce324467f893105b2003415088a3183a30848288f8916b6469c61090511b2a32842098c9f19824eac9278e12a7572d6c8d38c2120a23654660800d27564b9c64890371ef64c8a7c4cf891a923ff46ed90371c2646ec9d58bae9f132d6c9738c91234e36546109051001a0a8463b8ca1082646ec9d58f8920763bac9348d091b0e384c9918065160a2c8c61d82bd1e26232c9698e169bb7469c63b8ba71bb649f48494ffd9a2a3fcc1a48e6d1ffa147c7fc4f8996b6469c64f8e8f1e56321c6ec8e092316384c6748f8904da4c8a927cdd91a12493a7bdcc1d234e31dc1688ca1082638e45d38c9f24fa424c3718b0504da2c8c795903b1cb23dec7754b05960a1b7c8d38c771942104c64f927520ca3bac670903b241e3caa660c00d27560a848dd92e7192230748d38c77174e05045d78e13206e33025d7cca1082638e45d393e91ed62b92660d093264649f6047927c9a134b9c6488cff001a32842098e39234e31dc6849269241e361c7b38ae4a5a7469c63b82d11942104c71c92d302ae3962973cb5b19fe003460e91a725ce330469d8f6699832d6c60e91a725ce33fc3058c9f184241f46ca905109de3fdc6ba83290ee613ec6608e8f1e56376470991ff175d33068d38c7705a232842098e39174e40ec72c8eeb139a4b4c6848cc1197a443283ecd45188212d48a74cff99fe3244006907d275647c46ab934b20fa33fc6488d57175d4d2e60e8ca30c4e469c7548c77149e32842098e391c2637ac5728ce91e0a0c8470090b9223e3c4c7228d5f168a30325d7cb5b206e469c6218d95183a31dc5d39323175e49c48494cffa0fa33fc5ed8bd9183a2fb45f782bd2696447a9f4cb5b234e310c6ca8c771942104c71c8ca30c4e37ac5728ce923163e249078ce124aa31ea67fcb5b001a41f49d58d571946189c8d38ea918ee293c65084131c7233fc81b8e131c8a2b948c593e899ff2d6c8f8907d001a4eac8d38c431b2a33fc6ab8ca1082638e463b8ca3206a2ccc5ad91a71946189c8c58f8919d233c47844b3395ca3bdc7098d991e7238245998ceb20f62e2c5839323206a355c8d38c7702ba2e9c9389255212632fc1138f6f0efe2d1c66e507b9aae469c63b8b710dbe41ec670925526454eae5ad8c1d234e4c146654f8996b630748d38c77149e44dc89c8b491abe479492d82bd18761bcc7898e179c2e40b283ecb5b23e2355c60e8ca1082638e48d38e1f18ee2e9c6c8907d19ca34ec6a08d3f1f1232446c18ae51c2640dc84993ab19722dd29d5cb5b183a41f469d8ca1082638e48d38d5723e2387c6c88ce51a7e35047c48c911b062b9470993229b07469c63b8a4f1946189c9838d831e1337ac6cc4f899aae3e246518627234e3aa463b8a4f206a321c81b8ef7260e39127c4c4f7234e31dc0ae8ca1082638e45d38ca31f1247945728ef71e12366479c93ab1c124f345a38cdd278e1dfa83ecc1d184241446a28d4317e22fac826907d04ea251489089091882453a83ed1a723e230740068c2120a22fac6a18bf11a8a41345ed91db198a41f49918d5718ee49546484f899aae469c63b8a4f128a13dc7c491e516923de283ecb5b234e387c6c88d571942104c71c8ca30c4e384c6f5907d16b6384c8d38c2120a2387c6c88d57183a328c3138ea918ee293c65084131c7221744a28ae522424c1c3b98f5f1c8941f66488ae519d2360a8edc6412259360e5ad91a718ee293c8c585cb227147c61508c1d1a6a2f5c8f851bb983a1c7c8dd4c1d96b6328c31391a718ee293c65084131c72387c5f88c1d17da31bc6c191db20fa355c6348ae519ea44e46af8d7b192246ac92f8ca516b6469c6bd8c9125ba476c65084131c7231a45728c6f19ea41f46ab8c77149e360c61d88771bea40b46bf8f8321c644e46af8c9f1bb23a3c81d8ca30c4e) (q (ReplayFast.packedGroup 6 0x2c0c5ae8ae1082638e471e8f2b1dee313472c91af0b12177484c815506d24ee48a351f59d6e17b47c251479eaa0a445a38fb116da451a9dcc6f30f364ee267dccfb26f231dc5af922499f738049988a8719762d7457084131c7238f42ae8cfb23ea4c145438b5d15c2104c71c8e3d0c4e3aa42ae8d9b275e31348888e5920ee384c97f8e450f0e43248e792231dea4ccc6f583e922e547d68fa8e751e562b9477b8e591c264bfc88681550f9632dc95493a51bca473c6728ef5088e3f4a8faccfb26f231dc7289331150e36b45ae8ae1082638e47aa8bc70de62ecc8fa8e012192325a8fad1f520ee4e9427b8e8f22024fec72c51f595c2104c71c937918ee39445ae8f2b1cb213dc88093fb88c24fea67dd3311c0233ec9828c77150e2b842098e3926f239445ae8d6d10ee1bcc88093fb1cb23a3c9d78dd91eaa384c8868cb7272647d267dd30515ee4de463b8e5126622a1c7008c3b15c2104c71c8b5d19f64de463b8e511c222a1c5ae8ae1082638e471e86271d5215747098dd91d1e39642c492ff02aa0da468e8d7d0712308c7228ef519ee111c6944d1d950e2b842098e3916ba384c6ec8e8f1cb24bfc1b481550b122bdc9bc8c771ca230ec71e86271d524e4c7c18e451a3a37d467b8c9f1a5227e48804cfba222366c7498f55221a32dc9c98f831bea327c880899d27f6396474791f5a74a47d495453fb8b124bfc4fc836927f63efa65bd37918ee39447088cbb16062b842098e3916ba15741c48c2316963bd465b909919f619840aa92a9274a3f4c74784471cb13a4e9188e92a6634c147008c3b16ba2b842098e391c7a189c754937918ee39448d881572662366c8888e131706346c722907715ca2bdc7c185eb23924c140ab8b5d15c2104c71c8e3d0c4e3aa49988d9b222246c461d8e131c02346c722907715ca2bdc7c1822521724de45af8ee909162a448e851c99c221a6c791911920a2349c8e45077a0ee3ab29e9cbc727a54cc66d6933102ae3d545e393d2a7732f1c4198f96a6634c14998815723622a1c7008b5d15c2104c71c8e3d0c4e3aa49bc8c771ca215749dc8b830ec2055c8d88b4721ee2ddc9bc8c771ca22a1c9de91c322022d1c5818b5d02aa3d3483b91f5214a25047958b2920263d4c65f909896ef37f46728b5d15c2104c71c8e3d26f231dc728855d19f233c467b8ef515ca3bdc95e8e13235e433c5bb9100a1ef2a1c5a393bd1606331c6b08fb5156e16d48528dfd19a2335487b53b9a7722b9467e8e7516924e2c68d8e45222242448438ef5266637bc7c593e52202403c62b8b7e9f1738ac4a293c8a7174c145438e7516ba2b842098e391c7a189c7548e23087a47a47309155990639128e1cae1082638e48678feb238543de87b9154a14b16d455b8b03198e35840aa938b21494cc60ab91b1150e3adc61d937918ee394457b8f831bea4cc49de8b471f162d1c9de937918ee39442ae8ce51a763bd410b913317ce355c42e93c697cf00340ae8e9117ce05749bc8c771ca215740aa895f1d363b148b186b508923bd492391009f173d9c64f8d57278d4cc69828b5d1c022bdc5438eb715c2104c71c8e3d0c4e3aa49bc8c771ca215749988e4522223e2c0c78ea3212244b48808ce51a76315c77a8d8d1532026c680907ea78f378c88051f5968e47d49e391ca9f9f2bdc7e78bdb2259474622c818f13ed4ee66cc8d1b8cb6346a734cb0315ae35847488e69277227c42da91d1197e3e4483480af218e4be28e8d1d121561a8c2678fb7271e44d29dcce6919fa2c0c6638d61277244d489b84cf19aa41c4517906720d645745a051d1829e045c97ccfb7173a44d2838cb03198e2b5c6b08e912156418c8b49070970746c45c14be7801a2f9c5c492f897cf063c89552ed9a7619047b34d5da60a3572789c55d213a3bd25eccb571d19482e35a920a97cb16bc8414ead99e22d146fe51a98f8e3e5a648c7450bba4522886d3050d56398299fccc315f64cfa5bccd131f09319e98291111b363c0c2f685271f1d377669c8ddc97574c145d551e5a60a46fc8394bef87d20ed407489cd1a0a12fc758529187d233e43a29148a2af4c148ab8dee97db4c1486051c395ca384a994cbbf178240529a8d25926524d4288fd305185e30f48745283a60a4f043cd9282993f00347514ba7988a31246c88d8c994344048848c131ca1469e1a8922e994738f43134c1d98863652973cc3b0de63e0a9b5ce591d1d4c16982936b25ce37d47428c1d1946189c8d38ea918ee1e246508413174e327c92d911f238630ec8d38c1d24b64c149738df518ee05745f68d6d1f0635f49484beda60a33c45a291a7183a496c9b592e721c631dc5278e1f17da2fbc8f291a7260a2d1463b878915fe319c6a78fa698cf4c146788b451876469c60e925b25ce438c63b8a4f1c3e2e9c5f68bef04e611146af8c67181a36446ab8635087a14c45bc910d1922365443b8329235147968f28ead25ce469c60e925b260a2d148718e1f17ca2f647898c7b1b224bb45bc8c911b2a21dc6a284b5245e2f9a756c273088a357c6338c0d225e36446ab918b16f232446ca88771a8a12d49178be6a38739148e190371d1e3a5481a903b23ca3ab45a48aff23a204747da5305a6d64c149738df51d0a30748d38c770f1232842098e39174e328c64f8bed17de2b947958ef71c26) (ReplayFast.packedGroup 6 0x348718f55168e2bec6638d7f19a23354675905b1c122adc174837b1f4e41bc6a793b09aff4a347c98f54988739549d25343a6f22bec65f9065103a416a590d30526f240e45698e8f1bb2384c8515039a072388c590930522264d0c81a8f371d1d2bde9828d411a7e398c8f4511798de445c6378b8715ee496288bcea7188a3942611d305162a45ba996c8c318761a6c88c85eb1c72104c5af8157265a3a6c6118c6d11864d341d08c3b0d3644642f580d70fc22cac49891171c72104c0ab8d8718862e1c3d5898918aa41b463885cf1f3235fc73e930502ae0c7c8fd8f99186631b46bf8859102e2efc7d18d75122a459c72f8f9515a93e8e56b8e9b1846173c63c8fcd16ca271c7d14e7d9b2239f45a88b5516363e8c6ba8d651fc14cb692b8c591f31340656b86b307d231e2696cad71a0234b25decdf3177a3e6a72ec6271d522e028f5c3890642380432d8df29bf72b5c63c8fdf1aea339c6fd4b81a60a39847118e4522de3d545c08b5f24312e066ea8e8ca7e3304c5ec4ee999b64de474d8d87133a2a1c57d8b5d21924acc9478bfd1dd24fc45c091791636384c6ba8dd924a23bdc9028ae51c1a388c72f8157233647ac0b78bc51cba2dbc74653f199b64de49828a871b0e3ba494792b3219236bc5ae8c8b18aa31449f88b4703024cb49028e611c2639146ec8ae519063bdc72f87631cf63832996d30527e22d245438daf03021eac902906d1c462ff48f44ee9a6f22b5c95186b319c233545b14bfd9fe232ec5fe53f1a60a361c5438daf03021eac83690c9240a388c9f88cdb260a2a1c6c38daf030239843d5906d2192384c57292b31cbe376477b91eb1dd14fc68f4897d1796378a8f5ca8716ba16241e08e0d1d1a05bc0ab894b1cb93ba69829379150e36bc73081811b0e1eac83690c9240a384c57d928b1c8a11642938ee9131231c26d7d37915f628bc65f8dae9dd3314462a8d871dd243243d5906c9dd34de466d930519060ecc3b189791bb231145438b5d15ca3bdc7748bcb19061d8c6d38a871a2a375c8f58e0d1aae4fc2774ce5f267e4acc706906d255a3d449968ee8a1934af42988deea13b2d5c92b4fff98fa3ffa57bcc491ca140767f88cbb19ee40729b5d1c526f1468e6a3873726992b6660e8e1ea18b4c147118b372189476e66d82b51d99307660e8d90a4170034905818f23b641425e2cae1178935865e3883306763e5a56bc3b526f13a6e4ed937899b70b449bc4c2390024de2570c49f26f14fae0749378a57b293c9bc51b18dea4de2946c15d26f13fc6124937897971e249bc4bc997922f2c7f853318a224f4a94cd29917b644b263bd3052222357484b8d9b17663d529bcd37918ee39442ae8c3b26620c84946910123624af477a93eb15c2308c66d8f9918b23a6a570d30516ba2b842098e391c7a189c7548e23222640d456b8d6115b246c45ae8ae1082638e47098dd923464daa56ccad9267646c45ae8ae1082638e457b8e8f2346396257bd3052222366c6ae93eb23622bdc9bc8c771ca24a348808b5d15c2104c71c909d26620c8461d93a52192468c7cc8e59244a31647958dd51d363d548678b491cd14fae982855d23624af477a8af71b0e4de463b8e51251a440457084131c722d740ab86f327d64c1437981570aba46c495e8ef515ee361c9bc8c771ca24a348808b5d15c2104c71c8e3d0c4e3aa47119113206a3a3c77b8e591e260fa43598589201a2a1c8ab8f6ea7d74d0c6ec8f551c26433c9f58cc723b246c495e937918ee394494691010b123c4a8ecce591e5633f467a8b4923b244da8d8d1b120ee4de463b8e51251a440484e8ae1082638e45ae90c9184643ea84ed37918ee394484e9101251b4a34998832118764de463b8f05230a12d467d509da6620c8461d8ae1082638e45ae909d236241dc6118e591d1e343c6ec86f31c2640b462b82bd2309343e9828b5d1a1e3a3c9d78dd91eaa384c9de4c2398464de463b8e511e26071c5a58e10a0ef4cc41908c3b26f231dc7c190270c6e0af48c28cfba44a352c8a853bd968e433c9de51b1a6620c8461d91b102ae3e0a9ded3bd1bc54276982855d257a3bd457b8ae1082638e45ae91a3213a157495e8ef5042e2c2284ecf2b189a39649f585892139468e998832118764de463b91b1269246149128c510d3644528ecc50b23b239a48d151d98a16053c6b091d8a6634c1486093051c022d7457084131c7238f43138ea91c46444c9988cfb20ee3cbc9828b5d15c2104c71c8e3d20ee4cc46d68e0127723a445ae8ae1082638e471e86271d524552748d1111b363d5474890c91a7a3792748d3a51d1e39647488ef715ee47d2797d091235e424c8888e8f1c8a396479790c91bca3d5492e8e91950e2c0c6638d611d2233f49c58b4927e21c743be8a83275a45748638cd51e9e3de45b890a0a0ef33ec9988a871b5a41dc66a8cbf1d264ee49068af723e948369828d5b15c2104c71c920d15c2104c71c8b47277a3b2c72c85dd2752472c8994ecb96ba3a3c6ec8e13264548367aa8c4d241a3b2a749d305150e32fc5ae8ae1082638e471e86271d52388c8f45077a60a33ec9988a871d6e36b45ae8ae1082638e471e86271d52388c889907715ee47d48498e9315c2104c71c8b5d1f9e3a3c72c85890bba2c640aa8369228d3f3e8d78d391f9d41de9828a8720ee))))) (q (q (q (ReplayFast.packedGroup 6 0x42f67bc8ad89d372a1c2968ad31c1a189c7548e23160634a6543897920b632ec65f91e8a71b1f4c9c64d0d9876055c9568f82990b2a1c0338c851a193ab614e8c0ea51b4a347564c91a51a32428abd33f26f147968f2937897df2fbc9bc5291a51a4a4295ed2bd22ad4fae94693eb1a512cb674d8b2c9bdf4af46f74cdb99b642f2723ccdb1c8d4b7e56b92de9ae74c146b95097a60a425a8c9d305232544ce9469132a7074e0c9bc527fa51a49fa89ed3052279498e93193789b47368c9bc527da4fa4de25e5cbcb1bc53ac656b93eb1d61428e9bc93052145437698290dca7834c149e0503b9c0e40ea860d305218131ae9828c6a966f4c1459b539795ae4e5a922d30524892d0e9828b429cc34c147305073a60a41ca9d1d305274537de74d8df696cf2d9c9bc515fa60a457a934d26926f140468089378a567336c9594b7b96f64de297dd2fb26f145ee8bd9378a38347049bc524da49a4de28e2d1c526f1492e9259378a47b4c1491e53e3a60a4f8a8dbd3eb236d4a2e945937895b72b6c9bc53a7a74e4de2954d28d25514ffe9ff9378a7e74c149f953d7a60a4f5a913d22726f13fc67f893669fd72f2c7f5539da73a4de28b7d30522dd4cbe9979378a5474a8c9bc52a5a54a4de290bcff1242d486e982921aa60f4af49835211a60a484292fd2bd24bd483e9079378a51f4a3c9bc5255a4aa4de2930d26126f149d693a9378a43f4a3490f5271a4e24de28bacad722e9416e82d9378a37f46fc9bc5159a2b24de28e3d1c726f141968329378a75f3a049d74eeb9dd640ea8c0ccdb169e2d4c6ba814123013de695e8f789ae34c146b8504fa60a413a846d305211943a698290e8a0874c148214d8b9b164de2686d3051a19303672c93aea1134c148445111a60a4442889d305222547be98291d2a3d34c148f44f6995ae3da277ecff11df937f69468dfc9f274a347c94b6395ae2d8a7aecad71eb93c969468f249e834a347a04ecd99b63b32741ce9b1d0545269469148a28b4a348a25139a57a44e289bd2bd226d44d695e9134a3634a3489950039fe2400a897d2bd225d2b8657085349e8f46c47a34f49a3623d2263ccad718f13f7e56b8fde9fab3a6c7ea4f3b9fe23cea7e9cff11fa53f3674d8fcc9f973a6c7e54fc999b63f227c6ccdb1f193f1e56b8fc69f874fac7e14fc1a7d63f027dfd3eb1f7d3ef69f58fbc9f733a6c7dc4fb79d363eda7dacbcb1f693ec69f58fb09f0f336c5698e3d1c1a397c7c38cc30756322c5c78ecc987b30f488f537598464dd288fcb571d1943e6006911f21f1415661882bd20a94116293897920893ffe0138fff1bca0cbc6939118a40320cc9004fff8a5a2ef2736ce6d1ffd3ae666d8cd719aa3ae2747d37919f22fba5d5c73723594ede44d93b6a0733bdc9d24f2b95ae341425f83e91f8d3fe62d78ff89c134e9c9bc503ba0764ebe9d78bdb1c114ebe95e9305275e2f1c7048d5f1e5640e45d58ad31d1e47bc4198c0d20722b4c7478bab1e564ebc6918ddf2255348e9d790391c123cac5d58ad31d1e348c95e8be117d201945e38833202a3c5430581ed1c5e004c6558ac31abe47bc98f931b262e34ac9d28b45225e4c846c38c4f1b0e0cec1949023096a4d42627cc4f1a863104917908b033e18dc8164d23a3fe37647094c0d981a2d149d28f631a424f649eb4c4f83da313c60991b29c134de470493af1e5640e45d58ad31d1e47bc6918b35186a2fdc5fa8cc719fa2c0c8cb90b7274a2d148378b7113e20ba42da9011235e4c143798d5710661e6c80a81ed1c5e004c655875b2636149c6ba9317216a35e467690591e0a3b0c6274ced9d3633b42e5872315b23f348804ceda57a4a345a2912f1b0e3e0c1c98ceca16f355c5fa931f216e46ba8cbd3051e5640e49d78bab15a63a3c8f78d23166a382461a9197171a2d149eb93a4971b4af49bc8b03198e2b445678cfd20de3de489b8c0d171a27c41048b8525264182704d3af1e5640e45d58ad31d1e47bc6918bf51c124e6c8be91af18be4e946e586f327a9317e9468c5ea2fb40e45d5917d275d317e5a28c5e9b9734c46e550b7a60a27bc7308dd91c2547be67491ef1c11348e69193af20722eac4198ad31d1e42dc880913106764062898d28d1e5640e45d58ad31d1e356432d93a5168a44c298bcd27262d40666a88273178e38843ad8ddf18ed42de94692bd216e4ebc81c8bab10662b4c7478f2b178e1bcc80c928d1066356432d8bb7274a37245a28f410eb63c946be8e21222e3d6c9ef925b1ca140661398e210eb6372480c82690f36355c9d291af203a2d1491d89eb1c952b665d38ad91ca144ae3cd91fea16f4ebc81c8bab10662b4c7478f2b1c120dec1398e210eb637249cdd28d04d21e6c9d291af168a317a691cf2b20722b4c7479379260a2d9c6ec8e131cc147be6798cf1235e4e9411391eea6434af49904f2ba0722b4c6918f2aa6a71e6c9a94d23a75e40e45d58da182762f1c41986f31b421bcc6918d2109a22f1c09d90190eb62b0c0f6939b267a36c40c790b7030244aa6d0d0191b4236e29d7d30520724ebc7aa8b2126862b4c7478cb099a346e47c14d7f90ee310e78d922496434c146ab9039275e3d545698e8f16423cac21e8e611bb2384a590d03915a63a3c5d58b2118864c1481c93af15a63a3c5d58b21031e2f2c9bc8d391e42) (ReplayFast.packedGroup 6 0x13442889016974335749e48f8f0c62134407290169f1f35748518a86a34744446cd8d5d172a38e4209932327c63d544518c710c62144486e81ed264645e471c84131c163574543911124fa468c84891170a4e3e3c9598ba0a7c731c46d78a869603340c97d4ed385ba055c7694b95972a44446ae8b0127c6357454393391aba2a1c6aa90a3172a4c246ae5339a54a30329f1d09127c621844a28e86a7c7357454391111b364f8c7aa8afb12f234f4606915719061d8c74293231146149c4a28cbf26724c5c82d8eeb275e358c2098e8d187e0e2488c53e3a8023572984c833261148f682a902696032c0491e8b9499ef3d44846523d9aba2a1c8888d9b264636bc93e8f5528024242984c65b178e4c2469082690cb648f49984b0196022e5291ecd1915864cf491e4b01a22235745808cf71aba13441348a870cb64a945e38c0d27c64c2469093d899ef50048484b019aba2a1c8518d5d150e4c8c63884131b322c029cec69b1ffd36669b591bf181a252c7754b019aba2a1c9918b01197e416c40e8e871aae41929d3c43d1cc12e566ae8a8726462c0465f8b95274e36649ce93a71aea2e546ae8a87264632fc580911120b60f0467b8d5d150e4c8c5808cbf20b60f046b1939d09a24e9c29382271aba1e6c5439227237e30344a5901b1dd6004c2098cab1d1a4c5c61f88c3223533de8488cf71fa6023c6389109082630fc95291bf0de6303477593d3118631f48f68ac29b333664572905b207635745438b67264540ee6388413237e2074775906523fe44046388d75129605040c18c0d222e40ec69683e9019a2b640d38c78a73b4e9c5ca93232222366c6ae8a871eaa4e748488daf26d631c46068413129646fc77553a79aba2a1c99193a726d630329d3d3a7172a14446ae863109a22a1c9918cbf1602444482d8d63103a41946ab901b002632ac7358f571772424493e88c323654e9e8888d9b1aba3d549ce909102de055c81b90351aba2a1c99191111b363d545ca8f371c7a36bc88091b3182639449d38ea516fa31ba9ced3231aba4e7454353a79f2636649d38ae4972b35745439323197e2c048888d9b172a489c6069097206e40d46ae8a87264632fc79b8e3d22a23bdc9d29227181a2e5458091111b3605bc4a288612792228c0c48f151cae42146d390dd1c0a3d5479991bf20b64cbc7758d6316fa104c7f392ad20d9425e848939d20223d5484b91bf078213443188bc7203631d43ad8ac3215e369c7028eeb08264fc482c8e8ca2a34c8c5ca8d5d150e44446cd93a71eaa425c8a891c5181945465e38d5d09a24c8c88891790c62406c63a875b1586004c8578da7195638149e4909123fe49d49388eeb0826322c4c4912b1eb54e9e6ae8a87274e4c8a5cacd5d150e25849b58c0c9e672d245a38f329717009456c4f2ba7e247da799cae51b31400e65d8cf720052df667c8cf52071323e88f8b5f222b3a3461b8eab1a6e3a046ef8ed924ae352c6f491a71c023adc2f58c0f225a007c8134eab96ae3a3461b8c191d56398c88a8d711c162a1c5ae8c8f1c8a3aa43138e3d1bbe4fc45be906d1e660fa49df8ca919de11e463c8fc71e562e2c6678ce71cbe322c56c86a7172a45447a38f4915de48429dfcc3717fe34bc9df8753179a43e48478c271db12df65ab8d3b16f9445688a8cd525452df65be8e94a22b323c7558e45222a34ec8368b5d1d52189c71e8f331d61445688a8b5f223d44565ae8c8f1d56391475486271c7a445474a906d1e663ac25f0cdf517c13a567468c371832377c71b8d471db2495c8d38eaf9166164c7eb8fd9104e3aba8d3d1a72231445688a8e8d186e2d746478eab1c8a3aa43138e3d1bbe3ccc9df800d0ea637d474a8c6d236e35b426b8ae8a22b41b45bece8d1a8e38dc6ef93bf1d6e37a2574cedb18e2436c92b4c85850e19fc9c84eb18b120fa49518ce11d613cce71c8d671e653aae6ef8d6716ba3aac75486271c7a38e46428b7b1d1a17742c492a319aa45249f5839316da35d46548fb11a5e35b42308ae918e241b45be80211c8132167558ddf17fe2a1c6428ce519f233ac8368ca9277e445488f4c859d56377c2ee8c91190a00348a48393195234bc9df5115986e313a6f4cc37064237a488a4eab9c463aac620915f19ee408c8368a87166e35c49a89113206a2ffc8fe92a9186e313c6dc8bd29883388c7558a87166e4d4488990351bbe2ffc6208cd719f241b45bc86d115b52de67468c37189e2de46ee8e531aae2f4c638899d15fe2d1c7da4c419bbe388c88990351d562a1c59b85dd150e46c46488b47190a2f4c0068ddc9d57388c9a8911316f63a3461b85dd254a16248e292a319aa45249f58b6d1aea3ec46b684611db631c492b8eab137a324a9a8d11319ca34ec69c906d2046457c8e28c92a0471f3c223914927d62db42578fc29e6700843598e4116fa31c28bbd1771cc52f4e5e98bd11e65313e6a38bcc991f44446ae8a8726d6323a695c9a718f14c6e70686269c6f159c88f52ed8f56209492b4d0d8ace46b42f58d0ca57f190495f92ec9f3704ac8fd8e371f354c7e6618d051f912fa663e91ec97c33a54636512b9186447a6efd3f12372060404e8b0b23ed4bee1e092fa9a4725e48d08e818712447a9b3c181013a423a90cc027243145de32d92c322ee327a703c7531d45378e746936520d9)) (q (ReplayFast.packedGroup 6 0x21743138e3d1c724ab48368ee7213a229c277902b001a0e9c6d89193150e116476f9373209242547208d53176a07f48019176a0572c54773909d27e247dc8888d73206a444c7119205258640aa773cb15222235cc81a91131c4648147548627255a4fc48fb92c31dce3a8c5ae8e3d242a30f442e92c32436329c8ad8f67001a2af47428df521ae40bc4a8912b19a140be5ae8e0d205e348c7554ea38ea63a8a773d035222635cc7119205162a4444754862727e247dc61e885d25862d74773921b22b63d9c6f29035222635cc7119205222221747764de5801a38347428eab1d0237928adcd27096a456a773c7531d454ab642e93f123ee4b0c5ae8d3b191e383495684fb1dce42746a292be9dcf34ec7738abd1d6e38ec7eb8de71a8e413a6b9d0351ae638e420991131c463aa431393f1162a47dc5ae91112702365484e84ef1f1e42544a28c2b1c1a258443090db0a4e4f240b788a31c32395c1a8912b17713e3e4f792709857471454390dba22243041908d731c72104c9c08f0521394e068888d731c72104c61e93f1162a47dc96e93810bd6436c6155381a22235cc71c841327e22c548fb92dd206a444c7118ea90c4e4e045438cbf27ea2d7489592271c194e0696e84b5187a464c8a78d4b241135ce81a8b5996ba38f43138ea91c46444a888d0352222444c5ac841318e24fc458a91f7231609b47058e2324aa2d9c6708cd5150e483c89c91371ae62b645a283b30b96398c6548e8124452d6681a91131c463aa43138e3916ba38f29e0cc3f27e247dc8dc8f231db24272888d111240a3aa431393c116be2d6471e8e39223e104a9e0cb5d1c7a38e42098c71222a49f4706909527822a1c0b793810dc63e3c8365111a06a388c8894ca39946388a901ce371876480c7eb843f0b26446488f4afb934e2b62631cc63224939b67098d5d9aba2a1c7368afb2222366c7aa8daf1cc1328e6518ea89cdb39b494190a295f7428c7368afb202a07b483a8db11bb9405657d8e6d214617b46ae879b178e405257dd1111b363d546ae8a8715f639b485185ed1a72149c99190dd26d646fc1e08d991aba2a1c73690a3264646fc9b585ed22f24fc48fb8c7125ba3e148fa8ed50ea62af42868c0d1956397c1178ff69b33104c71c8d991dd6303468a816f1fe6228c0c48e57210a369c702910911864882851cd5d150e428c9919111212249f4736813b1aba319c5f1cbc70de62eca633ce6d03da41d46d8818f1e3141d63ad8e6d14e2027483a4ed59aba05bc73692c310c23e1476a8c669fef39b469c93f122f247dc9618ff717c613bc7f9909d18fe338a868cc3f21a139b68888d5d150e39b48488cbb1606416c7368d5d150e2e5471c841307823a3481b8dd5214540de81b90351aba2a1c40e911117423cdc7369091254a38345818cbb274a3bdc8ff90651cc14e965ca8e390826357454383c11d1a44447369091274a4aa482c8c7124fa398282cd1111b363d543798bc7172a38e420993f120b231da80ac833202939b68bc8b951c72104c7058e6d222e4fc48fb8d5d1c6e496c772879b26b13b968bc8b951c72104c7058ee523fa39b488b91a31c72104c71b8d5d150e2e2484e9187237e397a8d1cad927e247dc92d8e371a8e31c481b90352222366c5d08f37234638346ae8f552776471c77b8de9274a38046415359844e3d62736cb951c72104c8bc91fd1dca31c49f88d5d150e35a49598c8b1cbe39b46be91869cdb2e546ae8a871c72104c7728c712566397c68a91791c164fc46b48ad9063e269c7ae8c791aea1cc47208a5b1cda2e5471c84131dca31c43988e411aea357454392b31cbe34548bc91fd27e235a46458d4b2222366c9ac8d3d19ca2e5471c84131dca31c48bc8e0b27e235a456c89a7174240dc81a8f37234638348648f9320714d667aa86a700f64d642708e2b1ead39b67368b951aba2a1c71c84131dca31c49598e5f1a2a45e49f88d69191647f40c48da71bdd39b67f98d5724aa39828c3cd151a961a9c910918705b224c40c18e6c9bdf352c353807b1ff53b965d09037206a3cdc8d18e0d22f22e5471c84131c1644446cd8ee51eaa37bc6728d3d1a82445c7c993a69bdf2e5481b90352222366c7728f5517423cdc8d18e0d1aba2a1c6f78b951c72104c9f8917923ee4b748fe8f7f1ab937be9dd93a51dee382473053bb9c72104c8bc91fd186e44446cd8f551aba2a1c5818e0b27e247dc7c9928b237e33e46b18e5f2776445a7bfce81186e37947008dbd0642409c82a8d4b1efd4e9e9d28ef716924e9c6f78f791715437665f905a9dcb2d5c6ae8ee5172a38e420993f120b23a328d1cd5d150e4dac99153bb98fa350492d856727752e865ca8e3908262e8488f4f8f9c72104c430894b18e24f8e9598e5e97432e545d093e31c72104c27b8c711aba355c5438e61203732fc92a53e397422e5471c84132222366c6ae8a871eaa3984851894527c52e865ca8e39082644446cd8d5d26462e8478a8e5720363d549f18f8f10c2468c34d88c31771468e6ae8b951c72104c4b093e2a03718c4268901a97434c8c5ca8e39082644446cd8d5d11462e844518d5d150e468c9e490a31186468c07290dd002639ac6ae863112620b645439323197e2e5471c841322f21a6c7a88e051772322c72f8d75056a003c7664ba195862e849f18f550c62) (q (ReplayFast.packedGroup 6 0x21645e38f551ede2d9c8f751bd966e2f4a85cc67f1b5a42e45e380b5237a3e5c8608bb717b627da939d27325ba3caa5e2cbc508c231c45bd92731b152dee5ae8b7b1d52189c71e8bc5041631b42308c711ada44547559205205238dc8369209171633d461b91f9064217ac6d6927f1b4e398c5d9502996ba2dec75486271c7a2f141058c6d1ada40a461d85eb1bd239cc90450298cfe40a2739cc7d1ce537a65e2846118e22d745bd8ea90c4e38f472f8de91b162e2c9348b89213a484c6fa907ca4272d745bd8ea90c4e38f472f8de9171638dc9098bc5041631b46b691faa4d32d745bd8ea90c4e38f472f8de91e56387c9348b8b1c6e362c9098e0b178a082c6368ad91b2238ec3fc9026a4d32d745bd8ea90c4e38f472f8de916ba2dec75486271c7a397c9348bc508c231c46b692131b162e2c6458e3720fa37d47c14de9978a12bc5a98b4f1bd23e345818cc327052f165bd91151d5648145ae8ea90c4e38f45e28e0b23fa2e1c56c924d1d722f145c58b871916351471b8d8b24261a9c8a79221223d3ae672f89cd0b7613e475c8f8d1d063f345968b0d04da2e7407f912f169a2cec59c859115c22be458e4b87a23e2f145c58b5d16f63aa43138e3d23fa49a472f8d49170e427471b9213276e17ac03d9118a3fb2f145c58e3724263cac5bd91151d5648148c5924d170e42748fe8d47276e17ac71d807b22314ede5c58e371b16484c15e90269c772d745bd8ea90c4e38f472f8b8b170e47f46a3909d1e5644547559205231631c471b8d8b1c720c844a18e3b276e31846548ce9171e35d40d08f0b124a39025c7cb5d16f63aa43138e3d1cbe27345c78b87222a359c7c38ecd242232f46488e6322bd49366388bc51716322c71b8d8b264e47f25c5ce0b16f64454755920520da2e2c836924d16f6445475592051c162d7475486271c7a38e49518c71194e2e1c9318d2d24ae35dc6ba80211c82087c6db4ca79c1641b49518c7116ba2dec75486271c7a4454755920519ea4ffc72f83e91b16484c56c8c8b063e329c4848c790f0635d443b902517ba2b5c9704b8b834e2e2a951d3f11ad24a8a6c5ce0b1e564fc46c3925b25ba41b46388d6925472b645b7c31f1a012f166f48b030b122f145b792a31b164bb4939906d22da31c26c5cde9254a44545818589178a2dbc6c58e6323363a345ae8b7b1d52189c61d8b151c7a46049518de9254a44545818589178a2dbc6c58e632336444c7468b3b16ba2dec7548627169e2c545a98eab240a38f467a8cdb1c8e45b489b8e5f18e2355c63e8fe510ee3fea8c0d06d1a8e460457b807b23ca397a7fdc5af045e3fec72d8feea547361c6f492a5222a2c0c2c48bc516de362c731919b1d1a2d745bd8ea90c4e30ec58a8eab240a38f471c92a3237e3efc6628e5f1aea31f403d919918fa35f41f4922120da1d8464051999f6205943108e4118da2bdc83684c518e246641fb8da70f06487257bce3715ee443a6f4cb7b222a3aac9028d71251a398a88ad11f16be44546f4906d16be3a045ae8b7b1d52189c71e920519ea2fbc72f92b107d21acc2628fc316d231e2958cc7121ea26244fd9256a1eb30dc63e807b21ea4fd26f4ca9d1a7e2d7c9768de9186e351c6088b5d16f63aa43138e3d1c72488c95891191ac63f6461b8b5f057a4faa7ecd0270642250c71d8fd91fae209c6ba8e41247a359c5668883150e3ef423090fd18e148f60b292111f7a46fc230923d1cbd3efe7df8b651f794fae8d39256a56317ac9588eae9bd3351c7008de896f735745bd8e23222640d45438b3716264cec44193eb1aea480c73693eb193a35d45bd8e23222640d45438b3716264cec6b888832522447c6a38f2b191e2a7492d8de91c023fac9488e2316f635c4795925b150e359c87e4feb98e211849d18fbd22be273462e8e5f17a63fac57252039c8a17747e153eb9aba2dec7118d712522447c6a38f2b27d64a4488f8d471c462dec6b89113206a2a1c59b8b1326763cac6488ce524054fae7228d3f2407496c9014c9d96f6388c9488773028231c48af93a3a4fa41ca5bdcd5d25222dec7228e81254a4e8c2c48d67223e2d7c6a392ed193a37a49018b651c0235d48e790fd18e211847de4c9d9d02359c74692ed1a8e37a49018e011aea473c87e8c7108c23efa5bdce6d0b12323c5bd92271d1a335494685dd1a8e32748a493eb25da0e4c6ba8deb1a6a480a948cd5d1cda41b490483e9252216248998e23252234ac8e28b42a2673aac722922719f244cc7478cc51d622d148a48d750d662b945b58b6d18e2397c7ae8fb12332361c1058be11261309688990931e0534ae71192911a5631c49529209184a3cac96e8f7f1a7a4dac8f44c25a54a466c69e92731efd34ae2c4906d07d21acc2308fbea523357483683e91c46444c81a93f1150e35c459b8e0b16264cec9488e451a56388c90483891ae23cac96e8a8727ea43041904d2b98e21acc6b48ad9063e34aa589cb1320e53f064418fc39f8612bc7e0523d8ee631c2780cbc704d23c029ffcd05097e2d8a5d9cc2326ea35c458a911317663d549ff91572336397c1178fe523314ff661f93fc97672f1c19d84f717654bde3b18e011b7a4bdc190923c984f309c6124d73a06a35cc2098e3916b144465698ca3222535ce6b99111206a2c545ae93f123ee444c71192051d52) (ReplayFast.packedGroup 6 0x2f145ae91c7222640d45688c711f9a346c9ce8bd315fe25f44ce8b5716723ed28e3ce0d0c4e3bdc6f58ce9238e2a1c32d8c37160637cc1e08d28a38f444c81a8ad117a64dd45a48531238e42f47055245992e1c049224d6d9bbe35b49674fd79fae351c88f4d11944a17ac6048d10981f486c3a98bf29f9b3f346078d371bbe2ffc6cf8fb327e23a149054fb39f66473c88f8b5f1a8e30fc6278ccb27d63aba607ca9d223d3f367e68b5f223d378e6a5922e9f9b3a3469b8bc516ba3f343138e0d24322c2a7e6ce6d1d1a30fc60c906d1a6e377c5e293f11d52388c7e6865b1d1a34dc1c48c0f1bc53f369ba8f2b1c3e0e2476c93bf2782495c6c88deb181a4c9c18f8cef18e23f344d38c2525be461c72f4b0b987e377c76c8f2316164f029cecefb1a3630928afc9ef168547ee8fd915ea03749f480d915e986f3a3461b939d1d1a30dc59c8ddf1b5a0e247464dad9b5a131487a8c709b5b33d46ef91371aae492487a8e011b5a31c46918be321923dac7aa539da0da2a748e78e8d1c02492261bce8d07123a3461b8bc51bc638048e7906d273a2a1c6ef8bc5001e4acc74d8c7123d64fd29cece5f181a055c9ce4b399d1a377c5e28b5d16720e2461b91531e360c842f590d1186e377c78d8321229e1a6c7ff90c0a1a3303470686271d52388c7398e5f21822a1c8f5800f1a51454e746838922a6250c7368dd9178a2d7443b815721a231c47068ce71a96351c63e8ef7241e41b45f48c8aa2a73a3461b83891bbe409c6ef8e8d186e0e2415e92571a9610fc88d863722a5453e61b83891d0a38046de8321204e3c6c82a8d4b0c6e453a6f1ca871d1a30dc6ef83211e360e245e288772492302421f8c71181a4f8c6f14b119bb239b256fd0731c72104c5e28adf26362c42839cb110c4e2b7c71e4b1195a23aa47114ad195a22c448394d739ae631ea589cb130c4e2b747b88e3908262f147064b1396263aa47114f719ee24c1498e4b13959e2c4a607ce01181d3c0619d8f00999f11e47ef8ccf1e8d377e6c38ddf24e631c45be8b53169e3ba49768b5f17b13ba68368ee917d22c545af911e962b3a3458a8e5f1a0a24547e48cd516c52c567368c3722562c545ae8e3d15ca189c8648ea902ae1a6c711937518463d543188b8119ea2d1410b8f2516d637ea5f4cb4f16a62f145ae8c0d1c1a397c3138915263e3aa47118d709dd32f145ae8ee91d52189c706912b1c7a447c0ab8c3b18fa2fa48d2932c9dd32df458a927318e2388c6b8937518463ba47aa8b8122f63a3410b8c7d00f62c2473686f31876377c5e28dd916ba2b9477b8e0d225618c47cd932c96fb2df47408d191e564fc492d906d24e631c46b48c8b1c162b649a68c5518a230f46a18ddf1b0e2f145ae8fb71c463aa4902862719ea432471e8e0d02ae2e6472f82dd1faa2f145ae8e231d52189c706826d1e0614b488f930516ba31640ab86f31c1a4dea62cd1eb071230fc6ad8b5d1f323e0c62c909d1cba383434d8f510ec60cbc5de4fd5a272172c5ce8ca91faa37dc69892231aea37c43b18c63231e3a6c8444fb796fa3a046ad8f2b27e2496c836927318e235a46458e0b15b24d3462a8ddf1b0e2f145ae8fb71c7a38346198ee9166e31c45a1901b24fa492c769915e9f9b49f45a14b9989f2245496f8b991f993b4e72f8a611df634f47694fb79cda41b46ec86271dee3aa467a90c927a644e45ce8fb7145e39745a153d384da2e045a14b7d9aba39b49f88f2b24b641b49398c711ad2382c56c8ddf1b0e37645be93f11e56496c836927318e235a46458c5518a230f47058ad91bbe361c5e28b5d1c7a38349e98e231cc6481467c8b45260e4c846af85cb173632a496f8e5f05ba3c0c59582a1165e0fb4692935aa7a73574795925b20da49cc6388ddf1b0e30cc77490c9240a391459b93d296fb189c77b8b7d1d52432492f8e231c8a355c0b9826d168a45bc8f48b4326423d543cd85cb0de64f3c74e8dea9e07430478184e11bae3daa59bc79f16854f4e5a38bca98672f145ae8e0d22564fc4795925b20da49cc6388d691916055c619927d22de2d0c7aa93d315863d4488f4c33978a2d747068157222640d48958e3d1e564fc492d906d24e631c46b48c8b1c162b649a68c5518a230f46c38c33166e30945e9834d1fce397c27c89151d063f346ab88171ec231b27f3c2dd1bae252c6d48fe698672f145ae8e0d02ae44ac71e93f11e56496c836927318e235a46458c5518a230f454392b31cbe0b7459589311bae424c7aa86311f364cb488f4b2b9656447a8fdd27d20e54d3662a8c51187a496c836927318e2377c6c38d6d0b9e26749a68c710b9e2f142f591fb20da2adc2da85eb06423804638899d1ada2f145ae8c331c463aa4902862719ea383485c912b1ea23d547468d0322b20c3c7318c1f24463dac65485cb227130ce6ae8ab70b6a369c7008bc516ba30cc889903518e226746b690b9237a39b47aa911318e22f146ec8b5d150e4acc72f91ef16ce49f477b90931bae3832619ce3d181a189c8958f511d523a346819159061e391468d8beca3f731b4606912b1ea2447a9a6d34d23f639b46ae8bc51bb22d746be8e81225638343138ef716fa3aa492f8e450ade2d1463c8b9b26414d367368bc516ba31b471e8c0d15ca189c8958ea91c46444c81a911f0d364d343f083a11866)))) (q (q (ReplayFast.packedGroup 6 0x44425acce3916b131ee71c8c7b23de3cdc6515073a0e62f4a982ce39260a4de45698e3d0c4e3aa4711932323a6384c7aa9313267e3962626ce39260a3132572ce3915ca39b28b4cf7122d12f165e28eea9abb38e471e4e459c8a3572606ce3918194cee7b89073267537ae6f58e6ca0c73dc483990629bdb37b47364d499c72357479b8e3d0c4e3aa47224c49a606357471c8d731e6e38f43138ea91c8a344c69b8c0e988b31146249258984b38e479b8e3d0c4e30947548e229a27344c6a48e549b9b387c6248dcd1b2135260c7912c99033524640512d9c7235f45ab85dd260630348968d271a76445c7088c3f0d36055c88d8943176144b671c85dd181a2d846be912d001a1d4c6178c13187e3d4476c908e985f37d48748c31185e409a72ad3031ca9344e689930326a5344e68993031c194d4e71c8d731e6e38f43138f191d52388a78cce39178e20cc543818f1e324d4c0068f152662303495291c52649383671c8d731e6e38f43138e0d1d52388a706ce39150e4a2c606911f031e11645b0912d001a37d487193df21d230fc0ab8bb0a23f38e47368d7322263cdc71e862719ca34bc69c8f931eaa424c6f58393243d4a2e5818589238a4a2c5aed1ef1ea94a660068d372531344e6898e559caa357471c8d731e6e38f43138ea91c89395671c865b1a6e2a1c6b98f371c7a189c0c78e55225a00347428ea926c6388c6069113254a471464950739c7241ca7b8cf711c7338e45e2c4131aba39b45e28b5d223e38343138ea91d02391456f8dd9161235745e28b5d223e38343138e0b1d52388c9ba8e811c8a308c568906d19f23e4c6d08f5496132c2477b4e0b9cda35745e2911f1d022d7470686271d52391456f8dd91c162c2477b4adf9aba3a045e28b5d223e38343138ea91c8a2b4410b906c9c17382c6ae911f15be2f145ae8e0d0c4e3aa47119113206a2c4c6ef933b1d023914568906d19f21d148a44ddf9aba39b45e28b5d223e38343138ea91d023914568906d19f2377c9f88b0118323a349df8deb07264522705ce0b15a2377c8368a8716023a346458afb18e221dc64f8df51e0e42749fe8e0699172a1c6d08d5d1d022f145ae911f1c1a189c7548e4515a241b467c8b011f263a347058c3b1c4630346ef8f5523de063c6d18c8b15b2352c18f8c791fbe35d46828e5f0d4e48bc7278753024e44b46928dee9e33063c78c511fa23e44ac0ab8c3b1bbe3e0c34d93272256055c19089431cd62ee45f653279aba44ac568906d1d02447c9938ce519ea33e47228b0b24094c9e6ae932718e2447c6ba912b02ae30ec5688ddf20da3a045ae8e63223e1a6c89581571876377c7e38ce7223217ac7c14fc795a241b410b8d751f8e2dac8a44e639c8a398c75486271c7a2d8c88f869b2256055c61d8ddf19ce44642f58f8296c72d8c54c8ca916a62d3c6b88bb1263e17ac7398e5ea64f39b46ae911f16be1a6c6ba912b18762b446ef906d1d0237645ae93271aba10244308543223e1a6c6ba912b02ae30ec568906d1d0238e472f8e411a0a326c0668f2b19de2d8c7e382171c8a32a4012920519a217ac88c8d2727814c9e71e86271d52391467c821727ea4c9c2f592572232339c6938fc71db22dac77b8b451e8132a67058ad120da322c56c8f23034e4812677cd5d15a2377c8368e8119ca33d46778cf91c8a4814654864f1c7d2bee568906d15322bea568ce6d223e2f145ae8ad11bb238dc77b8e0d1bbe343271bd11f1876377c69d8e371db230445af8d4724ae469c3a98d3b21aa332c7574e3f987621dc71f4ad1a51a35745688e371bbe3a045e28b5d1c8a3aa49fa86270bd638348d6911e95a32b447408e6319e22d146fe4ad198e238dc61d8ddf178a2b44543925f23161d9c795926117964b9c8cd879b044e3d628cdc5eb233632ec4198f5b0c623f4c606810d1cbe39cc88f4bcb98e2497c8c58f2b18461d9c7aa8b491795497e5688c711c6e377c930925f1aae14c4136817322de44f468b525f9aba377c7408bc516ba497c3138e0d1a1a447a930cd5d1bbe3a045e28b5d19e2391475486271c1a343488f4ad198e22d0c9ba8f2b2316382c889903515a238dc93e826d145e309492a92611a82338466a8bd3241e44e43798ad919162e748bf8d751f95471e21e8b429d033a045af911e9d0339b47408ddf238e4fd41908bc516ba48647068fcd1bb23bdc61b90c0a433471c90c8ddf27ea374c6889219224a349c88f9219187e1a6c88c85eb188534463808a610a5a377c90d8d10967b258420485af1679310e6ef8c08a38f3a046ef91c71c020c846048e6d18e23f346ec8bc516ba383477b8c43248a14c47368bc516ba38343138ea91c463f346ec8ef7181a31c48e38e01064235b474287611bbe49145a490c9226e41b46728cd519e63f5c92a91e91aea050470a8fb89887471c70083211bbe31c49f884c5231630ec621906d0c6e4bda922ce6d248a471c70083211bbe4b9a922c6271d52388c88990351f9a376477b8c711eaa3dbc5b391eea38f39b46388fcd1ab637645e28b5d238e354464b8c5d248a38343138ef71d52388c9e9901b1685471e9118c711f9a2f145ae91c71c463aa49028ca90c4e33a47068efb1ed62f145ae8ea90c4e38346ef8d0d223d3dae83684c521923d547b5911f226e2d7c59c51c79cda488c6388fcd1bb2) (q (ReplayFast.packedGroup 6 0x2d5c6074c1d94e246e46504e1f983a387a607cd73181e391457292991d0a38ba722cd731e6e35743138ea91c89303e6a48d731e6e35745888ef7181e2dbc6b98f371aba189c7548e231a6e2ffc68c9055178e1c046088e11237217048928763267a39425b7cb6f1819303e6b98f371aba2c4477b8d37181d2dbe6c3911314e22dbc8898d8714e24c0c88086b307d234045b48fc296df44249478b6f24a130463808511178e3044013869b224639c463183b31b7a22fc8568013233a452a82acfad20aa3eb4609802714e24c0c8808efb26ce1d8a82aca71221230ec2e0815703023bec7008dbd064241547cc4efba2263bec9ce8bfd23f54a6694c8e2f0766196c0c784591c423b048284e2f950e38e47175123804e448a7e0d11307d235cc95284471f824cea860d08d15854c0e60991b91ca13ab64cf8eac9ce31a6c01385110e0239c2828c181013a4142717cd371c5d444e6b991131e6e35749818b11251a3bda889cd732606444c8608d49226e3cdc6ae8b111dee361c6378d3f1e6e35745888ef719721d8c70083b31da238845e18c25111639bc6ab8dbd00263a1445186271d52388c5af8bc502822f248448bc11b9131be637921b0ec531be6378c45262a31746228c6f1e6e35743138ea91c4633cc8af9139262a488c6f585cb168649c48c651379ae63cdc6ae930321822c4477b8d492226361c7d68aff16923cdc6ae86271d52388c8e38fb5226e44d46068ce519d2357c6f5829326c61d8c99483b298bb31746124bc39a7e3cdc6ae86271d52388c6c38cf322be44e46af8bc319e63cdc6ae86271d52388c8af91390526267c6f58b5f0b962f145a19271174e4fcc924908c97872f0c8448c151bd6172c5a19271174e31aa65cc0a919714ca67688e21182a2f0c8444e6f9d0a36f473788a300264ca2860d1131ae6430477a93031b4e2b946378b59188a2a1c4199401261230349528c9316ce328458780131b7a4c5464b4ef5a606369c5728d731e6e35743138ea91c4631bc5ac8c451dea2a1c581865b197a1d8c1d98e851c023b4471090b311460c8422c8d29188a31bc6649349271a33dc92c4d29981a16249b58d291a7a149c8f0912f06e227dc750900509160af48f9512f9bd644bc5a48f5523de2d9c6928ca0a25f33a46c39137225e355c6af85cb208e316c6c84d2593f6262492c4cbd950e320c9b58c0d1992346a6d3cd3f150e38e4717876308b20ecc710865b27ba31ae3d58825211d38be32d8a8719064d8c9b58c0ca1833cdc6ae86271d523912889d3031ae63cdc6ae91131622352477b90c11c5e07fc6b98f371aba4c0c5888ef71972380419092e69c5f31bc62293151e6e35743138ea91c4631146378e2f1c020c849734e2f9a92346479b8d5d0c4e31746128cf322be2f1c9738c3b064217ac7178c6b1b4e32f46908d251a4e430c8c79043179e3d6c3808c0d254a4e8c99d8ca1074a485c79d8bc51aea3fe265ed1250e0248946068e73254a2f1499d8cbd1fe13d6e6f987c71eb52d7e93a8b4299733cdc6ae86271d52388c69f8c5d224a488c61287011bd6457c60692a526763fc465c8b42a32332e45a15329a65246448214ca199422d7c8d950c19ae63cdc6ae86271d52388c981911316223bdc7d68d4915fe3ed46068c0921820c827dacb4305222d247da4fad9ae62f447d64fb5887a3ed257fcd7316062bfc7b7511396ae444c6b98f371aba189c88b8ea91c8a09a44198d7d1eb5445e8898d7d150e35cc79b8d5d0c4e445c8898d7d150e4c0c94391cf1d0a228c3b08bab12f2149c6408d41178a2b946619304a22f445c7548e111c46391471c8b03187e47ac68d8e01064230228f5cc0d0b124dac69491eb1e36409c6418637057a1d8c6f19258a227444c5ab8d731e6e35743139317222e3aa47088dd51c89444e5438d731e6e35743139113150e4c0c8498e090cb625e4641876307663a1471088a30ec2116429393dd1a824fcc6068c81178a47048ab8f55189a330c63d51139d5239148898c830ec641148e092fb178a339c6838d1ea08b196c8898c831cde11648228d651c020c849818ae51ae63cdc6ae86271d52388c6228c6f222e2a1c7088e87187e30347d88f5523de2d9c6bf8ca0a62f2f1c41993171a7e196c8e682691ec60ecc7008dbd1c42004c5eb8bdb27ba3e5c57189f712fe10fc6169365209d4c5e6b98f371aba189c7548e449f6316241488fb0a227196c6b98f371aba189c7548e23222631146378a8726d630347438b5f24494dae952936b19253a1e88b8e110a5a009c6f98e0106423022661ca8719063a143b08c81178a330c4bc88a30a4e350460685890ec62d9c93a8d571d0e4c5c6ba832923b632848848d95187e469a704cd731e6e35743138ea91c89424e9438bab8cb62a1c22c8ae51c722eac60692a51926424c7048f54975734fc9b1876307662eac71093dd16c24232943cd731e6e35743138ea91c8935066a086e3123a4a1a981d3031a7631146378c4916be489268fcd1f1d4d37165e38dc4989334ec88b8c491c22344c2ee8c0d225a3c8c2a792589a2734ec88b8e11188a31246898bff20e64efc6ee8d39001a309c6fa92e6a77f2d846b98f371aba189c612921f07264efc6f5507396c235cc79b8d5d0c4e41cc5a391b119d64efc6f54d3ba606344c69d8c0ea7474a949d14e399c72) (ReplayFast.packedGroup 5 0x2f146b18c791bd6026c69790d5190a44245f28752981b30343e7922722922dac7ae4c3f987e444c5ab82171ae62ffc79b8d5d0c4e3714612921f1ed20e4c5e28deb18fa34bc5e690d4a37346e47c98dcd15c93e4e5ab8a87222633e47c98f55189a116463d51b9968e3eb26e6ca871ae63cdc6e68d5d0c4e3aa471191b91876444c5ab8b61042e4a2c88f8c0d17e6055c0068df5176243a263dcd7316ae3cdc6ae8627222633e47c98f55031e085c61d8ea918f6388c65f928b223e30347908157001a3adc76d90e327be48947919052968f2d5c5a3911319f2085c8a24f2197e63c8460e8d5724a92d5e5ab8c0f1a9250046a8921b0ec535266b98d489aa3444c6a88e1f1b9a35cca008aff1e6e35743138d3d222635446b98f371aba189c7548e2328022bfc67a915f1f824b748928c0d088e464477e4fc19ae6500457f8fc11e6e35743138ea91c4634645a191089f833f046064d3d984a34f44458c1f1e1a46847568c0d05260e248468deb158645d49aa91089a3330fc5e38d190e0214440138c110d3637cc6908d271f3a446c82581ed235135466b9940115fe444c6a88d87098a00940d38ca1174e3c6c8928c0d262a3f0462e4d51a802354490d87629aa3444c6a88ca1251e2bfca008d7324fa35645d3527d9e6e35743138ea91c462d0c612888b262a46825a1d27d168535466b9940115fe354479b8d5d0c4e3aa48624d59a22633d46b98f371aba189c6ac8d731e6e35743138ea91c46444c67a915f1f8244e460685cb24453566612888b1e1a46846ac82931afa37ac2e58ccea44717049118deaa8032bfc4199401150e4c2460692a51c72324c5b38d611b9a480270fc025034e387a900c269240237548608dc89ac3196c1348bc71a32328427b8d611e022b0c690933d27ad2bfe8898d7315fe4af48898cc71b0e131401281a7174e387c6508f1b16b2320a663ca87198e444c67a8d731e6e35743138e011b2637347548e391c462d746418763163e33f46ca8f511ce54af67d692bd1b0e131401281a7174e387c6508f371aba189c7548e231686471c7da9275181a2f142e08c0921ea0b742f58943167a42327a8d2dd1e3539ce61d9109071239cc7a88bc527fe303267ecaff19fa444c6d18b7118f6418c7aa916916922d02700ca871ae63cdc6ae86271d522d64711865b19060ecc7008e21064211649ee8b5d19423c6c782898919112d768898b6721922d72641ca8719064dac60685c11a3543d61c490f4a24b30ec5e38d190e02170460491251eb60c8469090c29e3721dc61d87631c020c8478d93f5205a30a484652bda22635cc79b8d5d0c4e4af47548e22981f))) (q (ReplayFast.packedGroup 3 0x2f1c3798217160646e46c38c25243e40448df83931ac62f1461d8deb1bda34bc86a8c8527223b6c3a9908318621a9c8474cf9a2262d5c67c82170e8a4522572cae51ae63cdc6ae8627189a3aa471191b91b0e3c62626cc4d1f5a2a1c6e6845918f53eb65a38fac989b31345a38f54a37335cc79b8d5d237230348dc8da115c930365888ef71ae6303499d911316ae33e410b8745229130368898b5719f230348bd911316ae085c6b98c1d251e4acc9288bc5063e4e5c63c8c251aea34e4158834d1a2a3f8c657934ea2f7444c5ab82171ae63cdc6ae8627092e2f1c61d917b160630fc6e28c25243e3da48088b6b0726) (q (ReplayFast.packedGroup 1 0x2b945888ef717fe46e46c38b571ab6444c6c28b61178e34e46e28ddd001a37d487292e7184e3dda5e3cd731e6e35743138c4d15ca2c4477b8b572226) (ReplayFast.packedGroup 0 0x5ab928d1ae6313467c933a989b31346b98f371aba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x6000000002000040180009000000000000480000020000400400400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x6000000002000040180009000000000000480000020000400400400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have b79 : plus l z d 79 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 79 = true ↔ _s 14 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 14 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j14.mpr trivial)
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
  exact peel_all [8,34,46,58,77,103,106,156,159,175,176,186,205,241,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b23,b29,b38,b51,b53,b78,b79,b87,b88,b93,b102,b120,b121]) rfl
