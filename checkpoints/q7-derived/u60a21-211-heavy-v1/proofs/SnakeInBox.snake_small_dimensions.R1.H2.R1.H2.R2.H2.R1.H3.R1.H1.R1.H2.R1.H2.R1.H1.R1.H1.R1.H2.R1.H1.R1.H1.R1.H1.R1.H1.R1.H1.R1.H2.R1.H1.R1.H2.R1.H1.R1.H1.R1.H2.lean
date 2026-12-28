import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 127004935774343)) (leaf 114912724033613)) (.fork (leaf 88521357598865) (leaf 48185458718))) (.fork (.fork (.fork (leaf 460020114175) (leaf 139104664461493)) (leaf 105015105904687)) (.fork (leaf 29138736029701) (leaf 55417431)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 53286355050)) (leaf 57088803)) (.fork (leaf 106113677861009) (leaf 4571545))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 132506252353737)) (leaf 4227357)) (.fork (leaf 841863304062539150880236142612) (leaf 911196409186092210184164016176))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 50064736314)) (leaf 29140078370853)) (.fork (leaf 767577834835412069279418597398) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 54696447) (leaf 812149115899509319876720754696)) (leaf 123709890928845)) (.fork (leaf 140204578824383) (leaf 4473271)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 454113813233)) (leaf 4276521)) (.fork (leaf 35737416622125) (leaf 4456897))) (.fork (.fork (.fork (leaf 4571585) (leaf 657)) (leaf 119311441764553)) (.fork (leaf 68727329169461) (leaf 123708011454623))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276585) (leaf 762606125262424593148619816980)) (leaf 135805189939383)) (.fork (leaf 792339658304644129070137147440) (leaf 66526963769417))) (.fork (.fork (.fork (leaf 42817151055) (leaf 48934106112023)) (leaf 131407143362735)) (.fork (leaf 4506031) (leaf 5014111)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 107212249784323)) (leaf 1084509830362490931464203714614)) (.fork (leaf 58384725) (leaf 136904835899593))) (.fork (.fork (.fork (leaf 4571523) (leaf 56515293)) (leaf 4325655)) (.fork (leaf 48933703852101) (leaf 136905775440055))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 136904835670185)) (leaf 1247920940039705215139034103928)) (.fork (leaf 113811198697607) (leaf 141304224768245))) (.fork (.fork (.fork (leaf 57285435) (leaf 66524279119897)) (leaf 74225826193411)) (.fork (leaf 101716972740661) (leaf 54893079)))) (.fork (.fork (.fork (.fork (leaf 802244386511814693861076803650) (leaf 445120127705)) (leaf 67627683438675)) (.fork (leaf 641) (leaf 1129071441200555326253214793800))) (.fork (.fork (.fork (leaf 44964896879) (leaf 4489665)) (leaf 70927023808625)) (.fork (leaf 4424161) (leaf 4391293))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [115, 107, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 50, 98] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 55974555)) (leaf 68726792233005)) (.fork (leaf 1129066605497276867736515969096) (leaf 452771472107))) (.fork (.fork (.fork (leaf 4506029) (leaf 46734412161093)) (leaf 653)) (.fork (leaf 4588027) (leaf 141304224751857)))) (.fork (.fork (.fork (.fork (leaf 16512136888808595571) (leaf 438945358537)) (leaf 443509318355)) (.fork (leaf 140203907735727) (leaf 62128917192721))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 437468783299)) (leaf 732911280207620468745741565960)) (.fork (leaf 593) (leaf 136905775325399))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 52642485)) (leaf 1015176725534081272640691126410)) (.fork (leaf 62125695672361) (leaf 56711925))) (.fork (.fork (.fork (leaf 4588005) (leaf 58039191)) (leaf 56138415)) (.fork (leaf 112711552868493) (leaf 4440499)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 469148033815)) (leaf 51944013910)) (.fork (leaf 44535523123217) (leaf 58384765))) (.fork (.fork (.fork (leaf 112706183635021) (leaf 4243805)) (leaf 4211007)) (.fork (leaf 1129071441495703231432567619656) (leaf 4292929))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 57 61 125 (by decide) true) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 1049828770395719859609753681960)) (leaf 136905372803303)) (.fork (leaf 4276503) (leaf 62128917192783))) (.fork (.fork (.fork (leaf 470893077275) (leaf 88521357615247)) (leaf 250)) (.fork (leaf 132505178595533) (leaf 476665144109)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 123709085556937)) (leaf 53332555767885)) (.fork (leaf 99516339658901) (leaf 57826173))) (.fork (.fork (.fork (leaf 4424185) (leaf 11545744547843)) (leaf 110510650499207)) (.fork (leaf 1059748007188411278803332268172) (leaf 118210990497927))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 4489633)) (leaf 98416693764227)) (.fork (leaf 132506789404841) (leaf 53401953))) (.fork (.fork (.fork (leaf 4456857) (leaf 4506057)) (leaf 970605442699177659059233914888)) (.fork (leaf 123709085196433) (leaf 50467438656)))) (.fork (.fork (.fork (.fork (leaf 467537224469) (leaf 4342041)) (leaf 140200686117039)) (.fork (leaf 53332555767837) (leaf 58384657))) (.fork (.fork (leaf 55614063) (leaf 136905641074869)) (.fork (leaf 1119166712108040132263515553860) (leaf 138004750229731))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 10] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 85214097530899)) (leaf 141304358772929)) (.fork (leaf 4325683) (leaf 742796666782183246296282071052))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 4563499)) (leaf 891386950410734484999266664488)) (.fork (leaf 4358441) (leaf 53188935)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 1084509830141125496230477217846)) (leaf 128106595147973)) (.fork (leaf 1168683104938148213610415063128) (leaf 133))) (.fork (.fork (.fork (leaf 4374809) (leaf 1158785629363652716749034913876)) (leaf 14844816416771)) (.fork (leaf 4473315) (leaf 131404458745903))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 40266702889)) (leaf 99509627953173)) (.fork (leaf 4358513) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 58384681) (leaf 46173003905)) (leaf 53332287332425)) (.fork (leaf 16079734143533146123) (leaf 66528440148023)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 92919001325703)) (leaf 130304007577645)) (.fork (leaf 56187573) (leaf 139105066262651))) (.fork (.fork (.fork (leaf 134702591025205) (leaf 30239724199943)) (leaf 56351433)) (.fork (leaf 1267728283084202655529647472768) (leaf 4424137))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 20, 116] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 116] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 466060649233)) (leaf 4227353)) (.fork (leaf 136905775554777) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 4440501)) (leaf 42336097181701)) (.fork (leaf 4260169) (leaf 4456911)))) (.fork (.fork (.fork (.fork (leaf 127007486173319) (leaf 87421577420827)) (leaf 1138976170883411369896697167948)) (.fork (leaf 70926889607261) (leaf 44025258081))) (.fork (.fork (.fork (leaf 48453926946) (leaf 732911281978543932467369508872)) (leaf 24740957888517)) (.fork (leaf 35738356211759) (leaf 846815668756404478836625522758))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 443375084243)) (leaf 70926889607285)) (.fork (leaf 100617059377319) (leaf 128108608643239))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 53332555702301)) (leaf 455590388467)) (.fork (leaf 30238247673863) (leaf 140204578791547)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 58219437)) (leaf 4358529)) (.fork (leaf 4588017) (leaf 4342033))) (.fork (.fork (.fork (leaf 4440533) (leaf 140204577906811)) (leaf 55827081)) (.fork (leaf 72019286728707) (leaf 4440541))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 1238016210762704572061983604852)) (leaf 96217938911367)) (.fork (leaf 56548065) (leaf 53002939))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 1049843277800703140339202981928)) (leaf 1030033819615609697566438064160)) (.fork (leaf 631) (leaf 120406925860891)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 97318390276241)) (leaf 58006419)) (.fork (leaf 127008828317795) (leaf 66526963769431))) (.fork (.fork (.fork (leaf 53926305) (leaf 99517815234611)) (leaf 72018749874179)) (.fork (leaf 48934106505241) (leaf 679))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 66526963769429)) (leaf 129208120270947)) (.fork (leaf 673482905652448238364382035976) (leaf 4358465))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 693292363247137775041065943048)) (leaf 1143928535577245169356555534414)) (.fork (leaf 473577759523) (leaf 1134023806189564056888371396682)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 16084304263614980227)) (leaf 454248047345)) (.fork (leaf 96214716899371) (leaf 470624609051))) (.fork (.fork (.fork (leaf 70926889525313) (leaf 62129722695761)) (leaf 62128917192781)) (.fork (leaf 56531679) (leaf 132506252353741))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 8 (by decide)),(incC true 2 4 1 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 40] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 95110776004621)) (leaf 70925010313305)) (.fork (leaf 453979579121) (leaf 693292364427729395758477246472))) (.fork (.fork (.fork (leaf 4292893) (leaf 4473303)) (leaf 4596271)) (.fork (leaf 100617059360903) (leaf 66527500509225)))) (.fork (.fork (.fork (.fork (leaf 4473225) (leaf 4358445)) (leaf 4325661)) (.fork (leaf 911196409186092210184164016208) (leaf 4587993))) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 136904835899561)) (leaf 39033669476355)) (.fork (leaf 455456154355) (leaf 1084492905179650891422031331382))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 1257824460501553204927940493436)) (leaf 139103322218701)) (.fork (leaf 4571529) (leaf 757673105447744466510940487698))) (.fork (.fork (.fork (leaf 54352341) (leaf 4309347)) (leaf 106113677910169)) (.fork (leaf 4424105) (leaf 134702322327605)))) (.fork (.fork (.fork (.fork (leaf 70926621089857) (leaf 4571575)) (leaf 62128917192777)) (.fork (leaf 4374813) (leaf 4260119))) (.fork (.fork (leaf 970605443289473469417939566600) (leaf 38655893521)) (.fork (leaf 615) (leaf 123709085573325))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 64] (by decide)) (by decide +kernel))⟩,⟨(incC true 15 31 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 48934106603545)) (leaf 122606352326811)) (.fork (leaf 132503030849709) (leaf 1247920940039705221737177612408))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 577)) (leaf 70927023743073)) (.fork (leaf 4325697) (leaf 41743278143)))) (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 118209782145159)) (leaf 105015105675311)) (.fork (leaf 68725718556701) (leaf 4227345))) (.fork (.fork (.fork (leaf 96214717030447) (leaf 58384705)) (leaf 139104127393965)) (.fork (leaf 4243835) (leaf 467671458581))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 85222151577731)) (leaf 57645927)) (.fork (leaf 53205321) (leaf 4424141))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 106115557138605)) (leaf 911196409186092209084383756336)) (.fork (leaf 85214097530891) (leaf 29140078338053)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 625)) (leaf 4260177)) (.fork (leaf 128107132035271) (leaf 4424081))) (.fork (.fork (.fork (leaf 4506083) (leaf 980510172086854270676569718796)) (leaf 4243821)) (.fork (leaf 57449295) (leaf 4407683))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨(monoC true 3 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 116] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 51132727140421)) (leaf 58186665)) (.fork (leaf 54663675) (leaf 26941189365777))) (.fork (.fork (.fork (leaf 88520954880137) (leaf 4243781)) (leaf 56892171)) (.fork (leaf 76425118900227) (leaf 113810124955783)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 16516702610843853027)) (leaf 35737953542169)) (.fork (leaf 140204578660475) (leaf 106115288703145))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 1105924)) (leaf 4506085)) (.fork (leaf 101716973658265) (leaf 475188568873))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 45099130993)) (leaf 98)) (.fork (leaf 4489679) (leaf 70927023825007))) (.fork (.fork (.fork (leaf 4407727) (leaf 4440525)) (leaf 4473301)) (.fork (leaf 59928820162629) (leaf 1247918824308831417896466317432)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 53331750395921)) (leaf 469282267927)) (.fork (leaf 128106594902153) (leaf 139104127590573))) (.fork (.fork (.fork (leaf 4588021) (leaf 4456849)) (leaf 15976151900248694787)) (.fork (leaf 114912858284177) (leaf 100615985504407))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 113 117 125 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 54] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 441898509007)) (leaf 139100905971885)) (.fork (leaf 130307497500845) (leaf 139103053717709))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 137996964618331)) (leaf 53942691)) (.fork (leaf 52212482138) (leaf 4587991)))) (.fork (.fork (.fork (.fork (leaf 141303956250857) (leaf 4489713)) (leaf 136905775440087)) (.fork (leaf 464852542219) (leaf 478410187567))) (.fork (.fork (.fork (leaf 43756789853) (leaf 1228113899115955198962762645616)) (leaf 831958574674898568059919368264)) (.fork (leaf 138003407855771) (leaf 119311039013063))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 57072417)) (leaf 46732801122309)) (.fork (leaf 812149115309177476872504115208) (leaf 4276579))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 4211031)) (leaf 671)) (.fork (leaf 4211023) (leaf 38521659407)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 136903762043093)) (leaf 131407277777123)) (.fork (leaf 58022805) (leaf 1138976170883411369896294056012))) (.fork (.fork (.fork (leaf 643768717489364360317315907589) (leaf 138003542139035)) (leaf 54335955)) (.fork (leaf 132507057627309) (leaf 54712833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 48, 56, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 26)) (leaf 457066963705)) (.fork (leaf 47834058006599) (leaf 4522493))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 141304358904033)) (leaf 95115071070253)) (.fork (leaf 62127843385361) (leaf 96210421866511)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 72019286745091)) (leaf 136904298930377)) (.fork (leaf 4456839) (leaf 39192829977))) (.fork (.fork (.fork (leaf 122) (leaf 70926889590881)) (leaf 35736342700049)) (.fork (leaf 52883652708) (leaf 455858856691))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 76424849481731)) (leaf 134702322458677)) (.fork (leaf 4522423) (leaf 4555183))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 464584073995)) (leaf 1138976170883411369896696709196)) (.fork (leaf 935920755438411884356153589818) (leaf 116008879808643)))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 136904835915945)) (leaf 114912858317001)) (.fork (leaf 136904298930329) (leaf 4243757))) (.fork (.fork (leaf 31339772813353) (leaf 472369652513)) (.fork (leaf 55401045) (leaf 673482904471784551806394269704))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 1 (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(incC true 27 55 10 (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 16084238292916330507)) (leaf 4538839)) (.fork (leaf 107211712913411) (leaf 130307497681093))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 4522395)) (leaf 55958169)) (.fork (leaf 137997098901619) (leaf 4334095)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 66524279136309)) (leaf 4260193)) (.fork (leaf 1134023806189555049689116655690) (leaf 114912858316945))) (.fork (.fork (.fork (leaf 57729259987013) (leaf 633)) (leaf 792339655980340863884071403552)) (.fork (leaf 101716973494325) (leaf 141304358969585))))) (.fork (.fork (.fork (.fork (.fork (leaf 15944730714125) (leaf 139103322218709)) (leaf 4587977)) (.fork (leaf 21441483431939) (leaf 4440451))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 53331750412305)) (leaf 70926889394241)) (.fork (leaf 458543538941) (leaf 139104933028021)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 53328528744465)) (leaf 1158785629363639204299945443412)) (.fork (leaf 443643552467) (leaf 4522489))) (.fork (.fork (.fork (leaf 40132468775) (leaf 473711993635)) (leaf 106115691372703)) (.fork (leaf 123709622493385) (leaf 29139004497941))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 98] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 52] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 6] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 51133264076869)) (leaf 62129453998121)) (.fork (leaf 1252872095844639916863203786938) (leaf 681))) (.fork (.fork (.fork (leaf 4506097) (leaf 53025075)) (leaf 4456953)) (.fork (leaf 4538777) (leaf 1242968575345848894931856703606)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 46574649350)) (leaf 123705863954577)) (.fork (leaf 117111747322053) (leaf 442032743119))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 127005338427527)) (leaf 767577834835439091427274276886)) (.fork (leaf 141302345244833) (leaf 96210421899279))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 62127843434573)) (leaf 44535388905541)) (.fork (leaf 96214716899367) (leaf 42414448713))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 99509896421429)) (leaf 1084509830362490931463398277174)) (.fork (leaf 48856629288) (leaf 70926889607277)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 96211495673871)) (leaf 138004616012003)) (.fork (leaf 57613155) (leaf 732911281978507899821858521096))) (.fork (.fork (.fork (leaf 53017886822) (leaf 4555257)) (leaf 43488321625)) (.fork (leaf 940910596906454227163330347068) (leaf 53385567))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 59929625501773) (leaf 99517816152117)) (leaf 4407759)) (.fork (leaf 876496006111077417330701516834) (leaf 88521357615255))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 97318389293101)) (leaf 99513654485013)) (.fork (leaf 68727597867061) (leaf 812149115899473287231209766920)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 4374835)) (leaf 693292364427837485998026178568)) (.fork (leaf 1247920940039705221736103870584) (leaf 4407751))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 132507057823917)) (leaf 4309293)) (.fork (leaf 70926889525345) (leaf 1143923699357457876775989264462))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 70926621089889)) (leaf 132505178546321)) (.fork (leaf 70927023349823) (leaf 4342097))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 66528037642313)) (leaf 140204444672231)) (.fork (leaf 861672762837928402911926845516) (leaf 4407707)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 461630923525)) (leaf 110512261111943)) (.fork (leaf 53823291506) (leaf 4276531))) (.fork (.fork (.fork (leaf 136905372803241) (leaf 56924943)) (leaf 476799378221)) (.fork (leaf 80814775779332) (leaf 72019286777859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 54] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 82, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 62, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 688339999733990172990103502854)) (leaf 4505993)) (.fork (leaf 4571573) (leaf 55777923))) (.fork (.fork (.fork (leaf 4227393) (leaf 128107668906183)) (leaf 452368769771)) (.fork (leaf 96218744217647) (leaf 132506789404873)))) (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 114912724066501)) (leaf 46843117578)) (.fork (leaf 66526426865689) (leaf 4587979))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 106115288703129)) (leaf 141304224751809)) (.fork (leaf 35737953558581) (leaf 66524816023605))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 4522453)) (leaf 52822711)) (.fork (leaf 4587981) (leaf 4276553))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 125909316690019)) (leaf 106114751766697)) (.fork (leaf 130) (leaf 4407687)))) (.fork (.fork (.fork (.fork (leaf 16404050496141025379) (leaf 85221748859011)) (leaf 127005875314855)) (.fork (leaf 120406926319643) (leaf 4440549))) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 132507191861423)) (.fork (leaf 434515632827) (leaf 53331750363153))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 116] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 57 49 113 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 478275953455)) (leaf 4309361)) (.fork (leaf 57465681) (leaf 55024167))) (.fork (.fork (.fork (leaf 673) (leaf 123708011454617)) (leaf 96214716899343)) (.fork (leaf 4243811) (leaf 24740957921293)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 127008828350631)) (leaf 4309253)) (.fork (leaf 57662313) (leaf 56498907))) (.fork (.fork (.fork (leaf 476933612333) (leaf 137997098901595)) (leaf 1129071441495734758279361364040)) (.fork (leaf 140204713140347) (leaf 112706183602245))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 4588003)) (leaf 4506061)) (.fork (leaf 92918464454791) (leaf 53746059))) (.fork (.fork (.fork (leaf 4260137) (leaf 1208304440598833875863278780520)) (leaf 18144022437905)) (.fork (leaf 70927023611969) (leaf 43354087511)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 42334217674757)) (leaf 114912724066449)) (.fork (leaf 4407767) (leaf 1193447346517305449837751713954))) (.fork (.fork (.fork (leaf 49796268086) (leaf 33538661785629)) (leaf 4260225)) (.fork (leaf 1228113899115955198964373258352) (leaf 132504104607917))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 9 (by decide)),(monoC true 13 3 (by decide))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 4473305)) (leaf 99517413531813)) (.fork (leaf 4489697) (leaf 141304358969537))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 125908377215173)) (leaf 4571547)) (.fork (leaf 141303956250817) (leaf 787387293610801321311109300254)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 4243741)) (leaf 639)) (.fork (leaf 44) (leaf 55990941))) (.fork (.fork (.fork (leaf 4440523) (leaf 4260113)) (leaf 1119161876109595754168954421316)) (.fork (leaf 136905372803273) (leaf 4571553))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 56154801)) (leaf 58384717)) (.fork (leaf 444985893593) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 39034206347267) (leaf 53762445)) (leaf 4440493)) (.fork (leaf 83022322917507) (leaf 132506252353681)))) (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 4538831)) (leaf 822024830477183337389646970892)) (.fork (leaf 31339638497305) (leaf 62129856700463))) (.fork (.fork (.fork (leaf 44535523156041) (leaf 4407779)) (leaf 4325657)) (.fork (leaf 54532587) (leaf 135805324288227))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27, 15, 63, 95] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(endC h 37 true (by decide))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 101717107974297)) (leaf 812149115899509316028228730888)) (.fork (leaf 817101480593356629586108497930) (leaf 5021748))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 55040553)) (leaf 111610833232003)) (.fork (leaf 1158785629363652716749034520660) (leaf 26941055115281)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 1138976170440675999679115264076)) (leaf 1143928535060736335292688089166)) (.fork (leaf 4440475) (leaf 127005875364007))) (.fork (.fork (.fork (leaf 70925010280529) (leaf 66528305913909)) (leaf 4301323)) (.fork (leaf 4276533) (leaf 70926084087873))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 911196409186092210183895384112)) (leaf 464718308107)) (.fork (leaf 4227437) (leaf 46732801155093))) (.fork (.fork (.fork (leaf 55450203) (leaf 4268551)) (leaf 136901614280857)) (.fork (leaf 53959077) (leaf 51132995575837)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 62126769446957)) (leaf 47833655336967)) (.fork (leaf 136905775308983) (leaf 70925010083873))) (.fork (.fork (.fork (leaf 57056031) (leaf 585)) (leaf 113811198828687)) (.fork (leaf 69826572574767) (leaf 127008962797667))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 24 6 (by decide)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52232641372183) (leaf 58384753)) (leaf 4407703)) (.fork (leaf 51407077454) (leaf 475322802985))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 53332287234073)) (leaf 139105067163771)) (.fork (leaf 931005867408065628105368862776) (leaf 141304358985967)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 141303956299993)) (leaf 4456961)) (.fork (leaf 1079557465668652625655670014100) (leaf 134702322573365))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 53332287348761)) (leaf 435857973953)) (.fork (leaf 4424149) (leaf 53689057392))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 57990033)) (leaf 55253571)) (.fork (leaf 457201197817) (leaf 1228113899115955196763739390064))) (.fork (.fork (.fork (leaf 56367819) (leaf 120406926254107)) (leaf 53582199)) (.fork (leaf 55073325) (leaf 128108474425541)))) (.fork (.fork (.fork (.fork (leaf 4276485) (leaf 15971647750865510403)) (leaf 445254361817)) (.fork (leaf 4522497) (leaf 95119232573485))) (.fork (.fork (leaf 42682916941) (leaf 123705863905425)) (.fork (leaf 4309317) (leaf 4522393))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [47, 35, 11] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 108] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(monoC true 14 6 (by decide))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 891386950410734484999266664520)) (leaf 35737416605737)) (.fork (leaf 123709622493337) (leaf 125907840344261))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 4407755)) (leaf 136905372803301)) (.fork (leaf 123709085556881) (leaf 53328528777233)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 70925010329693)) (leaf 56171187)) (.fork (leaf 4530727) (leaf 54483429))) (.fork (.fork (.fork (leaf 1124119076801887445821395845190) (leaf 118207768879239)) (leaf 46440415236)) (.fork (leaf 4506001) (leaf 48933972287513))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 4374837)) (leaf 4497955)) (.fork (leaf 469013799703) (leaf 136903761928345))) (.fork (.fork (.fork (leaf 4489723) (leaf 443777786579)) (leaf 4210991)) (.fork (leaf 132506789388457) (leaf 827006209981051255601953849358)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 53221707)) (leaf 4522491)) (.fork (leaf 45636067449) (leaf 64327672045637))) (.fork (.fork (.fork (leaf 4342109) (leaf 1030033818471898054197563752480)) (leaf 673482905652448238364382052360)) (.fork (leaf 4243763) (leaf 56695539))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 36, 116] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 64] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨(incC true 25 50 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(monoC true 3 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [46, 34, 58] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 451026428647)) (leaf 127008023044231)) (.fork (leaf 58384665) (leaf 4342113))) (.fork (.fork (.fork (leaf 4276597) (leaf 5021876)) (leaf 55056939)) (.fork (leaf 138004481728715) (leaf 62127843418185)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 14844950634499)) (leaf 4530727)) (.fork (leaf 688339998553290462583100424198) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 129207851573347) (leaf 931005867666333557036501762104)) (leaf 41877512257)) (.fork (leaf 4440461) (leaf 4465183))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 727958917284696616160911966214)) (leaf 124808194449539)) (.fork (leaf 58203051) (leaf 100615582834823))) (.fork (.fork (.fork (leaf 4309357) (leaf 4588033)) (leaf 25839664226311)) (.fork (leaf 4424129) (leaf 4473299)))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 53332287348821)) (leaf 4358509)) (.fork (leaf 88521223381137) (leaf 4456929))) (.fork (.fork (.fork (leaf 4587973) (leaf 841863304062557166928214392852)) (leaf 4555191)) (.fork (leaf 138004481663099) (leaf 92919001391241))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [107, 115, 67] (by decide)) (by decide +kernel))⟩,⟨(endC h 11 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 0 2 (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 27, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 27, 3, 51, 83] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926084186193) (leaf 57809787)) (leaf 54303183)) (.fork (leaf 4374801) (leaf 18143888220177))) (.fork (.fork (.fork (leaf 455724622579) (leaf 72018481422339)) (leaf 103915996995637)) (.fork (leaf 437334549187) (leaf 901291679798411096616602468428)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 1267728283084220674327277469824)) (leaf 4440573)) (.fork (leaf 137997233119323) (leaf 70926889590897))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 119311441666201)) (leaf 4407803)) (.fork (leaf 4432411) (leaf 96216999387271))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 1163730740281207899548793618518)) (leaf 54876693)) (.fork (leaf 106115691372719) (leaf 132505178579089))) (.fork (.fork (.fork (leaf 435992208065) (leaf 118211393151111)) (leaf 53331750412365)) (.fork (leaf 99517816021045) (leaf 62129856946281)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 53332287299657)) (leaf 629)) (.fork (leaf 127007083520135) (leaf 97318524526737))) (.fork (.fork (.fork (leaf 57729796874309) (leaf 112705378295877)) (leaf 96218610196615)) (.fork (leaf 4309265) (leaf 137997233135739))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 64, 40] (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩,(monoC true 9 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 26] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 52] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 4358523)) (leaf 645)) (.fork (leaf 42334217707533) (leaf 4506087))) (.fork (.fork (.fork (leaf 16512198461460668643) (leaf 86322064891931)) (leaf 4571537)) (.fork (leaf 58399683) (leaf 54628696190)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 4342039)) (leaf 120407194820635)) (.fork (leaf 57105189) (leaf 91818415939715))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 458677773053)) (leaf 1064700371882249584611865968782)) (.fork (leaf 635) (leaf 42951385169))))) (.fork (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 61027123585067)) (leaf 965653078595662189055595044870)) (.fork (leaf 53795217) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 4587983) (leaf 47380054034)) (leaf 470758843163)) (.fork (leaf 58384761) (leaf 69825498701903)))) (.fork (.fork (.fork (.fork (leaf 119310502125765) (leaf 649)) (leaf 4407799)) (.fork (leaf 4456905) (leaf 51272843340))) (.fork (.fork (leaf 53565813) (leaf 4538755)) (.fork (leaf 4571527) (leaf 931005867666333557035696324664))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 113 117 125 (by decide) true) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 70927023743041)) (leaf 66526426767385)) (.fork (leaf 67626206978075) (leaf 172))) (.fork (.fork (.fork (leaf 54139323) (leaf 99509359386645)) (leaf 85214231765019)) (.fork (leaf 129207986053219) (leaf 84122371432583)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 55630449)) (leaf 70926620958785)) (.fork (leaf 575) (leaf 140200551833775))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 141304224768237)) (leaf 87421577486363)) (.fork (leaf 4555201) (leaf 4342021))))) (.fork (.fork (.fork (.fork (.fork (leaf 1267728283010415679234809266304) (leaf 53332690001999)) (leaf 68725718556749)) (.fork (leaf 53330676293661) (leaf 106113677893785))) (.fork (.fork (.fork (leaf 136905775456473) (leaf 4366867)) (leaf 4227333)) (.fork (leaf 70926621089897) (leaf 4538829)))) (.fork (.fork (.fork (.fork (leaf 1168690358751333830315790762072) (leaf 1178586625400023222798062420060)) (leaf 58384685)) (.fork (leaf 68727060930605) (leaf 451160662759))) (.fork (.fork (.fork (leaf 4538769) (leaf 53975463)) (leaf 123709622067353)) (.fork (leaf 106114751783085) (leaf 4342045))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(monoC true 16 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 108] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100, 124, 76, 44] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 140203773255855)) (leaf 141304358985975)) (.fork (leaf 732911281978543932467369525284) (leaf 4456919))) (.fork (.fork (.fork (leaf 53598585) (leaf 134705544192197)) (leaf 1109271653573455062324326301760)) (.fork (leaf 18143888236565) (leaf 54319569)))) (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 4211019)) (leaf 439079592649)) (.fork (leaf 95115071037453) (leaf 871577492225609515379708264480))) (.fork (.fork (.fork (leaf 4538779) (leaf 54499815)) (leaf 55433817)) (.fork (leaf 665) (leaf 4571565))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 35738356146207)) (leaf 4440531)) (.fork (leaf 44535388905489) (leaf 4440517))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 57629541)) (leaf 118211393167559)) (.fork (leaf 56908557) (leaf 226)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 127005338443943)) (leaf 141304224555201)) (.fork (leaf 439213826761) (leaf 463107498759))) (.fork (.fork (.fork (leaf 96210421899303) (leaf 95115071037483)) (leaf 136904835915977)) (.fork (leaf 141303956300021) (leaf 42280214599))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(monoC true 15 6 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 30239321546759)) (leaf 5014110)) (.fork (leaf 120407060602907) (leaf 4473223))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 1247920940039705221737177874552)) (leaf 134705544077493)) (.fork (leaf 95117218521101) (leaf 950815326183454880137596502112)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 123705863954585)) (leaf 4538785)) (.fork (leaf 99515801968661) (leaf 131403384971311))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 141303419248833)) (leaf 58384669)) (.fork (leaf 105015105871919) (leaf 460154348287))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 4243717)) (leaf 4391267)) (.fork (leaf 461496689413) (leaf 47245819920))) (.fork (.fork (.fork (leaf 42145980485) (leaf 135804250415303)) (leaf 4505997)) (.fork (leaf 1030033819615609698666218127392) (leaf 99513654517813)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 4292973)) (leaf 87421443301511)) (.fork (leaf 4235779) (leaf 1228113899115955198964373520496))) (.fork (.fork (.fork (leaf 747749031476021552104815771662) (leaf 109410601984131)) (leaf 4506063)) (.fork (leaf 86322065793051) (leaf 4309289))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 123] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 139105067032699)) (leaf 4456887)) (.fork (leaf 4473317) (leaf 4235779))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 62125695688749)) (leaf 4325755)) (.fork (leaf 4473335) (leaf 4260121)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 4440571)) (leaf 955748349207967563039883952259)) (.fork (leaf 53008689) (leaf 134702322065461))) (.fork (.fork (.fork (leaf 4571561) (leaf 85218258296859)) (leaf 57269049)) (.fork (leaf 100615985488007) (leaf 43433863553039))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276549) (leaf 846815668756377456688769843222)) (leaf 40669405231)) (.fork (leaf 647) (leaf 141303956119745))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 29139004465157)) (leaf 4456945)) (.fork (leaf 4497955) (leaf 452637237995)))) (.fork (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 44535522664463)) (leaf 931005867666333555936184696888)) (.fork (leaf 4432411) (leaf 4227453))) (.fork (.fork (leaf 140202833862871) (leaf 68725718491165)) (.fork (leaf 24740152582149) (leaf 2698708711537573147103288501221146424141955106))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (leavePort h 48 (sub (by decide)) [50, 51, 53, 57, 33, 17, 114, 115, 117, 121, 97, 81] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 132506789388489)) (leaf 950815326183454880137596502080)) (.fork (leaf 703197093815532109814848192524) (leaf 117110136316053))) (.fork (.fork (.fork (leaf 4522401) (leaf 56875785)) (leaf 101717107974313)) (.fork (leaf 58384693) (leaf 57252663)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 970595771292620742025836265480)) (leaf 45501833335)) (.fork (leaf 70926084202605) (leaf 931005867666333557036501631032))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 110512261243017)) (leaf 54680061)) (.fork (leaf 4325725) (leaf 26941189365801))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 109411541508227)) (leaf 132507192058031)) (.fork (leaf 141304224751841) (leaf 4473289))) (.fork (.fork (.fork (leaf 51809779796) (leaf 140204310323383)) (leaf 132506789159081)) (.fork (leaf 136901614297269) (leaf 472235418401)))) (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 67627817787491)) (leaf 4358525)) (.fork (leaf 1143928535577249675705230868558) (leaf 4456873))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 103916265447477)) (leaf 5218911)) (.fork (leaf 80823433846787) (leaf 4211043))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 32, 128] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(monoC true 25 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 4473337)) (leaf 54494462076)) (.fork (leaf 4292909) (leaf 4210983))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 35736342732825)) (leaf 1049843277800734667185996464168)) (.fork (leaf 105015642808479) (leaf 125906229502117)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 4227369)) (leaf 106114751766673)) (.fork (leaf 50601672770) (leaf 4440565))) (.fork (.fork (.fork (leaf 450892194535) (leaf 7129)) (leaf 1178595087991454503742496538716)) (.fork (leaf 473846227747) (leaf 693292364427837482149534138376))))) (.fork (.fork (.fork (.fork (.fork (leaf 121510599237829) (leaf 140204444672215)) (leaf 134705812644067)) (.fork (leaf 4276505) (leaf 110512261177481))) (.fork (.fork (.fork (leaf 4588009) (leaf 4465183)) (leaf 31339772813337)) (.fork (leaf 46734143692805) (leaf 124808731320451)))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 135804116164807)) (leaf 673482905652376172523805573128)) (.fork (leaf 132503030833297) (leaf 136905775554793))) (.fork (.fork (.fork (leaf 135805190037703) (leaf 4473257)) (leaf 85221614641283)) (.fork (leaf 4210967) (leaf 67627683438643))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(limitC h true)⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 5 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 99, 123] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 39058595863)) (leaf 53331750395977)) (.fork (leaf 7194383321030331514884) (leaf 467805692693))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 68727732084829)) (leaf 4596271)) (.fork (leaf 1228113899115946189564484649072) (leaf 56335047)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 119311307448473)) (leaf 4407783)) (.fork (leaf 1049843277800734667185862017064) (leaf 4227433))) (.fork (.fork (.fork (leaf 123708011454609) (leaf 87421711769627)) (leaf 4268551)) (.fork (leaf 4358505) (leaf 62127843434569))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 16408554645524209763)) (leaf 137997233119347)) (.fork (leaf 141302345474209) (leaf 58384695))) (.fork (.fork (.fork (leaf 67627952005219) (leaf 643)) (leaf 473980461859)) (.fork (leaf 583) (leaf 47782756376)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 673482905652448238364382052364)) (leaf 436126442177)) (.fork (leaf 1005271995260933923337441165334) (leaf 136904298930389))) (.fork (.fork (.fork (leaf 136901614280873) (leaf 47832447000599)) (leaf 141304358985919)) (.fork (leaf 792339658304644129070137081888) (leaf 1158785629216065251710269030484))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 57 49 113 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 128, 80] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 124807791796355)) (leaf 53778831)) (.fork (leaf 623) (leaf 43085619283))) (.fork (.fork (.fork (leaf 4563499) (leaf 16516641038191779955)) (leaf 599)) (.fork (leaf 53332287348809) (leaf 55810695)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 43435608825863)) (leaf 4260161)) (.fork (leaf 141304358969569) (leaf 466194883345))) (.fork (.fork (.fork (leaf 4292987) (leaf 871577492225609516479219892256)) (leaf 35737416605713)) (.fork (leaf 437603017411) (leaf 4555249))))) (.fork (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 127007486189767)) (leaf 911196408632676376074215096368)) (.fork (leaf 136905641205941) (leaf 138004481728683))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 54843921)) (leaf 136903762026697)) (.fork (leaf 4555177) (leaf 432904823479)))) (.fork (.fork (.fork (.fork (leaf 119307817394325) (leaf 30239724216359)) (leaf 58383297)) (.fork (leaf 464449839883) (leaf 4440469))) (.fork (.fork (leaf 921101138278652443468940214356) (leaf 4489627)) (.fork (leaf 35736342732817) (leaf 4456951))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 57 61 125 (by decide) false) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 42, 122] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2f761588b6297b71a244e24bd98d12223a5ebc6890ae12f5634484b706f92f4e1e08b6497a3264c5b24bcf863a2d925e6cb6500560a8a52bca5716c92f2e5b286ab05452f264b08b64978f19045b24bc585c62d925e1c7bd16c92f062528b64977f048c5b24bbd911a2d925ddc56f16c92ee60fa8b64976f0ef45b24bb596c61adc5b24bb396c60d845b24bb190422d925d7cb650a3a2d8a5d6cb65120e2d8a5d5cb650eae2d8a5d4cb6308922d925d3cb65018a2d8a5d2cb6512da2d8a5d1cb6513322d8a5d0cb650e8a0a8a516ca2d16c92e7e5b2829716c52e7622a8b64973703345b24b9992ee2d925cbc65316c92e561808b6497271f345b24b918d1207525c7c63d0a1a154438f825710c6053c408889f086a01d25b9cb73024d2e363da82ae96af2d5c5a989af005e157c16a82dd04d6060c34a8b5c96cf1e4c5b28a5714a62d9a5bacb07110219442928b0516022dd45a989af16ae2c141358183170a1a5418a8b5d08a60b741b3855f09020a0c0988b8c96eb0b54017828302620ed45ba81ec971b13940f64b8790aa2c145c34b8b84ee1d0c5778af310b52e2642a8b8791a207b25c2cb53135e29d4538826b03061a545ad4b8392c615cc4c84b69925a2da44f889f3115a12f4040847c96d32d4442880ed0efe020445689f709792dee5bd8a1f1436190c28a89630ae620545b44b818c862dee0fd8b7f8fda09144968b7d16fe27cc4fb8b7a96ff2dfc15b87090fda0c6c122897b01022a4425e4b7f81da11f44288b5113e222b45458a8d097a25ec30c831b0e112df64fa89f916f726945a888ad16f31dfc4284b7785aa0ebc2224b7589ca1e125b9c43f06a6041c39389a70b1e034c48980e710812dae42a85b711a21e145b54b71943618025b7c3fd09792db60b084810c3e13945b5c3b515fa07b25b4c60116c22af44c884bd048a02025b3c24700b92d8e4958b6296cb184c5b1c721082d2d8650d8601157628744bd4b5f885e29b439d4b5d94de29cc5adc42f166a1cea5acc2dd14de220459b842e96af25445aac8e916a726bc19d4b518d12162a5a7c3410a612d362ef853096971ccc2984b49884e14c25a3c0350a612d164c38530968719842984b41845a14c259fc53107d606d259ec531054a06d259dc5310ed206d259cc531106e06d259bc5310a6606d259ac531070606d2599c5850c0d2cc610a8606965f1b943034b2d87aa181a595c0510c0d2ca64ce8606964f1d9c33f8530964b1d9c195853096471d9c3f8853096431d9c2768530963f220c3b34b1d83de1d9a58dc0390ecd2c663348766962f1f8c3b34b1589aa1d9a589c9270ecd2c463068766961f1dcc3b34b0d88de1d9a585c0e30ecd2c263618766960f1d9c0d58464960b1d9c14c846496071d9c22c846496031d9c4be846495ff1d9c183846495fb1d9c3e9846495f714c40e780da95f314c41ca80da95ef14c400c80da95eb14c44ea80da95e71d9c3b7837c95e31d9c235837c95df1d9c06f837c95db1d9c41f837c95d725143034ae985de181a573c7c30c0d2b96257860695c704cc3034ae19132181a56fc57d0c0d2b76102860695b71b6c3034ad9878e181a56bc0450c0d2b561d8860695a7181c01882a295a3181c26482a2959f181c37982a2959b101406d4acb810a036a564c93101b52b1e30e80da958b114406d4ac381b625cc41a4ac181b60bf441a4abf81b612ec41a4abd81b622a441a4abb81b6161c41a4ab981b6085c41a4ab781b60f5c41a4ab581b6014c41a4ab381b6267c41a4ab181b61dd41be4aaf81b611c41be4aad81b603941be4aab81b621141be4aa986a2181a553c37d0a26036a552c37d032e036a551c37d11fa036a550c37d0bde036a54fc0eb06f92a76427837c9537275c1be4a998d760df254bc36306f92a561be88a100012a4e1be820d00012a461be83cf00012a3e1be804b00012a361be867b00012a2e1be832500012a2633281b4950f01c40da4a85923e06d2541c2a903692a063b681b494ff11a40da4a7d836a27a42984a7b836a1b242984a7986ea06d253bc1b5122a14c253ac1b5053614c2539c1b508be14c2538c1b5130614c2537c1b5061a14c2536c1b50fb614c2535c1b50fde1192534c1b509c21192533c1b502be1192532c1b5119e1192531c4110545298631482a294bf0b1c1514a5d843a119252dc1b5026a20d252cc1b5040e20d252bc9c3054529560b482a294a7234c1514a518b7e0a8a527c2510545293638982a29497102c1514a49926e0a8a523c6250545291616082a294871e3c1514a41854601b43034a3f854624743034a3d8c120a8a51dc2a3054e181a51cc2a31072181a51bc2a30a6a181a51ac2a30376181a519c2a30012181a518c2a313ce181a517c2a301aa181a516c441054528ae026883494530c9c41a4a27906a1c6406d4a25906a023c06d4a23906a24ec06d4a21906a26dc06d4a1f906a0d1406d4a1d906a202406d4a1b906a141c06d4a19906a22ac0004a17906a16240004a1585460c5c3034a1382aa0a8a508c8c30545283e2d482a2941b08ec1514a0b8e060a8a504c3f70545281e0b18000940b16e40004a03849a0002500c9b1000127fe000887506f927f6000856106f927ee00087dd06f927e600088b506f927de000859906f927d600083e906f927ce000806b06f927c6000891b06f9) (q (ReplayFast.packedGroup 6 0xa4429389951a73328c0064d37892231543004cff831e33fa69acd0f14da316a688c18f1a2132e659f88810af632e42224cdd88b633741b64c57873602ca65ccb3d197229b4537873b05ba315c674c3af04d60b5265ccce919712f4e5e989ea96bf126421285dd10062d7a699cc37042534c636c824a9a5f1c7c0804b6b96d61492696c2d7001629e2695c8550a4934a65918b270b75344e2fe83311a252d860318b609a1f342c22283c50af6259c4408d0f05b9349e61f838096db2db41b3865108a6149418a8ce916d5349661f89ea9a47273405f4d218a3e070268fc4d90ee1344e5768aef15e22d64689849296c32b5c5f185fd0a9e2d840204d1d970e149266accd5055d346e627872c9a3317243cb823299cb33944404d1790821ddc2954b53815a10bc5a986329a2b0eb402f4d1398ea1912664c5c909161a8c1398075016226ec37d881110c62374664814f0aca0ab422580bb16b1344616d804e9a1f273459d84990e76343640184249a1713fc13582d5075e0b7267ecc5b0b6e12041b3865108a6149418a885519fa1c3a5acc4a915a604a2656c53d195932ae0d78caa96af2d5c2fa4b8184c62e025b6cb5916d9336666c829499af335c30f4d0996b213925b0cc83053d33e667c88729983259c4e682dc991307c42d3847306e61d843ea83e309e6322466082cd0e0215cc2b482af18fa318c5b04d07855e34162b487009a070ddc2b24d018956000a67fc87f009d33f659c8b3f085e0b7444085dd0db212644e6896699ab0f6466a4cfb902210d267cc73b10061cc267bc0c9187b04fc1bf4ab1987a2ac2644cc89170133d623b85cf03e533ce1bb864e99d329cc59c8b3d167e10bc39d8ce9110133c6398896710e6206a5aec4ff084a17744018b5c96b7126421285dd10062d6a677c37712712f6e5508bda98b7316c16e4ced8e9e1eca645c2cd0d5932e665c82dc999b1a8c6664c91970232445bf8c8b0ebd33ae145897099d3315c2bd85dd088a12643584ce78db21c3a672c4450af5321e643891299c7303443c4c8b96fa322c1b64b7d97c62df2670c39b0585337e166814100c2175266ec14100c2238266dc975134133664ee82bb19af05845accb5916ae0a0a664c0b1102233244314cd58b92046c2458cd38d461cfa65fccbf0ba9334635183d9199f17242454b89971220a401b4ccd84e601d25aac3af16aa02b2665c9090f7d33262e488dd0916053c3518cc504e60ab403a4cc78a3e1a02662c98916ca198a661c7610fa933064b185150922238465fc061108205043bb852b08b532f622d814100c132ee1cd816499732ce459f842f16ef22045a98b770af53226644826295632ac45798af9037932de078890e996b244c659c72701a6163c4d34cb18f0a14925acc20302622d642224caf989a11fa656c603195725fc112868b08362e02654c9a51159329e4318810994b147c0db4c7195b62aa457d8af518e1328e255812c98ff2aa463f4ca198ee15da638c65b0aea31c40d64c9f97c606ca64ec25b193721040e187771055325664a89f1115a11f45bd84910e4e269c2c780d31226039c4204c9994f60fb251bc853146e0ae264bcbe516020dac36082f712de1f142b18bd515422a9456a4a998a5e2a6414f4c9596a221440768b7b09221c9c4d3858f01a6244c07388409927318c4bd4c9192c614542488c8f8e4e21044d380e70b1e244c0694c8d951612f2645c2631913269c2c780d31226321e0738840990b1e6c12185db15522f941a5865b18f606ca635cc6b13dd31ee1bf8c7b0359320e63c889496fb301c4184b6f93f62dbc5be4c818bb620c263fc65b035931f65478a9316d131ee48481c698f30ddc4f74c778f56259263ac39b083931ce484838698e325943d589e498df147c29d4c6d8f5607a2635c377002531a64f78c6786ee27825b0ca95152625ec4fd8b7d097a0ff45b088cb0d5a31943384b8394362874300897b0d5a2e0a632c9630ae5318e4c88244970306a4434819917012d664408b3716762d6462b873b14da29cc6304b598d62126413585dd05aa0ebc5ac4c61885e0b745a98c5f85aa0eba62ecc570e75316e13582d5075e11141e2857b12ce22044e68b3718b312642ee842e98af26bc34a4b5396a6060a5aacb550141315640a8b8096ff22445bf4c53813a2522628c62d0595313e3cc848e989b040c4324c4b8aaa0782624c3a70051311e4e086a8988b14440ca4c4391f617b2620c2770e8530fe21d80b6987b257c31f4c3b85c21eea61cc4a3024130de1dd803c986b26343364c3386321f9a618c4db02ad30be46285aa985b08fc3824c2b87f201f2614c0e91091309e29f81cc984b0e4400a4c2393a61ad2610c35f103d307e48285f8983b0a1c3aa4b638a2e2d8a60dc19d16c530664808b62982f17c45b14c1584fe2d8a609c74d16c5304634485a2981f1a241f84c0d96c610543034aeb95d62d8a605c55316c530260ef8b62980f0e945b14c05804e2d8a601c9bd16c530063528b6297ff0d3c5b14bfd90262d8a5fdc50f16c52fe60c88b6297ef0acc5b14b6596c61de45b24bf596c611d45b24bf396c607245b24bf196c60e345b24bef96c6273c5b24bed96c61acc5b24beb96c60d6c5b24be996c620745b24be796c6146c5b24be596c61cbc3034be396c6108c3034be18d1201ea5efc60f16c5) (ReplayFast.packedGroup 6 0x1eac0088b089d2b1eac4948bf69d271eac2b18ad49d231eac1498ac49d1f1eac3268bd49d1b1eac3f44e8b8f56119a744c7ab03453a1e3d586669d0b1f8464c4e838dee3262740c6d1193139fe06e8a789cfb06fc53c4e7b8a6e29e273cc45714b939de1878bb09ceb08bc51e4e73898e28f2738c1391b1539be25c8d8a9cdb1f1c6c54e6b8b02362a734c5971b15399e3c38b909ccb151c5c84e6380d22e42730c14b1681397e1888b409cbb132c5a04e5b90862c2272cc1a71589395e2ff8ac49cab24345624e5380fe27f2728c2b513f9393e2fd8bd49c9b206c4b34e4b83a6243a724c8110161391e23983729c8b10fc0934b81934e2e025bcc4df16f1390e4658b7987fa2de261fcc5d18b52d866148b609a8331346a04c39932e313459687d91a8133fe61a8cfe9abb307c6ae4d5595ba355262fcc4d18bd34566238d149a2730e46894bd3987e2f4a720cc4110ed38fe62087a89c7b30fc0024e3b9886031a71ccc4d132938de62686d69c6b31343394e33989a0f0a718cc4700bd38be61c82ce9c5b30e42494e2b98721e72714cc2312b1389e62182889c4b30ec2ca4e239856047a710cc1f0fe9387e61285189c3b30ac4444e1b985615b270ccc230f5d385e62884f69c2b29940ff4e13987e1332708cc510ec9383e61f87de9c1b30fc1894e0b9846025a704cc4110b5381e62080f69c0b30d41e84e03986a0842700cc35009d37fe61a858293fb27f423d4dfd98a226aa6fdcc2b048137e6629840e9bef31242844df59892202a6f9cc510c0937c662880d69bdf30944e54ded984a0d5a6f5cc47137d37a661181149bcf30fc0dc4de598a20cca6f1cc510d1d378661a80929bbf30d42094ddd986a25026edcc3504a937665da88189baf31340774dd5989a15126e9cc530791374662980469b9f314c44d4dcd988e1a9a6e5cc1f04b1372661a871c9b8f31343c04dc5983e237a6e1cc1f09dd370660f85ca9b7f307c0ba4dbd98721d2a6ddcbe500f136e661a86e09b6f31340204b6d983e06b266fcbcb19bd2f3657a8c45118d32466178c909b17295c6c54d79985235e26a3cc351a8d2df66148b7c96cf30bc5b34cc5987e33126abcc511aad2f865558be097232e845c84c99979a32626b1cc511ac535c66118d70946f313451b4d5b95c2356a67ecb6d19f936766ce83dc9b6b36d46db8767114a14c26dbcdb7036a24fc2984db788ca03f43b34db59b6a36dc232885f0ecd36de0da80910a6136d63b3813b0a6136ce626831e9b63053c46e88629b5f12ac2eb4cdf985e017412e858c970730ac3dc4d059856128265accb50e0221040f885690b4e34143bb82450a562e0c22d8cdf035132065f18c2904863202633cc67105d36b61bb87409adf134443186e70e3d32a65ea839b0f8927de61c8108991b186415b847d191a27dc4f98ca8991b32346b74d438ec21f541f18d42995b32b44204dab86ce114a65ac841196a2dc26d4c6831b4f02646d2c55119b314346b0c63d16a32d441fa8d60970f054c6d1cda3170e35b466c4da399722e1a5a8c03b0e020ee45a84c95992a1c042b48a95055d2dee0d48a8d16f532560d48a8d19292d466b282ae9a171ac468584989a0b31f415749ff93fe34145a849ff95260aba631c1a915162dee6b7849116f52d460d48a8b19292de65bc8b5096db29bc53b8b6c9b43368463189ff13e6367a6d0c9fb1b3a25ea6cfc9a516d136766ce8d9f01b623641be4d9f9b3e20d440680da9b3f0004479837c9b3b36746cf80010bca0df26cfc8350692036a6cec0db02da0df26cdca43185228b447f8bb90b213666628829c96df31f41228a95152619c44c888cb16de25ea6cbca8f1ade2dec24881a89b2b31244a14d93987215626c8c61106e535b653b8a7514e235b26c7cc530e2d36365518aa50b7532465e58105148a0882644ca8f055e15a43808c230352322464888c906d931560d4849118aa286c3004b7183522afc2488c5516e134f669e84029957039c6554d8b9446083a6c4ca5b14b2298429484e29b0f26442d94d8592a61bd451e4d838b2613026c0c4c10b261f426bfcc2b0b5935f63e589a09af71c7c4314d79945a089a5aacb5505b935de34481f8994f02c438f8ca69aeb2cf44fe82af03523254380856901622044431871f134225d451083149ae730e45778af1059d35c624e8ba90c71356e6148d5a970f16dc2408367019608640b982c9004a17a444387b50e7e0abc3518b87091614942e4865107b135be076847d10a222b44f88b509adb316c5aecb7718b9342e5ae8d0a9ad71c341ed4d698ad208e265eccbd0ba933c6217873b100633c262fca5f073a03ba5c2ca77170a317c16e4d6783e2169a6b2ca8f192a06a25c1cac1157e2e0a6b1c06517561fea65ac0e71969358665688409abf12ac1c54d5d9416186c3fa4d5b8fd62df26acc059104e16ea6abc46117e6245a6aacc4d165a0a4404589949aa731345968291126a26526a8cc230229353e60f8a470ad605d26a6c8c10ee1352e13586329a93063c40089189a8f2bb457782109a8b0bdc4f18b089a8705e44a54d4195b230bc57589e1112a149c3c4899499a330bc57583ad0a4d2e361bb882e99b30c5466c821902e60b2401285e9110e2e3439f8b7519a12dde59a8b3b085e2ddc16e4d3f87b634f638683049a7730bc57584f10116))) (q (ReplayFast.packedGroup 6 0x3ecc37886850dd2268c6858eb11d723b5c7528f511e9e2ecc5db8bc1185a04140898cab1ea62dfc76f87e5119232245438faf06f2340453c8c3318ae1fcc5348a671b6a2e0c70d8ce517d62c7478b8e0b1a56310c4ab8e411b4d3ece20c8b9907fe176c56b8c291b5228245d08bcb1c42372c47687ad1e9e261409e8305097e1f446858b91147a3a847528f03150e3cd43488a59105a1b2c7d88b7f180e232464484d71f5e0de465d8c571f6629ac75d4fb39d4e2edc655832f1c3634a458e8ce5112e3eca7dac3ff190e2e045df8f51060a3c3c7da4fbd977e3d2a7ddcfad16f93ee66608ce69f6f35ec697811719f53ed66b58f4b0e6a38827d9cf171a3d3ec65e08de89f5f322426b8fad9d8a0de27d5cc8719663c8c6324fa98ad6390a7d3ce211f4b1cd47d1cbbf1e953e860cd8f4a9f3f29847394f9d948e26143788f9b9c4223b47a74f97999e392478d8f971f0a36c27ccc98502922efc7a480a51e953e5e6678e491e36003c6d84f9595ae3e4e6048a989f23286c69b4f8f9f0e2dfa7c6cadb181232027c5c9f513f23e264d28f389f0f286c6454da99afa36a46bd8e49196932662fb8c989f0b28445ce8e6296bf13fc5af4f839e2e32da7c0cc5914e631727bfcd091e293df66438cb29ef71ec47044f739ee629dc6604a7196de3a5a548ca9118c129d653a8a711ef3352c5a98a91966a31726c3cd871522195c338815a95232a345488b689eef169c68b4f7598023d027b9ca7514e213fc5ad4b61989a2d82642cc1f18523212721c05b097a22b44bd83bf1c852de602d84bd115a195c01f8b789ee32f2c61783a90b1934ee6268add1a75344626e8c351a2131c660f8b2d18e13dbe5d185930dba19e27b6cba301a2227433c4f6b9746167c1e5867899c729ec3d5849b19c537663d586af1bb13da63d5875101813d9e5d182090cf13d9653d80a319c53d8e53d863519c53d860f28dd89aa71f6456e8d529b131cac5088d8898f72b846148c0915522f8c60f866f0986218463d829e9a932f8c61484dd1a913d7e5568c2105bd313e627817e9ebb30cc577818a9eb728b461486ec9eb328b461489a89a6730c40704a5b94b634ca52cca59188a0d727abcc2d0e453d566228af50b5d28666108a1910793d4e6108a1905553d465e58c2f00b93d3e5e58c2f07bd3d365168c2913513d2e5168c290b213d265e58c2f04413d1e5e58c2f0b193d16613886a9e8730bc57585269e832f8c6148830993f30a464f4a9998522f8c54c4f3f98522f8c14f4f3d98522f8c2974c7f95d2307c63f4c3795e230dc57d87589e772bc461b8afb05192f6e50a84ab0aae2f6a79cc05b097a22b43388e4297c32e7c3d586ff17c13cde50a87ab07562f6a608cc3115da3042607cc3115da303a79aca410e1a05ac38d4f339482251c275871a9e6329042cf85c50e353cbe52088d70e353cb652082530e3538565da8593025638526ddc4ab0b4a36ea795c377046e36ea794c7ab0dfa36ea793c1511b752e1e42081c3170e18443634cab908232ac0e14d9190822e1c6c84cc386da330c1f184f297030db45c080d30b1d322e0d48c8b0c0134de69b81a89a87350c0d44f2583520b341a94f238352124428a4d2385ba348c3d94ce999d20b72790c2dd06b20bb266bc3b5006e1e144144dab876a0c5466b8daa9ad30ed401b8cd70d7d32c665883b4996f32dc1da4da7862a13446d3897500a9336618a84811b55336e66d83149b5336a417f83149b4b369412b814e9a5f08cc6978cd8995b0abc3b88d691959334e1578cd302353c7e016860099f333e42174d0d815a1cec68687a49a97352c0564f1d8dce134278dc6fb137602c26b0cd61069a1bea67dc07519f62d42698c8811a6207b25abc8810f662d5c2bd4ce799ce220278cc8810086021a78bc8d103d9342668481ec9e2b00dc24086be9a3f00dc42a88289b47368c68f4a5d8e1a25e452e4a3d8e1a167451e4b918e1a120c5c84f138e1a0fca788c70d08053c3e38687d69e1b164c32a8a5c9763164c1c98bb09e17164c0798b909e13164c0104f078b2619f2782c59300ed3c0e2c9826e9e03164c1184eff827e27b277ec13f0bd53bee09f86749df312ac31d8118961312ac0e28b0895ab12ac0888ad49def12ac1904ef5895610f2779c4ab08853bc61bb8389161127f61bb861713f93bbe1bb83369ddb0ddc4114eeb86ee1daa774c37701713b9e068884b1761362e06882f91b153b9606881889dc7034410d4a79928e20ec53c4ee1928e033c52e4edf928e22e451e4c99928e133c64c4edd928e13a276dc947073d3b664a382489daf251c32c4ed5928e0c225fbc539047a2fda769c5390f4e2b52562c5390a462b12768c53907f627f25eac53903422f52767c5390f453b3629c82789d9714e447c4b418736166c5a04ec98736127c08c4ec787361d745624ec587361df44fe4ec3873613ea760c39b12153afe1cd869c9d7b0e6c2194ebb8c6e1f3c52e4eb98c6e255275bc63706a93ad631b88a69d6718dc2e84eb18c6e0fba757c6370a953ab631b862e9d57167c1c28a789d53167c1818a5c9d4f167c00b8bb09d4b167c4518d8a9d47167c42b8b909d43167c4e84e9f8b3e249274ec75f04f60b9a74dc75f087e129a5bfc75f12c62dfa646c97b0cae0efc0ad4d8792f6195c6c38c8c9d331eac45b8b409d2f) (q (ReplayFast.packedGroup 6 0x33947ed8fd7198232f47b989851fe22d9c7a88b57147e292c6618c07131e354a7f8cbb317862efc5aa8cc310c22b5c4c78ff0a0373314622854120363c6a7fdcd6d1972336a6a1cd911a8540a68148ffb1f8232f277dcefb11c53f060f885a71a2d40a68148ffb197a3f048138fdb1fae40546608cbd1ee639246338fe90de2291c8015029944239246bd8ffb19b62afc6c88d431fb63f5c8139015198232f47b986f114363c7c7228fe9148e400a6a9c54f1fe13fd62fe8e2c98cf409c80a8d1d1b22350c4e38cb916ea0f645838ce51af6310c5798aed1c8a286c78f8acb158e2b342bc87c11d3a3f8c07a89b3011236c478e8b551716301460b8ad918ce1c543138d2118da3a647a18b4719893b1e282839d10ba3de27f8caef15da3fc47024dc38dc6375a6e0cdc1146a370a7b9cfdb1fae2c1c6858f7319ca345c68e85a703e239246bd8cdb16722cf45af4ffb9fb63f5c81390151982310c6b28b6f160e2884792900f1c8a2afc5658ac7159a3fa45058ffb204e3c947228fe90de2291c8014ffb89fe342c6728d1d19b635ec72481f11a9a15e43e08e9b1fba2e4c4d980891ff6369c6a58c45171630147528715134634848018a3f14aa3d0c1918ceca02b2c1c53b8f831fee32e46728cdb1a1635ec3788e4903e2169c68b8cbd1e4a39147f48a472007282c6e550279fb635945828b0716023e0c6b68cb919ca342c8138a6514d63fdc6848cdb1af639240f885a71a2e32f4807902114ae2e4c256812f19ae35348018bc1188a28e473b50279f0635b465c8b0719ca409c6308ce916ee317480a8cbd1a2e169c0f88e491af63fb466d4a39947239a27ffc1051e9d3d4e5838ce519d22ddc62e8d0b130a2f045228cdea02b2c1c6728d0b130a32e45ba83d9201e4084256812f202a2f045228cdea02b2e4c6678c431aca2bcc5788da31a9a07c47248d7b201a3f8c07a8933200236c46668f1b0c2a4052813cb071f0633946748cb91ada288c5368c5d1ff2409c65e8d65160a2c04807812f1b4635340f88e491af63f9480650279b22350c5ba83d918862dbc54a8a931a2e3f042d3812f0502067c0f88e59200a392477f8d7b19b63f8c07a89b3011236c478e8b55182e21bc60286231b313fe65228b0719ca342c4c28ff9188a409c7a88bab17523a0451d8e689ff32c1c6728ce91a16261465c8d6d1ff20dc47a98d0b130a39246bd8cdb1fc615347a88bab17523ffa7a9c1f10b4e345c65e902117262f047a8854d1ea62a0c7f18b571cd2336c32d8a131af635827fccb0719ca33a45368c5d1b22350c685898519722dd41ec8c4316de2a545798a9315da3fe47638d9116ea0f646678d0b130a2bc4576854d1ea22ea45df8bc1204232f46618d170b4e07c47fa80bb2002408a763cfe30be612b48078ec7200a32f41d983e11782345c6628f510b4e314c0f88e311c9207dc6bd8db1100a3c727fccb0719ca342c65c8d6d19b635ec72481f10b4e345c65e900f095a400c7fc4ca18bee406a813cb0719ca33a45368c5d1b22350c6858cb91ada2dbc629854d1ea62d5c8138b7507b2333c54a8a93194232f468b85a703e239246bd8cdb1fc612b472a8ca32036354a650cae915e22bb48078b93095a39a47f18a151426336c6bd82911ac2196c5968893194238e2813d021197a345c2d381f11c9235ec66d8fe3204b17cc25690049aa7354c78d502396b23c6a810cb6f1e4a403c1008e9aa03f2f045228cdea03b12b48078cbd14422bd466d8d7b1c9207c42d38d16a0372e4c5098e68a033298c7405017975239a280ac4c31991404e59e8b3919d240468038c60a01f2dbc8058c64a00740346bd8e49144232d41008d171fd6400a806d00d157e288466d500d96de319468b8cbd2017286c645500996a6352c803ca6d18b9401674d8a1b1e3d400e66d8d7b18862dbc5798af115da3a6c07a893317263f7c5c78cc510fa3bcc8008d6109862d62800ca1312d239a27ffc0c31cd228ec7404ffd98ba31627fdca21196a310c5798aed01ea26cc7ef8da7198a2e2c67083b29feb39246678c4315e62bb46798d03198a36c42a48859199a3fd45aa4ff99fb62c145808d0919ad3fde5828b011fc93fd65778aed0cde21847024ff394c21b8c6574ff199ee3cfa7f7cc3d0e8d2d6e27f854d06862d6a5b0cb2d16c13fb65828b011a1232c2653cca703e13fae65e8f249fd32a5463e8a8f16f332344fa89f913f62de27f3cd0919ad319e56c8c0510de188c6cc8c671f8d3f966848cb09fc72c147bf4d4799d63bd45778aed151e351c5eccdff05ca2f627f0ccbd1acf39246b38d169fbf36945108cda9f073f6c5828b011f053f767ed8b051e2e347a7edca211b513f662948e629faf392c5828b071a613f567148f030fa13f4e1348f3c9fa315043fc8e309f9f2af455d8e8e9f9b2bf46584b97972e38627e5c9a500b636745ea4fc998123cf27e3c4f11e853f164738f3c9f870ea47a44fc19b46345a5bdcabf1681318e6cb8c6316f63a3a7dfcf23125e2dfa720cadd1b6b17f471c4f53900e07645ae4fb38486232474d8d86971f33ec6bd865119b60f6465a8ccf19992d465c78b509f6b255c6274fab93fe341c50f8cad1f563e2c64a8c9316d2367c7da8c8719653ed65048d071f6a341c2ed8ad718523c8c5108a09174227c45e58cb514360ffc5cc8d370832) (ReplayFast.packedGroup 6 0x31f65ca8ff794223f62813ce3519063f4a68ecd65144234748138ff7194e403c65e8c7d1fee39246bd8ffb1f0531f60f885a71a2d329e55f812f194d409e68e8a211fb635945828b011f063fdc6b38d09197a403c54a902719ad2a5655f87c1194f336c6538d4ca04f409c05a8b0719ca342c3788a1f143a2a5463e8f251c8a32345058e691732291c10f856b1c41347652b90271fb62c145838b011a3a29945358f831ace34246728cbd1a16403c4c29035204212b45c98bc119ae39dc0c98a331ea140d66b38cbd1e4a39148078b071f0633946858ff71ff632e45828d09143a28848138fdb152a31f45808c8d14a240d45c78e311876310c6a38a8f203938c67188cd6a03b042c6974d1d9a3a07c42d3901d1a2e32f280eca45204e40747fc8fdd03262dd48108bc11ea23aec09e4d1d94423474813901d1ff23f7446d8b8f032619441ec8ccf16ea3f6c7eb8cc11876310c6a18b6f15de2bcc5788aed1c9235ec66d8abf15ea2ce459e8b5f130a408c5d48a451ea1408e8009023199202ec07a8cf3200a04947014ff99a3a2dd45118ff91ff63d4c6bd8fe12041407668e865107b2333c5ba8fdb1fae330451090271876310c256901d204a403c5e08cbd1ee6345c4c285a703e239246bd8cdb15ee2ce459e901f18ba31645228ca11ea2408c629902a9a3b2dd45119027160e34746728ff91a1633a45bb8f53130a31748128fe3032602d47ff8ba919213ffe7348a351ffd40966a1902516dd2dd67ed8fd71982287451090271876310c5778a9515e22bb463e8b7516ba404c0f88cb50b4e336c7f58c8d1ae62e3c7178a2116ea3f6c7eb8cc116ba409c8098cb519b607c42d38feb1ae62e3c50e8c7d152a32347238c3b18863e945108b751fb63f5c6608b5d204e404c65a8cdb03e2169c7f58d73171e287463e8a95191a30ec621810b1a5e2a3c8078d1719793e967d28f251a8e403a717cfdd032602d44a68691202e34bc27f8d0b1ee633b465e85fd201e2b1c5668e2f04ca33cc6778dff17160e8c6d386991a953e966bd8d6114162bbc5768cbd1ee61bc40a48fa51f8202ec7668cf31986380a7d2cc450a8239a45cd8da4998729444c78e211f4a330a6a3ccdb1af635846218b6f158e2b3444b8e9b1a8e3b340468fc1171615046d388051b492a3e5778af115da2a3c5668ac917b135ce81388db1fba35ec50e902718763f6c7eb8a9518fa3234528833504ce0b4481a8d611a5e342c7b98ced197a2b7459685fd201e2b345648d731a2640bc4714feb9c8a345c7f550138ca20f647ed8fd71982286c50e8a211886350c54a8c7d1c9235ec66d8abf15ea2bdc59c8b3d20263c7c5af8e45191a40cc7ee8e31832602d480b5033941629444c286f1199e30ec8198a0b1c9230ec7ed8fd702fa042c6768d190bfa35cc63a83e11c62314c7ce5033a04631dc3758e3118a63e6a5aecb75143a28848138c3b18862bbc54a8b0715e231f46728ffb1a1635ec37881491c9207c42d38d17197a3c948078e4516ba2b345648c8d14a2282c81a8b8f1aa61f2463a8e2b1a5e23dc7104d539b2e2bbc5768e031bfe263c6248d52a06b282c3788a1f143a2a5454783a11c4215ac7218b991cc52dd68138b071a3a32e46728b751a160f6466790351fc6236c0c980b5202e3fa47228f25197a345c2d39033160e34746728d0b204e40d47f18193016a405c7f48e451e4a36446178a231876310c7f88e1f1a8e043a819cccd03e1405e4c28a511416405c7a850359a3a40d468e8cb916ea0f646678b0719ca342c50d90271876310c6a189c715e62bb47248d7b2066392465c8b7507b2333c5838ce51a1605246c88a23143628748138c3b1886350c5778a9515262bb463e8897201e3c7c72a8e4519d636bc6468a5114163fd46668e031bfe263c6249028a0672d7478f8ac7159a40cc5648acd158e39246bd8d1d19722dd41ec8ccf204e30ec6218d43138e2bbc5798af115da3a745648e491a3a32e45ba83d9199e409c61d8c43160e29445058c67066a0b447fa8f1b16ae34644718b2d15ba17f48178d129d3b3fa474e878b073236c478e8b8b011a189c6d78c6d1c56331468c854103c63c6a819cccd1a8e21f40468b8b1e3a3b348198fe91d3a201480d8db0a06b07c42d38d17197a3c94807889716b940ce7248d1d19722dd41ec8ccf160e339468590271876310c5058c671e36408c818cc450a8239a45cd8db09d9b2bbc5768a8f1d9940be665825f1c712d765838ce51a1626146748a1d16de2a5463e8e451d3632345c98bc114a2282c7348f5119be2a0c5ae5029a052330a7facb0719ca342c3788cb916ea0f6461d8aef15e20cd41688e2116ae346460e8ff4a05b191463a8e2aa05738c463b86ea9acf3e0c7fb8ffb1af6359a766c27d1d9a02ea633cac9159a39246678c3b15de2bc45768a8f04ce23940858ccd1fc634645ecc8971c5605ec1328ecd9d9a33cc5ec8e029f832bc45768b591ac1354e66e9029977e3d32811caf115da408a813d02720522d6c7228f25197a345c2d381f11c9235ec6a18a1b1c8a3c7c55f8a211fda336a5adca211fb63f5c80a8cc116de2c1c7f48a511416400c37886850dd2268c6858f731dae339465e8f25201e29e474d88971fba2d6c7a88f4f17523a9406181051a5929e676b8a2117262f047528f5119be2a0c53c4ff1960e)))) (q (q (ReplayFast.packedGroup 6 0x32265588e129f5f0dbc7514ff5965a0cc46d94b058f6e2c126c8ca0b143a32d45108cdb1f4a32b41ff8d91195a0ffc5058a1d148e287c64a8ff5148e3eac6568d07190e32cc50f8c951f5e3e2c7918c649f5f321c5c08ad718a60ffc5238a211b5227fc6cf8b6909ae10642ed88c91f5e32243678379194a340465d8c571d7e0ba43f98ff11a162a4c6758cab065e34a444b8c6d1d162e6456b8c07186a282c5c18e1b17da2fac58e8e0b1d2e255c5988ab11eba34fc61d87fd066a36d467683c51e3d34fe6e589a31d4a3a8c6228c3106de384c6d24d91971e291c6838a1f192a3fd46438b8115ae263c6598a47143e32544ff8f2318ca3e2c5b484d70832176c7d782db1f6e36443db8cab1c4234fc6754ff5a0522694721856b033638847fa8fa2a053291c78788ed014a38847de8ff59b06015a6d7c56b1c413ea65058a1d148e1bc47f88fa91c4133ae5db8f7095272e645058a47060a12fc6b58b911d423a946e5836f15061ff452c4ff197322e845058a57148e1bc47348e631c42372c541836f0f5a1ff419a8a591ce63cd41c74fa786722e0a787ca09177e291c7a383051e1e35ac7d34d91931e2b5c5be8d010fe60de462b8cbb0d9e301c1978b831a522fb45f58e0b1d2e24f407d8b311e513e766838b8b190e32cc10090339e462dfa78fcd1f0b6e3c5c57e8cd6a05f0b6c7624e7794ca29ac73b4bd99e8e330e3698f489f173e2c6494ecd9a0e2dca5c5cd07143e361c6328c8719663c8a6c3cf8b1b0d3e9632883d9199e358478d8d7b196a288466d4fe79a0e321a580cc251acd2c161688dbe9fb73f6c5828b011fcd3e160078f849c8f3464717c7b71b7d35ce685814918920e8c7a69013978e2d525aec5031b7d28d61788e689fff0dbc6934fe3988a338a815ca2d029239cc0f38f4aa03f2fac5c14f738fd63cfa812ced91bad3f865e4837b045625742038e17175e37a27a9cbc51e95317e52780ab1e9936f65e387391e993ade75b8a470dc636f462f877b1a5940164998de8a0472e447374aed8a0a0e746964a8f828a3a162a78db2974b2e9c5d28e729b7b1edc3718dbc9b17284c5228f511e9e2eac5d481051b1639ac6968a631d09354e6218cc4993317dc5098bab175232647364b7597823d1a80ec75317363a927efcc6b1e8140560ec88071a5940865e586f1130a371447687ad20412a4667483430a9a2a426aaca4b177e337a816cce902ce022c8084fc199d2188c2de901099f7346467d4fdd96562a566098ce29b471edc6e24d138c92298c4da8d12a007400c6744d13979e3a02801c2bf049e40425adc10518b9403e8078c9a95e7284c5794bad9426291452b89850bee298c7348bad175239cc0898f469fd33e8c0528f469fd724445e94e1f90660524657826d1eb5329e6538ce89a3b392461d87f91a321edc6e04ca78812139c8084b6f9e8e23b47104d65941a099c6e550219e8e2e9c739500f9b3633727f6cc3b0d1a37ac3bd8d189f0730ec5ac4b0789862db26b3cd67160e3e0c5108fed197a403c8108d6516de329c5c98d1d04563ec27c1cd0b19ca3e0a810cb6f2042359c65e4d978116059c191900895e30b6451e4aef948a2f047a84b6f9a3a3f6c7eb8d6516de2bbc5838af11fda365c5108e1f157e2b345648cdb1af639246b081f10b4e3fac68b8fe9197a3c945ad8c3b20062d6c6cb8a211fda387c55f8cdb1af639240f885a71fd63fa45238a0b1ac23f6c5828b071602225c7c18d0919ca335c685894d0d221bc46978b571a263882801ce9b1726400c6d18a9515b23f7461d8a47141635ec5778af10de239a47108c4511ee3f048168d2e9fbb342c6728fdd129a1a446978ced1c562cb42fe872911c6332c6aa8e3902ce3a62801cb93160e3ec41158d0b19ca3e0a5adce1f14423fb455f8cdb1af639240f885a71a2e32f47928d971fd63fa45238a0b1ac22b2c68e8fdb1fae35945b78b0716b6400c80a8da3152a1bc44d1805719822b642bc84ff1a163c0c74d8ce517263f746f48ea505e2030c5d98bc9188a3f7c62c901d1a95387e50d8b6f18ca322c6b38cbc9d9f33446f74d139416287c50e8c1d0ad6344c10f8c45173239a26a1cb2d1b69365e7f68d1d1b2e32cc5b78aef160e2bc45108d43157e2b345648cdb1af639240f885a71fd6345c7f48cbd1e4a3b3c3e085791d362e4c70f8c3b11ca042c0be82671fba34bc5ab8b8f19ca38ac5738d0b02f608ac6528b751bd233745d98bbb0a9e3f4c64d4e1f94423fb46a18abf19b635ec72481f10b4e3fac7f48b6f1a2e32f47928ecf0af23a6c5c987c11596284c68e8fdb1fae365c6598b07202a330470f84ff1a1633947ee89691ce23a9478189a316ea37a48018cdd17662f245dd8a551a96326c7188cec9c3f1bc452390029d9f350c5108fed157e336c6bd8e4903e2169c68b8cbd1e4a288c7f58fe915922b345098d1d16de2bbc5788da316b6294461d88e50216099c6978b8f1c5605ec1328ecf19e6387c6bd8e4903e2169c68b8a13160e225c7ee8ce51a1605246a98af316a1387e70f8e9b151e2e4c5e083cd1bd2369439b87531d492bce5cd87531cd1350e50d8b6f18ca322c6b38cbca01b15ac6ae4da39aca368c6a681f11c9240346bd4b75978a37a27fccb932001407660b8b330b7a3d946a3cd211e8538c656c832303ba40d67a18c691fa5) (q (ReplayFast.packedGroup 6 0x176c523861b141e288c5ca8c231c9235ec1ec8c430732101c3c589331e3a36c467780bb1d9e3e0c64e838f1cde2eec52c8a6d14de2a0c54390371c9235ec6be8e4b1e323c841118a4716be33046738d0d1a3e19dc61c8d151fa2348c61d8d1d1a321b8c81286e89ddf35ac6f48d711776308464d8c9d1d9e31e46d68d031dde2a647d38e1b17da2fac58b8ef1161e26e47098c4f1b6231047d78f069dc735345e090511dc638846f48e2911da1edc6218c2112422dd468c8f1d060a256c7048f831de60232783c6f9143135ae2f187371ad640e2677cc7919de3dd454d8a971c113e0e5238d6b1722372c6188f8296df2914378898516dd3b8e52288f10bc63b5c6b58b6e9fd32f145ca89f1045605247148de91b36248450c8ee111753dae5108cdb191e2dc2767c87113c23b3a766ca47141204742a18e209d4f29945358ea69f573eac7664f3193e224bc5e08b9314363ec471489210f1624cc50c8a850df13f7e55484c30cde3f7c5b64d8597760da47144da7a08a3b543748a43201940de378822b1cc63ac66e583a11bd132d65eb8f74a08330048204fab9f4a341c6438cb31e46319450f8c951f163eac6c38d9113fe2da420c8d9f141e2e845c98a57144232d4758812f195a2f044978a45206e291412185db15522b6c2618b6d002631e46408bfb19560ea47ea8c2113be369a81bcb8f206e24cc7d888f10e6e3b5c7528b671e8e030c7988d84a06f29144978bc11a1e32ac1db82430bb62f8c5548adb0832283c4f88b93143632ac1978bfb19021b3c1bc8c791976315c75f8ec5002634a47d38e1b163a2db45f3868d14e23d745988c411d2628bc81b87370df228647144eb19a0e321c6598f2318ca287c64a8f8b1f56361c6c889ff16d210646cf8a0f172628847d28b8114862f147588d07190e32cc7918c65143e32547c58fab1b0e04bc6c84eb1995a24bc7cd8cab065e0edc19c8eb1171e3dac7d78a8512663ec44788ed51dae3fa26c2c1131b09343e5c98a45125e2f045d08a5719d612fc3e8904b1d513dae5218143097e3fa2542ca0f1742287452b8ea11d4a29645378a851ed63a9a758caa915b6130c2d88b6d0d8a279465d8ec1205e3a7463b8d29186e34ec5988e969a77283c449857518623114811502f935a40ba7d5cd071b2227fc5b484191b3e283c5d08c87196a288466d8b9314ae3e9430d8a4720922e0456b85db1f562ecc5e08bbb179232b465583b71a761bc47348e631c42372c3db87ad1f5a39cc3fe833506de414a69dc3b70bb62b5c523861b0832283c5108cdb1a760edc0bb84191442336c3e08b93141e268c7518c310c363a946228a4714ae2e8434280571e061ba476c8eb10bb62b5c82489f1143628846118d0f05e2030c6d28ee30a061edc3d68fad1dbe30d43fe89331e6235c450c8c411e0e003436089e11a023a2c6368dad1dda2a645588e1b198a051c71d4f079e86314c51b8c4915321b3c1bc8ca51d1631b462b86b91562386c66288b31c753b8e771809b00ae3c1c7818a471742268c74f86e91dba3b6c76c86851d723acc7588ead13e234cc3fe89331ae228647868a6914ce29cc7a28f571d5e28c416c8e3f0066222c6f08dd71bed38fe6f58e3f1bf206346574eaf9dc6026c02b8f070d0a3abc4d186e91dbe075c798875b051e37840198dea9a1f3a8c6188ea11a1613fc56b8da91a3e343c2ed8ad709ba3dd41bc8cbb1d8a34a416d8ce51711343e5c78faf1b4a29645368a6f1a1e16dc66b8aff16622d8c6738cc1200a352a69dce211b961edc6978fad0ffa0cd461d8d0b09fe05dc2ed8ad7083236a456687c11df6347c6738e4d19da2cb469d8e311a1a352c5398cc09f57341c64389ff1b3e41245c08a470c36283c5d089f116d2364465a8a2119b62e4c52b8fab08322b1c8274fab995a3eac8288e211b9623b43d68b75060a12fc51e8ea5150e40ea829ca871e6a0e3c52c4c5b9a1613fc1e28ce518b6393459b8b3b14e633e2802c9b91532329479350518dd2411c76b8ceaa09f176c56b8a470c36283c5d08b9314ae288482787b70f5a3eb48288a0f1726268c02b9005206d41466e590390ffa1cdc6f483a10f16399c5c88edf071e406c737504f948e186c5078b9314ae38848268056a00b3c0c802504d9742412c7864d3589fe34d2825ca6514d62ec277dcb23164a34a477d89f6a093186c5078b93178a41246cd81431daa3a7c7528ea30dd223c481c8de9105a34ca824cbc5148e186c50789f11726286c8238e210e6a3d2c4578ed51d6223c481e50479726286c34280571d623c0c81e504594862f147d05041a0823dd2821cf4120830b9479e503f99063cf27afcd05170602bc7af503d9bd238a44908a189f5b2e3c7db84dd1f5a3dd281dc01b1e6127f63488dca9b4f369c26187b116da27f40094fd597823f547a34ecd9d9a36427cdcbbf1486366c6c08f709e0b2a1c17886911a663c147974fa987fe26143788a0b143e291c7d48f9aa073282c5238e211b961eb43fe903797322e8452b8ea11d4a3ebc6c2901b950e29626c8ca1b1a0e3642633c66b1f4d2e8e5ce8fae9ed32e8c7b44a8f965a2a3a74ec11704c23b127becc651efa3c8a6dacad71a7f23242ed8b7c952723245be4d91991e34da819c36f1cc53e765938b211d253b367668d071f3a321c65990330af236427f8c9a51c85) (ReplayFast.packedGroup 6 0x39246bd8f83184a2cfc6bd8d7d1c9633c478c8b39167a2d7c56c8ac315823e2c5b488c90bb62df41bc8c750d9e28245238a2715f62bdc32883d91d6a2e3c7728d7b1afa33c477086e89dcb38846e58b05183a30ec19a8d1913ee348a726cdcf16e232cc59e8b3915862b047d58e491af63b8c32883d9199e324c4f98cd30b4e3e0c68b8f8b1b0e33745b48e4d16be05246cd8c9b0cd60ce461286f11412291c7248ccf1c42372c61d8ee49c9b373c7268faaa05335341ff90291bd6337452d8ad71192176c7f78b7c9bd72cfc6bd8d7d1c9633c478c8b39167a2d7c4f98d871412291c5618ac11f162da468b8b711966289c55f8ab90ca20f648148cdd15ae23242ed8b7d0d9e329463c8d0105d221c43f98eb5171e37ac37489a31dae2e8c6758db119362f7c3358eb71c1537ae7108dcb160a40e44768c3b066a346425f8f4f1a46314c6a14f09963a38727f6c5f3171e004c3f98ffb16da13e43c98a791dc218ac6e68fed018633e2797c65107b230ec34684c31a322e3c371842d146d3ade2e38dec94b71bc45048a471b9630ec5ac8b991862398a4fbc5fd13ed3826596844f1b6d3ad659f8d7b1afa33c459c8b3d16be33046738c7715f62bd475a8b590c1632da678cb3f167a2ce45378a7319e23822582ca471609391e5238c3b09ea391a726ce491af635f459f8b39167a39347044ee597323b9466681591db138267258d3119ce382276ccafb15ee30743db8d19022e3b440bd8e2a9d6b282452389f3144e2cfc6bd8d7d1c9619441ec8c3b1162051427a8dcb1ff6346434286e91d6a3b6478c8a5b1d6e348a726ce4d198229bc5398cf9184a05243788a09148e38846e587350f5a3d2c7ad8b99178e2e9477289d91bea3c247974dcf9f5639246bd8a2119b53b8e7d58e491af6324c32883d9199e3b8c6e78cd3157e37aa7afcc9b193a3af675e8c571ebd3cae5998e92972f1e2c5cb4a859bd224847144deb8b4e32fc7c74ee59412291c37881491cc6372c71081db0e6a3d6a7fdcd7d1ff63c7a6e7cfab1c9235ec5108cda99870ea46618f709b03290c1d48d9b1b023d227d7cd010fe6382a623cab11c1929e66218d7b07b20cfc2a48f1d1b62262c69dcbdf1c1533262ed8f40992719441ec8ccf1442336c5608ac31b3e3e2c7c18cd30b4d3e2e7c589fb19253b8e61286511f4a3eac7248d7b1ed63b8c5108cdb19922b0c56089f314360f646678cd30b4e345c65e8abf191631947c58b690f362dc46598b3f167a2ce457d8af515522b6c69d8b8f14f2311c7d78bb317822f145dd8d4d19ba326c64e85db048632046388379194a31e44b5801313c22db47a18c3b0d1a314c6e78d191ca630844428d711e3a3b94423809b1bd53ebe5b88afb15f22bd45078a5715522b6c5ca8ba11af635f46f4822b11e2178c39b8ed517223a9c7d78c311b622a1465b8b3116c607f413e80bb194a340c7958e1318922fc46408e0719b929e65078a57199e334c5ca8ba114f22bd457d8b3f1436333c66985a71a2e32f455f8c8b18ca2b0c56089f31f162da469d879b16e232cc59e8b39141e2aa456d8b951af635f47bd8bb3178a2eec66e8c9b193a176c1218c8118e2067c1bc8ca518f2347c4b5801313c22db47a18c3b0d1a373c68c8ce1172a27c41b78faf06521cdc37c8ddb1ae208d450c4ce19b62338446a8d0e99c333846108d7104561cdc5af8ea11d4a29645378fb89ef7295c5ca8ba11bd208ac39b8b5f1d4e3304673819f1a3d29e66a68bc1148a3ec447887371d4e29e27c1cc651442286c68b8cdb197a2afc6454e5398ae386c1698ce09c0f290c7a64a8596722cf45af8cc1167e339a6deca431b79338675f8c571d8a386c58e8f5c9a771e6c5078aa915b62e5426185b116da1b144f28c771a762d645988c3114e23a8c8178737184235c2664cac3158227cc50d83d9199e334c2d38d17197a2afc6458c651f162da459f8afb15f22bdc57a8e491af635f46218cc907321e2c4998f1d1b623094687c5a7172a343c5618ac113e6286c68b8cbd157e322c6328f8b16d22dc459f8b3d1672283c6708bbb150a1e6c57c8af515b62e5460085db048632043678c3d18da381c662842b1862394c7518c210e6e38a2542ccdd150a2eec52b8b951742366c673814902862d7c7538cc0950b067c68f4d0f9a9a2f046878f31150a1cda777cab7156a3e2c5b44a9b8bb64102704cafd196d33863cd8b7119662cf459c8af915ee2b6c64d8c9d06722fe44428ce11c0e10dc36086270966386c6688f431c120b4c54d8c711b9d381e59f8af915ea31b474b807319893386442842b0842382470d8efd08193326621879b15522b6c7248d7b07b2333c66685b109862db466486c513ca004c4028ce118ee33cc78e85750f622cc47038e01162e29c2771c65107b2333c66985a7172a27cc4f88fab1c9235ec7b58fa51442286c5078d1719b632f455f8ac115862bd457b8af915f6322c6328d871f16186c5238b691dc619441ec8ccf19a6169c68b8fab1c9235ec5108cdb16e227cc50d8cbd157e322c6328d872092337456b8ac315823e2c5b485db0c3632cc59f8b3d16722bec57c8af715ea283c5118b9513e2308c7d28c011dde300456b85db172a308c82086cf06f231e463b8ce11d9e32745dd8f830bc637a47148c43184224847bd8f1c9ddf2e3c7778c0115ae))) (q (q (ReplayFast.packedGroup 6 0x2e6450d8a5714222e844fa89691ce239bc7528e6b18e23c4425f848d199a348c67c845d1a9a360c66e8c0115360de46528c7918ea2d7400989f716da3464569855b1b9a35026c1cd831e063c044f88bc5207933e65228bc114ae337c5778ceb19f217dc53f8e711ede2ec27f6ca45178228445d089f11fda3a9c7cd8a851c52337c5ba8a1919f2044c2d08a6314793c467888a61149217645768af11bad33c66be8a7719e2336a4fbcafb15ee27da561cc111e5139962d88ccd0a522e545088ebb1cc92b065108cdb15822b0c76acf8b16d140565b68c6f802631bc63c8c9f031e4052638cb95142231c2698ccc1031e34c25aecc4313662d743d88f1c9fdb3aec2144fb99782292c7a54d1f9f72347a76ccb9f16c63a526a4c79b16d93aa60c08bfb20853a9e5ca8ba1097e3a9c7544d539aa6364450f8e491af619441ec8ccf19a6169c7c18d871e16291c5cc8fab1426352413385291d46268c6128dca9a9328847248d7b19b62b0c5608a1b0ca20f646678cd30b4e3e0c7c58b691a6e309432883d9199e33340ac8a47144239246bd8cdb167e2bec57c8af715ea334c2d38d1719662e647d58a131a92291c32883d9199e33340ac8e491af63dac5108cdb0b4e284c76c865107b2291c5108e491af6336c57c8af514263fb46e586e913463b547878d9b1dfa326a76ccd4d177e3e6c64d866b067236046e58e2118763b626a4ccdd0bb62b5c6038b7d1a920de443e8c7520a2268c7178dcb1c42346461d8c1d1b25354e6c88e49192635ea6e6cc531b99364e08b8e2aa0a33c3c7518db11862227c6624d8197322e845098a21134636042fb8ea49e17287c6bd865107b2333c66985a71f06361c5238d17197a2e647d58a1314423e3c30d8f0b1f56287c50d8d7b0ca20f646678cd30b4e3e0c6c38d17197a288c7c78a470c36288466d8ac315823e2c5b48d37196e33742ed8b3f15f62be457b8af51ed632cc5cc89f1142613748288ad70bb619441ec8ccf19a6169c68b8cbd1f1e3eac60090471536352464e84850f120de443e8bbb18ea364c4d180571e1e3a8c7818db11862354c6f44d939c5e364c68c50519a9a2f048288dcb1c4230ec4768ed918423f52785cb8f1acb14a46b28f0b00ad364e08b8d92a08f30048208c791d9d408e5cc8a132046372c4d18ea30f063a9265bca4717322e845098a570c362f1465b8bc513e21ba48238ed51b3532de71087350f5a3d2c73ace751d46050a811cb99142607444ed9022a07b366c81e4d2d868615346964fed91ca240c7fd4efd8cd6300c7248db117be333c6668159113e382c0b8832d18da3bf47068bed193a319a5aec44d1c02344480ac0231cb535266808d491532008c5844d8197961a1437489a31dae3a9c66f8d2c9e1f28440078b9d1d4538be523810b1c5d3cae3678f2b187d2dde6838f7c98e314a45c84c3f8d9e31e47ce8e609ceb291c6e58e2106ca1cd473a8d831e95289e6838f7c9adb35b465c8cdb1af639245138d07143e321c6598f2318ca30fc62d8c711b0e08046b68cb919b635ec7248a1f18ca316c6388d871f562dfc62d89ff192a3e2c6cf8b991742295c6838c87196604bc5bb4c3f9ada32e466d8d7b1c9227fc64a8c651f16367c50f8c5b187e3c3c1008d86987f316c6b68cb919b635ec72489ff192a31947c58d9f17322e847d58a1f16fe373c6c38c5b130a295c612812f194232b45e08a451cee337c61f4a279ada32e466d8d7b1c923642638cd7b1c9227fc64a8c651f16367c787cb991f56284c5238e63184a34d63788a131a6940a66278e1a9b9f1bc45cc8a130c36291c7318d359cd220946e54dd99d322bfc6ec4f8194de3e0262dcc5b14de34d27d2cb951422186c73187831cd12dde6568bc11f7e328473b8b769dc7300454c4fab9f5639246bd8ee31ed63e9432883d9199e373c5608ac316e232cc64989f319a6169c7c18d171f162da48148bb3180e300c5fe8cdd1a9a326c1d48f0f1b0e31c40a48d9a98e31c1c3cd8c71144e2cfc59e8b391c9235ec6be8e4b16be33c478c8d231b36360480a88ae9477291c6ea8a3714762d726bccbb91af135662e98d589e1f0ffc7874d7991fe35e2814cdcf15862b047d58e491af619441ec8ccf19a6169c7c18f8b16d2345c6498b711966289c59f8afb15f22bd47718f6b1afa3e948148adb15521c1c3cd8fed0292261406c82811a9a291465b8a45177e3e8c0528c251e8d32de66e85db16fa3f7c367837918f2340461285f3171e31dc6368c5700261fcc6758b6d193630ec3358ec5186632dc53c8ddb18620dbc0fe8db116622f7c7098e9717da3c2265bccb91e3d3fb65618ac11af6169c7c18f8b16d2345c7b582811a9a30946bd8d7d19e22ce459e8b5f0e0e1e6c6388b3f1c963c646918f2115522b6c5b88a270ca20f647f68d7b1afa33c459c8b3d16be31c459f8e4b1e32348c6608ce715522b6c57d8af5196e2efc5248a271af60c2c7fd87931ea234f47974cb796da279463b8575166232da7f6ccdd0bb62df47ef8c791a023fb2814cdcf15862b047d58e491af619441ec8ccf19a6169c7c18f8b16d2345c64989f316e22bec57a8ee31ed63e946c38a0920523eac7248d7b0ca20f646678dcf1926334c2d38f8313e6361c5618ac11f162da457d8af51dc63e9456c8e4d1192176c5be86cf18ee3ad46128a5a9d6b) (ReplayFast.packedGroup 6 0x24cc6b88a071bc12b262618aa915922db2813cbfb204d3f0e5db8fc2967b2ee440b8f4a9a6b29445088b9907fe34d47314fbd83022a4a661cbb7198535d66ba8fbd167a288466d4d759f7a35d46bd8e49192a3c2c68389a5143e28745b98e429e1735ec7248a271e1627cc8118d87040235ec7248a271e1627cc8118d871a0e28846d48fab1ada323c65b8cad148a2f0473684ad1e3d32de6bd8e49144e27cc8118d87025e3c2a811ca471af639244ff8c95144e3e2c5b48d0714423eac5088f0b2046135c65b8cad17962e641ff8c871b02368c73a8d831a5e324c7328b8e996f3c2c2bc9023a04635ec72489ff192a289c7c58b69196e3c2a811cd7b1c923eac52390231af639246838f0b1f563f9c2bc8c8ea04732b41ff90229927321c5c04c8f991e2dfa7f3ca471af63924611902316ee3f9c6594f0b9af639246c84fbd9f7a3c2c7248c931af53c2e7858abb157a3ef46cf8f8b1a0e3df27decf0b1f7a39246bd8abf1442336a735cc191e5139c63ec8db29f7b3c2c7de8e71148a04bc6564e719f7a3eac7858d07190e32cc7918d6d025e32b47388a21178239b45108da9095a3c7a738c20116fd39b65cc8a5714222e8412389691cda39c47358ed7209634b47a84e0f9562383a647cc8f1e453dae5ca8e629f7b341c7858abb157a3ef47858b8b148e341c7b58a211f5628446be8a571732321c65b84d70af232b41ff8d811c5e360c6978b8f1cea39945c04fbd96d23e2c6328c8f1e4539962ed8e649ceb28445238e210f5a1cd45d08bbf1cea3ef26c0cb991422268c6c08f0f1d462ecc5df8da50a522e045ef8b8f16a223242ed8ad71f5e410a65bcd07190e32cc7918d6d16ee2dfc6838c871f5632dc5c08a21148e2e646b28b8f09ba2b5c2ed84191ed6284455e8ac7159a2b2c7db8ac714422b5c2ed8b99083236a47b58a110f823eb471789a31d4a25a478f4fb7995a2f046c08e2f1b9634bc7db8c3b1da23bec35e817b1e7638aa6b2ca111ac935f667a8faa96ef3c8c30d8b7e9e173c2c6498d7b1c9227fc64a8d9f16ee3e2a6c1ca111b0533ae5228ceaa02b130c80a4f0b9e1635f46038b7d19e219441ec8ccf19a6169c7c18ac10e0e3dac6838e491f56362c06c8985184a0a042f98a211a9a336c5228ceb16e232cc64d866b0302356c1bc8d010fe633d43cd8ec518662cfc66685291ff63eac6c58c2515e53fee6d88bdf1c16310c7fd841f1bb52be64dc88f51d2d2cfe32883d9199e334c2d38f83158226145228ceb19b62dc46598c9b0302356c1bc866b18f2004c3678b3f15f22bd47b58d07198a3e5a6becf0b19e219441ec8ccf19a62df47d58d8b1ed635f42d38a111742261461282810be628846a68cdb17962ce459f8b711a2e33746aa8bbf18ba2e648008e691cee347c2fb8c5896fb19441ec8ccf19e23dac6838fab1422362c5be8fab0ca20f646678cd30b4e33c47c189f31b0e3c2c7b58d071dfa362a5becccd0a522e647314efd8b4e3e0c5608159186a291c5468a8b1c922844378865107b230946d18d19022e098477e8ad70bb62df4367837918ea2ae47488af715f638ac61d8dca9dfb30945238f6b0b4e28440a486f10ca20f645108cdb15ea2be45b88cb31a2e33746cd8f851c42326c77e87351f7a353255ccab91442336a785ccf11e16288466d4dc394c229246e14f0b99e219441ec8ccf19a6169c7c18ac11a2e2dc46c58fab14223dac6838f0b15ea2be46598cbd1f1e31f46668cf51ca233742ed879b15b616c46128e4b148a353454d8c010d9e0de46368e289c97309432883d9199e334c2d38d1716e2362c7d58a1119e23dac6838f8315823c2c57a8af9196632f47c78c7d199a33d47288cdd15b62e5459f8b391afa392c5d089851ee219446c58fab14220f646678cd30b4e33c47b58d071f062b0457a8af916e232cc68b8cbd1f1e31f46668f0b0b6233d43cd8e5119ba176c6128c0115b62a6c1bc86cf18da38a27b8cd4d17962f045ba8aef1ee2337c73b811318a6326c62e8f191ce63aa45d69001148229846528c5905d23fec69183711d09331663685db0f362b6c2d88ec5205e3a5c5b1802312463ca46628ad30f2a2db2714cec318ae2e5411583d91cc63e5c6188cc51c52310c2e0857f177635c464d8c9d184240bc8144e518f3616c45ca814904560f645218bc51ea6398c7cb8c2718623094714ce291bd22a146108c431e3a33143d88c6d1ca13c2e7b58d071e163922678cd7b1c9236426c1c2671b9539960ac8ad71d3a0de45494da3948e042c6d14d8b9b1619441ec8ccf19a6169c7328d8319e235ec7248d909ccb36447248d7b1f062b026c5cc931af639244ff8c9516ee354e7c58d9e9b07360c32883d9199e334c7d58d531b2217cc7248d7b143634dc6598c87173228447fd8969144230941408ea51cd6353425f8d2d1b15360e32883d9199e334c2d38a1b1a6e354c6c18d911a2e32f47c78adb0ca20f646678fab144236a466d8cd30b4e345c7328b3f1c963c647908b3916be392457c8af51ed63e0c5cc8a1b14ae28445d089f5184a3c447fd819f06e235347f68cf919ba0c1425f85db18e240746668db11a620f3464f86cf194a31b42268cc51a22248c5384d839af639246c84f118f362b6c32883d9199e3eac5108da919b6334c2d38d171cca2cfc7258f191e422ce45af8e491ed6)) (q (ReplayFast.packedGroup 6 0x182c7354a5994b22efc7a64e75996636068268f90992f2f9464b503f8f120e5c81f8e32996b2cc460a8cb49a732b641488fc71a7238ca64bc6c1192e3c7e5558aaf1d2938260a28e089cdb2cc45b18f2695932b6c5644cb784e233926b6ca4514b23e827d5cabd16f22da25eacd67157a2aec5ea50239f86326a66ac7ad1e0a39ca5c2cb99048e400266dcfcd19b532266448d749f9b35d46208b851f9929de6b38a771a2e336c66a4f879e4a3a6c5bf8d531f0d335666a85a69bff1ac45c84f1d9ace3802789c4ad1f213dfe7bf8d749fcb3f946ba4a85a016361a592cabb197f32fc8054e2d8d7a05ec5928e2c9eef339c5368f8899fb337450c8f23157a2aec6328ed49af7359c36783791d26315c5528c5b1d1d413655e8abb1da929b65398a6d166e318276fcc651b0d29fe5d58a7f1e9129660a48d0a9cdf3e446a9cabd1576354a685cd0b172335d4644cc411f9b298c7e68ce49907320c64f4b57810640026a4c5b11a9136ae6ba8b0315fa32c46d58b8514c53c5e56c8b03089e3a6459581671c653cee6cd8c9a9b3b26b416d8ef8a06f282481b4f058ffa20947824d4395ba0cc46a14a9794162a5a661ca4519853dce6038ae11ee53fc66ce8ff09edb29ac7b64f6794d63d9a7b4caaf1ed12c965928aa71e7530de5928aa7186d34ae6958b571e2d33966958ce51e2d3e265ab85b694c733942db4cb9926635c2729cbff1ca540ae521902a9c3f293c70f502795ae409a810ca5120413f665f28fd89e73305479c4e0995ba38226ecccb91bb13f7e5708fde98cf2ff46334c8595c6321254bcb9b152d412650f90489d6310b47584d6b94aa35aa5b7c5b516dd28d65cd8a3495372b5c54d4da3941a368a547cae3151d32665318c98a02f0ffc80b4fc595ae3f127ccca4b1f3132065708c809f8729147e1502da05a1ac2820cadf20813dae5048f6a9fbb1c447ee4fa394963e8a7bacadf1ee936866d08f889ddf368477750318e1639a280fd01f1c15402e8058c6498b72ab45578b8299b7336466d8daa988335d457f8b031fc9286650d8d1719ba34da695cd2b1aeb35d46b3cc251acd3e062a78eea99db2f0c0c38c909fa72b5c5fd8fd29fd7111c7f54cfb97863d22775c98f1dd53fd65968db31fea051467d501199d21e3438890109e5732e47954c3f997230fa6d5ccb91b55339e6768ce6958b32e45624e559972395272bccb91cad397665c8e5c9cc332e47304e5f9972397a5a0ccb916813a6665c8e989cb332e472c4e9199723a4266cccb919b133066608ce69b2f339c6608d9719da3f045aa4c5f978e317a816d02d02ce022c7c050139f82404c81cc6b11a16052462f8b55160329bc5398f7899732c0465c4b6f94122f045b74cb58c163ca2802cc09182a40126b5ca09066a372a738cb2d1ce1399e12d8f429af3290c6bc4e439c8637c25b5c7a10bce355a6cfcb791b3d32e665c8b6b1ae92a5e3858a349fb32d8c7ec4d03972a398a561ce8715853bae6038f3e9dd331f46664b178cde3cfa567cacf0b7536666cc8b171be13ac65278f4c9abb3d0c1cb8f3c9e73142c6058df093f7057457749f595b6090c2ed8c9e9b8721b46e14fc795b23f1a6c3cda11b0d3f5e6328e0119663c8a6d4caa91e3636427edcfdb1e1635d2673c3c519ce2c0c6d48fd71aea3c5c6954ce79b523f5c6ba8ce71a5536a65108da893f327e44fa89a513f63ce2781c9f3199e36846c38f031436357450d8f0313e6333c69b8cb31c02333c6d08d8714463ac456c8ccf19a6169c69b8cb314122e546ba8d2b190e345c64d8c9d1a0e33745fc82691d9e39246668ee918f236b47758d031eea3f4c54b8b831c362fb45f58b171cce186c6b58a0913e2291c6958c3106de36c465a90391b961be43fe83a11ae2286478b8f0b1882316c8188c889ccf398c62d8f169abb26947c48eef1aba34dc6698cb30b4e380469b8cb31a2e3ba466e4ea393fe32546a94eb1977634dc6598a09172a2e845238c871a0e333452b861b1ad637a4499878b1d623a8c7338b9113460e3c7378e2114b21eb45438ede9d632e545dd861b1ad6295c5238eb1209a015a823ca871e6532d63788c5b16d53ac65048b951d613ba66008ad9193632741348ecf1dd231e465a4f039b42361c4f98ccf14363c0c50d89f3199e34dc6598e01199e334c2d38d371b42361c5048b95174230d45238d751446411c5dd8a571b22186c68b8e4919ba35ec67e8c0115b211346798ca51eed33f667e861b14ae2eec5048b95174230d45238a850de208ac7348e211b9637a405a87ad105a39cc5438f12950b316c5b54cfd9cc63a8c7338b9109fe316c4d18737098a39bc2db8e471c42372c6f480b50f6e1eb47128d191dbe297c6588cfd0c16008c5424f03934a3e247778d3719a632cc2d38d5d208e38026aec56b148e186c5c98d5d1b0a3c0c02b4f1394b234ce6998f13071d2a165428de91e3a310c2b38dfe9eef3b3c1cb9040a08f34dc6598d17208e3372721cf290a59411e56c8c9b193a09a482349f3999e27cc7218ccf18ca286c7bb49f396fe334c2d38a1b1916345c65e4b738ffa3332721cda12092361a56acbe516622b52700cc8719a63532702ce05117a38027bbcc8b197a334c7bb4da790fe3422824d0491b4e3e22785cd691e2a336e57e8d089fb32f7c74a4a1394262e647ec4a07883e) (ReplayFast.packedGroup 6 0x38466d88bdf184a225c1008d751b0e29447088e0b1b963bfc5b94da19c022e046a98a0f14ae2e8468586f1184a225c1008e691aea361c5268e631c4233546e54e1199b60f646678d0b0de205645b98dca986729dc66d83d9199e32cc66e8c331c013bfe60b832d1dfe05c46208ff51be2384471b8e99168a2d1c6978c47092a3f927fac6a10bce3f9272accf11716336c1ec8ccf19a6169c68586f11f2228646598c331e3a3ff472a89a51aca328c1408d87149a282461289031b9635d447286910ffa253478d8e2b15b22df47fa4e5599e2336c1ec8ccf19a6169c50c8a2d1f2232cc6858e551ffa302c12d8da104b63ff44f08d211b5a2e345bc8b7115b236626d0cad91e85395664d8bb914ae39da619ca2d1a162f2c5df8e769b3327845c68ffd15d636647f290239616325a654cad91ffa2bac12d8f4313c234846d68b8d16f22dc46cc8fe51662325a5b8cbed182a1bbc7f28b191a092de66208df11aae304c0868e5e99e3302c5c58cdb07b2333c66985a71b1633c478d8ad716f22e2c7248a77197a336c1ec8d0b06f235846d88b71201632a44d28a0f184a225c51a8d7496e3336c1ec8b8b1c9235846d88d010d9a0de462b86cf15ae362c5f18c0b1a160a846208a6914ca2dc43668d8b1816342c6208bed1826305472e8fe50aba239c6ab8c531ffa0afc5a68d751a0a408c6598c331f212dc65b88df11c2238dc6ba8e99181a2d147db8e550f420b4c7f28d6f1a4e3ca272acd0b1d2a2aac6198e5496f33dcc69f8fd31f8a3cf47758fe5072e333460a8b311f52361c8268f911966326c5bc8f1d15d63ff464b8f4296f30ffc6754fa994ee32f47928e4519b60f646678cd30b4e342c8058b251efa2af42bc8d4d16d23ea45bc4d2791d630c46934c33952e08046c3502399b60f646678cd30b4e342c4c290231c01358668086cd0d9e362c5f18c0b1882305c5ef8d6099e3362c5f18c0b1716392466d83d9188233c46198e6f1b422b8c6858c2515e52b8e6d88c1717be2b8c3678d010d9a35866f88e111c6e3a646068b471d2a0b4c6234ae39966362c66d83d9199e342c3788f731b0e28342b58a47167e33347758adf15c6380471583ff02fa371259fca0d04ce353a619ccf1134a362c6058b8b1c9229dc65e8f251c8a336c1ec8d0b188231948058f2319522f54659837903623dcc6cf8c33182e304c60a8db11cbe3f9454b855d167e3f6a619ccdb07b2333c6858c411be238dc7fe8e5f1c02093c1ff8ffa99e329dc65e8d0b19e2402c61288971ff533c66788cb318662e2c6b08d8b17c6302c7248cdb07b231045608db1182e2f7c56b8f3f0d9e34043f986cd1c1637c471b8aad158e3a6472a8c0d168a3eda619cfdb17162e846c58c0b19b60f646678cd30b4e342c3788c41184a240c2f98e011b0e2f2c5288e771b062edc6668c3319353fee8008d749c7b342c1508a6914ca003c3a98e3c967f0afc6ab4c3398661b3c6808b710d9a304c60a8e991fca0afc5b54c339b163f4a5b8cc410d9e34043668df11c6e093c74c4d8b91ea26e47f24d6199b60f646678d0b131e3fdc6664ac19a160a845348a65001e12c471e4cf19a163e4444b8d75184a40025c5c9ff192a341c7be8f8b16d22e2c6568ea31742342c5e58e771782323c5db8cab0cd62efc6498181119233c466d83d918822b5c69f86cf06f2340462b87f315820bd409b8d751ac22e146854d619b220cbc50782471c3639a451a810d116608a46228db116f627d46b04ac193fe32546838f7d1f162da4335901f065e36425c5cb8b1a0e321c6598c549717286c5c54f8394ae39da7fecdff14e629bc31185bd1ff92e2e6838c87196634dc0978d071efa321c6598d371e462dfc7518ba11a16295c50786f117162ddc5238f6b1cd238846e587ad1ce63c143e08fda99e3342c5d98c051cee2f2c6564b7d8a1610c47f24e2b988234ac7c48afd19613bee685814914863d2a807ccb31a16052468b900e9da3342c0a48a43178e3d2a752cd0b130a29145e0892f1cd22a0c7a84fad972a030c0418a0f1cd130465ff810d1be53ce679c864b026e3042654cabd157632a27dbcaa515423a4a566cc0120820e5c7a14d6595162a3472a4faf983211e46714b5193e23c8c6328e6e9b3f269455e8abb1b3d38be59781eb1eca3c9c23c8e2e9dbf3c8c7898ede9af3345c6858149196633746bc8c9a99d7342c4c28cea9b4b10046d94e6d80e639b2634cc011f8e31a47e24f0f98022ca469c4e2f909a3042568cd07190d38de6f88b491c2138d671a8ad11c6d409e2fe902699072b8c4c084dd190636ca6bec47913e934b62f98a84a09730247e24ed7980a3f1a623ce8b18da311a55fc34b15c636ca7f3cacb1b213c2e0cf8f1498ab15e462a4da99ace36a2637cd6718dd40566b390149e07359c7814d919ace36426bacf0b1ae93f5e6b38fd69c03359c70049f39ace27ca57ccd6715f1289e6b38a269ccb359c6c84b8b9ace2e2a7e7cd671f9d3f2e6b38fca9ad335a46ba4ca99ace32a278acf151ae9334e6b38cd29cb7359c72d4d459ace351274bcd671d2d2c266b38b089c9f359c7274cb1996235d2747cd671d1d341e6b38d06995b359c65649f59666338a74acf691d29378e42c8de29f772b5c4648fba98d7090c1388c7f18d627d25c7c4dd193d2b262d88ac89a5f248c7944e6b9666))))) (q (q (q (ReplayFast.packedGroup 6 0xf646678cd30b4e342c0a48c4916fa362c7158fcb19f93fd66788ba914ee336c1ec8ccf19a6169c68581491fea2b4467e89f118922df47e58e2a93e327c451c8bff19e22ea450b8a7314de37fc53b8cbd1e4a391466d83d9199e342c4c28b571ffa35dc60b8e3718ba316412787111aea38ac50f8b9916ce3fc47008cb316a135de5cd8cf096af27c451c8bff1be2355c60a8b569f97293c7a64cc7943e3fc2568cad1147233c46638d611735331e6c58fd2991b32345b44ff599e22e644d249f195a233c45d48a7719b60f646678cd30b4e342c0a489f118922df46c58e2b1fea19ac67e8a4f1e993fd64f88ff51b16001c66386cd1dea2b4451c8bff19e22e7c7058fcb1aee2e644d24fcb824a382a4f8ccf1000e27c45cc8fca93e31b346808cf119b60f646678cd30b4e29dc4f88b51134a32cc6438b79000e34845ff8ffd1ccd2de66a68d851fa633f26c2cba91ad92b466788a77197a2b445c98f8696af1e847f24ad1973233c251cccf114722e6e50b8a77197a3c947228cdb07b2287c5cc8b9b1fe236c45a88e4915a232ca51cccf114722e644d24a39826e33c45c98ca899e333c451c89a517422d5c6c28b79065e39545198d011d9635d41bc8c570d9e28e45ab8cf1134a2e846c28b79076e36840c08d8b1c3a2e2c7248cdb07b2342c1508c4114d2299470d8b8311660f9c5a482d30f422fac74c8d6f1fca2d1c5a28c471e52349c6d84e5594660de462b86cf14722d5c67889a5174236145bc83b71b4206046c58e1d1716392466d83d91a160a846208a6914ca395451c8cf1134a2e845ab8d85065e2de272ace551886386c11487a1021a3f9474c8b2f19c6379c7944a33947236846c58f9496f3336c1ec8ccf19a6169c6858b7919b60f646678cd31a1628cc6a68cab17763e0a5bccc8f16fe35347918a57196639dc5db8c9a9b0b368470e8b5714723ff456f8d851a0200345a7cacb1e85368653b8da119ba32cc6788a39134a2e845a78ffd1c3a336c1ec8ccf19a6169c6858a571cee2ee464d8b7919e228e44d28ba116ae2d3c6d08cb319b60f646678cd30b4e29dc66e8d0b14ae39dc5dc8c9b0b9a0edc5078ffd1c3a2e2c724814918922df47fa8e2b199a293c7ad8e63184e399c618836f0d8227846d88e8b18da36b460b8fa71c362fac7074b799cce38745c58e4919b60f6468582a1188229a4532800d0d8227841b58b791ffe2e346218df318221e845a08fe5165e338c6dd8de7988a01bc6f34da199e228e44d28ba116ae2d3c7fe8e1d1716392466d83d9199e334c2d38d0b1e462dfc52b8a0f1cee2f145dd8b8119360edc2e68e670d8227846d08e8b18da36b47fa8b71199a398c19c8fa718620dbc70d8beb1c1e36c26d0ca39134a283c70e8d0b1882003436089e106d62de47ff8b8d1b4237cc6088d750f422d040418fe5165e3f8c7344e0f828e0b4c7074b4f99b60f646678d0b18663c8c5bf8a57146639dc7008bc51701387651c89a51742342c5d98a571ced3b367668d869d97310415f824f1cb93ffe51c8b8b1c92336c1ec8dff14e629bc5f68c17182630546d88c591fca31743d080671ffe310c6ab80071d96341470e8b4f153a3be27ffc9a519b60f646678fff199a06946ce4de79bce36c25abca23147226945d08cf119b60f646678a77197a342c7c78f911aca28cc6598d011c02361466e8bc514ae39da6c2cc051b162b7c54c4a399b0233c46548a391b0a2e8466d83d9199e334c2d38a771a1628cc52b8e77178a33f45ab8e011fae39d251ccd851742336c1ec8ccf19a6169c6858cb319362eec52b8e769b033c8c6328d80995329dc65e8f251d3641347c74e6795b2399a5bccbff13c234845c68b789467342c5e58bc11ced2d5e6c58bff1ffa2b6481a4fff9a160a845348a651ffd36866218b8b1c92336c1ec8ccf1a160a845348a650dbe12d46d88fff199936166788a77197a3e1c50e8f251c8a336c1ec8ccf19a6169c68589850456295c50f8ff116a232cc6c28a77197a36847ed8cf11f0e2d5c7fe8c0514ee32f450e8f251c8a287c7f88b511966295c6788f8719b60f646678cd30b4e342c5198a3f1cee2f145dd8cfd1936362c81a4b5794ee32f450e8f251c8a287c7f88d0b0de240340cf8d529b0b30cc7008bc1125e39dc6a88a3318863d446298d851b16302472a8fd29b0b361464d503584b640d26a9ca77197a3c947228d9f150936866788a77197a3e1c50e8b8b1e4a391466d83d9199e334c2d38d0b0cbe05245358a671b42354c50f8b571fe23c6c5a89045196633f46048ca91a16295c0538985178227ec73b8439147132a67008ca919362eec4e48e1186d237ea6a9cda119e229dc65e8f87143a2e2c7928e4519b60f646678cd30b4e342c1158a1f16ae020c7f88f1b1aa22d445d98bc1177632cc7008ca9193539566808ca51ca936866788a77197a3e1c50e8f251c8a336c1ec8ccf19a6169c68581490456310c50f80831fe235448228b5117662f045dd8cfd1966362c56b8e0119363ff464e903499e32e2c7248cdb07b2342c1508a6914ca33c462182f5026e35d46d882f11bcd33c65118cf09cab1b345bc4cf194ee32f46788e5518ca402c7918579186539566788cdb07b2333c72a85791b4239546a98d0b141e413426b8c0b1716392466d83d9199e1bc47088d0b0402361c54b88971fb5) (q (ReplayFast.packedGroup 6 0x330453a8dab1a123362766cd0b0de226947918d3718ca3b345bf4f859a163e146d88cdb07b133066608dff9bfe33c45808d0b045632a46ba8c2517362f240448b931aa132a66548a1714ee32f40cf87c115092e6e6548a1714ee32f47928b9b1d36361c0978f8e973732a450b8a77197a15e41408a84995332a450b89031aea309450e8b9b198e342c3788e6f0ad63d62737ce6f14ee336c1ec8ccf19a6169c6fe8cfd1952285c4818d75184a28745cd8cc716a232cc6438d071c92300c68586f11e3615ac6e087fd0d2225346668e2b1a32263c5b04dfd9bfe28745cd8cc719e22c046858149178e3e865238fa0973739bc4ff8b9b175232a460f8d0b1bfa3fdc7d48ca91cde285c5cd8d0b13fe37f42bc8dff14ee336c1ec8ccf19a6169c6788b01178e33f456f8bbd18060dec5338f911966326c64e82691fae2e6c5d48d0b1cde27fc6fe8ff71bfe29dc66d83d9199e334c2d38cf116022f1c67e8bbd193609a450b8c9d1c921bc45048b051a3232a478d8adf180628fc5508aa5142e2b7c5f18aeb06f23cac65d88271b1928fe79e8a3f1c5630946b54fd796d23e2c62d827518ae34041b58f3d1fae399c6248d7518a618846b149ff93fe32545138ed49bfb285c7378dff14ee336c1ec8ccf19a6169c6788b0117362f1c67e8adf177a28246548c031a161bc46668dfd1dd61b3c6808c63001a32cc64d8b911c5629547eb8d75184a27f25c8ca17172240b47334b9b97422e6c6854ca99cde37fc6788b011a1632a45e48a6b17422e5452b8e7694d737fc6788b011cde32a45e48a77143a285c66d83d9199e334c2d38d0b06f6197c5358a6714ca331c5a88cb3190e341c7088fbd19fa2b7c77783691bf635fc6138c2d2016410c6f28f3c9ddf39bc6548a171bfe29dc66d83d9199e334c2d38a1d198e3ef467e8adf1c222d446598c871a0e33c45808bc91a160dec5338a6519363274134900b1fa6410c6f2cc49199a101c6f2500b942e39bc53b8cdb07b2333c66985a719523ef467e8adf1c22307c3678c7920163f3c7778ece9f7b342c0a490449c232d446598dff19e22c045e48a1719b60f646678cd30b4e29dc685865f14d6299c5fc8c011936337440b8e109cdf288c50b8e6f0af226945d08a171bfe33c45808cdb07b2333c66985a71a1635947c88d011966295c5cc8e77178e2ef450c8c9b15be3ef2737c9a514ee32f47378a47134a28245d08a171a161bc452b8b991cc630943e08e691b96388466a8d749cdf3e3c6ff8cf116022f245d08d0b172a295c73b4fd79206285e66d83d9199e285c7008fd7196639bc5cc8b3c9eb323946e04b3d99b60f646678dff142e3f5c7008cb31cde32b47248cd31a9a2cf46788b011a163d645d98bc717922ef45c08c8f1956286c69b904d09ae23240c08a931a021fcc7458e3d1b622f7c705820b184a3fea745ccdb07b2333c6ff8a171c0233c45808f59178e2e046698d4d177a32ac7eb8cb3143634dc82681811792323c59e8a931a021fcc1bc8c570d9e31b474588c909ae39bc5078bb3195a39246858f1b08320cbc1008ec5184a225c80f8b831c36361c4ab8e691aea03fc5f68b1d152e2ac46228fe51b6201cc7094f5999b60f646678a171fae38046598e6f1742342c52b8e769bfb063c0118fe4942f37fc6788b0114ee32f47928cdb07b2333c685837b130a299c5328bc3142e3df46838dfd148a285c6328f231bfe33c45808bc314ee342c0a48f59189228fc7a68cdc9eb32cf450b8f591fb63df46838dff19e22c045e18bcb14ee32f47928cdb07b2333c6858985045640e450b8f591fb630944fc50399d362e4c73b8ba1134a402c2bb892f1aa2101c7a88ccd18a6260481c4dfd9c5603e45298dfd1ea231244ae892f199a3a6c5148c3293f331946ff8cf116022f0c53b8cbd1a1626147a38867112e322a619ca1718ca3c8c6ff8cf116022f0c5e58b3d1a1639dc6198ba11dd6269480586ce9eb337fc6788b011786342c4c28487148a091c7a84a17948a37fc6788b011786342c4c28a17184a37fc6788b011786342c4c28f511eb239bc4fc8cc7167a29dc6c28e6f19663a8c4fc8cc7147e37fc6788b01090e3f6c6298cdb07b2333c66985a71a161bc46758c9b1fa63294174903918761d8c3ec8d871e3628342b58dc49b0b33746c28c32942f38ac07c8c251ea140e66d98e351652113c7f24f59979637fc6788b011786342c5d08b991ced2df60398f28947f09c41a58fe49a7f34fc1758d011ac92cf66ff8cf11602342c59e8bcb178628fc5d08b7c947f2b5c6ff8cf116022f0c51f8cdb07b2333c66985a714ee342c0a489a519fa3d640558add1c552cf666d83d9199e380459e8dff19e22c045e38b9120722b747154b3d95ae2e025cdca5716fb2e6473b4cf199e22df45cc89a49aa7302c09b8df096fb33c453b8cbd18822df46a98e2b17322e4c5cd8f87026e305c6058b3d19e2285c5cc8cc71fea336c1ec8ccf19a6169c5a88b7d1a0228ac8074b3d8d9a37c471b87111cb9354e6788b991fea33c450b8cdb07b2333c66985a714ee32f46638b511966326c6a98d0b0292293c59e4d5399fa354c5c98b9b1f0e04dc6b04d5396fa28ae6788a17198e29dc65e8d0b0de228a45c98a2b1f0e3dcc6a98a471b5d402e53b8cbd1f9e402a663ca77197a3c947228cc696fb33c45d48a7719b6) (ReplayFast.packedGroup 6 0x3cac7d04cfb9ac633ea59fcfd7167d3fe67fc8d0aa01b3f5c8064e079e56381a7e1cd631f853cee7958f3a9adf35bc7244a7f9ac629fa676cd6319d92e165c28d0a9a07340c6854a139426342a54bca971a15318e6318fea9d633cac7584a07947e32545034d6b9fae35aa5b7cb6f1a152e467eb8b911475370e5c88dc29987358c6614a35946a342a7dccf2b1f7136f67958dbc9e6328fc7984b059fae2c12723ce491fae391a7f4cfe91a153dae7b58d0a9f4b3e946854dcf9b9e342a6d1cfd71b45360e7eb8d82a08b3cac8224b759ac62dd26a7cfd71a9d2e965d28d0aa05740ac6854ff79fee342a7f0cfe11a1540868108d0a98fb31f46854dff9bfe35ca5cbca3f172d35566b18d549c3f387c6854d139a26342a800d0011a15405e80b8d0a95e72bcc6854aef9ac62bba650cca11a153e8e7958fa29b373cac6cd4e639cc6342a734ce691a1536c66d88e489f333e646854c919ac6324266fcd6319bd3c6e78d8f529a3334647244ccd999a3d4a7d8ca3f1f613a067408d0a9ce739cc6854f979ea63e5c6854d51947e35426c4ced51b113d6e7958f5a9ea3358c7a84ea39ac63d3a710cfd71c413d367958f4c9c3328fc70c4e1793fa385a7a4cd631e913d1e6b18f469ae328fc6b84de9947e37a26f0cc951bc1377e64a8dde9bbb32546ee4dd79722375a6eacb911ba9372e7eb8dca9b9332546e44a37972228da6e3cb911b8d37167eb8dc49b833f5c6e04dbf9fae36fa6b3cdff1ace1fda4fdcd63195a27ea6d5cb9114920f4c4038dc6942f342c6288a171952007c6d54d0796422ca474b4caf96460a447304bf396422cac5bd4c9f8046327c54c82fb17e63ca2635c79b18d5327e26e8c9e95132e446ea8a89195d34966318bab175234924ffc6a1196934d669a8d0a9c9339247a94cad95221e4c6734f539ea632b44ff8d071b223a8a5e5cd0b1796294c7cf4c1d97f63202589cc591626298a751cea3195a288460e8d63148a3c346128f509f133e2459d8f76983b358c6568a45184a3d1a7f3cebb0d3e37d2732ca5d1cf53c366858113148a2e845e58a0f1ce604145408f0d1cf9364656d8bc1177e323c64982011a7d2f666b18bd8995b36446564a27929e3c5a6c8cf53025e36427bbcce71eee317467450199a16314c6738d97203231827a9cc251a0e27fc7a98a271926301c6da85db119239941bc8d0118ae1fcc7f38f530af236427f3ccad19d632ac3358fe7203d289e7eb8f2b1a163a8c5138d87148e30945048d0713fe3d4c6cd8dcb1c4232ac61d8c1d0e6a1eb45fe83391e963b447ad8fa3174a2ea46248cad148227647318ad904b6365c6188ac51cce0ba400689e11b663bdc6d68d2918ce3e245f68dbb196139967eb8d0b1d46289c6c38a47184a28244ff8ba11ea62b5c73285c71ea5399652b8e65173233542bc8e211cc635a465688ed0f5a30c47be8e73148240127becd631e8e3d3c5e18a9f1e2a0d0c2a68f789a6740b46d94cc78c3640da7a9c9ff1a0e321c6598ecd1fae358c7518d07191e289c6c38c871966186c5358c3113fe3d4c6498a0919aa37f45238a411c4223b45ba8cad206e331c56b90050f8235a2663cb550f82331a81bca3f1a16291c6e78b9514122e845e490371bd20af4699901a9d473df47514f539e563f5c5138d071b0e323c5048a4d1ea6186c39a8e209efb341c7be4cd59fae342c5cc8a0f1cc62e8452b870b1cd2291c6e58cd51c4138be78a8a9f96aa2a7c5aa8a7b1c5e330254fcb53166e298a64fcc9f153e36e2818cd0b141225a45cc90309c5f2cec5314ee99a163ba478d4b0f9426342a589cb0119d12c465888b13161e2a54717806f1c4d2f4e631828517a52c066548c5c9c570034715817716023972532cb03089e2cb45328e32956b2adc55a8e8e94cb1c443c68e5c9a0b1e846824be195562f8455b8e8e9cef304c6f94a6b9a163df46478f6b1b0d27f61bd8d0a972320cc6854c638542342a76ac4631a15325606c8d0a9ac726146854f2b8292342a51fc22b1a153f5e3788d0a94cf2aac5568e0a96c3130c5b04fa995963d0a562ca8d1516191c2bc8ac496c32aa46a44b8f8bb62e3a715c6231f8d300e680800d0d9e304c580825b1d2931ee5708c0910c231ec79f8aa31d1e1b3a820cd0120813c165438f34a037295c52386f11b96388473487ad1ce63c1480d5033973a28248194bd1977a1d245e84b5190661bc419a8a3a99e30ffc6784d2d912e34b267ecc9b1c020ffc6754dfd9742342c3788f2314ae283c6328d8716ee291c73987ad1c413d665908b2f161139be66985a7201d316659b8b3b18ba3162663cf151ad22bfc5314a7787b2333c7004a179a1626146748b5519da31725cdccd30b4d32a659a8c609fe7342c4198ff2a0132cb432d8db2a02337fc80850139bfe404a6cbcdff1b2d3fa66ff8fe8952337fc5484cc1a0123302801cdff20053b1e7638cc09f8337fc7e04ca79bfe329a630cdff18c12d4e5a98cc098b331646604e799bfe39e2786cdff1e1929766ff8a5c9d7737fc75d4e7d9bfe39f2674cdff19d139ee6ff8e7a9cff37fc73f4eab9bfe3aaa7bccf791981352e6a58cc096ab37fc5aa4ff981063fe27b1cc13166611e47b14b018b7a2b647a14de397f2399a5e8cbd11bc533c65e18a511ea136ae2fb9019979e406271bced7180a27845c68e3694eb))) (q (ReplayFast.packedGroup 6 0x32945664b8f9dd62e3c5bf4dc58ad6371250dc45d1b653e967468fa49f0f3fe47c34c87990e32ca7eeca610bb237525becb6316f92ca660a8afd194a2ca43678d010d9a3a5c6838c151e522b0c7ee806f1be12dfe7928e9b16fe286c8268c8a9bbf37842368dde97ff1a4c6088bff0d0e2fb46824c91900e32426e3c1d914be371a7eecadd0d9e329463c8fdd05d22eea54ac5bd180a2b640bb8f4313c22e343608a951d1a2acc6098df11be636ec3c8806f1dda12d47358bcc9ddb16f46028ad902ee3d0c4f08eed1a421b042bc8b1096333cfc58c8f409cb32a2c72c4be597ca31cc3608b0b161a3edc72cca8d1cb1408e2788ad917f23602586cb0d204536064f08dad001a3bdc63981a50d26363462d8e5897372e6c7924d37978224bc66f4c559c8a315468b85a719b60f646678cd298ab32f47924bdd95b23004473904297372e6c65e4a9d997e361a583caa315422c1a727ca671c9e396454e8bdd1c1533de4c78eeb19ee3812601cf9d161130fe5758c03187d32ce6598d7097372e6c68b4d719ae2315469b8d81134a2e847918c6516fe2e545078dcf1f2204bc6b84dcf9b0e186c7b58a471b9e39a466a8dcb1c4237f43db8a871e6619740e58e252066342a766c997194e339a69bcf2318ca34dc6c38d81134a35c462a8b7f1dbe3b346ba4d379ae204bc7c8503189ce102474c4edf94aa1a447234d719ae2333c66d83d898433a4c34b8e329f4b2f347ee50118bce1174808844f1c6935c67918d711f4a3c6c6108b7f1b9e3b7c7fc8f1498433c8c6328c211e2a40c469b8d869f4b3e9456b8a211ae233641ec8cd31b0226947918e491e2a34fc5bf8b951f7e3c8c7d28d711c9234fc5f78b7e9f7f33344998fbf1a9a29ac1218a0f01063eb47318e69146a37a46188c451b622ecc5e48cb116c633245988c850d9e340480282f31ba627d45a94d3f9e2a36044d28f2318ca34fc66a8d869c933c8c7c88e491b0226945b78ccd1f22334c6118c7d170235342568a6a9c93225c5bf4b6f9e463e445f7889716fd2fbe7918c651b023e945f78d87144235c466c83d9134a2dbc7244d719e4635c48238d7119a6308c7898c2319023e947918c651b022fbc55d8d8719b60f647244f13999a2aec6a68f1314d5411e5bf88971f2129ae6c089a518fa2e546118ba11e4631946c38a6b1412186c8198d6b1cd2342c6fe904703952fbe3cd8bee990335c476f8f1b1e46373c5bf8c21912e3e426e7cd811b9e26926b8cf2318ca35d46b88f1b2062361c69bcf2314363fe469b820116fd40c66c0903113492eee6578e329ae335d47918c651b0226947c88d71040233546c34d719b0210647d28cd31e4631944d28b7f157635346b88bef19aa361a6b8c0831b0226945cc84190bb62b5c7918c65199a24cc66a8de91ae2361c5d98bbb179230841218aa9190232ac54f837918f22b2c0098e530d1a2db25f7c5db15523f7c5f782430bb62b5c5b08be313ca3e746374d3f95ae080469f4fbf9e462dfc6c089a5172a3efc7d84ccb94c237527d2cfa51b0226947918c6519963b1c7c89049199a3e946698d81134a28947918cf504022dfc5c08d4d192635d40418fe89997361c66a8d74a0933e947638d81134a3e445078cd314ae3c8c82484c304022dfc6658ec71b0226945cc8a0f1cc61e0c6128e6899972b240e38ccb19e63c8c5bf8d81134a2e645078a451f7e2aec5e08ea51ea2337c78a8cad152231647048ce499e735346498cf31a0541267918c651b0e3e946c089a519aa35d27d2cf91112e3c8c6328fa516fe41246c384ad1f212e067918b7f1b0226947988a451f7e0ea45ba50499e4631946c089a516de41245c04cf3955216c4618801319e6279463b86c51d82290c5e28f4d205631245208db91126045c61b4fa59d8e36044d28f231f4a225c7c84fa596fe3e9476f4ec79e363b1c7f58d811e4631947c88f1b134a3b1c5bf8dcf095a361a7f5cf2316fe3fe46ba4abb9e462dfc6c089a51732283c5e08fbf148a3a9466f8b129d8f3e4444b8f911e4631947638f1b1b0226948188d749d8f08046c34e2f96263c527f9c86d1fe6370c1a38ec71c5d32366588c4115fa34aa59ac86d1fe52e067008b809ba33e246738f1516aa344c6304dd39ba62cd46e84f27a09631a43678da5994a0ba478b4d1b8ffe14b46f88df30f22346a594cb2905d236947934abd950a2af455d8c8c9faf15ac6e04e0395f23b8a64fc4f91d8e375281bca8d1516300409780bd190230f472c4c97982a325a6b6cbbf1ad92e1e6758b869e73001c0f58c150a162ca479c8f269c6f188c71b4e47941223346e54b778d2e36da697cb631a5d323e0b3808b1d31392650d8ccf134a334c50484dd0bb62b5c5238c1f1c0235346598d37083239246478a6b1bfa2ddc6188a411c42391c81b87b71a32045c64f8379194a3b142268c211c06310c6b84c9fa086327c6048a9f1961392620c89a51b6a135c1bc8cd5205e225c7bf4f059732398c52b8a4717423334700903307fe342c7348e211ad60e3c3d68f051ce540be26e902e9c131cf47044c5f9f0e2a1452a8a0d02fa186c6e54f3d84e23cf280dc1d9100e2c4a7a9cf251d3624bc5774ecd9206067c3e08ecc9dd33ba47a94d0ba036342a819d0331a153cae7958c5e96a32d446854cf19ac633c27c2cf851c913eb67d68d0a9f43) (q (ReplayFast.packedGroup 6 0x330265ccff1147f0da451f8cb89b83333c6598cd30b4e32727e4cfc91b82398447a89b91a1232c2730caa915b230145758cf71dae39847a14dc19b8223d44dc8d09196137066678a1d143e341461e8ccd18aa334c2d38ad9180a2d3c65f8d8715d640d47b18267161e3fc46e08ccf1a0a33341338a0d17c634046518ef520963cfc5eb8d531b6224446e48a05117e36fc68c8c4114aa350c6954dc18d9a30946e08a051bc237246218911182d3f267e488f5137237ba7e4cccf143a287c78d8be318aa2b646028b4f15d6404c5f08ccd1f92333c50e8a1f199a3c6c00686c113c234045c6904b1ee62dfc7748ff1187e336c57f8c151aae37cc62187911bbe134c6b74c3f9a1232c27e4ced71e860a040cf8c25072e2dfc7e48ee90d9e32947f88c3f140e35a26f7cd0919612f86667901315b2301478d8be3169e2bac3378acd1e7e1b3c680800d1dae0a040cf8b7f187e3fe46b44c3f95fe305472f8b2f1569404e6678a1d143e2b646028f1b18aa334c2d38b4f197e361c8098ad9180a40d45f18b4f15d62b340038c3f17c600343608d0117b63e748258eeb1612355c60a857f17c23a5261fced71e860e5c82186cf1a023cdc0878c3f16ca37c432584b51bdd404e6668b0f167e3fc2601c00d18061b025bfcccf19a6169c8098b7e98f72aa45f18c0515b219bc79f8c7b155630fa730cbe3072e14047308fc899ef2f8c00686c1192e34047ce904b1611305e6f88c171b613d8e6678d05143a287c56c8c05206a30f46668c5519a6169c5a78cbf1b0e2f8c6178aeb1dc6291c6a98db120663fc42b58f63148e2f8c6028ad915d634047e4904b072e3d0c3608c9715322c2419a8f9d142a36fa7b1c00d1dae3d0c61283970a0238847e48a151cc31b3c63c8f9d1d262ccc7304c979662325a6a9cc1717be354c74a852c987b2b646028b4f185e30f47718f63199e334c2d38cbf1b0e283456c88611a02412c6128e2d153205f452a8dca9ec7043c0068ed71bde3d8c6208e5c9c5b27fc7164c3d90c22f8c6028aeb1dd6192c4c786cf1a0230f467b87f31c9e240c7db8aa70e8e29045908b33179e2ccc5988b21131e071c5838ab7092e3a5c74c818f16362c7c7758379197636342788dec979f1b3c775818f10c212241628f7f19ca31845aa8bcf1a2626d45ac8c451d013b8e6678cd30b4e3c0c809cd171979360e6c190131dc529b66748b3b14da3172809d0131cb231cc6678cb319a6169c6bc8d969f2f305c6a95013a02635e46dd8ccf1ae205dc56c8c051e8627845c68dad0d8200344d28cf5185231246208d571f2e3334737842d1dd9355e6f88d571826305474c855d16113e5e682857f1f2d308600686c119462f6c6105013999e32cc66985a71af2404c5d98c051b752ece6678d7102ee2b646148cd30b4e3d0c00686c113c236b45d98ccf1ae23c6c6148c411b7627fc58489ad1c552ece666842d1b763bb480750139cb231cc6cbcde31e7535e66dd8fc119113bb619c83b71dda386a715d00f076e1e8470d4a9999462c246588b23164238cc7c44ee39b06312456c8ee31ae2333c56c8d831892334c2d3841902ee345c66e8c010bb62a641bc8d01197634a47158b5519113b8e6678cd30b4e359450c8d011dc53d963d080671c35360e6c18f651af2365c8098c889ecb360c7b28bb318a6365c5278fdd194d35e66b88ccf1852334c2d3812f1cb231cc6f18d78976735c46678f6518522a345458cd30b4e2ecc6bc8dbb1bc6003436089e106d63a446d68ab316f63334530872b1c3d2dee6678d7102ee334c2d38c411af20ce41db8e1b0f4204346b38b7b0d423d6454a4f659eca3ebc5884f65999e334c2d38f651a2e32f27b2ca43134a2ecc7b28a8514123d6c61287351c413ebe7e08c889ecb2acc6678d7102ee3c6c61489a519a6169c6bc83391bc62fe41db86c113c234846d68fa71c362fb46dd8cdb199e341462087a1021a0b4c6b38e5f1ade2cc44ff8f651f5e333430a8d75067e36c427c836f1bb92ece5d98e06956705dc56c8c291e86333c6b889e11b5a05dc66985a71af20ce41db8e1b1b763bb66208d2106d600343d0810d1ace34ac72f8bf30a162a526ddcb551911360e6678d7119a6169c6c18d71199e334c2d38dbb206e345c66e4dbb99ea36ec7768b109b77333c6178cd30b4e36ec5598c0115b205dc7a18e0316aa3222559cd651a0236d47818d171979360e6c190371a2e33726c1cccf1e36360c5598eed1621329e6448ca71ae93ea60068d6518022b7c7d44d83999e35c466985a71a2e3372559cccf0bb6300456c89a519a6169c5598d65197e34046c39043148e33346128d8296232d546444eed9f8232226ddcccf1ae2334c2d38d1719b92ace66785db18022b644d281771e8600346809043142633325ddcd65143234046da4f03999e341466985a7197e3c0c7c74e038bb62b645468a8b001a1b046808ef71d22380c20c81771a51333e6678d0599b60f62645c69b0bc22c4a716cc151a371b046028de31dae346a78fc92f15dd391e80d8c911e922c4c6e3c1851b8d3e1e523900c9dbf23343488edf1fae3fc2722cf251c8a287455e8b7f148e23947238f86969f3f3c3608b4e9b4f28747928e451b4d2ad655a8fb71e3e3a424facc1913e93b26290887f1d91369e55e817d141a186c6e54c4b9896369c7164acd9a42) (ReplayFast.packedGroup 6 0x36d47dd8cb50d9e0de46808ca5199a32ec5db89a51732283c6da8ca505d2340436683791d7e1b3c56b8c0b15fa305459889b91be240147368c4300920bd46188db11eba2f4c6a18a3515fe29145318f8918c2391c4fa8c451a4928d651a8f14976f32c45db81dd15f23c5c7c44bb785d2291420c8bb714ca02a47c48d1920361e7c3718a36976f396c5918b2114da34a47198ce7065e391c5db8c9a965334ec78d4a19934a360466985a7143226946c08b2919ea269466985a71a2e38046678cdd196a33346598d871d363cc44978cea965339fc78d4adb9b7636047b68f8d18f2004c1bc8cbb15162a343678e910486176c6048adb134a2e845648f1b1422380459489a514222a2c5468f8d0d9e3a4465282e91a021b341bc8cbb0bb6302456d8ba110c232246748b35202236aa594cc8919d229b459a8af9170a286c7c484ad165235a250dc4ad1e29404656d90111a0e286a6d5cf89196230546f884b5170a3c5259aca4514c22f2c59a8dab145e34646ac8c5c95932b6c3cd8cd30b4e2b245548b6d184a2b1c565868d1ca638046758c9a9edb334c2d38d1719b93c965228cd30b4e345c65e8f2517323a6c69b8a0f1d4a3de273eccd30b4e345c66e4f1d83b2316269dc4d71816345c66e88c91b6a34043f98d3b184a2bca69dcdb1026e34ea721cb31182a302c32586a11c8528d61238a349433359465f8a191e3a34046c38ad71812176c8218d35196539fe5088ba11b02295c7008ccf148a34d46c38b991d363a945e08d37125e39fc73e8ceb15e63db470a8bb0996728246594f29982a2cc47368f291b6230c45ce8a0f1cc532d62ed8c0915ae291420c886120861b3c1bc8ca5196a32ec1748cb1151e3e247028e5b1e2f391c6948bb719870cbc64d4e0595ae176c6049043194a113443086cf196a0de426e841905b640bc70283b7096a326c6618d689b0328846c050239bc6408c00686c119463c5a6c0cd811b75390e3058e429b0336047e08c889b0336046c18fc91e9a31246148c051b02360c7e48f4d1892315466985a705022dfc5e28e2d208a3bec50f857f1f093016666842d180a0a045bf8ff9033e35d2602cad9180a2bac78d8d711bc6003464b8ca3196240247c44e2d978a334c2d38f1b208a38b477d8a1f188612d45ca8de9010635a26c0cd831f923d3466985a7180a2b645a78cbf1b0e29346c08c351f92334c2d38d83180a2b645a78cbf1b0e3d346248aeb1a0a37d45bf864b19ea3cec6f1800d0d8227845ed8b8d1be2355c5fa8f9c9a0b3f2466985a71b06301456c8b4f1e9a312478d8d051b3638b43258cb1160a3cea6c0cccd085a36045068267184a372a6c0ccd30b4e301456c8b4f1e9a31245758f1b1b363cec64e8de3001a1b0464b8ca3153232c46c08f171f113bee6cd8efb184e3bda6faca4d19a6169c68b8cbd1b4e37d475d869e960b3bdc3498d089e9b2c147a64e2d95fa38b2582cf5b05022dfa7adcbc51c0d3d3662a8cd30b4e301456c8b4f197e361c5268f4d17523d6c5828cd30b4e301456c8b4f197e361c5268f4d178a2dfc5dc8f5b184e2bac3258c9d1dee3d0c5f285e71a1232c2582cccd160a28347fb826714052c165268f4d17723d6c56c8c0515d6334c2d38f1b0336079c39a8a1f193a28247a18b05174a36fc0068c971a32290461d8335194632c47208f889407287c5018dbe9def2b646028c9d19363d0c00686c113c23bdc6d68b8d18b6355c7478aa31a51333e6678b9a957b287455e4cb3999e3c146594cfd9966333c67e4d719ae2333c7374a7599662d4c53a81d914ed403e8078d709e773cec6594d6f99b635ba78eccb3199e3c72700cccf1c0232ca682cd0513e53d7e7af8cb29f6728747d94f6d943a3db26d8cd051b613c6e6678f1a99a7333c6694cdd99ba35c268ccd051a3133366678ccc943f287c50e8ff09937326c6594f67943a3d9a64ecc9d19653d8e6678d7119a6169c68b8cdc9f9336ec7e48d831ec63f046444f63999e301456c8cd30b4e2d3c7b18a189dd334141e986e318ba34645a48ec89b83333c50e8a1f199a2b647a18281184a37045bf8ee919713d8e6678c491ec6404c5f08ccd200e3c9c6028ad915d62aa476f8cf719623d0c7c48b2d207d3c9e78d82811ff22dfa809cf631892404c76f8cb11f123c9c6845007999e401c76f8ed6a00f3c6c8038d0515b2301481a8be3169e2bac57e8aff182a346c55a8e95165e341c5cf8e991f12339c71b8f1518c2310c36f8c631b61401e0cf8d689daf067c6b44edf97c6301456c8b4f15d630545988ab51a353d8e6248f631dbe310476b9007199e2f8c6028ad9169e2bac6098d1b156a2ccc78d82811ff22dfa803cc8919d2401c6304edf999e287450f8d051ec6312456c8c05206a2f8c62a8cd30b4e2d3c65f8aeb1b0e3b7c5bf8d53152e36c268dc6cf2096346a76bcccf180a2b645758ed718d200345848d01192e3dcc78d8ff916fd2f866028ad915d62f8463d8aa919ee3b5a7b1cf63033e35d27b1cccf18922b646028cd30b4e2d3c8098f63187a33345878d751a2e32f44818c5e9f933f246dd8fc119113f266c18dbb199e2b6466985a7180a2d3c7e48a18a09b2b647e78177209a1b046688f149eff3dfc78a8b0314c5413650f8a1d1e4a41342bc812f1d363b7c55e4da9999e19bc78d8da9090a405259bcb371676)))) (q (q (ReplayFast.packedGroup 6 0x32648008e2e9ef3044c7394fc399a636046038c871a9a3d8c73e8c530b4e29147e18f7919a6321c6a68c091546314c52283ff1d4623b45058e2095472a8c5924f7999362fec5518b2507fe3d447518113020a282c80b8f79150e2e92551cf1b1552314c7e18a4515ae2f8c66985a7193609a478f8b7f1ab61b3c1bc8c57197630947518c2d18b63a3c5518d8d1a522d2c74c8c0d168a35ea603ce7d180e31fc792879b0bb6090c6c08d351c022cdc5aa8a8d1516314c66985a719ea3f0c64d8bfb183a1b3c1bc8c6d1d22315c761832f076e36247c68e1b1f4e3b146738cc117e62c746278bed17d632dc5a38e970f62255c4778e0d1585301e5468a8b1cfa314c6c08cd30b4e3c6c6038f9304861e6c5648e011f86326c60e86cf1a0231e474882f3002612b46e94f939f262c42603ccd30b4e345c66e4f258bb6360469a8e01134a2a345458c5319a6169c7e18f251936301c4648db50cd61b3c1bc8d011d22315c76187f308320cbc7dd901f1c362d2458e8fb49f1b2d245a68e1a9a6b380469a824315c230245468a8b0bb61e6c7c686cf06f23a4465d8c5719a6169c6298fc319360cbc1db8d291c3636246e38b4919ce3e2467490031e2a31740828d63148a091c7a74d359a6a38026c4cdc31a3226945088ba11796298452287251d8a045c666872b1b12375c1e9887b14ba3aec7a48e7b175617dc7414d3595162a3460490430d9e3a4468087f306f2315c2ed8c5319a6169c69a88c909ae3d4c7e18c9a9a6b26946298d349ea70cbc70d88b3203d34d666985a71a2e32f469a8f529b8f1c443c68e98a087176c56b89a520862c3c6664c7f99a6169c68b8cdc9ba731fc6e94f93934a314c6698d810b4e38047c98c49012a218447a8dc714da345c57c8cbd0d9e36d46cf4dc799ce33946128dc69f27314c6c08cd31c023f0c56b8f1b151a2a2c2d38f930d9e3a4420c8ad71f260de465d8c57194a1b3c60485db134a326c19783b71a523d947948e969b3f32cc7a9cf531b0d39f673e8f631b3e27fc6dd8cd31b02321c6a68aef14da2f04624886111ea07746668d2b19d2294c530872b1baa2a2478e4bc199a62bbc6c08c871a9a2f0466985a714da33a46048f730d9e0de46808c570d9a2ffc68086cd19a6169c60a8df11f5624bc1238b7f05ea2b6c78a4fab948a33ac7d58c9b182231725ffce97184a29146758fab19362ffc62e4f739ee632a44978b7e97832f045bf8f731a021b347cb8db1184a2bca4ffcd9f19a6360473e8c871a9a3d8c6448a6d16aa27fc47a81dd15f21b3c6128ca91a5527fe66985a713fe326c6128cea978324bc5e04f1d83b22c02577ccd31b02321c6a68aef1892218447a81dd199a3394673872b1e3a294c6654aef95de32f466985a71a2d2bbe5708c1f19a636046438d4d15de24bc5bf82470be63dfa577caef19a6169c6758c9b189a30241348fd30d9e0de46808fcf0d9a38cc5228c2313f62dd46168af31d7a36c45f68d750dbe37c2719cb7f1f2e2bcc6d84aef99ce334c2d38d81190e35346758c9b1fa632941748aef16462c847194aef99a6169c6c08c871a9a33ac64d8cf515de3f4c68086cd06f2315c65286cf1e7234b47cb8e971f4a2ffc74c4aef96fe2f065108a4517822bbc66f8ca11ff2363c75585c2995333a45228cd30b4e33ac7d58c9b18ba09a46548d5b03b22bbc5bf4dc79e3a29147d58ea31b8e31626cfccd31b0239f46438d4d1ec62c946cf8b55166e352c65b8ce707fe29ea6a5ccd30b4e367c68b8b551b0239f47b18b8518aa334c2d38d17197a352c5aa8d81190e35345928a511e362b5c67e8fd3194a0ba41ff8a7b19ce2cb47198e7105222d6c7be4a7b94a23eac7bc8a7b14162d4c53a8a5f1ea23a8c0898ba49f5704144038ea29b3f39f46cf8f62964b315466985a71b0e32fc5928faa9b3f31546698d81190e35342d38d9f153a21846668f6d1a2e32f254ecc5519a6321c6a685a7153a29b468b8cbd157a33f47b68dc5199a30ec0be88e5021634648138d2b1f1213f43d08f15096a2dac76481b0953b334c2d38d171709367e62a8cd31b02169c6448a6d1a2e32f467e89ff11ea26e46b34a0d98aa334c2d38a11141a367c54e4b8598aa334c6438d4d197a2af467e8f6d199a3f4c65282e907fe368c68c8b85141a29840be9020970b339c2fe80631c6937165068a451a6a0ffc6e28a1e9edb2af459f8d35143d39de19a8fd693ff2b5c78d8c0917c63f4c36783791a02315c36689ff1d2e1e845ff8e7693ff3f3c60a8b3118222ad46068e9899fb334c2d38cfd15793c764038f1c9cef39dc74c4e7d9cfa27fc6c08f6d134a2b2478d8a8b151a3e343678e911c022e1450d8adb095a35a273ecb5519112b6e57e8d0895933e3463c801315162a343678e9106f2090c2ed8ac893ff27fc6c08adb1cfa3a9478d8a8b151a31247ca86cf1d223f344d28cd30b4e34ec73f49ff96aa3222792cd811c023c9469a8d869d4b2a2c5468c491f2a1b3c7488d010d9a0de465d8ca5134a334c2d38cf51d4a106417485db15ae27fc5478cb11f1238047028e5b203634a47e18cc29d4b33347528f971b622e741b78a0f1cc53a967008a45199e3ca46598cb11b0e2e6474d8a0f1d4a34dc5894adb95b63f346dd8cd30b4e28645dd8cd30b4e2ca46c084d70832334c2d38d171c0233745228ad70bb6) (q (ReplayFast.packedGroup 6 0x2bac6008adf16fe2e3c7ec8d01001a3f1c4818e99179a2cbc60c8ce29fc336046128fe09f6f3edc55a8e8f1686299c44f8f60a01b2c948068b7e966334246584afd9a8e31546698f1b190e35345758adf15fa2bfc5988fd71a8e31546698c871a9a31dc5928d2b18aa334c6438d4d18ee3c6c0118b3115fe314c2d38d17197a28845758c0115be2f8c6c0904d15fa3422826d04d1dc63bac4c786cf06f2340465290311cd63edc55a8b7d18ae1fcc78a8e5f1d1e2fb46d88b49169a2ab45338e23133635bc64d4d2b948e34ac7b5900d143d34ae0118aff15fa334c2d38d17197a2b7c5c786cf191e34aa7ebcccd1fae314c6c0895d16a22c941408b7f1792101c70b8baf184a35427ebcf551d9a3c547eb8f551d9a3c546c08b7715fe2bf478d8aeb18022b7c66985a71ed62dfc2bc8cbf1f1640cc6d88bdf16c62bfc57e8be3155e2fdc736834b1a553e2e7c58b69154a2a8456a8e5d1a552dde592828116fe020c7444fd7943e3f5c5928aa91a560d2c6478e5d0cb615dc5bb8ad49faf1ff43858fd696a32d446c04f6b9b02331c7b54f5595fa342263bcf1b0c16008c5988aff18022b7c2618aa90cde3cfc3678c771d1a40c47358b7d1eaa1b526a3ccd3190e35346a38ccd1bb232c47e28f8918d234246584c6998022b7c1388c691e7a36946ae4f3d91ce3cf27e2cccd1bb232c478d8aeb18022b7c5f18d8118a231347e28a3f0d9e3404652800d02de3f1c7a18d950a022c0c74c8b331d262aa460d8b24947f37646588d8112ba292462a8cd30b4e2b7c6008b4f197e3c6c6288a3f1b0237646588cd30b4e2b7c6008b4f197e322c4ae83351721322e6458d86947f287c60d8d87155228fc6018a41193e067c6b44a3f99a6169c6f18281033e309464d8b7f147e35a2601ccd30b4e2bac6008adf17c63604360836b18062ad44738bed1ab63d7c5bf8bbd080e0da45c98e189837257419a8b90991736041408c2516fe3a265ca8e889723322c5c84fc595be30045a78f1b15d62f8c62a8d5d1a122c0c7e28c691a023a640068b331e862ad42808c1b1d2636c450a8aa9164a40cc19a8d4f143d37666c08cd30b4e2bf457f9035193637646c08bbd15fa315466985a715be30045a78cbf1a12309473b8c251b0235ac6c3828116fe2e546f44e77943e39dc6c38281033e2dfc51f8f149bb337641a58d2a9bb33c6c5988aff15fa2b7c6008b4f15d62f8c6288d5d156a2df460c8dd91a7234aa6aecc0115be1b3c3608d5ca06b2bac6008adf1bc62c3481a4d4799a6321c6a68adf18022d3c2d38d17197a288478d8d471e36300456f80231b522bfc78d86cf1a023294735800d1f8e397a6d4cf3f1dd619bc7814d479962410464d8d471962334c6438d4d15be30045a78f1b15d62f8c6c08d091606063c4738bdd18d21b3c6808c791d321fcc0068b331e863edc55a8da91cae2d9460d8ee3155a240c6d8898f1c1635a44cd885d1add351e7c48b2d151e153c174903f1a8d35be6b789fd17a141066f18269208200326eaca6114921cac4ae8dd49cbb059c0458e5ca08730048214f759c023dd46298cd30b4e345c6678c25197a33747d48d011536283c6664f759eea334c2d38d171c02333c65e8cdd15b233346128a0e96a325745a84a0f934a283c5cc8a57174236047348e89150a40cc5238d6b19aa39ca542d0371b0e2a142bc8e9a9d132f246f44ad98bb6300456c8f1b151a2a2c26e8a9b0d9e0de46808ca51d1231dc7468e91197600340bb841919a234a4563902f1d3a351461b8b310c16008c5be8e6b1eaa397c0fe8b4b159d3dd661289a51b02334c2d38d171c02333c66e8fa90bb634047ba8a9b199a398c4d28d6b1fc23eca731ce63148e3ecc5cc8bc91bd1398e4d28d811cc62ea45e48fb3141240cc66a8e211cd2414c3d68ba49cc736044d28ba114ae2e645078e631cd20dbc6f48fb319aa39ce71090530f5a39ca6f4c4071bd136066c08d6d18a639f45df8a4b1e9202947d14d819b0238026b6cc5519a639f46c08c871a9a35b473c8cd31cfa36046438d4d1426292c5168a11177e30d46dd8fe7179632440898e7b03b23d226ddcbbf1c0d284e5098ccc9adb35b450f4e7998aa39f46698d81190e353473c8dbb205639f46698d81190e35347dc8b7f1e36292c5df8a2d1852295c7bc8c0b199a35c452c8eb1185631247d180a517b235d417a8ebb1402297273ccd6d143d29765ec8d751912297473c8f671dce2ed453f8df118c235f42964ebb94962efc7d180a51d763d227bcd02b18aa39f46698d81190e353452b8f79186a283c7218fb916fe3f9c5258a2d1e362efc648901b14bd390e5df8e069ef335b450f4a5f9cf63d2452f8f789f73292c5df8fb9125e02947a3501b977e3ac480d8ccd1c8632c2815c9a52056284c7cc8c071cfa3f345df8fe71c0d3f365df8c9103b239ee52e8fcd1cf53e666038f991cf940ae73e8c0714ae40ac51089a51732283c7328c251aa940ae73e8c0714962efc7a480a51f453aee75d902b15023cb26aaca4b177e28b46aa8f471cd2044c5418e731e6a39ea732cbbf192207647324c079b02380273ecd811cfa301c7e18a5119a6321c6a68c531e3d29467e18c5519a636046038c871a9a39f46298a57164a283452883ff1ea22e9c7518dc5202e00747bc4f1f9e3e2dfc5228c250be63d447518ba9020a) (ReplayFast.packedGroup 5 0x30945638ccd09ba3a7468c8da31b862a147c48b9520023c527d4cfa91a02410a7b1cc871ec635346a38da71eaa32c46288acd18a6300456f866f1e7e19bc6e18d091a32063c58c83e510fe1b3c6528e87089a33fc6dc8cf5029a303a79fcf89205a153c22e8f3f194a298c1748b23164236da566cccd159a3e248168c8898a33d546588c5519a6169c68b8cbd1b4e2bac6008adf17c636046288b25167e291c6668ecd1f1235a4816854f1c8a263c7758a630d9e34046528b211f9e3a626a3ccd3190e35346a38afd1962375457e8cb11a8e334c2d38d17197a288478d8c871a9a2bac56f8be3164e2bf46588d4718a63c6c6698c871a9a2bac6008adf17c629248068aa91a12239c5ee8fdf0d9e027c19e83ad1a323a4c6b486e3148218c46eb500d94922bf46a38c5318aa334c6438d4d15d6300456f8be31b023144592900d16622c0c5ee86cf206233546b4500d943e40342bc898f16622c0c0c788e717ba1b3c1bc8d01194a40c43f98d690d223edc5208dd71dd233a46444b279f1240b4596854f028a298c5938b231b6e0ba46528bd51da63bac5548f029bab33346ea8c5316a22c947f0828116fd37567c4902d19113a663f98fb69eab369c7aa8be315be30046d38e990d9e314c6c08dd5148e333458b8b249eab3b347aa8f1514fa3fe41408b7e94fb31545928a7d19a6169c68b8cbd1b4e008c57f8aeb18022b7c5f18b2f184a2832597cecd1eaa3c5472285791dd61b3c4b48c8f165e406253ecb3f19992c5e0118b169d332bfc5758d811f9e40c45978e9914fa35d46898e7a948f291c6298d8114c205f46eb83d3194e344c73d4da79b4e33345668c691b4e33345668c5519a6169c6668b3f164a2bac6008adf19ea40d464d8bbd06962c347c48dc11e152ef66c08bbd206a2bac6008be318aa0a046ae8b7f1ed231f42038a1f06d22e5c70c8ed91b6131a66588f8918d2342259fcb3f161e287a566cd811baa1a6c2f08e7a9b4f300456f8d8118a2369c566866f1e8619bc56f8c01169e2bac5f18aff00463cfc367819f165e37447878e989e8732c47c4854f08ba3cfc6808ca5001a0ba47a187891c692b366d38b25159a008c62a8cd30b4e345c65e8cf51aba41047b58f87143d2b366588f890a9e2bac56f8be319ea35746348f371f3a3a5a6d3ccd30b4e345c65e8da7196229245308c0115be36046288cf5159a34245ee8d01001a3d0c6128485141a067c6b48ff310ba176468c8dd707ca312a506ca49164a28340be8dca9b4f008c57f8a4915be30045a78aeb17c633d46ae90411b4e19bc79f8d01001a3f1c74c8b2f965e306455a5041a0823da4746802315fe))) (q (q (ReplayFast.packedGroup 4 0x3d8c7958c8d9f1232327b1cf63142e334c2d38d1719b92c0600f81871601285e50b8a8f15c2307c6c08ced17863d4407c8487003e2c0462c8ce71efe29145f18cd30b4e345c65e8d2d16fe24bc7a38ceb185a326c5fd82691fa61b3c1bc8c791f9e315c65d8ebd18b62fb45f38e8f156a36345958cae9fa732dc7e94f51948a36045e18c251ea1285e5478a171b0233b478d8cf101f2007c5808c5919ce31ac6724cf1948a36045e18c251ea12a3e6c08a8f164a33c4676801f16023222547ca17134a2a3c6c08ced1e362b5c6748a451b022f0c07c8c251ea133a66748c53090e007c5808c5919ce3dfc6528db5199e33346178d811966361c74d892f1d1132963ec8b2d0d9e32941748abf1ce238e458a8e9699d329146c08bc3184a3d42547cd8119da30bc62a8cd30b4e2a3c50b8ce8951f2c946788c5301f2007c5808ce70a9e2a3c68b8b84951f153c6178f1b15ae2a3c1748ca51f023f4c5bf8cfd0b6a2e1c65e4cf199e2360250bcd81142e3222674cd8119da3c6c2ed8ce901f2121c00f8b0119ce3dfc596854f18a6320a674ca451b022f0c6128f5096032c046744f75a05a32227b1ccd31ec638047ba8cd30b4e345c6678cbd19ba3ea46298adf17c62bac4d28a8d151633d481b85db20861b3c1bc8f371d223e748188c8f161e) (ReplayFast.packedGroup 3 0xa045bf4e019ec636046de8ccd1c0231047ba845d15d204bc6b28d5f194635245698db29a2f3d8c6c08b251c0232340558cd30b4e3d8c68b8cbd1eb604bc1408f8e964b2c947958a4316592c965928f63149a36045e38c551f42287c5048ed10e6a30947104a439c02334c2d38f631b02290c5738aeb1b7a33345468a8b185233d4644902d1da2366c6ff900f184e32745fc8de3001a1b044f08ca31d2236b41db8e1b1f4e289c5f48d0718413106620873d101e359a596cf2b1e363d8c6c08dbd199a05145968add1852334c2d38e01191240b47038c491a660ba4690cd211bc6403a703cf631b022f1c7034f2b9b02)) (q (ReplayFast.packedGroup 2 0x2c947008d16990f321c6a68c55199a287c7b1904505022dfa666cd811ec6333478d8c8c999b36f46664f1b9ec63c6c6208f75189a2b946148cd30b4e3e148078de3025e003436090231532341c6974f1b99a6169c78d8f6315ca30a47ad8c491eea402469082e8991b3d6c7b18d81015632327adcf631eb6) (ReplayFast.packedGroup 1 0xa231b02334c7b18b0119113d8e7b18cd31496360467d80a51da1334e6698b25190e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000000000000040080060000000000000450000000040400800420000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000000000000040080060000000000000450000000040400800420000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have b14 : plus l z d 14 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 14 = true ↔ _s 13 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 13 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j13.mpr trivial)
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
    exact eq.mpr (j8.mpr trivial)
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
  have b50 : plus l z d 50 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 50 = true ↔ _s 49 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 49 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j12.mp) (eq.mp a))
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
    exact eq.mpr (j10.mpr trivial)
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
    exact Bool.eq_false_iff.mpr (fun a => (j6.mp) (eq.mp a))
  have b121 : plus l z d 121 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 121 = true ↔ _s 56 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 56 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j9.mp) (eq.mp a))
  exact peel_all [8,29,34,47,58,66,100,102,106,161,162,175,186,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b14,b17,b23,b29,b33,b50,b51,b53,b80,b81,b87,b93,b121]) rfl
