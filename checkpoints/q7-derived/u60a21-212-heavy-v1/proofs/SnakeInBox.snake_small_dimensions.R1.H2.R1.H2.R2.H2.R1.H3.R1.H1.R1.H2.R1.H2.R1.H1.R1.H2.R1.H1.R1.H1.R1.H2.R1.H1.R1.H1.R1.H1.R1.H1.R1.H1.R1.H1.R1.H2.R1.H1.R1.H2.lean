import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 131403384938543)) (leaf 57645927)) (.fork (leaf 732911281978543932467369525284) (leaf 138005152948451))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 66524279119897)) (leaf 4571537)) (.fork (leaf 1228113899115946189564484649072) (leaf 4505987)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 4538831)) (leaf 45631544647683)) (.fork (leaf 50601672770) (leaf 451160662759))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 56924943)) (leaf 54335955)) (.fork (leaf 473846227747) (leaf 100617327796375))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 107212249784323)) (leaf 57088803)) (.fork (leaf 141304358985951) (leaf 140200551833775))) (.fork (.fork (.fork (leaf 4374829) (leaf 4276569)) (leaf 106114751766697)) (.fork (leaf 55073325) (leaf 62127843434569)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 72018481422339)) (leaf 127005875314855)) (.fork (leaf 1005271995260933923337441165334) (leaf 53188935))) (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 117110136316053)) (.fork (leaf 767577834835439090877182820374) (leaf 51132727140421))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(monoC true 9 5 (by decide))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 75] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 48932092846089)) (leaf 1247920940039705215139034103928)) (.fork (leaf 822053845287203943693542834188) (leaf 70927023825007))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 125909316690019)) (leaf 53331750412365)) (.fork (leaf 458543538941) (leaf 432904823479)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 40134926082057)) (leaf 436126442177)) (.fork (leaf 68727060930605) (leaf 817101480593356630685620125706))) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 38655893521)) (.fork (leaf 69826572574767) (leaf 85214097530899))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 767577834835439091427274276902)) (leaf 4407783)) (.fork (leaf 1134023806189555049689116655690) (leaf 44025258081))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 70926889590881)) (leaf 4268551)) (.fork (leaf 593) (leaf 123709622395033)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 1208304440598833875863278780520)) (leaf 4596271)) (.fork (leaf 464449839883) (leaf 66527500509225))) (.fork (.fork (leaf 31339772813353) (leaf 1010224360840251973481186525208)) (.fork (leaf 58186665) (leaf 26))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [4, 28, 44] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 62127843434573)) (leaf 4587977)) (.fork (leaf 51407077454) (leaf 4473289))) (.fork (.fork (.fork (leaf 455724622579) (leaf 99509896421429)) (leaf 70926889394241)) (.fork (leaf 62127843385361) (leaf 58384719)))) (.fork (.fork (.fork (.fork (leaf 141303956250857) (leaf 136904835915945)) (leaf 4522491)) (.fork (leaf 53008689) (leaf 1228113899115955198964373520496))) (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 140204577906811)) (leaf 4522391)) (.fork (leaf 437603017411) (leaf 128107668971721))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 4227369)) (leaf 53331750412361)) (.fork (leaf 53795217) (leaf 131403384971311))) (.fork (.fork (.fork (leaf 435992208065) (leaf 4260113)) (leaf 46440415236)) (.fork (leaf 140204713140347) (leaf 43433863553039)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 5021876)) (leaf 101717107974313)) (.fork (leaf 22541129293829) (leaf 123709890896033))) (.fork (.fork (leaf 4424109) (leaf 66526963769417)) (.fork (leaf 68726792233005) (leaf 133605898084451))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [104, 108, 116] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 104, 80] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 140202833862863)) (leaf 124808194449539)) (.fork (leaf 106115691372719) (leaf 4243789))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 135805726941411)) (leaf 455590388467)) (.fork (leaf 4522457) (leaf 85218258280459)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 64328745918563)) (leaf 4358529)) (.fork (leaf 58022805) (leaf 4243757))) (.fork (.fork (leaf 55531042021381) (leaf 48185458718)) (.fork (leaf 134705007239381) (leaf 926053502751125314043747418166))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 4292891)) (leaf 53332555767885)) (.fork (leaf 1247920940039705221736103870584) (leaf 44535388872717))) (.fork (.fork (.fork (leaf 476933612333) (leaf 33538661785629)) (leaf 57269049)) (.fork (leaf 85214231748619) (leaf 4309289)))) (.fork (.fork (.fork (.fork (leaf 467537224469) (leaf 53331750412305)) (leaf 55056939)) (.fork (leaf 70927023825015) (leaf 827006209981051255601953849358))) (.fork (.fork (leaf 123709622493337) (leaf 4522493)) (.fork (leaf 457066963705) (leaf 134702859460661))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 122] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 51, 43, 27, 123] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 88520954912905)) (leaf 569)) (.fork (leaf 58384665) (leaf 4555265))) (.fork (.fork (.fork (leaf 4538837) (leaf 123705863938201)) (leaf 4424093)) (.fork (leaf 4538777) (leaf 54893079)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 96211495673871)) (leaf 4276521)) (.fork (leaf 14844279480323) (leaf 4456873))) (.fork (.fork (.fork (leaf 123708011454609) (leaf 55531042086981)) (leaf 96218744414255)) (.fork (leaf 69827243729007) (leaf 53385567))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 87421577420827)) (leaf 56171187)) (.fork (leaf 457201197817) (leaf 62128917192721))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 1129071441495734758279226654792)) (leaf 87421577486363)) (.fork (leaf 58384761) (leaf 945862961526514563876414799934)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 117110136348821)) (leaf 70927023743073)) (.fork (leaf 128106594902153) (leaf 141304224751857))) (.fork (.fork (leaf 136901614280873) (leaf 5021748)) (.fork (leaf 132507192074449) (leaf 47830836387863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(endC h 11 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57729259986953) (leaf 55630449)) (leaf 140204578857083)) (.fork (leaf 4210971) (leaf 42414448713))) (.fork (.fork (.fork (leaf 132506789224649) (leaf 130304812884013)) (leaf 846815668756404478836625424406)) (.fork (leaf 53959077) (leaf 131404458745903)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 4563499)) (leaf 469282267927)) (.fork (leaf 45636067449) (leaf 4456929))) (.fork (.fork (leaf 47832447049751) (leaf 51132458688525)) (.fork (leaf 80814775779332) (leaf 70925010280481))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 469148033815)) (leaf 439079592649)) (.fork (leaf 64328477483107) (leaf 18143619719177))) (.fork (.fork (.fork (leaf 54352341) (leaf 458677773053)) (leaf 767577834835439091427274276886)) (.fork (leaf 121506572230797) (leaf 29139004497941)))) (.fork (.fork (.fork (.fork (leaf 123709890928797) (leaf 46173003905)) (leaf 1109271653573455062324326301760)) (.fork (leaf 58384693) (leaf 4473271))) (.fork (.fork (leaf 22541129293831) (leaf 123709890961617)) (.fork (leaf 62129453998121) (leaf 50064736314))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 52, 4] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 116, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 64, 16] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(incC true 18 37 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 4489645)) (leaf 54876693)) (.fork (leaf 623) (leaf 133606032564323))) (.fork (.fork (.fork (leaf 4506097) (leaf 140203907735783)) (leaf 136901614280857)) (.fork (leaf 96218744217647) (leaf 452637237995)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 85221748859011)) (leaf 663578176264681548157429039108)) (.fork (leaf 131403384741935) (leaf 136904298930389))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 58384767)) (leaf 136905641074869)) (.fork (leaf 106114751783085) (leaf 53331750363153))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 4292989)) (leaf 4587989)) (.fork (leaf 57662313) (leaf 136904835899593))) (.fork (.fork (.fork (leaf 57285435) (leaf 7129)) (leaf 4301323)) (.fork (leaf 55530505150469) (leaf 4555249)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 53332287234073)) (leaf 926053502972486242928262037558)) (.fork (leaf 4432411) (leaf 1242968575345848894931856703606))) (.fork (.fork (leaf 69827243728991) (leaf 698225385127853240133640929290)) (.fork (leaf 5014110) (leaf 51133264076869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 6 [5, 8, 2, 14, 38, 70] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(limitC h true)⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 51, 43, 27, 123] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 97318390276241)) (leaf 53332690001951)) (.fork (leaf 44535388905489) (leaf 136903762043081))) (.fork (.fork (.fork (leaf 4358521) (leaf 437468783299)) (leaf 53582199)) (.fork (leaf 4424129) (leaf 4292961)))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 137996964618331)) (leaf 1188499817268446144018875940960)) (.fork (leaf 4211071) (leaf 55417431))) (.fork (.fork (leaf 40132468775) (leaf 58384727)) (.fork (leaf 24740152582149) (leaf 39058595863))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 673482905652448238364382052364)) (leaf 136904835801289)) (.fork (leaf 4276565) (leaf 4243813))) (.fork (.fork (.fork (leaf 4571543) (leaf 473711993635)) (leaf 4243739)) (.fork (leaf 101716973658265) (leaf 4555259)))) (.fork (.fork (.fork (.fork (leaf 460020114175) (leaf 66528037642313)) (leaf 250)) (.fork (leaf 631) (leaf 22541666230281))) (.fork (.fork (leaf 56548065) (leaf 43085619283)) (.fork (leaf 29140078370853) (leaf 52642485))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(endC h 42 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 5 (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 70926621089889)) (leaf 4407731)) (.fork (leaf 4276601) (leaf 40133315338245))) (.fork (.fork (.fork (leaf 4506029) (leaf 69827109511223)) (leaf 18144022437905)) (.fork (leaf 141303956250817) (leaf 47782756376)))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 127005338443943)) (leaf 46843117578)) (.fork (leaf 134706081079523) (leaf 139105066262651))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 4489665)) (leaf 62128917192781)) (.fork (leaf 139105067245805) (leaf 4440541))))) (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 4211019)) (leaf 66526426865737)) (.fork (leaf 132506789404841) (leaf 1188499817268455153417690808416))) (.fork (.fork (.fork (leaf 51809779796) (leaf 99517815234611)) (leaf 136903762026697)) (.fork (leaf 4497955) (leaf 4465183)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 138005018534011)) (leaf 105015105904687)) (.fork (leaf 641) (leaf 822053845287203942044074016780))) (.fork (.fork (leaf 747749031476021552104815771662) (leaf 14844413698051)) (.fork (leaf 4309361) (leaf 88521223397525))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 122] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 66528037642341)) (leaf 98)) (.fork (leaf 141304224751841) (leaf 128108608643239))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 137997098901595)) (leaf 473980461859)) (.fork (leaf 70925010214945) (leaf 911196409186092210184164016176)))) (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 577)) (leaf 822024830477183337389646970892)) (.fork (leaf 56187573) (leaf 463107498759))) (.fork (.fork (leaf 95111044505613) (leaf 1168690358751333830316596461656)) (.fork (leaf 56531679) (leaf 55974555))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 67627817787491)) (leaf 639)) (.fork (leaf 464852542219) (leaf 926053502972490749277473914934))) (.fork (.fork (.fork (leaf 4456857) (leaf 48933166964745)) (leaf 55433817)) (.fork (leaf 4342047) (leaf 4424137)))) (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 106115557138605)) (leaf 56892171)) (.fork (leaf 4358441) (leaf 132506789404873))) (.fork (.fork (leaf 53565813) (leaf 4342113)) (.fork (leaf 141304358985975) (leaf 139105067032699))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [40, 64, 16] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(monoC true 18 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63, 51, 27, 123] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 44, 4] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 57990033)) (leaf 464718308107)) (.fork (leaf 42334217707533) (leaf 46732801155093))) (.fork (.fork (.fork (leaf 42817151055) (leaf 18144022454287)) (leaf 132506789159081)) (.fork (leaf 58399683) (leaf 124808731320451)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 70925010313249)) (leaf 4358525)) (.fork (leaf 4571549) (leaf 13745036271623))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 4555257)) (leaf 43488321625)) (.fork (leaf 4342093) (leaf 1188499817268455151218130681952))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 72019286745091)) (leaf 58006419)) (.fork (leaf 136905641205941) (leaf 70926889590897))) (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 123709085573321)) (leaf 54680061)) (.fork (leaf 47830836371463) (leaf 42951385169)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 4260209)) (leaf 111610833232003)) (.fork (leaf 99509359501333) (leaf 4456911))) (.fork (.fork (leaf 96210421899303) (leaf 26941189365777)) (.fork (leaf 1010224360840251973481320841240) (leaf 451026428647))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 64, 16] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 3, 43] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 4489713)) (leaf 55253571)) (.fork (leaf 42686259806) (leaf 141303956119745))) (.fork (.fork (.fork (leaf 54696447) (leaf 633)) (leaf 5218380)) (.fork (leaf 88521223397517) (leaf 1208304440340565946931072008296)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 990414902064898750246649167888)) (leaf 461765157637)) (.fork (leaf 4489725) (leaf 51272843340))) (.fork (.fork (leaf 4538769) (leaf 4276563)) (.fork (leaf 1119166712108040132263515553860) (leaf 99517816152117))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 4424089)) (leaf 136904298930377)) (.fork (leaf 58384725) (leaf 466194883345))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 53975463)) (leaf 851768033450220264447797690392)) (.fork (leaf 136905372803273) (leaf 58384687)))) (.fork (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 58039191)) (leaf 4456953)) (.fork (leaf 95117218521101) (leaf 123708011454621))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 57731139051561)) (.fork (leaf 645) (leaf 40266702889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (dblC h 37 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 82, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(endC h 22 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309349) (leaf 45099130993)) (leaf 4497955)) (.fork (leaf 4243837) (leaf 4440451))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 22541666164741)) (leaf 53332287332425)) (.fork (leaf 114912857825423) (leaf 4211027)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 1124114240803434059977488121926)) (leaf 58384685)) (.fork (leaf 53332689936415) (leaf 437737251523))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 4456849)) (leaf 15976151900248694787)) (.fork (leaf 635) (leaf 53332555735117))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 46574649350)) (leaf 443509318355)) (.fork (leaf 647) (leaf 478410187567))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 87421711769627)) (leaf 14844816416771)) (.fork (leaf 4555177) (leaf 53689057392)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 4440501)) (leaf 136905372803301)) (.fork (leaf 4588017) (leaf 56335047))) (.fork (.fork (leaf 44964896879) (leaf 467805692693)) (.fork (leaf 66526426767385) (leaf 881482221023039860632889884708))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [71, 72, 103, 104] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 67, 35] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(incC true 4 8 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 5218508)) (leaf 4440531)) (.fork (leaf 1010214688548219814063071363096) (leaf 53401953))) (.fork (.fork (.fork (leaf 4243787) (leaf 1158785629363652716749034913876)) (leaf 4473301)) (.fork (leaf 583) (leaf 26941189365801)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 4325653)) (leaf 141304224555201)) (.fork (leaf 1143928535577249675705230868558) (leaf 4260217))) (.fork (.fork (leaf 4391269) (leaf 1109271653573446052925511303232)) (.fork (leaf 114912858284177) (leaf 95118293082253))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 141304224686305)) (leaf 40134925950983)) (.fork (leaf 990414902064898750246514917392) (leaf 39192829977))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 871577492225609516479219892256)) (leaf 4391281)) (.fork (leaf 4432411) (leaf 127008962797667)))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 443777786579)) (leaf 42336097181701)) (.fork (leaf 4588027) (leaf 29140078338053))) (.fork (.fork (leaf 67626206978075) (leaf 475322802985)) (.fork (leaf 136905372803303) (leaf 4588003))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (dblC h 37 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 1257824460501553204927940493436)) (leaf 137997233119347)) (.fork (leaf 53205321) (leaf 58384695))) (.fork (.fork (.fork (leaf 40133852209159) (leaf 464584073995)) (leaf 671)) (.fork (leaf 70926621089897) (leaf 69825498701903)))) (.fork (.fork (.fork (.fork (leaf 123709890961569) (leaf 139104664461493)) (leaf 4210999)) (.fork (leaf 141304358969569) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 122) (leaf 40134926016521)) (.fork (leaf 80823433846787) (leaf 7147429601283))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 42334217674757)) (leaf 127008023060679)) (.fork (leaf 575) (leaf 106115288703145))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 53332287348761)) (leaf 65426915254343)) (.fork (leaf 101716973494325) (leaf 132504104607917)))) (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 62125695688749)) (leaf 861672762837928402911926845468)) (.fork (leaf 4506093) (leaf 476665144109))) (.fork (.fork (leaf 135805190037703) (leaf 57730333745161)) (.fork (leaf 53331750395977) (leaf 1049828770395719859609753681960))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 2 (by decide)),(endC h 26 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [44, 35, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 3 (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [44, 52, 4] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 1267728283084220674327277469824)) (leaf 911196408632676376074215096368)) (.fork (leaf 100617059377319) (leaf 56498907))) (.fork (.fork (.fork (leaf 58384681) (leaf 4292941)) (leaf 470758843163)) (.fork (leaf 48856629288) (leaf 34638307647519)))) (.fork (.fork (.fork (.fork (leaf 40133852209157) (leaf 1049843277800703140339202981928)) (leaf 931005867666333555936184696888)) (.fork (leaf 66527500738601) (leaf 41743278143))) (.fork (.fork (leaf 138003407790235) (leaf 4325717)) (.fork (leaf 69825364418591) (leaf 708149458509379421723259224078))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 123709622460577)) (leaf 4440557)) (.fork (leaf 95115071037453) (leaf 1193447346517305449837751713954))) (.fork (.fork (.fork (leaf 43756789853) (leaf 585)) (leaf 4506089)) (.fork (leaf 665) (leaf 4391293)))) (.fork (.fork (.fork (.fork (leaf 673) (leaf 43433863536647)) (leaf 95115071070253)) (.fork (leaf 437334549187) (leaf 38521659407))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 53746059)) (.fork (leaf 138005018599603) (leaf 4440477))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 63, 15] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [108, 104, 80] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 66526963769429)) (leaf 40134925950981)) (.fork (leaf 123709085573265) (leaf 106113677893785))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 53762445)) (leaf 599)) (.fork (leaf 4506031) (leaf 683387635040034771392100712452)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 53331750395921)) (leaf 133605897429091)) (.fork (leaf 51132995575877) (leaf 95110776053773))) (.fork (.fork (.fork (leaf 53926305) (leaf 47832447000599)) (leaf 4506063)) (.fork (leaf 1059748007188411278803332268172) (leaf 42280214599))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 123709622460617)) (leaf 105015105675311)) (.fork (leaf 96214716899367) (leaf 133))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 141303419248833)) (leaf 67626341195803)) (.fork (leaf 935920755438411884356153589818) (leaf 136905775440055)))) (.fork (.fork (.fork (.fork (leaf 38118957065) (leaf 4342101)) (leaf 58383297)) (.fork (leaf 25840603750407) (leaf 4334095))) (.fork (.fork (leaf 57056031) (leaf 452771472107)) (.fork (leaf 434515632827) (leaf 140203773255855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 57, 113, 121] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 108, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 127007486189767)) (leaf 58384717)) (.fork (leaf 469013799703) (leaf 4440517))) (.fork (.fork (.fork (leaf 4424193) (leaf 132506252353737)) (leaf 140204444672231)) (.fork (leaf 136901614297269) (leaf 53328528793617)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 4571571)) (leaf 67627683438675)) (.fork (leaf 1208302022488926717672722595944) (leaf 139104127590573))) (.fork (.fork (leaf 139105067229307) (leaf 99513654550581)) (.fork (leaf 86322065793051) (leaf 16084238292916330507))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 53221707)) (leaf 1084509830362490931464203714614)) (.fork (leaf 140203907735727) (leaf 442032743119))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 85218258296859)) (leaf 4506085)) (.fork (leaf 138003407855771) (leaf 4407683)))) (.fork (.fork (.fork (.fork (leaf 99516876496949) (leaf 1010224360840251973481320742936)) (leaf 131407143362735)) (.fork (leaf 29138736029701) (leaf 54628696190))) (.fork (.fork (leaf 140202833862871) (leaf 460288582399)) (.fork (leaf 105015105904807) (leaf 841863304062557166928214507588))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨(incC true 25 50 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 100, 84, 52] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 140204444672215)) (leaf 132507192058031)) (.fork (leaf 47834058006599) (leaf 56711925))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 4465183)) (leaf 85218258313243)) (.fork (leaf 4473335) (leaf 226)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 457335431929)) (leaf 1158785629363639204299945443412)) (.fork (leaf 911196409186092210184164016208) (leaf 470624609051))) (.fork (.fork (.fork (leaf 48453926946) (leaf 841863304062557166928214392852)) (leaf 55827081)) (.fork (leaf 68727329169461) (leaf 4522393))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 70926084087889)) (leaf 136905775440087)) (.fork (leaf 55528894341157) (leaf 66526963769431))) (.fork (.fork (.fork (leaf 67627952005219) (leaf 54499815)) (leaf 4522465)) (.fork (leaf 4243835) (leaf 1084492905179650891422031331382)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 53025075)) (leaf 653)) (.fork (leaf 132503030833297) (leaf 54319569))) (.fork (.fork (leaf 846815668756404478286534066198) (leaf 141304358969537)) (.fork (leaf 4424169) (leaf 990405230067978467210733617168))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [40, 48, 56, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 438945358537)) (leaf 98416693764227)) (.fork (leaf 124802288099427) (leaf 1228113899115955196763739390064))) (.fork (.fork (.fork (leaf 4563499) (leaf 4292877)) (leaf 1084509830362490931463398277174)) (.fork (leaf 4210975) (leaf 62129722662957)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 46734412161093)) (leaf 4473241)) (.fork (leaf 4235779) (leaf 4227453))) (.fork (.fork (leaf 4506083) (leaf 990414902064898750246649135120)) (.fork (leaf 940910596906454227163330347068) (leaf 57809787))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276549) (leaf 16084304263614980227)) (leaf 99509896388659)) (.fork (leaf 1049843277800734667185862017064) (leaf 121506840682651))) (.fork (.fork (.fork (leaf 131404458746027) (leaf 4587999)) (leaf 1064700371882249584611865968782)) (.fork (leaf 48933703852101) (leaf 137997233135739)))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 140204310323383)) (leaf 1148876064014398190837610709072)) (.fork (leaf 52212482138) (leaf 139104933028021))) (.fork (.fork (leaf 107211712913411) (leaf 4235779)) (.fork (leaf 4456887) (leaf 53332690001999))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 2 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 119] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 72, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 56154801)) (leaf 99509627953173)) (.fork (leaf 1252872095844639916863203786938) (leaf 136903761928345))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 57629541)) (leaf 96218475782191)) (.fork (leaf 1188499817268455153417153937504) (leaf 132506252353681)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 70927023808609)) (leaf 4391289)) (.fork (leaf 1079557465668652625655670014100) (leaf 58384765))) (.fork (.fork (.fork (leaf 4571523) (leaf 4407779)) (leaf 70927023808625)) (.fork (leaf 52883652708) (leaf 67627683438643))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309261) (leaf 14844950634499)) (leaf 45501833335)) (.fork (leaf 4522423) (leaf 127005875364007))) (.fork (.fork (.fork (leaf 42145980485) (leaf 132507057823917)) (leaf 463241732871)) (.fork (leaf 130) (leaf 66527500738633)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 23641312026627)) (leaf 85214231765019)) (.fork (leaf 439213826761) (leaf 1010224359954776731096469012504))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 4227441)) (.fork (leaf 39033266823171) (leaf 1109252612881106658073752371264))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 1084509830141125496230477217846)) (leaf 95111849811981)) (.fork (leaf 4473321) (leaf 110512261177481))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 141304224768237)) (leaf 139105067180253)) (.fork (leaf 4211023) (leaf 141304358969585)))) (.fork (.fork (.fork (.fork (leaf 4588007) (leaf 56875785)) (leaf 39035280089091)) (.fork (leaf 443643552467) (leaf 132506252353743))) (.fork (.fork (leaf 4571585) (leaf 132507191861423)) (.fork (leaf 54532587) (leaf 43891023967))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 106115691323567)) (leaf 4530727)) (.fork (leaf 127008828317795) (leaf 134702322573365))) (.fork (.fork (.fork (leaf 4587983) (leaf 106115288703129)) (leaf 435857973953)) (.fork (leaf 105015105871919) (leaf 4211043)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 69823216607263)) (leaf 64328209031237)) (.fork (leaf 130303739076653) (leaf 43354087511))) (.fork (.fork (leaf 132503030849709) (leaf 62128917192783)) (.fork (leaf 54494462076) (leaf 802244385921482852506127581188))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [87, 88, 95, 96] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 2, 98] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4325663) (leaf 846815668756377456688769843222)) (leaf 132505178546321)) (.fork (leaf 767577834835412069279418597398) (leaf 4374825))) (.fork (.fork (.fork (leaf 470893077275) (leaf 120406926254107)) (leaf 871577492225609516479488393296)) (.fork (leaf 70927023611969) (leaf 134702322327605)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 30239724216359)) (leaf 629)) (.fork (leaf 66526426865689) (leaf 51129237069837))) (.fork (.fork (leaf 58384741) (leaf 472369652513)) (.fork (leaf 123709622493385) (leaf 478275953455))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 43435608825863)) (leaf 69827243532351)) (.fork (leaf 40133852274697) (leaf 55990941))) (.fork (.fork (.fork (leaf 851768032564776548909739212824) (leaf 105015105872015)) (leaf 72018749874179)) (.fork (leaf 4506001) (leaf 13745036271621)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 141304358904033)) (leaf 53332689952847)) (.fork (leaf 4456905) (leaf 125906229502117))) (.fork (.fork (leaf 53017886822) (leaf 62129722466349)) (.fork (leaf 4407759) (leaf 4473337))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 6, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 49 true (by decide)),(incC true 27 55 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211063) (leaf 67626072694811)) (leaf 52822711)) (.fork (leaf 1242966761957119472988094644342) (leaf 4571545))) (.fork (.fork (.fork (leaf 136905775456473) (leaf 66528305913909)) (leaf 4456945)) (.fork (leaf 4227429) (leaf 679)))) (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 1247920940039705221737177874552)) (leaf 445254361817)) (.fork (leaf 693292364427837485998026178580) (leaf 69825364353055))) (.fork (.fork (leaf 4325685) (leaf 172)) (.fork (leaf 4522421) (leaf 762606125262424593148619816980))))) (.fork (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 2163392811492445440261135065858036871672676356)) (leaf 4292939)) (.fork (leaf 140204578660475) (leaf 55530236715013))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 4243805)) (leaf 812149115899509319876720771140)) (.fork (leaf 871577492225609516479488393248) (leaf 1158785629216065251710269030484)))) (.fork (.fork (.fork (.fork (leaf 4227425) (leaf 119311441272983)) (leaf 841863303177095435342177665044)) (.fork (leaf 110511187435657) (leaf 4440499))) (.fork (.fork (leaf 4374801) (leaf 66524279119913)) (.fork (leaf 827006209981051255601953816590) (leaf 911196409186092210183895384112))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 115, 107, 91, 59] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 136904835670185)) (leaf 68725718556749)) (.fork (leaf 136905775554777) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 846815668756404478836625522710) (leaf 138005287166179)) (leaf 911196409186092209084383756336)) (.fork (leaf 18143888236565) (leaf 133606166782051)))) (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 58219437)) (leaf 4588001)) (.fork (leaf 99516339658901) (leaf 4522489))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 4276581)) (leaf 476799378221)) (.fork (leaf 4424149) (leaf 92919001391241))))) (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 1218209169838954549289179250796)) (leaf 123710025179351)) (.fork (leaf 4473239) (leaf 931005867666333557036501631032))) (.fork (.fork (.fork (leaf 55450203) (leaf 119311441666201)) (leaf 1129071441495734758279361364040)) (.fork (leaf 4424105) (leaf 96210421899279)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 125908377215173)) (leaf 96214716899343)) (.fork (leaf 31339638497305) (leaf 57252663))) (.fork (.fork (leaf 136905372803241) (leaf 69825498701855)) (.fork (leaf 822053845287203943693542785036) (leaf 466060649233))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 53286355050)) (leaf 4227413)) (.fork (leaf 62125695672361) (leaf 4227341))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 836910939368709853920291733522)) (leaf 4440493)) (.fork (leaf 655) (leaf 467671458581)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 141303956119769)) (leaf 141303419347153)) (.fork (leaf 4325729) (leaf 4342033))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 52228882915351)) (.fork (leaf 4309265) (leaf 101717107974297))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 822053844696854088489839919116)) (leaf 114912455172233)) (.fork (leaf 99515801968661) (leaf 57826173))) (.fork (.fork (.fork (leaf 56367819) (leaf 136904835899561)) (leaf 41877512257)) (.fork (leaf 51132727140365) (leaf 56695539)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 4366867)) (leaf 30238650343447)) (.fork (leaf 137997098901619) (leaf 55810695))) (.fork (.fork (leaf 4424177) (leaf 681)) (.fork (leaf 4325759) (leaf 124807791796355))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [118, 128, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 6] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 76424849481731)) (leaf 46732801122309)) (.fork (leaf 4571573) (leaf 47245819920))) (.fork (.fork (.fork (leaf 53598585) (leaf 4506057)) (leaf 56138415)) (.fork (leaf 11545476112387) (leaf 116008879808643)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 649)) (leaf 51944013910)) (.fork (leaf 57105189) (leaf 97318524526737))) (.fork (.fork (.fork (leaf 4424185) (leaf 4473257)) (leaf 827006209390692394298373619726)) (.fork (leaf 1228113899115955198964373258352) (leaf 931005867666333557035696324664))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 4440571)) (leaf 4440573)) (.fork (leaf 106113677861009) (leaf 4407751))) (.fork (.fork (.fork (leaf 132507057856721) (leaf 931005867666333557036501762104)) (leaf 132505178595473)) (.fork (leaf 4555201) (leaf 53614971)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 12644987756547)) (leaf 53942691)) (.fork (leaf 136904298930329) (leaf 62127843418185))) (.fork (.fork (leaf 4440533) (leaf 950815326183454877938036244544)) (.fork (leaf 139100905971885) (leaf 1148880900271092483464258715728))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 104] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(monoC true 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56, 48, 32, 128] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 120, 40] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123710025212121) (leaf 22541666164743)) (leaf 134702322458677)) (.fork (leaf 444985893593) (leaf 757673105447744466510940487698))) (.fork (.fork (.fork (leaf 4260137) (leaf 110512261243017)) (leaf 31339772813337)) (.fork (leaf 56908557) (leaf 460154348287)))) (.fork (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 55040553)) (leaf 140200686117039)) (.fork (leaf 96214716899371) (leaf 4440549))) (.fork (.fork (leaf 134702591025205) (leaf 1247920940039705221737177612408)) (.fork (leaf 4309317) (leaf 861672761804897222335639683100))))) (.fork (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 461630923525)) (leaf 955748349207967563039883952259)) (.fork (leaf 44) (leaf 4456897))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 30239724199943)) (leaf 141304224751809)) (.fork (leaf 458812007165) (leaf 72019286777859)))) (.fork (.fork (.fork (.fork (leaf 85218258280467) (leaf 4268551)) (leaf 1049843277800734667185996464168)) (.fork (leaf 135801968418967) (leaf 472235418401))) (.fork (.fork (leaf 120407060602907) (leaf 55777923)) (.fork (leaf 53778831) (leaf 139103322218709))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 14, 110] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 75, 123] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩,⟨(monoC true 6 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 443375084243)) (leaf 52229017165851)) (.fork (leaf 1119166711812874212685653246020) (leaf 18144022454295))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 53332555702301)) (leaf 4210991)) (.fork (leaf 931005867408065628105368862776) (leaf 1247918824308831417896466317432)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 15971647750865510403)) (leaf 130304007577645)) (.fork (leaf 139103322218653) (leaf 64328208916533))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 4506065)) (leaf 136904835915977)) (.fork (leaf 123710025162959) (leaf 136904298930391))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 4538849)) (leaf 1143928535060736335292688089166)) (.fork (leaf 1183538385630951721292142985310) (leaf 37933755179011))) (.fork (.fork (.fork (leaf 1178595087991454503742496931932) (leaf 56515293)) (leaf 125909315919971)) (.fork (leaf 841863304062539150880236142612) (leaf 455858856691)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 69825364418639)) (leaf 55958169)) (.fork (leaf 88521223381137) (leaf 5014111))) (.fork (.fork (leaf 44535523156041) (leaf 8246941245443)) (.fork (leaf 141304358772929) (leaf 55531042054213))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 79, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 126, 46] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 66524279136309)) (leaf 70926889607285)) (.fork (leaf 461496689413) (leaf 66528306044981))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 70927023824991)) (leaf 118211393167559)) (.fork (leaf 101716972740661) (leaf 136905775325399)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 1109271653573455062323789299776)) (leaf 123709622509769)) (.fork (leaf 136905775308983) (leaf 58384657))) (.fork (.fork (leaf 49796268086) (leaf 57731139264581)) (.fork (leaf 72019286728707) (leaf 441898509007))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 136903762043093)) (leaf 106114751766673)) (.fork (leaf 137997233119323) (leaf 134702322065461))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 657)) (leaf 822053845287149898848545570828)) (.fork (leaf 70926889525345) (leaf 54712833)))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 66528440164409)) (leaf 990414901474535384244131266576)) (.fork (leaf 1158785629363652716749034520660) (leaf 66528440148023))) (.fork (.fork (leaf 4325683) (leaf 66528440164439)) (.fork (leaf 4407703) (leaf 85222151577731))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 44, 28] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 4522453)) (leaf 48934106603603)) (.fork (leaf 4358513) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 47380054034)) (leaf 1143928535577245169356555534414)) (.fork (leaf 16079734143533146123) (leaf 4972590)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 123708011454617)) (leaf 4424157)) (.fork (leaf 4407767) (leaf 62129856700463))) (.fork (.fork (leaf 4571561) (leaf 4522419)) (.fork (leaf 1129071441495703231432567619656) (leaf 48934106603545))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 625)) (leaf 62129454227497)) (.fork (leaf 4530727) (leaf 871577492225609515379708264480))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 1262776220732490710621275799678)) (leaf 4407803)) (.fork (leaf 4325725) (leaf 68725987057749)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 86322064891931)) (leaf 99513654485013)) (.fork (leaf 120406926319643) (leaf 96210421866511))) (.fork (.fork (leaf 55614063) (leaf 1208304440598833875863278518376)) (.fork (leaf 99517413531813) (leaf 58384753))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (dblC h 22 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 119311307448473)) (leaf 4522397)) (.fork (leaf 58203051) (leaf 4227345))) (.fork (.fork (.fork (leaf 65426915254295) (leaf 1228113899115955198962762645616)) (leaf 40133315338247)) (.fork (leaf 46734143692805) (leaf 1143923699357457876775989264462)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 58384737)) (leaf 62128917192777)) (.fork (leaf 53823291506) (leaf 767577834835439091427274178582))) (.fork (.fork (leaf 4374815) (leaf 742796666782183246296282071052)) (.fork (leaf 615) (leaf 4506059))))) (.fork (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 445120127705)) (leaf 120407194820635)) (.fork (leaf 70926889607261) (leaf 4424081))) (.fork (.fork (.fork (leaf 4407775) (leaf 138003542139035)) (leaf 56351433)) (.fork (leaf 141302345244833) (leaf 135805324288227)))) (.fork (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 643)) (leaf 4596271)) (.fork (leaf 68727597867061) (leaf 99513654517813))) (.fork (.fork (leaf 7194383321030331514884) (leaf 69827109511255)) (.fork (leaf 123705863938193) (leaf 57072417))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [44, 59, 11] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x284c58d4b8192022c6a5bfc5fb16352df61638b1a96f720bc58d4b798a6e2c6a5bbc1e116352dd658e866f16352dce58e832f16352dc63dd8b1a96df2c6c26f8b1c96db2c6c2d18b1c96d72c6c37f8b1c96d32c742058b1a96cf2c6c0628b1c96cb2c6c4888b1c96c72c6c16a8b1c96c32c6c2398b1c96bf2c6c4a28b1c96bb2c6c129827696b72c6c376827693f327e458d4b599636099c58e4b57882e2c6a5aac61516352d4e1718b1a96a31da458d4b4f8bee133c28b86cd045e202c0a287a5107e0fc40384b4d8e9e0a025a5c3b307d52d1e1a284b2961b2c345848959007a149415882bf047e05c43268b109693209c30984e516822b345658ac70a7a10045a48b0912b22c345668acb047e05c459f864d05e62c4420a82bf066e1494220825902362d1a5a4c2b1007a0e0412c82bf02362874592c38b164a076a5a3c4a903b52d063ff8acb16812d1611181da96871ffc5a0c86903b52cfe5848959148e290c11f81710c9a2c3a59ec9030a7224e259dcb070ff2278c4f0806507522134242891f0e420e4443183c2967326d41004b378ae214f42008a1d007a0e0412c82bf02362b2425481da933b22942d0826c9343234c4d0899b133a213424280810875268658387f901d61c84040884d1342121259acb0912b208fc0b8864d16292cce5958b3309ae240c29c87af162e24e410e808114f61212599cb2b0f5e2774598ca770b612cae2fe81e5165f1e2410e88d3165a2cbc4ce89a116552cbe59782910d821e2417e821d123e02045308484965f03ac21d87f9160e266c4264b2d933e268c595cb07109a2ca639087f8964f0ac41c08400964b12a43934b1f8ffe15c44348727163d2c8e1e184849643056422085cd09522c7e1c58ac303b52c764688b189637172458cc6cf07b12c5e58b89db14f2247a58bca770b612c565768af116270fac51f86e2962329045228b0f87d62bac3714b0d91ea2c2e4438b0992b20c52583c6430aa12c160ba84f89607090427c4b0187ca13e257fc52b09f12bf61c284f895f7010427c4af9925613e257bc20b09f12bd627c88c503392bce27c827b03392bc627c842903392bbe27c87e503392bb627c81a303392bae27c835103392ba627c83fd0e252b9e27c80b90e252b9627c89070e252b8e27c86010e252b8635185ba95bf017c2dd4add929616ea56dc1dd0e252b66498871295af18943894ad58efe1c4a569c2850e252b4606e8712959f19f43894acd8e261f442124acb8e2609ac2124ac98e261c1c2124ac78e2624842124ac58e2618642124ac38e261db42124ac189f206f406c4abf89f20d8c06c4abd89f2006406c4abb89f225fc06c4ab98e261c541a54ab78e2610c41a54ab58e26036c1a54ab38e261f9c1a54ab191ca16ea557c2d30b752ab63ae85ba955711bc2dd4aa9823e16ea553c8390b752a962a085ba954707ac2dd4aa18d2e16ea54fc3990b752a7602a85ba95370e0c2dd4a998b7600fc13b4a978b7624a413b4a958b760bac13b4a938b76123c13b4a9186d20362547c01d01b12a3633980d895170cd406c4a898f8a0362543c0d912361f82542c0d905be1f82541c0d908fe1f82540c0d910921f8253fc0d90a921f8253ec0d903ee1f8253dc0d907461f8253cc0d900c21f8253bc0d9129a1f8253ac0d90e2e0d2a539c0d908660d2a538c0d901be0d2a537c0d90fde0d2a536c7ad0b7529ae1a584d501b129a61a5818101b1299e1a5889901b129961a588410001298e1a581f3000129861a5839d0001297e22d819c94bb07640ce4a5b8712067252cc92f0339295e310819c94ab0bc40ce4a5384fe0672528c42f0339293e0ce899109f129360ce868509f1292e1a1819c9493067445c84f8948f067413784f8948b067420e84f89487067449284f89483067417384f8947f06743b984f8947b06743c58424947706742518424947306740a98424946f06744328424946b0f4413b4a33811e09da518c5db04ed28be1508276945b1ccc13b4a2b89d61092514c8b10849289e2d78424944b09a42124a23884a120c3894a21884a153c3894a1f83fa109250ec42504661c4a50dc19d02421f8250cc19d10761f8250bc19d0a861f8250ac19d03da1f82509c97104ed28460af8276941f089c13b4a0d91ba09da505c5d504ed28263968276940f09dc03785ba940b16fc13b4a0384ee09f42dd4a0184ee10ac2dd49ff84ee13f42dd49fd84ee06942dd49fb84ee1a0c2dd49f987f209da4fbc5a70fc127d620787e093e703243f049f1922a1f824f7c60f0fc127b634d87e093d70c1c3f049e98fc2023406c49e78fc2237c06c49e58bb21f824f1c7e10e6203624f0c7e101ee03624efc7e10a2603624eec7e106e203624edc7e1004e03624ecc7e112c603624ebc7e10f4203624eac7e1099603624e9c7e1090200024e8c7e1025e00024e7c7e1109600024e6c7e10a9a00024e5c27705ea16ea4e4c14904ed271e42e8276938b085413b49c3877209da4e0c00100ee1f824dfc00111961f824dec0010b8a1f824ddc00105121f824dcc4ab000126de1e58000936b021c00049b391ae00024d8c5cf000126be0108000935b193c00049ab862e00024d4c79d0001269e00088170695269600087770695268e000885506952686000855b0695267e00083af06952676000806d0695266e00088c10695) (q (ReplayFast.packedGroup 6 0x100429e8c23057e25e40ed890b19ef1a4c1114cf5889e0842679c6cd01f133c61598009149533be3ff84e4986f14d461b4ced97d6227c3e54ceb95662ad434e4ce997f60d3a58fca1d16420cdc309841509ca0bcc6538b1e99cf2fec4c94ce589c206aa671cb4109c93246648828099c3303436c4cdf8afe1cdc1084ca19942209a66ec7e90e3213c266dc0a907d62c242f64cd98afe112405689690d69335e22a86e30f360f8258ac4c3047e0ac4333838108aa0afc1f085870f362c52663c441166a15c41c58ac5198d330e60d857108820cdc309841509ca0bcc3ff8cc30d8d31be5ff8a5899772fec65d4c939926007a586cb0d0b352cae11b8b2a964331bc5904c95992a099259acb350b99335663784a899a70afc3a683810ded32f665e8814984728746114b2598de28745924c7b921625e415f4c4d83be159421a83410e121dbc1d584bb189a31ec15586b90a7214c41408c45184a2cf2668c00308d61a1a667c281199b14c435c4ccb868a14b2664c46b0005321e32d8475190d2966602865f14b2072a663c2bf104e33161c08ca099872bbc57a83eb057e209c2c3869308aa25e44854c91874a3242660c7a507e12d3e5a78704997f12d439b4cbd8dc61e6c36e4cbb946e28ec0024cb9819632de099834c94eb2fe453a4c4d989a2caa65ac3450c21329e5228aef15e60fac3718ca7104d2c4626183e10b0e1e6c5884b0f88aa0f842c3879b161d32965f986a09837306c15f8aed104e14f465283ea99671bdc3a64cb18556198a657c14500e212d412484490cb52afe57a8abf057d32b625a84489957196c6434ca984be245a653cc170a7a32962c3840108aa199a651c6930d8d3286200853c9897312c45b4c9f978e2072596cb99165932761b6829e993704d4033887e96372f9c58d4c9997fa041a58ec91d129d297e52e8a5f16370f0435f8b1b024a2c7264bcbfd03a532564c08c93852e2cd60ac8c6f98de0964586c03d161a2cd41584c918afe04442248c8f8cb61b9a646c3f706520aac63ccc790b01322e32d83a5191315fc2244c6198c218425a1cb430f8e0112643c24900e12c2e1c08b0b01513216454875899072ee41394c8189c218ea63fc92d175a187a63ec7090edd31ee48184d7089a21fc63cc0670fd204d438c84f1083131de20c813500cd2afe57783eb164f209c5848b270a793136626823694eb29d455c8abf15ce069a5d3cba717562a6a63ac0f1115531ce36980d10aaa254a638c72709c931be08d882698db0db419c4c6b8b622c5c3f44c69981610f258bcc15089a1b4c4a9855501a222dc07086b903be14c42b284350e320d04278870908321dbc09a83ab00ce05a42c088ed055600e433183f71206045c29c8b1710c62c8c48f8939043a31141404c6790161e92632c4e1033d318e61a867698c30d1441a4c5f88d6046262ecb990331316e1188c598fd206bc38c87d498ab31544cd884d08762ccc22686d312a6155406888b701c21fa262bca4d076527fe3fd89ff0525315658387f901d62ccc22686d312a6155406888b701c21fa2629cc25123d31465cb81c0989f1b4c3f4895301c2155445b80d0987b2fac558898d06b6244c12f8527001630f2626c9530aaa034445b8c4b81c21fa2617cc2f132d3126605886d0b5624fa596cbbf0fb92c8e4d28b2316592c5e31683910a72240c3318b16988f20b458c4c4594c62682621c8a9036931061a28996987f0db41ed4c3d8f96131454d4c3b91520d5a61cc4e10a0130de38f8b18986b1d140eb4c338d52213c48988a90ffa0d5c0e08ba30b5930c63088c2f868a0042616c35b08d6002a615c99718530d144c24b3d94ca298c48f89a5165a12141e18b1710c6198c613862c93af24e448f49d593aa275c2d8891f0cc62cf2613c9030a71309649c821c9657064c40781831655308e5638acb0716076c43480f098430fac15f8b09183f0ac41c04c1d982e1b8a592cac715962c9260dc23f05620e04200853d104d306622a858707d5305e4ac864c96132c240b84b0b9616028260ac7af16552cbe4198b2e9827190c43d4b19846a2c62608c09b11d1303e2f382a8981b1cec2254c0b81fa2032604c51d0399301e1be8032980b25bc3304c03864e1eaa600c4d302f92ffe44b859497fb09343754bfb87ea02d25fcc8ff0bf12fde162875497eb119408a4bf3871a01325f8c9350c512fbe17c878297db126c0a54beb90be159a5f4c2190d792f9e1df807c97cb039c3fa4be38a0606e25f0c36100292f7e4be866c97bb0cb43dc4bdb914a16825ecc25d0df92f5e20480c297ab061c58e4bd3913a2c725e8c59916392f3e12a8b1c979b1bcc58e4bcb8c86083a5e4c64307692f1e58e83d70b752f1658e80970b752ac65588b1c9787146458e4bc183922c725dfc37916392ef60178b1c977725ac58e4bb98cba2c725dbc32316392ed63d38b1c9767134458e4bb182f62c725d7c28b16392eb658e871b16352eae58e843716352ea658e80e316352e9e58e87f116352e9658e81b716352e8e58e835d16352e8658e801316352e7e58e866b16352e7658e87b516352e6e58e86db0b752e6658e83df0b752e5e4648b1c972b170458e4b93850e2c725c8c64308ee0d2a5c7c68f16352e361c98b1a9717014458d4b8992762c6a5c3c62f16352e1617f8b1a97072c6c01a82769427) (ReplayFast.packedGroup 6 0xac459284e5123a253c366880b06421ad46b68c111a5e1ae402485f7099e145c04a863d14fa35ac17982e1104e2c241588b250f8e0114272891d129e1b3440587a5015a08bc4558c2308aa0f845668af70abe0b641c3850915722acc6ba86e3182e1e6c2c3868b07d62e0c51a8d6516952e9e1f08ab91566305c3cd85870d160fac5c18c571acb2dd45c68145172e124a6bac1df0aca308c22a882715962d143498bc514ee279c622821d159a29945318a3f148a0fac15f87e90b0e0e0438c84c30dee13c445f874d0832161409a819300ce323458b8581022e16c41558d390b8e2cf46b9851b006224e430b80a517c211a45368d749adb304469786b9009217dc2678517012a18f453e8d6b05e60b844138b0905622c943e3804509ca24744a786cd10161e9405681df0aca0fc4190822f1156308c2f68455159a2bdc2af82d9070e1d942848bc514ee279c622821d14ca298c6b68a7d159a2bdc2af82d9093e30040a78a8f15222a346008c111a5e1ae402485f7099e145c04a863d14fa35ac17982e1104e2c241588b250f8e0114272891d129e1b3440587a5015a077c2b2832101f222ac61185ed08aa2b3457b885712261b542af82d9070e0ce40e88a7713362ccc622821d15722adc55a8ab314ca298c5fd882d16321c7c55186b51aca0fac2c384c3182e22fc4cc86e30fd21c642788419026a064c033844d191a2c5c2c086d30b620aac4a988eb0b8e2cf42aa893901a211a45d38bff0a360dec1ee80ed169d2e9e3bd8ba517a202a460f84c50e52110c62d8ba7120a129c3a4812b19e935b635a8d711ada34bc35c80490bee133c28b80950c7a29f46b582f305c222ac6118455182e161c6b283ea9adb1b8c51f83eb0fd2161c38c84c309e222fc20c81350326019c6468b170b02045c2d882ab1a72171c59e893908d235cc30b8a6d1ada2f840768d749adb304455c8ab300620dec5fb8bff1ada31fc0a24d7583822e4c3824d738e46220c0184d719a5e1ae402485f7099e145c04a863d14fa35ac17982e1104e2c241588b250f8e0114272891d129e1b3440587a5015a077c2b2822f1156308c22a8acd15ee157c16c83870a122f1453b89e7188a2ae45598a6514c6181c3c6847107d605142c38c7f172e130c60b8bff117e1b8c3f48193191a2c5c08b85b11a72171c4b68be10e46070453686169adf14340384d6d98222ad45598d6d0a1a200c03880a90122151a6b6cab51566146c1bd83dd110603b403881f50c2e0bec3824d659a5e1ae402485f714fa35ac179882716120ac459284e5123a253c366880b06421ad42678517012a18f417087c71156308c2f6845507c228fc51a86e30f361a2c6b24d6b94ee290c1f58d2f0d7201242fb84cf0a2e025431e8a470fd21b8c6b58c171156161c22a8c229ad729f453d8a790ece0b844a782f30d9a277c0c9880b0b621e940568b169ad32adc55a8bf50a3d359e5fd8ab91566049c5e8877a998f29b453e8a7b14f22e645ed8cc707c6256c3e9867f131a0b6448987630abe149c5c88a9b159a2be457b4cc7985e110c38f882d16312c862208b21198e209a617cbe517322f6c61787d29acb30445c18305128602a40228b850c0e315a6b1caaf17b6004441a85b30532014a6b0c5c30681306e5248a471486306a6afcbe710c129a65338a690ae535765ef822c9ab7064c22684d712062cbc30187049ab30e8421e4d57981e2dbc5b489569aab32140da4d539706293432a8b85169535463658ba311c5353e5178655104a141a6a6ca1b142a28c427684a49a9724e42b54d4982da28c411049d7934a269c4ee8b31134214e410e8a7913ad351e47b86b1140935162ac84889a872f9c2b44d418ece253a69fc6cd101534f64fc820096172c2c15f4c67815a1b346334d3b97ea2ad455b82ac9a532f946944d39809e12840a88b230722247a5a0c57108820cdc06681f902ce0a94016859310521d3c37382810cb62d0422484e50afe184c1d2499b81d610ec3fc884d13362c1a69bca1d1837306c69acb2718392c4650687df027a2d7422f8201048610f258acb111629331636183a698ef31dc2c04b319206198c5984b25964a33145a04d33945e0dbc0774c1f95622fac3e54b3f94922cfc60f82be9a63077c2b24d2f98aa064a696c06b16d61e5a589caf315de2c2611f8b09182e2c4a695c46b06b530be61787dc9a531e1c5964d2788422e9445d4d2597ca1e1c1678d1e9a472ce4690c90d03fd347e5cc87dd185e2672636cc6d07b534766898c311339310e1ab8c431339346e5ef89b30575311e38f8c469a3333f40a24d17847e17b268acab10b5a04c43e54d1395662ad40fa4d1185b2262c5674d0f82d223b2686cbeb15621f2c1bf84e899170d143ed4b4d85e632540fc8167054a00b42c98829169a1b9c5a48c8a964f2bac57883eb164e0afa685cca90f252c965668b25057d34265f58ab1096e022c13184e9127e341e62f800a982b113460a85b0966f2d1c4c24b21943a2c82663cb37198d329e2ac827895eb209c57a853d194e1002682cbb91937106464d833c9a071b9c0884d0186da02c2653caf3194d33fe5ca883f0bc1329e6538a3f14821b8c15f8c17157f0e0411f82b0994f329c55f4cfd971a264a5a2cb45038533e62618cf899f711541f08cf98b0e1e6c5894c23904e2b3456581c30cce))) (q (q (ReplayFast.packedGroup 6 0x33e63f0831f01b1308e06c8163069535ae60382d70ec21cd2592cc0f04e12c8e622821d14ca298c316893910c62c8c48f4b09904e2c241588b2509ca34bc35c80490bee133c28b80950c7a311410e8acd14fa2bdc2af82d91ad60bcc17088ab184611542f6891d129e1b34117880b0f4a02b41f881df0aca33e462687e90e3213c420c813500ce16040c982ab167a24e4646846903be15943f4871909e2106409a80670b02064c1558a7714c6299458b85b113ae2e9c43f86f5069204f419c8bc51ada2a7c60889db16962ee45dd833d0e0a20dc48681fe9adb077c2b287e90e3213c420c813500ce2e9c43f86f517d60ce433f8bc5188a29945318d6d12862ab45a588af17722eec382833d163234e408b83f706521fa438c84f1083204d403385810556064a58cc6f517ae2c6422186f90c2e29b43e94b198e3e20b458c4d6d974e1bd45f58339178a35b45de8635169621ac0c84d6d8672077c2b2871909e2106409a806710fe1b4c4a9855501a21f546b6882715962d1434983d3070e0d1c0548c830dea0ce443a8bdf17262eec4168b190e3e2a7c60f823106d606bc6b883d3068e2b2c5638b9917ca2cb427b893719d935c619e889b141234f43708bd700e21d842f04c838e0a320c5668ab9156635c45c4829b097a191c0538a3919a535c60a280e918fe2e5c2498bff07362dd425e86e100e1320e19e8b99154a2f5c6418acb158e2ae45598c0711c235c40a280e9073631fa5d3c99b166611340c94d7197120a6c25e4ced980e23826b6cbc516e635b431a80a916fe2dec5c0833d035e1c14552823119d935b65b986f517d62f145a5886b0321313653e88271a5e1ae402485f7099e145c04a863d1ad60bcc17088ab1846115458482b1164a139448e894f0d9a202c3d280ad03be33e42b28c4514ca298c6268d39022e32340c94c4d989a2b345e28a7d15ee157c16c8339104e2b2c69786b9009217dc2678517012a18f46b582f305c222ac5a286931846115458485ed05622c94272891d129e1b3440587a5015a1f1c0228d6d1ae22a345d3832114ee299453188bf0d16354c1f58587182e1b8c52282bf07021bdc3a6819318d6300405681df0aca311410e8a6513b6247c49c85c7191a348423487231aca2aac30b4d21980200c42c286b499f333e41f04d5397d62a346008bc5147e290437182bf182e0e042c386f70e9a28bc6a980a9177a2d2c4358190989b2b345e28a7d15ee157c16c8339104e35ac1798b0905622c94272891d129e1b3440587a5015a077c6b68d71151a159453b8c45043a299453187e90e3213c420c81350326019c6468b17189a16042d882ab13b6277459e893908d22ab45a58bb917760cf438288371a4135962e38b4b17762ef438280a901da02241bd4b4b97d616b25d3cba7169614444b08d6496970fac2c38c170dc6222c18d8d64974f2c241588ba69acb02a45568bbd0b5935c669786b9009217dc2678517012a18f453e8d6b05e60b844138b0905622c943e380451156308c22a8acb168a1a4c5668d71174e35c46b68d2f0d7201242fb84cf0a2e025431e8a7d1ad60bcc170882716120ac459287c7008a139448e894f0d9a202c3d280ad03be1594190822f1156308c2f68455159a2bdc2af82d9070e0ce45e28c45043a299453186b51aca077c2b28c2308aa0f845e28a77188a08745328a63182e1e6c2c3827507d6181c28889610fd202a438c8aad177a2d2c27885ad17f6106405d8603026a064c0338c8d162e160408b85b1055634e44ed89dd167a185c49c84690e0a03cc5aa8d19001e1a540ff4d658dc628fc445831b07d61fa405485870e322ef45a58aad098613c42d68471117e10645f080bb0c0604d40c98067191a160408b82ab1a722cf430b8939110611a452c80f30e092e9e5d38a450992334a5d3c6e3182e161c1f58a4106de334a6b8cd2f0d7201242fb84cf0a2e025431e8a7d1ad60bcc170882716120ac459287c7008a139448e894f0d9a202c3d280ad064208bc4558c2308aa2b3457b855f05b20e1c28486b51ae22e9c0ef8565184611545e28a7713ce311410e8a6514c628fc1f587e90b0e1c6426184f1117e106409a819300ce323458b8581022e16c41558d390b8e2cf46b989390c2e11a453680bb038235944ea8c509acb2e4c0a2870501da03cc1bd4ba78dc6305c5d38587146a0faa6b6cd2f0d7201242fb8a7d1ad60bcc4138b0905622c94272891d129e1b344058321182235b46008d710d6935b66b68c111a5e1ae402485f7099e145c04a863d14fa35ac17982e1104e2c2415888ab184611541f08acb158e2d143498acd1aca35d45478a8d159a29f457b855f05b2048c6088d6d107a2ef469786b9009217dc2678517012a18f46b582f305c2209c58482b1164a1f1c02284e5123a253c366880b0f4a02b40ef856507e20c8411788ab184611545658b450d260e1c43a8a77188a08745328a63147e29141f582bf0fd2161c1c0871909861bdc27888bf0e9a106409a819300ce323458b8581022e16c41558d390b8e2cf449c84690d6a16146b9851b0062185c5ff80a50e0a359c2f0814505f635ba6b2c6e3182e1e6c2c3868b07d629045c182bf0702100437b853d0e9a28bc62b8b8b071603c443481da96972ae45598145172e2f442494d759a5e1ae402485f714fa35ac17988271612) (ReplayFast.packedGroup 6 0x3abe0c982ab06513ab60c9844d09ad2afe55f82be991b0e2c02287270f8d2cd61c582f3166a3232755c38b008a2cd433a4c7198e20e2a63acc75071531361798497189a24740314c9385e6011464984149d530bcc2208c8c963b2c741794b3d967a0b841794cbf828a08445908cbe9a0705141088b4d10ee03e24d3c9a7045e0512656c145164232b2589cb130bc60842679c21119e62d32612c2810d6a30941bb8d02962f0a040388b1711260442647c281191e0442753c0390b6132f665e83ea9a2f345c0544c95992a152c24b4ea58d4a125a641c6b500e230946414b078d6a01c4583896907e13a8e35a896901592d065a083210d6933060388cc1160d33de4138cf703b52c36413874d161a14f2651cca3104d3a8643481da99ab33540ed4e9f808a110433a4e9d808a1ffc3e34e9b8d860eda74cc6c307893a5e36187709d2b15641024e938ab22502748c5590b693a3e2ac807295ef04cc3bc8af69d1b04cc3044e8b82662652567c46b03662b3a54dc46b020a2a6a5c8c46b0e022e42744c46b0af93a1e235898e9d0b11ac3df4e8388d6010a740c46b06052ebe1a28079175d39fe1a280c7172139f61a283129cf70d141154e79868a091a502c0cf0282281273bc0cf0c3539d606781fa98af239c24a8c569ce7239c2584e7191ce087a737c8e7027139b647382e49cd713fc10b8bae9cd313fc0c58b909ccf13fc0bc4d7786da00946bb4e6586da11840864e6386da05fa730c36d0cad397e1b683ee9b0317cc15c8d80943f17cc3b58a1e9cbb17cc19989e893cb17cc11489e49cb717cc01d4e598be60caa72bc5f3108939562f9870c9ca717cc24e4e518be6143a525c56106a6292a5b8c561002e2dc2727c5610af22792726c561041a315a725c56112f539262b086309c8f15840964e458e0a09441654e438e0a0fdc2344b2f8e0a240c5974d4b923e185c1c881509337247c30b8d4b133539063a2885715ed38fe3a288cd175d38f63a28527153538ee3a2860d172138e63a287849c6f1d142164e358e8a188a719c3e71b0138c63be8c569c5f216462b4e2d8d66315a715c68b18ad38a60dd8b709c4f0ba45b84e25891a2812711c01b13d138861b289e89c3f21c44f24e1d85da2bda70dc49115ed3866055810c9c2f1fb45674e1587762eba709c819153538463d9890a9c1f070c4554e0d8f4a02b2705c3f7022d2cae4a98b2a9c0f12847034e0990c6381e1e18b2899fb2f6c308840d00220ffc2774d639816358a68ecbf11a3930f654f8c3c9a472f946914d73980a35ca699cc0b1a65353e6058d4e99ff2f7c67f4bfb97f633f25fecbfd103538165fe85289c072fec0024e01981624fa6ffcc0b0d2137f660586329bf7302c1cb4df9980a0c2a6fbcbf5055937d65fa844e9be72fd439f4df197b622d26f7cbdb0b6537b65ed87d29bd7281c4234de9980e177a6f3c9cb093137965ac87029bc7301c1514de197fe15d26efcbff02b52f9e5f3882a9bbb2f9c2994ddb981e12f26eccbfb0925375e5e281c09bab303c3874dd397f61dea6e8cbfb0285373e5fd82ee9b9b30143224dcb980a1e526e4cbdf07a9371e5ef80929b8b301425c4dc397fa03d26e0cbf1073d36fe5f889489b7b2fc40fa4dbb97e2016a6dccbdf0bc136de5f885469b6b303c4ab4db397ce086a6d8cbe7029936be60885d69b5b303c2db4dab981e03526d4cbff0b49369e602896c9b4b2f7c15d4da3980a072a6d0cc050a35367e602837a9b3b2fec0d04d9b981e0c3a6cccc0f0c8d365e5fa83fa9b2b302c0774d939816141a6c8cc111079363e602865e9b1b30140184d8b97ee13ca6c4cbf10af5361e60587249b0b28843e64d8397b621e24f4c9e90f79360652787489aff2fdc3eb4d7d97ea165a6bdcbf50de12e6e5cd80749af32fc434e4d77949e257a5a5cab1169534f65f28d3c99d72fc46754d1397e2344a68acbeb1a29297e5f38a5e965b2f945964c7f97f631fa693cc0f1a4d35465ef8d5098af2e0c62b4d2d981e34b267acbfb0fc62dbc27d49ff981627fa694caa71a51330e58f8cc29847308c1d44b4f95622eec5a54d6f98160c026b5cacb158e35ac5eb85e0951f2fd447e885b039e165a691c9f916fa348a6bac14510ee202a670c72f19c13146235858293ab22cc1e34d19949a2f1c0eb852d0e8a0d1433b82b516962a4c40e4d65980e1cd26b3cb951acd2cc6591853916620aac0c94ce1959a2b2c6704d2197ce1d4a635cbe708c5305e5578bdb07920a642d94d53955e2614558830501762d2a614cc290fb5334e4c28d71868a1ba2641c37704912d16112829d161134e624b880b0d4a1b3258cca7914f6267468e867f1adb2e441b6876293af2fd407f499b8522266a687c7090ede0eac6874b17805a30961528b1382ce2c860fc8c95992a033419b8b2105622c4c2208c250ae1323619b8414967b18f4626c095134f145c5a6c4cf168317dc5834ccd828e33345a08c1b1699309660d82f2999b2bd45a04b0780921ae46974c5598aa1ae42988a6505012cce599819298ab31540c94b158cce2c5422a4a6394c633345834a6394c60a02599c99b089a2cca583cc5503252ca65948b06963f29045248b1e99f333e461289a7134133e64d2891f1847308c67c80d910e60d2a67cccf90fc21e8c06c4cf98002223c1a54c23984633e4000858d0695)) (q (ReplayFast.packedGroup 6 0x3a7479a8f71159a3d9c7078c7b14fa2d241d28c8914ee2ffc6978ab9156631fc7b98c791e3638344ae80891a7e3c5c5818ea49ee72ffc5598ab918fe29f45918b1d1a7e38340ef856519ba31dc7578b311c16390c4ae8089189a2c0c62289db14ca352c5668f671c1e31ec68b84c30d5e2a546234f719eda03cc78d8e43163a3abc69f8c771edf38346988cdc9edb2d241d28d2f134e35d4795cf2b16392c0e5e88c9c952b27744ed8a651b86270c778c6951c11370e50581131b053cd67b38acb158e3cd264ec387193a04247458ccb08b22f145328bbd1b860abc4098b090aee3b6c54a8ef09b872ef46e18b2516063dae2bb8b089d3b3d9c5658ea11d393da650783e91b253d9e6978d41167a34fc7954dd995722acc5ea8dd89de339ac5af8ef09ecb3b9c4c68dec99ef02f40ff4e0f9c1e2b2c67b4f6399121f7c7068cab19be042c0ca89ff1dc201745c58d369ec308f45604f5f999a31dc77f4dc395722ad46e14f5d958631c27adcf1313c2277c77e8a771d4d3d6658f8b270ae13d5e60d85709eab01946118e68952f36b45e88cad152e2cca7a9c00719ca2ef46884add97822b0254bcc8f1e22326a7a6cca1162a1f7c5038c211a6e2b7c6238b0d141a1b5c0858d589ea33d445d28ea91e962c7c2b88ca1157e22cc7a68c21147e30745038407162a2e347158c1115262a5c0058d10952f2d245684d11896e3afa568ca7b14f22e427a8cea91e962c7c2b88ca1157e22cc7a68c21147e30745038407162a2e347158f511e9e33542918b351e7a042c58689190bea304456882751ac22d246888bff19ea2fec4e98b55152e2f045e18c7d1d5e3bf254bcdad0d0e001c0cb8e81152d34467548f4b163e15c465088b31e9a30845038407162a2e347158f51177a3aa42b88a0719422c544598f4f166a3cf40858b0d163e3d2c7a68c21080e2e347158f5118222afc51f8c1d15a209d45a48dab0d0e001c0cb8e811a22246454b85dd17f53bf67218efc96c722145604a97952e2a545498b5916c639ac5398ef31ada19043258a689e9f2b0c66a4f51963e3aa47a5857119423d346108f5116162b747a74f51963e281c7548b350ae233545c78ca115922c54585874b1dc13d3e32a8b0c95a33aa42b88ca1162a281c6038ad11e7a2cd27a6cea90ae2328458a8a0715c22b7c59a8b0d02163cf27a5cac919a9347e5498bbf0f0e2a644ce8d1f047a3ca27a4ccc11a7e29f458e4caf94ee30525a6cb4d0a2e1b3411780f9028a084440184710e3a146a590cb21036219ec6574f4798f6328a701cb8d1c053d166ba8cc09e87171c6cf4f41933e268c7594b3d94fa2cf279fc8251dc13cf65c78ee09e7734fc6798b41039e330279cc09f1be13cde1b78e2a99f7130c67d4f35943a3cce7508c749e6330645228c1c9e5f335474f4e039c062fec20f8bf89e5b312c6394f2b9c1a31e2794c011168e19fc72f8b9314ee32f66ae8f091e3d38466518b0f961e29245238a431c2231ec5768af119793c9e7218a771d4d3c9650d8a151e0e3a8a791cb2f14ee32c2790c9df14ee305263cc1df199e159463c8f029e3f2e4c6dc4f1d8aca31e278dcf1313be3a9c5978e4319622c8c78ccc77191e3c4278bca4714863c5668b8cdb15d63072787ca771961266e3018a771ac227844ef8a790176343c787899a94c3266c53086170c5a0542530ca6113413c4e6b08d0e9e23159466e4f0f9d4e390a786cbb91d713c2e53b8ea71c862e4c6ae8db91e1323ec7684f0782aa280c4334f0597722a7411e82311d7230ac60f4f0393be2cc2780c9e313c2308c609c1ff18252c3e5238a4309862c3a77fceff13be29dc6584eff93c2309c77eca7b14f2314c4d04efb954a326c5994e0780ca1214426891f0c2e09443ab868d1c0d30ce5f58ab11865304e0328c129a3f2a9c5f28d1e9c130194242884d123e0e447044ef980ca12144268617009e381a692caa7177e3492684cc0b15463422624cadf154631226c2cb5d0d8600346c24ef793761b0c0258de69deb2d742ac89871b0937ae23582dd1bd53bce57484ff114602fa6ebc9e709fe0a546eb4ef195d20db420280be9ddf2d7c2f980570c6d3bb65ae85610cf2361264fca4d0e8a115c64f4eeb8e8a11f46f54ee995d21d1437d80be9dcf279c3a287fd1bad3b965ae81ad1b093b8e5ae833b1b093b865ae819b1b093b7e5af81ef0c6d37964e688ad1bc93b764dd86271bcd3b6e52682b5193d3b6652680a3193d3b5e52685f1193d3b56574859f017d3b4e4f3843f1bad353636b89c71a992f765388bdd05813b465388bdd021d3b3e5728c0d04753b365728c0d02dd3b2e55a8bef11192ce64fc8be516712af66018abd016d3b265f687ea994b286c6524ec7947230343324ec5942a30043db4ec3942a300426e4ec19472303426c4ebf97d62ac42744ebd97d62ac44574ebb98062af41274eb997322f943ee4c5d97ca317275bcb9917ca22f275acbe5173209ca560cbe5173213da55dcc011576053a5f9cab717e62b041304bf997f2274c4934eb380ca1214426862d1c112f265f68ab317912f2e5f68ab317952ca642688d316512e6e510846b0ac62e6a758ca210e8a1adc5cd4ccd8fd206bc66685c30d0135863f48ccd1ac131f619e8c7d075612ea595c33d165603442aa4cb1832632c42d84c15982a064a687cd0f0325) (ReplayFast.packedGroup 6 0x3abc598860313b627747e34b039f6a2c0c66e4b6f9f66382c7578a7d14ee31dc7538fd393be269a65ccccd153e0c140e38ebf18563d827e5ca770dea3ddc6718af516920e947e58cb911063f4c63b8eaf1662382c59189db13ba180c5b781df0aca337463b8eaf1de2390a65ccce315ea2d241d28c891f6625d46228e0b1d5e3a9c63b8cdd0aca180c0ef8e451d46338c6228e0b1d5e31dc66e856503be27744ed8bf715ea2d241d28c891ac22ad4559858507ba2c346558aad17ae3e6c63e8bb90a2a32e27e5c6f51eee338c57a8b49074a32246508b150d5e3e147d989751f96382c7578ea718ee276c4ee8cdd0aca180c0ef8e4513ee3df465589c318ee33742b281df1c1a27147e48fcc938730dc6e189c31f7127de6718c7719ba15940ef8af516920e946448ea319c63e3c63b8cdd0aca077c70689dd13b62bd45a483a51912328458a8349117e08246b08acd1fa232ac7e48bd71f3631f45528bb91f4e301c28a8807161a2c2c5c088051b4e27dc6ed4fcb99c6328458a86af188a3f2c62286f51eee338c57a8b49074a32246508b150d5e3e3c7c28fb316462b344e28fd918ee33742b2860303be38346ce8ce3188a328458a86af138a370c6234d9d9d4e390c12d8cab1f9a36747e78a0b188d3f665988ca1162a1abc4e28dc3188d3f2e61b8603152a31dc6718af516920e946448cdd0aca3a8c0ef4fd59faa338c57a8b49074a32247c78c7719ba15940ef8ca1162a096c65589c51c1a1abc5668fcf1b3a3f2a7ebc5151f0f3e1c6754fd59416311a7e9ccdd0aca077c5b7cc891d4532e675a8cb91af1334e6698ddc93ef27dc5b78da49f9334fc6718ca1162a22fc5668f8f157e2bd45a48fc89f53338c6508b150fbe3e3c5668fa89fa327744ed8fb312ea299408e80bd1c0d3ea66038515100e3ea254acb231d5e2cc454a8e429f532c2c7d48b0c9f9f360c4de8ef09b3b2c5413a8209139e274c4e68da516d62e0458585451aea11c46ce4fcd9f96282c6234fcb99c6328458a82090d5e3e3c6b08acd1b062f5c34a875b0df226f40ff8c7d139e27345528bb91f4e36944038b8116153f267e485c7087230747528b270c72181c58589611b1d3f266718ca1162a22fc57a8b49074a2b347c78abf1b46369c3038471164e35d460e854511162c2a7e3ce431de329947784fc588f20c146b74fc3873612bc23a8d751d4a2c2c5aa87c9170236927e0c4751615336660e8607164d3df64ed89dd1f5d269e58e8cdd160734fc58185649f7f184c1d28c891c1a34fc7da8e9d11063a8a581ce0d03bd3dc665581de9f0b3e1405d8f709f0b382c7578c7717fe2b3453e8a77151a2a247c28d611a1e1bd43018ea71c8a277c66e856503be383469f8b1d19c63e3c7bb8ca101e625740448b0316153dc67b88fbf18893dbe79a8f8f1f6a34fc7b74fbf97fe3d9c5918acb158e2a345448fbf183632844d38667143a3e3c66a8fb51a7e38340ef856519ba1bd43018c77191a3abc72180f312ba02247be49a795122a3453e8b23134e306c53e8b49074a32247068d3f163a3a8c44186f51eed269e0ef856519ba1bd43018c771d5e390c4d38cd919422ffc56680f312ba02245858b03168133667bb8fb51a7e2d027dfca7d1a5e338c7df8a7d16920e9437a8e9d110633627dfcc79163a1bd469f8e9d11062d02581ca7d16920e9455c8ab31a7e35d45818ea4934f328460d8bf717fe2b3455a8ab9156605b411c8883161a3ddc7da8f491e36207c3438c7f134e0a6c3cf8b0b189a2ef418283751b6e349c6d582db10262f347204fbd90622c227ddc75b1f731a540ff4fb793ba276c53281e905a238227dacc1b15ea2c727d9cd611a1d3ec658e8d3e9f5f14fc30281fe9de31d6c7784fad8b5637d27d5c4c906de201478a4fa9900a364a7d3cab515663e1c6e04fa58d3e36527d1cf671c1e2c545878ca119ba338c2b281df1c1a34fc58e8aef15e633ea7d0c4071f3f2e347154f9d88b2374a7cdc837121a07fa7cccaf315de3e5e55f8f939f2630827caccdb1a2e3e4e51f8c1c9a4728246914f91983a30627c7cacb158e3dea7c6ca311f171a7c6344f898c0a14fc7044f8799723ad2633cf671c1e2c3c6334f8592ea35846874f83988e29f45a483a5191229dc0ef8ea31ac227146878dc31d4d319e53e8b15194233746718565163a319c0ef4f7f93ba276c53286050a7e3822622ca65188a3be66a5899f1346269477c4f739d5e337463b4f7195122a3453e8a65188a1bd430180bb1ee2306c6508b150d5e3dcc7bf8f77163a34fc70681df0aca337463b8eaf1662382c4ed8d4b152a311a7c0ca1d193b33546464f7f99422c543578667183629f45a48bff159a299455c8ab3188a03cc4ae80891efa2c2c7bf8c7f17a232747528d3f1c1a077c2b28cdd18ee3abc5988e0b13b6352c54a8c469eff32840798b150d5e29f45a483a514ca31146ba8e0d03be159466e8c771d5e2cc470589db1a962a546234f7d94fa2b2c55c8ab3158e28745208a4519aa3c546388f6d189a2c0e5818c7e9ee72c8c7218eaf18ee33742b281df1ac2343c53b8ea712ea391453e8b49074a3dca7bdca1d1ef333546384f7795963cba7b9cc4514ca276c6a58c891ee627147514f75851a1a7c6cb4f1b99522f5c6894f7399422c543578dc3188d3dc653e8b49074a322453b8b2319c6)))) (q (q (ReplayFast.packedGroup 6 0x2d2c0058d2b17ae26727f9cf771fc631dc7578fcb164631847214ffb98663712801caaf177a2d2c0058d2b17ae2672630ca6d0e162abc5a7800b1a562f5c4ce500d8e963de261ccaaf1f5a027c0b58c391be13f8e7bb8fe3201a3ddc6308feb19c63e3c7f18cdd0aca077c57a8b49074a32246508b150fbe1abc6b08acd157e3f2c80189c51ff63f8c80189c519c63e3c66e856503be383469f8af516920e946448ca1162a08243578d611f962b346238ff304b632ac7e1810119be3eec5988f1b17fe11d4257839b16163a946ba8b8116aa36944c18bd70df233347828c7c9f872a8c6238ce319422c543578d611b863f0c5984ffb961a28c4508816d04b6360c65589bd13622f5c3ad86f903fe276c7fd8b3098c331846718f771fc633742b281df1efe3fac6238ce319422c543ef86af201e27146758a0b161a05b45188fbd1b05403e66e856503be3f2c7d98975188a3fc4722500d99c62bd45a483a5191233742b28ea303bd401e8038abe9baf33946eb8ba31695402e516810b18d1402654f8b4aa00f0f3c2568f929fcb2ab47e14ffb98fa2ee45528b4b0016332475a8c07100e31a46c98b0b14ae3fea78dcf1b0aa63f927ddc9db13ba3eea7e1cbd70df23ffe63e8bb91fad400e6719003161a28c47d98a77188a382c7538f8f19ba15940ef8e0d1a7e2bd45a483a51912328458a82091f962b347ff8cab200a3fbc5ff8fc2a00b3e3c6718ca1162a311c54f8a0d19ba15940ef8e0d0fbe2bd45a483a5159a2ad45598bf712aa210c66f869f1b2a31a4603831d16162ef45a5800b19522f5c6e050039f6629dc6228e0b1d4e3abc6718cdd0aca077c57a8b49074a32246508b15027a35846238aa31ffe32ac7dc892318ce2f5c800cc7d17723e1a7f7cf1b1fdd3ffe7d98a77188a382c7e88ea69ffb162c7fdc6551a693fe66718ca1162a1f7c5658ac71b263fde0858f789f7b131c6ca4f9f962a300414780e9184235d451a8f9e98c3338c7bb8fe319ba15940ef8ca1162a1abc6088f7f18c227146758b0d142205b45188d8317ae28446088ce319422c543ef86af1f1e3f2c5918acd188e3e0c2638a9f1c8631a45a78bbb063a26147de8b0a98c3304466e856503be3f2c7d98975188a3fc47224fbd968e0b5c78f4ceb938a29dc6718cdd0aca077c7068af516920e946448ca1162a1abc6b08fb312ea2c8c6238aa31fe633ac6718af516920e946508b150d5e33742b281df1c1a27146238ff31416322455a8ab31fea360c080823917ae337c65585ab0ec236f40658765190a30fc6248fbc99d739147218f831d4e040411c8fb719be32ac5eb8c7d0b5614546758c611bf93fd65518ce319ba15940ef8e0d15ea2d241d28fcb156a2adc5ec875119be16ac6fa816b19ca2d3a7f9ca0b17ee1aac6c1875119bd3fc65dd8ce314ee2e4c57a8b49074a32246b08a9f169e261473c8b471fe21d846a88caa9fe32f5c78f4d3b88be3de26a8cbbb1f6631147058ea713ba276c4ba8a6517ae35747848f0518fa100c2368e069ccf2a8c5a78985168e2eec5eb8f1e95e7204c7524f7f94ee328458a86af1646309c7578cb11c1631144e28f7f138a2c8c7578e4314ee309c6588e0d15ea2d241d28c8919422c543578fcb15e6311c6e1810104722f5c66f8cab0b561d8468984110eca32047338c3f1e3e354469d8bb5071e3b427bfcb0d02da370c6234fe39646309c63b8eaf1c1629dc6228cb113b627747788c771d5e382c6228ce31fc62c8c6138a771962390c7f58f7e9fdf002c2a98feb153e371475e828f1fdb12dc5844feb879e12b45844fe39fc6311c4e28c771646309c53b8cb119422c543578dc302da2c347f08fe990da236c5844fe797722d2a7f1cc771646309c53b8cb113b63abc70589dd1de13dfe7e58a9f169e2eec4c28b4715ea2d241d28c891f963dfc5838bd71fc53f966e58dc510620a3c5844fe38ec23c7a7eecf051e113ef67de8d3a9fc32c8c63b8eaf1c86309c53b8cb11c162e9c7db8c9b177e2e9c63b8eaf1c162c8c6138a771962311c4e28ca1162a1abc7db8c9b17ae370c11c810115462bcc57a8b49074a3f2c7ef8cc11fc2328458a86af18ee2c8c6138a77196227145798b931d5e382c57a8b49074a3f2c5d38ab5156e311c6e18aa304c6040466f8bd71f6e20c464d8df71fba05aa7f0ccdf161231241668ce516953f7e28a87611f4d3f766328c811cce2cb478f8d5d047a3c22579cbf71b86311a577ccdd0aca077c7068d3f163a2bbc5798f909f9b33742b281df1c1a34fc58e8aef15e63f327edc0c1145e38aa6cec4c906de34d27ecca7d1e553f36264836f1f2127de045815d060a3e52633c9dd13b63e6a7e3c41b15562ee47e349c393ba276c08e80bd03fd3f1e3158fd69f333e644d34fbf9d5e390a7e5c0bb1f953cae30983a51a5e33cc66f8f2a9f7327744ed8c070a2a348c63e4fad956a2adc04f8fac9f0b0a3434f8da71a66132469a4cd99b4e363c2e38cd89f973f2c5b78c450dea180c7c28fb918ee3efc0ef856519b93e163018a7d1f962dbc6228f851f8e270c63b8c67117e27dc58e8fcc9f732dbc5918eaf1662390c4ed89dd1de13f3669f8e0d03be159466e49c396de2c8c7578b311c86276c4ee8ef09fa729f47e949f7942e28546d14fc796de3f1c7da86f51d393f1e69f8e0d03be15945918cdd18ee) (q (ReplayFast.packedGroup 6 0x3f146554cd996163fec5938c1d11163364441878d188a3d0c6314cd997fe338c7c78c7719ba15940ef8e0d1a7e3f8c6508b15117e2bd45a483a5159a2afc7d98b231b1e369c66c847101ca3a9c6ba8ea51c1605846228fd51c853fd67f18ce315ea2d241d28c8919422c5445f8acd1f1e2afc55c8ab31ace2c2c7fd8b27184230745ea8dd317fe20fc52c83dd19553e0e6718ca1162a1f7c5668f8f157e2b2c56385851b3a28345188d951b260e8466a8c1d18e22c9c51286071c55297e3a88d82939f0a346d14c639d4e382a619cf8f19c631dc53b8cdd0aca077c7068fe319422c543578b23159a30cc7c78ce318ee2a8c66e856503be38347f18af516920e946448ca1162a22fc5668abf1f962ef45a58677130a30d46458f9f1aea34242388b27184230745e68dab06ea32ac1ee850d14b130ce5858c331fc62b347c78ce319422afc58a8ffb164e30744458c7714ee2a8c66e856503be383457a8b49074a322445f861d0d5e35847e58bf718c631144e28a0b1b0626f436f875117ae337c0348cab0ba23ebc2ce8da7139e31f452f8f05199930ce6198c45138a282c4418f831b063fd472180891fa930ce7f18acd1f1e338c6508abf162a3fec5938c1d1116308456f8aa3117e2bd45a483a51f963ecc4ba8e0b18c63a9c3c685211e86337c04485ab1c8a38046838b4e98c73f8c5668f8f19c6328455f8b151ff62c9c60e888b117e2bd45a483a51f963ecc4ba8ab91566382c75385c719b236340448803180239146ba8b4f18c631fa7fdc607146a25847fd4d0995463f2c6718bbd169619dc71c800b18be29dc7f18c0519422c5409e8d611f6625d45c18a4d0c0e28d45848263096e32e46228e0b1d4e276c4ee8abb1a122fdc71c8ce318ee33742b281df1c1a3f8c6028af516920e946508b1508462b2c5638d75157630cc7d98a77188a382c7538fe31f9625d44e58ee7172639140798ce318ee33742b281df1c1a2bd45a483a519123f446558fc913ba276c6b08a0313fa2f5c7cd8c7d154a2ee47d48fa698670f1c4c48cd518e134266848dfd1532301c0e38ee718fa2e4c6918e449f3f2ae45598b9717a2374a65ccbbd18ee3f8c6718ca1162a108c30e86af1ac22714505888304420f1c6c189c1135a26c444486df0e8e07fc71289cf13a227e45b38db1197231f27decfe319c6328458a86af1d5e382c6228b31138a220c6e14c2d985a2afa7fdcb851c5533ae5c28ceaa0272b347c78ce319422afc7fe90129fc7279c7f14c2d853a08947c95015a02a2afa7f4cb0b18d20c746ca4b459ace2c2a78ec1df1e3a3aba7f9cd3119b931867788e429fc73f8c7bb8c611eee3fcc6718f8f159a32845a28b0b1fd22c346089013188d3fce7f18f771fe630b46718b0d14623e3c66e856503be383457a8b49074a32246508b150fbe2b3455f8fcb15962b1c6238f1b141a32ac0698ffb073611d46ba8b0b1f7a2c9c60e83a10b1640446c34ffb9542311c6718b0d14da2f1457a8b49074a32847c78acd158e3fec1478f9f1612308432a84b716163af45de800b130a33946958deb1916121c6f88c331b9531867f58ce315ea2d241d28c8918c233742b28ea303bd31866718c3718c22c3453b8b23184e31dc65889dd13b63abc5508a6d1f962e9c5658ac71682405c5a08c37141a338c57a8b49074a32246508b150fbe2b2c5638bf70406034c66f8b070d3e402c66a8c70a02f405c7e189dd13b62bd45a483a519122c8c16b84751c862c1c08e80bd03fd3f0e7e18aa1169e002c6958bd713393f0e7218fc319362ee45a5800b1a563324744899d1be218ac2858ceca02f338c5868aa114da2f1457a8b49074a328458a8f8f159a2b1c7fd8c01051e03a45848c211aea12dc5178b8d1d7a38ac005898519ca19546958deb1916121c5858df11b962ef4619501590da236c7c94ced99da2b02630ca7719c62bd45a483a519123f2c5918c27174e3a8c0ef856519ba31dc7578cb113b627746308e4318ce326c7e38b07023a02f40ff50139462338c6508b150fbe2b2c5638a0d19aa31c44128b871dc2364c6c387c1074238ac69b4ff98dae3fe2808c8251ef13ef65c48a31080e33ae32a8e2a98670c645828a9b17562c92616cf771fc61c2c5578a6d1f9630e46168c33051e2c2425b8ebd001634ac5eb899c985b29b43858aaf1ff60a3c58484b71d7a002c6958bd7133930ce3858aaf14da29dc6eb8c3312e637e42238abd096e3af40058d2b17ae2672807c2991be13f0e6718ca1162a04f45658ac71a76348a7f9cce31fe62c345918c771d5e3f8c7e18e4314ee309c6588a6d1eee3f2c5d38aa1201e2a846238a0d19c6328458a8b2318ee3abc7218a3114ee309c65887df15ea2d241d28fcb174e2fdc10180d31386319c6608c9b19be2ee434f8b4b18d2002c6038cc917ae3ad2807d00f15d60a3c6eb8ffb186637e44b9844718ce2af464d809f177230b46f8500f954229b458484b71d7a002c6958bd7133930b66168b4a9f873ddc7e18a6d1f962a845a7800b1a562f5c4ce4f7f960a372a6d2c2fb16313c6e6718b0d188e28345188ca1162a1f7c5658ac70dae3fe466a8c71021606546ac8ee114a234da7e1cb9314da3f2c5508bbb169e19dc4c28ee7168e17a45eb8f1e9fe73fcc7bb8fe30e162abc53b8b23184e31dc6588a6d1f962e9c6338c9b1772) (ReplayFast.packedGroup 6 0x2c1c6cf8fc71802326c6eb8c67059a390c7008b9305f60a647b24c6d961a28342f58cdf19aa027c6388a2d104a2e1c6c38ddb18122dcc6fa8c6d1695318e7de8f1d1542280c5fb8fe319c62bd45a483a51f962d045de8b4b001634ac62f8c5118c62d045508bf719123eb466f8451160e0dd48074c63961a17ac66f809f14da37c2807cd6f1bfa2a648074f1d94063ef47f18ce319422b347c78fcb1e3a2c2c5668ca1157e34d454f8bf715ea2d241d28c89156a2adc7518b4103be159466e8c771d5e382c622864911e22c3466f85ab1866380416681e719ca30fc75e84431be930ce54f8b15159a281c54c8adf1612308425b8b851d7a38ac33b8c010ebe30ca78ecfbd153e280c7f18ce31f962ef45a5800b18be2fdc57a8b49074a32247518b4103be159466e8c771d5e382c62287990c9223c45838b0d19be0dd42d58dfc9f5332245918ea31e3a3ea25cbcd2b1bd92a5666f8cc094073ef46718a03161a2a545068f8f1fc62b346508abf1b3a2bd45a483a519122c543ef88bf1f962c8c5658ac71d46077c2b28cdd18ee3abc5988b971f1e338c57a8b49074a32247de8ea303be159466e8c7716622d045018b0d152a2a845068fe3159a328455f8d9d162a1f7c45f8fcb177a2d2c0058677130a314461a8b4718c6369c7c28c030b8e337c60e809f15e52e5e5858fa91b4e33542e38c711a9e34da7d4caa1011234c4721830918762d3a579c7c31ad13df65a38f1e952b2a7c54a4a039f7a2a8c5018ce315ea2d241d28c891f963a8c0ef8f8f0aca337463b8eaf16823f8c6508b15117e2b3455f8a6d16623df47c78ce315ea2d241d28c891f7a3f2c5018ea303be159466e8c77166229b45518b411a7e3f8c6508b15117e2b3455f8bbd1aa62d2c5a38ccb0cee0ce46318af3180236947738c21172e3ea27becb0b1efa2a8c5918bff011217447218b0705f6106c68e4f7d9efa30046eb816b1a6a369c1468e9119bd336656f8c209a632d0464480890ba2200c7218b071aea2eec17d8cfe9f8b2c8c46c850d1f8a390a748c5571f5934d64b0888b1a693ea63af8d7494072a8c54a4f7d94b2363c60e8961164d2a5653b8fbd1fc6338c57a8b49074a32246508b150d5e3f2c5918c27174e3a8c0ef856519ba31dc7578cb11c1631145058a951efa370c5dd8b4f17ae3edc5838a030016326c6648fa91d693ef64f38fbc9b4b2b7c7eacbcd193d3ef66718fe31f062c347de8aaf15ea2d241d28acd1f1e328455f8b151f9629b47ea8bf70f1a0f742908da514da2abc5de8b4b001634ac62f8df1155e30e414c8cdf1bfa0dd46604da596163fec5938c1d1b4a30e466f4fd59f7a29b46718fe31f062c345578ca1162a3e3c7e58acd1faa2b347e58f8f19c632847f18f83161a3ef45368aaf177a2d2c33b8e911a62338c7f18f83161a3ef45578fcb177a2d2c0058c5f1a562bd46a98ccb0cee29b45a483a51912328458a88bf1c1a33648018c1b1c1a3f8c6718af516920e946448ca1162a22fc2ab841b19be32ac1468da317fe342260dcc391be2337c14c828d1bfa368c1ba8bff1a1232aa801cfcb19c62bd45a483a51fc63ef45368f83161a2abc5de8b4b0cee383466c8d531996400c7068d3f1fc6338c57a8b49074a32246508b15117e09d42118c1b1f1e155c20d8cdf1956274c6ba8f9f17fe21bc70f8da29a6334c453b8b23184e3e3c6718cdd18ee32c47f18f83161a3ef45578fcb177a2d2c0058c5f0672328458a88bf159a2afc57a8b491a062ffc52c8da3183a300c21c828d04c612dc6bb881302763a946fe855719e5340e6818a771646309c7c78ce319ba31dc6588fe31f062c347de8af5177a354c6658b47155e3f2c5a583390cee29b46508b15117e2d241d28acd157e34fc66c8c6315e5340e6718fe31f062c347de8fcb177a354c6658b4714da3e7c8018a771646309c6718cdd18ee32c47578fe31f062c346508b15117e2bd45a483a51f96155c20d8cc11a0627747f18ce319422c5445f82750846306c7c7850d1166368c7838cf508720a345fc4d039a060a346d188d919713f565858ffb18422b7c7ea8ff49b4b3f8c4458a6d14ee338c6508b15117e3f2c5918c271c1a33040ef856519ba31dc7578cb11e862ffc0448da49fab30047488dd71db219dc5d28b4a9feb3f8c5668f8f19c6328455f8b151ff62c9c60e888b14ee22fc57a8b49074a3f2c7d98b2314b2363404488030b8e2cc47538c771c8633745c98b4f0aca19dc0ef8c351c1a3fd46ba4e919802181c7738c21175a2b7c64f4bf9994a2fe4748847a95e729646d18c1d180610e413184b715e635da631ccdd18ee3abc1d28b2317fe3e7c6ba80f31973390c5eb8f1e9a1314347cf8d749f8b359c6ba4e1f8fe63a924e9c50d1166368c7838cf50fe627044e98bf91d22387a66ccc0108e230ce7738b971ae936966d28e429f7b338c7f18f83161a3ef47f18ce319422c5445f8acd1f1e2afc7d98a7718662ffc66c8c3317fe3e3c6718c77154633742b281df1fc62bd45a483a51912328458a88bf159a2afc7e58bbd1696002c6728c5f1f8a30cc5ff8ce318ee29dc66e856503be383469f8fe315ea2d241d28c8919422c5445f8fb3170629343038a351a122c242a2886f096e32ac7528cb907ba31146d18e0b08723a9a7e2cb271842307456f8bcd1db2300452c8bf707ba))) (q (q (ReplayFast.packedGroup 6 0x2c547d18d17196631dc5188cb11b8618fc3538e711f593f3e6318b6f188a311c50589c51de22b347b38e0f18f62c8c6138fcf0d5e18fc35389511cea33142618b15161e3e8c72b8e711c92026463b8cb113ba340c62289db13ba318c630800b18be19dc54f89c51de23f94623811314fa318c58e89c51de230145668f671c1e31ec55c8ab30cee261461a8c8b1b1601a40948f2b051a2d3414681130c0e368c6b98bff12c231225a6cc1919e22d346d28e23180231ba5a6cd17111635cc6d38b4d1802305a6c5c00b1d0e19dc4ee8e5714fa3bc46028acd1ece383c63d8c631e92362c5fa8ca51b7a306467885c71f3e345c6d28c0100fe274c7834fe59fca29f45668f671c1e31ec6318b31183233c42e38f9f1a2e3694600807f1eda29627f2cf491fca35bc6fe8adf04c62c22630cc771d5e2a7c7e58b23169e3182681ccb3146235ac6788d331a0636f27e7cd61153e311c5058c6316de3f2c7d98b23184e370c6c18ea719622f5c4de89b118ee3ec47e781ff1c860b447eb4d038d3e32926b5c4c91fbf0e846ca4fe5974e14547db8c9a9edb14347b64b318c0e28d41e38195143d31267118d1693a722cc7b64f9f8ba2222c6d34dbd8c0e28d41104fd797762d3c63e89851e0a39e45a38f0a9f6329f47d84ef194ee3bc26dbcab515962acc5638ca91d1236dc68982c91bd13bc66318b6f188a3bc45fb8b23184e34bc54f816d04723d247eb8c6316de3114697816d1ece383c5668f9f1b793f5e74e8b03161a31dc6588c771d5e2c8c7eb8ba69f3f401c4a18cb29de329dc7784bd9879e12b467d4e1f996628c46ca4ef198c62dbc6228b23184e311c69789c51de23fac6318b6f188a34bc4e28c471416387c5668f671c1e31ec5918c2717b22c547d18c77196227747cf8dc3196618fc35389511462395c7388e491b26365434f8a1f194a289c2b74ef19d3a32845818b1518ee1abc6e18cb09c3f29dc6318b6f188a30445918c27174e34bc54f8e1f17ee05b411c8f491b7a3a745818b0d18ee3abc7eb8cb09c3f311c6318b6f188a282c69789c5153e30445668f671c1e31ec7e58b23184e2f642618b15161e3e8c6508c771d3a3abc65889e713b627746e181130c7e1a9c4a88cc51cae39c47248e4b1f3e32cc5188e1f194a1a7c6348c07063a345c5de8b4b130a322c71182d71de2390a7ebcfbb1c862f5c7db8bbb1fae326a6decc6316de31146de8bf718c634bc5b78c45047204047a48a7d1e56318c5b789d3188e2a7c7e58fb3164631247e98d6108863a9c5988ebd17ae3f940058e43195234c26decbf7153e318c6978fcb1ece383c5918c27159a2ad4559816d047232cc7a48b3f1f3231dc7578cb11f76390c5eb8b4f0ec2375c6de4e23977a318c53e8b1d1a7e38340ef8565174e31cc6938dab179a2c24081881318b2313439e81a900f6388a70fc2210ade294c1418ec29f3f311463189dd13b631dc7578a9f16463e7c70f89dd13b63eba70fcf491c3e3f2c55a8ab317be2e4c5dd8b4f0ec23f7c005898519523a245a38d6b1b6d387e7788e429f3f318c4ee89db12463ebc7a44dd79952002a4e9ca9f1646309c5d38c771d5e32c47dd8e431f6e2eec7ef8c9a97b3108c3578c631a5e311c7b38e0f159a2dbc62289c51416360c6e18bd90ea22cc463b8a7d1606403c7958e9d13a61f7c3578c631a5e311c7b38e0f159a2b2c5638b6f188a27145058d831b861d442638b3118ee29f4581900f1e561aac4aa8cb31bae3d224e9cc49196628c46848b1d1a7e38340ef856519b9342650a8a1b04413fb65b38b651c49312654f8fcb156a2adc2d58df502d622046728c851d7a31247f64c1b9996359a801c787185d34be53e8d2e982f2ffc63f4d638f0e2abc68f8d63182e3ae2541c45f1e653e165418f8495e7236c4368cfa9f0b3c0c4d34f258c260e946448f251c1934c655a8ab31a61403e59f8f989f6327844d34abd888e2af260bc8010a1638046aa8dee9ac72a8c6328c41059a00446b18c171c0134be30983a5191234bc7518b4118f23ec27d6cd93104a287a6cfc62b1a3934c63b08dbc9be73d9c5658ac70406034c7958f490d3e375e8058f32951f3f4c6584f498c260e946448d2f195631e47a44f259a7e2c7450b89e113c6286c7928a8f09da07fa7efc9371fbd31b65c28fda9fc72afc0ae808b1f25318e6718c631e3a2c347f18c1119422b347c78fa9161631b461b90110c923f2c5fb85eb1bae382c6228a6d153e2c5445f8af516920e945918ab5156e2d0466f809f1be219fc4c68011036a30fc5a38c3b1bea37cc69887291806367c60f8c0117463b9a6ebcaf516920e946448eaf18ee33742b28ea303bd280e1188c1ea0232b2c5639011145a33546385011941a338c6508b150fbe2b2c56390111b2531b66718ca1159a3e3c6318fe31ece383c63d8c6d162a057450189f698db2c347c18c469f532afc2e985771f25280e7fd8c209ed7174c7b54f1d82ba022c5844fbd8d921cac5844c63988e338c7c78acd19422afc7f18c63161634d47de8f1d1542280c5fb8af516920e9458a83490fbe3f2c55a8acb156e2b1c5a08fa918da3e3c6718af516920e946448fbd1d46077c2b28cdd18ee3abc7e58fe31e3a32845668c6316162a847d48b41157e34d45018bf7162a22fc5918c27174e29dc5368c33196230e466f845109b6) (ReplayFast.packedGroup 6 0x2e74773828f161236dc23a84af006e2f746bb8d211d9d36de6db8f7f164931be5d38bb918ce326a55eca6d1a5637c46238319013e2a6c7758aeb051e2af2795cb2318ee3abc67b8e429e6f2c546508e9d1de235ce6b9800b15563f2c5368d2b17ae2672577ca310fbe3d9c5658ac7141a35ac57786071e6e3a845c58c749fd335d47064ab9970638926aacd551de22ae46318fb31ece383c5918c27159a3fa4581900f1fa632cc7538cb11e563d9c7078acd18c6403c6598a311f622c0c6b08ef114da30143ef813d155631ec5918c471c4630447d58df9001626146958cc91d0e2d1c6378bbd14da3f2c7e682fb0c163c7a7e6caab1f9635fc04f8bd71bd931be7218c6f18fa3e6c4f18fcc9e57311c5188d6114da1f7c5558c631f963d9c5658ac7141a3cac0058d2b18a226746fa8c69169a3d243158c169e5728346b087df027a2aac7b38acb158e37e46088d051b262a0c63e4fe99aaa2ae45918c2718ee32c47f48c7713ba276c7578ef114da2aac5918ba7188e3cac7788aab1f96002c6958bd713393cae6628d051e56326a60bca8318f9280e5d88a0298df2b347b38e0f18f6318c8078cb31f562ef47788aab18de119c4e74c6f980a3bc45558fcb1afe027c5eb8dec939f201c75a4e23941a3d9c5658ac71b2a364c34f8ea11fb231d41d6810b1e913c966318f251645362e5558ab118c63f2c5918bb91696307c68a8cc71e4b1e1c7924d0594da2aac7e58b991772307c68a8443161237c457c8c3c9e4b18ac7924cc59f962e9c6628d0516953fa663b89dd13b63abc7788aab16462e9c6238fdf19363fa45d38ef118ee3abc6238fdf19362c8c6c58985168e19dc7788a6d180a22fc6318fcb17262eec7738c011c460bec1d68f1f1fb22ffc4e74e2380163a1c6958ef115563f2c6bf809f17ae37b26c5cc671c853fa66628f2b9e5629b45558fcb17262eec60f8d1508862c2457d8bd71ec93cae7cd8e42998b31dc7578fcb16462d3c7cd8e429fbf29b45558ab118c63f2c5918bb91fbe2aac6318fcb164634ac6648d031c86270c7a48467198a3c327efc00b1696307c68a8cc70f0e119c792ce4313863d226aacab91de23f3c6aa8c631de22ae47e78a7d0e22108c2ab841b188e3f647a48f2503be159466e4d5598c63f2c5368b23184e3f4c6588f1d1ac204f45558c471aaa002c6958bd71339348e5bf86e11672100c0ff4cf7823a33da7e7cf1d14da301409e8aab18c63f2c5918c2715962b1c63b8eaf1962276c4ee8fcf001619dc6958c5f1d1230d471c8c471a463f2c63b8eaf13b627746318fcf130a2d1c33b8a6d117e2c8c2ab841b1fb23d2414689c31c862e4c5dd8ee71802368c5ff8bd71e3d348e6f8899d053238046fe8adf180e348c7a489c31c862e4c5dd8d631dce35966b28d67157537e65068c771f963d9c5658ac716962dcc5dc8bb1199a31f444d8a831a792af66e28abd1bf12d367b38acb158e042c7994df5956a2adc604869f1fb2027c6fa4df3941a3d9c5658ac7182218d41e784ad1b263e544128f32a017311c5068f6715962b1c06982031e923f6434f900b1e65355663b8aab1d7a2d2c11884430e522dcc5dc8ccd18fa226c5048d3d17ae301c6f78d551bf92ae66318f671c1e2b3455c8c771606403c74e8df318c62ae463b8b031d3a3bc45368aab1f961c2c6b9800b1a562f5c4ce4df39966318c63b8b031de229b453e87df15563f2c6238a0d1be62d340058d2b17ae26725a6cfeb14da2aac7e58ebd169612dc2218ba3161237c41478ee7131935ce7e58feb188e1c2c5368aab1d7a2d2c25b8443174a2c246f88adf051e34ac76b4ab99646309c7578cb11572318c7e989dd13b63bc45368a7d0fbe2aac7e58f671c1e2c8c5d38c471ae6002c33b89851a5633247438b47169a311c6318fd31de229b45558fcb16462e9c7ef8c471de229b453e87df1556318c7e58ba7159a2e4c5dd8d031dce326c5048bd7133a3c7c6f685e9061a3a747958d7f161a1a7c3058a311fd13f7e72189c31e923f7c6318fd314da2aac7e58ba708ce37b42858f0d18ce326a7efc99d0c56319c64d4b4d994232cc74e8a31141a37cc6f8899d013e142c795869f18d2301c5a68e431f36326c5dc8ac09ae73bc45558fcb16462e9c6b98c470fbe3bc45558fcb16462e9c7ef8e43193a362c5a54d7399423a747f58b4f1696362c7214b4d9556318c7e58ba71a060bec64d83e91e91362e5dc8f9b193532767b38acd15962b1c60890071ed63a745858b0d146228346c9882519393f7e5668abf1de22aac7e58bbb169e34546089007183a3a745868a31141a3f7a55ccc631fa627744ed8ef11f9e002c6958cc91572311c6318fd313ba276c7788a6d15563f2c5918ba708363d244e18e431a063f9464d4ab994da3f2c5558bd71339348e5918ba71f8e0bec64d8d231c853f96201846d03fd318605786bb0256365a681c7871a5233162858dec9f9f3c745558fcb16462e9c5a78b4b1c862ee47cd8c9a9de3318c5b78ef11f9e31144418d2e9f9f29dc7e74e75955a2d2c68a815d19f53f3e7e78c631a5d387e63e8f051e1533c6264836f19e13eb66338c9a9f9f318c5b78c45138a2b347b38e0f18f62c8c6138c4714163f3c6088f1d1ed63eb450589c518c63d9c7078b23184e2b3435787df1b86360c65884c718ee403c70f4fad8986)) (q (ReplayFast.packedGroup 6 0x2c543ef8fcb174e3fac0698203198a3d247ec800b0d3e34ac6648c691a060fa464d4e6f991a3f7c64d8fe51e92119c1d68a5b1fb2307c34f8677130a31a46ca8c351c723b9c6458c0718223eac3058e6e9fcb27744ed8fe49b87318c5b78c4514ee318c6978d551ede31dc5918c2719623cd47f08b0d19422c54357816d138a370c6234fe194ee3f846318d551e6a3ed46508b151ede31dc7578acb19aa28747e58f671646309c5638cb114da388c6aa8f6f1fc23cd46508b151596335450e8f67158e2fdc3858fcf1919388e7118c3917e23cec7e78d7319193f867f08fbb188d3f866318d2e9f77318c5b78c4514ee27146aa8f3519422c543578f6f18ee2b2c66a8a1d1ece2c8c6138ac719623c746e18fbb1fc2220c6464d5594ee355279bcf6715962b1c541500b97ee402a79eca331e7934167b38acb158e17d47994d559aaa318c6974c4395563f2c3158c431a0935566318d551e6e0f747a485851de229b45fb8aab1f963d9c7078b23184e2e9c5668d651d1a32cc59f8f9918ee3abc6588e431b16002c695899d1e4a3eb26c5cb231de235545fb8c631e6e0f747a48d651d1a2b342c28f671c1e32cc59f8f9918ee3abc7218c2719622e9c6c58c67193535966318d551e6e14847ec8ef114da2fdc7e58c389e6f3bc45368d5517ee2b347b38e0f18f63f2c5918c271e6e35847788a6d1aaa2fdc5558c631f963ecc7b38e0f16462b3409e8d6518ee2c0c8078fd31f623a747538feb1b223a2472189a71bf2318c63b89a71f6235847e38f9b18f937e66598df9001634ac4ce862b1f3631f26fccd611bf2311a6b2cef114da35545fb8aab18c63f2c5918c27174e3abc6588fd31aca318c5fb8ef11646073c36b8fd91e563bc45368fcb18713cae5868e9d1e56270c7214d659e92388c7468e431aca002c695899d0c56319c64d4d6598c63d247e98ef115563f2c5d38c6719362ee46b28b4a9e6f2c547d18ca118ee3a747578cb11fd636447448e431e6e31bc55e49a794fa278c4d34d9197ee318c7b38e0f1e921b5c6b98cb29d1b29b45558fcb17262eec17d8e89133a3fac7b5898d036a3b9c61d8e8d1b21388e6318f491fa627744ed8a6d1f962c8c5d38f1d1f8e326c7448f9b1c853a265558b4f05f6310a795cfeb14da2aac7e58b4f001634ac79c4d559de22aac5668f671c1e31ec7e58b23184e2e9c6aa8fa318ee3abc6588a6d1e563a247958ef1159a3d9c7078c7b1aaa3e8c63b8a6d1646309c6588eaf162a32842618aab18c63f2c5d38e231e5630147788acd1ece383c63d8d551f4631dc5368b23184e32c45558ab11f962b2c5c98bbb1f3e119c6238a5b183e002c33b89851a5638e47738e79168e35c473e8ded19fe3c7c6ae850b06322aec30589471e122bac57f8ecd15362e746354f9f962a3d9c7078f9f17762e4c60289dd13b63bc45368a7d159a3d9c7078c7b1f462c3c2618aab18c63f2c5d38557083639d46238fd91e92002c33b8985051a34ac6648c351c723b9c5a38d031802326c5048e8717fe368c07d85e51cb239b46918d171ace016455d8c4d15d6084c6308cd69d0f2eec7e58bd71e3d3e7e6598c051de229b45558c631f963d247cf800b1a563a1c6bf809f17ae37b2711ce431c4627744ed8cf69c473d2420d8467075a311c6598fd914620a347118de3001634ac6648ded0a163c346338c9a9c473bc45668f671c1e31ec6318fab1a2e388c0448e710bca369a744ce891c863b3c624800b1a5626743158c6719353b3e5918acd1ece383c63d8fa318ee3abc7448e4313ba276c6318cf71e9131267788c47174e319c6828c9a9acb2aac5588bb90c562c6660f8d15198d34165558fcb177234145a54e89980a3bc45368b151556318c7e58f671c1e2e4c5dd8e89196628c458c8b151ece383c6028e8919662e4c7788a6d19422b3463d8fa3161e2aac7e58ba71f3e2ea400586771a563144773899d1be230043c38c9b141e3bc46318c471bea027c6348fd90b9639c41468cf10bca363258ccf4905f62c644ce860b131a06d47738c3b1d1a2d3c6c8cd1515f63642744cbbb17263bc45368aab159a3d9c7078c7b1f962b2c5638f1d1cea002c33b8d2b1992317c7448c351c723b9c623899d1be2340c17d82991c0237f456f8d649bc73f2c5de8f6b16952ea67b38acb158e042c7994a5b977629b4555844304623ca46f64e6f9ace36ac5e68aba9f3f2eec2618ef115562b347b38e0f18f63f2c5a78d1518223dac66b8d170b8e3e7c47c85d10bca39bc7388d2d14b627fa795cef1159a3d9c7078c7b1aaa3e8c63b8a6d1646309c6588eaf162a328458784c315563f2c5d38e9d1fd63cac63189dd13b631dc7578ca11de23d9c7078b230e16034c6238cb31e92283480580851d3235145d48ef11556318c4ed89dd1fd633144c28c8b00163a246648d2b0cee311c1018fd9015e034c7a4870b14da2b347b38e0f18f63f2c5d38acb158e2e4c6818ee71936378c2f48d2318912ea667b8e429e573cac6508e9d1fd63bc45368aab1f962d3c0058d2b17ae2672795ce431e5631bc5a5800b1a5626743158c6719353cae7b38e0f159a31ec7d18c7718c62c8c6138cb113ba276c7958f48957b3f2c5368aab1fd62d2c0058d2b1be2339424383391cc626146458e7d1ae239e433b8ab115962b1c6238abd0886142c14c8ba91756) (ReplayFast.packedGroup 6 0x2d145518ce315ea2d241d28c8919423e3c6318be1159a40545dd8b4b001632a46898cdd0aca077c6558bd71a61344e566901518c62f845dd8aa3169626145a38e791fb92d167bb8723196231dc66e856517763f8c5a581df001619dc4c28e0d1956317c6548b4718ce2d1463e8c0706ea2c2c5eb8d3516fe344c67f8d509efb2c348098f8316163ddc61682d71ef93ffe7228e431d5e3a9c63b872319ba3ddc2b28a9f03be35546558fef08ea2c2c8098b0d17ae3edc7ff4d5197fe35d45c48dda9fbb31dc7578e0b1646309c6588b931776318c5f08ba717ae3edc78f8d5d1fba326a66ccce315ea2d241d28c8919423e3c5668fcb188e318c5f08fb312ea31147058e451d5e3a9c63b8cdd0aca077c66c8ce31f1e31147058eaf1e362a8c5c98c63194235845f08acd17763f8c5a589851cf22d1c6a84cd9995633647f88ce31f1e31147058eaf18ee33742b281df1c1a328457a8b49074a318c5f08acd1546399c7bb83250a422eec66f8fe3169616ac005867718be2d14700837518662c2a7f8cce31f1e31147058eaf18ee33742b281df18c632845668c4717c23fc46718f8f188a382c7578c7719ba15940ef8e0d1726318c4fa8ca1162a22fc57a8b49074a2b3455f8be11546399c7bb8bbb1fc62d2c0058677130a317c61a8b47168a0dd45858bd71a6a3fec78f8c2117fe270c6d04ff1961a404c7c18b0b1eee30b47f84cd9961a404c7c18b0b1eee30b47f84b459546338c6508f8f159a2d1466c8d6e98cf145449b8f869ccf338c7c78ca118c62f845668761202a399a4e7c5f51ef13f2e7d98b231f96311c6318be11f6625d45918acd19c63e3c57a8ca1169235841d28c89139e338c57a8b49074a32246318fb312ea2c8c6338f7118ce2a8c6718af516920e946448ca1159a3e3c55f8bf7188e318c5f08fb31646309c5658fdf15623f8c5dd8b4f001619dc4c28c5f186a39e45a38d711cfa2e4c6ec8f8f19c62bd46318be115462b346508fe3169e2e4c4c28b471cf22eec5a483a519122e9c3918f7717ae248c6dc8d5d19563c240ef8f050aca337463b8c9b1d5e382c7db4dd9996231dc66e856503be38346558129124601a47bb8b4519be2c9c6108c1d15be270c38e8dfb1bb22f5c394865110022a447858db91536251c3058b9d1d993f7e5518ce315ea2d241d28c8919423e3c5668bf7188e318c5f08fb3159631147058eaf1d4e31dc4fa8cdd0aca2f145c981df1c1a32ac09489231eee3f8c5dd8b4f001619dc4c28c5f186a39e45a38d711cfa2d145938c2115be270c6fd87290ca220046ec8a9115362e745eb8db91aba251c3058ecd1e113dc67228e43188a3abc7538c770e4633747bb8f710ac9273e58690131f062c2c7bb8c2d1e36273c5668f8f19c632846238b0d1f063ddc8098b0b185a0b5c7be49cf9c8a390c6228eaf1d4e31dc66e8bd71f6e159454f8bbd169631f40ef800b195633244e74fcb96de311461e8c47138a2fdc7b38e0f1646309c5668fcb1e923f7c7e58f49188e318c3918a9f1d1a3a744218c630e463a745dd8be11fd62d2c4c28b4717ae3c7a7efccb118ee3dbc8078c7b16063e8c2118fdf18ee318c5f08aa31776269c78e8fb117ae35845a58fe518fa07a464e4fdf996628c46848d6115de31dc5668f671c1e3dbc63d8fa30fbe2c0c6238a0b17ee210c4aa8fd90d3e31a45eb8c071e6e31f454e8bbf1f4d30f67218eaf1d4e3f4c63b4aef95de3a7264ec2d103fd3a366318bbb1d1a1c8c5b78bf717c23d9c5d38acb158e32847da8b151a7e1f7c70681df17ae3edc2b28cdd19363f945a78feb1f0232727f2c00b130a33245a38eb50f223c7a746cc630e462dbc5f08ba70252248c74e8fb51a7e38340ef8bd71f6e159466e8c9b1d6a3c74620898516953f2e5918c271f5f35546588c77134e3ec47d74f7d9786318c5f08bd7153e2d2c7be89849ee3248c7b84ecd9d9a31aa6eccc3519c6328458a88bf15ea2d241d28acd1f1e2afc6d28dd9161635d469a88031b412d1671c8c3517262a8c6318be1149a2d145848ee704c62a646fd4c679f6625d45918c6719c63e3c6508e6f154635846318be1159a3f8c5a789851cf22d1c5c98d5118c62f845518acd1f1e338c6508fe3169e26145a38e79177635846aa8e1e98cf39147218c451aaa3a9a6a8cbbb18c62f845eb8d511b71270e60084711bb235d25a2cf7719c6328458a8f8f159a29347fd8b451575310e3a58fe194663b8270fcc6317c23ecc5918bd70b3a387a737cb23184e3abc6588e0b13b627747d78c449b8722cc794ca35080e0f1a6aac9dd13b63eba631ca7718c635546974a5b977629b4555878714b63c1460f8f29001633246814d559aaa3dbc63b8b23184e32c46e18a6d1d5e318c5d38c471cde3f847218c43164635547b78c771d5e3f847218c27138632c2621cf491886319c64d4fe19cde311c6aa8fe11b863dbc63b8a6d1646309c6588aab18c63f2c5d38bbb1d1a3d247f28c9b17321e1c68f8c3d133939be6238d551ede31dc5918c271962370c7578ba71cde390c7ef8c67193539be5fb8d551e6a3f845868c47141a28c46e18f6f18ee29b45918c2719622aac6508b150fbe3abc3338acb19aa28746318fcb1ece2e9c5638b93177639bc5fb8d551e6a3f845868c47141a3dbc63b8b23184e32c44ee89db1b8629b45558c631942))))) (q (q (q (ReplayFast.packedGroup 6 0x2d247a98bc116c631044c28d109ea73d4c5de8a96992729f43098c931eae3a7a659ca7d166932366468d409c1f32cc7074b0f961e383a722cb3d1c89381e59e8e069d4f343c7534d619ac231f257bca7d15ed386e53e8e1a9c3b29f470e4e4194fa39027f2ca7d1d5131ee63d8e0e963b29f458e4e8d94fa2d225cecb2313b63c3a766cb2313ba3c3a785cd0507d22c327fcca311ff13ede7078b151f6e33ea798ce0f18f627dc6598fa916153f8e7f1815d01163cc27dfcf851f7d376653e8b49074a32246238f831d453c565208a451e293f7e53e8b49074a322462390131d453e166318b2301da3c3a713c9cd13a2389a547cd611646309c5d38c9b18fa3e145474f3d93123cf2675c71d1b4128be5178cea9ee308c475f4c33970e0af41ac8ee09ccf28245434ff18e86163c6934d51935a3cfa689c189169540565c78a2d0f9e042c7704b458cf63cfa70fc35916ae11c45c78ce69aab2efc75a4e6f8b163df61d08d8695ab2c9456a8daa9fff06547f04f3f945a2e1c79f4fa590223e92768ca09057a2a1a5cfcbbd0c6a2d2a700cadf1c01269654f8d1094c333e45304c539d5232842b84c15982a3ab45408a7f184e268c62989a0933f27747568c271f713c9e74f8ac919a931e65318c5513423d046678c44998f2fdc68acc6317c22a945dc8ab114ee2bd43158a6d133a06d461d8d151696331c60f4ca3943a3d9c7558a8498eb35046778a85158e31d2707cd411c1e2a146518cee967b25d4687cd611a1d35066a08d3f1c1a2cf463c8f269347268c4cf89a51d6533c65318c5519e13a6e74d835e9e8f28747a34f1993ba3c647874eab9d563a7c5d5cac319a93e8651a8fa09b6f38940ea8d3c96c328d45288eec985f29b405d8c2e9f9730ac5604c2f97722a9c3158faf185e311c62084431f9535264e28d489b631cac67d4cd9954a2eec66c8937152333243c98cfe9fdf2a7c7f74d1998962caa627cc4f165d334e5018bb119a5374668c8dd09f6f05746594c4f989e3ab2542ca851a7e38345318c5513423edc7a04d0b946a294c1e34c9d94663892698cc5918e53e965188a0d1f49297e505810114bd33c67a089a09ed328c436b8f689cef214473b8cf10ada36526f9cf4113412bbe51885851b293976057828d1cb93ade2c28d9299032efc5cc8c65190239ac75b8dc70f023bca6c1c8831b05342654e8eb89f6f333c6224f03999e31127f7cbbb1a293cc65208f30a003199c6504f8b9f16337a799c2bd1e652a1e5bb889b1a79373e53a8dce950b184c1d28c891f822c745428a8713423d048008c8f0ac93d067a089a518a53f0677f8c7719ba323c2b2500194fa2c744ef8cdd18ee3c3a7dcca7b14f23d044d04f0f9e1e309a7bac5eb1ee93f2e4c28c1e9f5f2ee47d75005962a32827f5c71d025635ea7d7cfaf1e193ece75c8faf85922b027eecca91b813e0623684031c112e5e5cb800a9e5b333c7968b2e9dd32d7c7744c45984e3cb67968eac99b324dc7864c3d972a07c46dc4cdb9cee122a5fdcb1504ea199c65d8ce717f62e2466d8aed1615400e5df90029e833d046294a619e822982793cc4f1e413c4e78989df1e4d2bd657a8a7d16920e946448c3d18ee336466e85651d46077a57accd91a5e338c57a8b49074a322466c8b23184e31146588c7719ba159475181de9ecf3d9c5658ac71f0131166318ce315ea2d241d28c8919423e3c66c8be116462b3475181df0aca337463b8eaf1c16390c62287231eee2eec8038a9f1696261473c8b471fb933666318cd91f5e3364631866919c63e3c66c8c3d18ee33742b281df15ea2d241d28c891942311c6318be11f662b346228e0b1d4e03b47bb8feb200a338c63b8c63153e03b47bb89dd13b633742b281df15ea2d241d28c8919422c5409e8d61188e3f2c67b8cab1f722f5c7cd9000a00b3c6c5868cab202628c48028fc11fdd3ebe5b7866918893f2e644892319ee32aa61ecc631646309c7578cb11c1614146224cd99f662c8c66c8c3d188e33645b78c45138a3f2c7b38e0f1646309c5668faf1e923c0c66c8faf1e922dbc6228fcb1646309c5518fb71fa632c45dd89a71f62319c6b08c7d03d20b440ff4fb796de31145918c2718ee32c45518b6f174e2eec6338fb719353c0e7818f6f201e31ec5818cb31f4628c40b684230fbe34245778c4718c62f843918e9d17ae37cc54f8d311bae2d3a577ccb115de1d846318be1193a2efc49b8f1f1a1634c2781cc47141627145b78c6317c23d9c5918c27174e31cc5658ac718ee3c0c6588a7d13e627bc3918b1d1a7e2a7c5dd8e0d03be15945488e9d19422c3458a8a3102da18743ef8bd71f6e326c7828f8718b2301c63482b7048633547f68c8d1b622d745b08e2495232eec54f8b93178a311c6318be1158e1d847f58b4f001619dc4c28ce51cf22d1c6b88c8b090e37246e58dc515220a3c5848eeb096e36dc0f18b0517562e7c7688c6b0b1238f264ecd61134e3ec463e81e919393ebe66c8b6f188a2c8c7d78c2699b33f2c6238c6317c23ecc4ba8b23159a338c7c78af519422d246b083a5191233647ff8c4719b2338c6508f8f159a3f2c7be8cd919c632847c78d6118c62f845668e6f1aaa3c6c5518bbb1fc62d2c4c28e79168e387a7becf7d19c62bd45a483a51912328458a83491f1e35845668abf18c62f845918c271546) (q (ReplayFast.packedGroup 6 0x77c66f85650d3e33744ff8d3b19353e5e7cb8e8d074a32245d38a65160e3a8c0ef856519ba31dc64d8eaf1d9a2e747c04f9795962b1c5478f97146633546384f97951e2cec6718f97161a1c2c7bb85571542311c5668f8f19422afc80288bf084631ec5fb8e8d074a32246318be1174e2c8c5bb89fd1412326c6b08cdd1d5e3e147f185651c86077c5a78e0d1d4632ac33b8cdf186a27546ba8d67172a2c2c7fd85d11a6a2c9c6108c1d138633aa5bbca8f15962b1c5bb8e8d074a32245d38a65191a2a3c59d8ce31f2e2c343858f770aae2a846238acd1f1e328455f8b23200a108c3ba8c7b17ee3a341d28c8918c62f845d38c53151e2cec3858f770aae2a846238ce3200a09d4388842319422b347c78c7b17ee3a341d28c6317c22e9c5918195137e273c8068a25193635845858cdd1d5e3e145de89f71aa615947218b4b1996077c6b386771c1a38e466f8d751f8a11c470f8ce7078e3c3c7548b591396216c7738c611576293469b49bf832a2d745478ce3200a32847c78ba7159a299479e8fe116d62db45c38b8b137e2c2c69b8d41151e3e3c6718ca1159a40140ca8fe11716308456f8b8716163e4c79e8b3b0e163ddc550842301ae2fdc74683a518c62f8444a87a9078e36244e389b71d5231dc66e8bbd0aca2d2c0ef86771c1a3f5403f8d749a8335045478b3b0e163ddc2ab8c4719c640145fb8e8d074a2c8c66f8d750e3a04ac60d88bf0e2204f469e81d50dbe38946cb8d7b12ca16a46d04c1b9ac23abc7c28bbd1aa6306c7214d419c1a077c2b28cdd18ee326c7578b9d1a81314e6558cc103be337c2b28cdd1fc631dc64d8eaf1f0a314c7218b0b17762d3c6a98677199638e46b38d7508e226241e38f0f13f6272c4e38b9313e227cc7548ee7030a2aec0e28aeb02563072646cb071d46077c2b28cdd18ee326c7578ecd173a3e025bbccd518e1275623889d49f03382c7c04f97988e2b345478f8f19c6328455f90050fbe2cec5fb8e8d074a2b2c5638c0b141a3e5c5bb8a8f15962b1c5168cd518e12dde6348d931ab21a7c6ce8c1d19aa3ddc5938c710406294466f8cc11ffe2d026a0ce0b1f012a3e5918a8f1a822df459d8b7316fe2ddc6468fb51a7e38340ef856519ba31dc7578e43174e31cc62c90050fbe32145868ca120022aac6318be1188e34bc5018985168e2dbc0698acd075a2c447ec8b0b1f4a3eac6514b6f96de2a3a646cc8515562b2c6468d051e92034c2338f371685323679a8c851556318c5f08b23159a32347ee8a0f17ee1f7c5b783ad1fb2311c7c68d2e9fbb2b3479a8c7b174e31cc59184c3161e3e8c68b8b1d18ee34fc7578e0d1c86077c2b28c591556318c5f08a03130a2d1c5888b6e991b383c798900f16162d2c63b89851d5e2d1c7218b6f1623318c5f084670c163c7a6a0cb3b151e321455589f917ee2b345658d41151e2fc45b74d419e92034c1d684671fb2311c6978a091a822a3c5048c6317c22c8c55a8acb15662b1c80290011f6a2c343ef8d3f0d3e3e945188e0d182231a458881df180e159466a8cdd191a31dc7d58eaf1f0a3f726a0cf35168631ec79b8d411e6a28244fc8acd15962c54807813d18ee34f459c81d51d523a844d689a918ea28cc7f08b6d1c493506707869f146231a43ef85cb11aa02147d18d4518ee34f459c81d51d52287c4d689a91dda2db46a34f379e6a318c5f08b23159a2ad45658ab3158e301c79b8e0f201e31dc6a08eaf1f0a3cc45858fdd977a390c5a5860b1fba002a642c41b16dd34ee5658ac71a7526fe4df89bb1c492cee5eb8aaf16753e4e55f872b0d923e4a629ca0919c6401409e8acb158e2dfc6298b3919aa3aa46388c33946630ca557caaf1e1630ec5578c6317c22b346428def188e110c7008ebc9e17318c5f081b514da2672700c15d01162bda642cc8515622abc6318be1159a263478e8b4b1d7a2e8425b8af714da2b7c70081731c792cee5668b3b17ae3a341d28c89174e2c8c7858aa117ae3e6c63b8acd1ede31ec7d187df027a2b1c5658d1d16062a0c5078c6317c2311c6978a87146237a46668f4914061b5c0058c6918a237d2785cc9b1ac23abc7668b9d19ba159455581df1e1606d46958fef1cf6390c67b8caa9677383c5868f3519c6403c63b8aab151e2f5c7cd4fef98762aac6318be1159a3fba5b7cb6f1e92100c2368b3b1d522c7463b8d3f1c1a077c2b28cdc9a3b29b46718f8f19ba15940ef8acd19422afc80287df027a283c5eb8e8d074a32246318be1133a34740da8f97195630ec5018ccd150e30dc51886d71ed231a46088a571d7a12dc60e4f9b98c62f845918acd1d5e3b345ce8f9b1c863c2c0da8d2b18763fbe5a78fef15ee29b45c98afb1da53c2e6318be114da26726f4ca6d1a3939ee5368d1d97ae318c5f08ab515962acc563899d1a3a004465a8e7b1af211e46f44f979d1a0e946448ba715962b1c7cb8acb158e3c2c0858f79151d3e5e7a48cab03be159466e8d3b193540365658ac72019314e5658ac7057a3de24e7cacb158e273a754cecd173a07fa53eca7d143a3aa47a58f9718a53d6653e8ea918a63d6455c8b149e6729f46294d419e663502541ca831a812d0e5a18d40963f29f4754857119423d2c58f8f4f166a281c58a81951e9a2e2c770874b16162afc51f8c1d02162c343958cd50a4617d46038f511526) (ReplayFast.packedGroup 6 0x34547a48ba914623dbc63b8f35200a1f7c3888b23184e318c65889f113ea27bc1018c471fb2283434f8d97005231a24f7cc631646309c7b78c77196227bc4f989a71f1e292458e8d3f1c1a077c2b28f35200a187451c8b3b174e31cc6178d2517c608f452d4c2f96463dbc63b8f8f1a2a3d245ce8eaf1ed633dc7214a5b9636316268acb3b01a634525d4cb3b156a3e3c5fb86d71a2a3d2257ac2a71b412ad655a8ce31ed62cec6318be114ee2bd46238ba91f0631dc7d88a5b185e3f4c67b8f4897532ea455a8ce31a5e28c46238a7715ea279c5668c7b1646309c6318e9d16322fdc805820301a61f7c2e588d5010a3f647a48fa31cb23924725869f18ee32c44f889f51b2e216c50f8ea9032a271c77a83c717162e3c7614b1997ae2c627c1ca7715ea2cec6318be114b63efa58ccb3b14ee2bd45538f0b18762c625d4cab519c6311c53b8af5175230bc7a44fd394ee2c8c7df8e4318ee3f4c7534ab5956a311a58ccb3b177229dc57a8bc5153a318c5f08b191fcd2ad674683a519122ad47c19011156a2d0459d8a9d1942318c5f08acd1ffa2c2c6168f39156a3a341d28c8914ee2bd44d38bc51f0640143ef8acb158e34ac6178b071fee3c6c74683a517ee1d045cb4f1b9e363e2c5168f789e3734ac5068b3b153a2e6474683a518c62f8478d8df119be0c6434f8a9b140e31a279cc00b1fcd40467bb90111d46077a808ca7715ea2cec6318be10aca337463b8a5b1f7d3ff66318ab51d1a0e946448a7715ea269c7c18b3b153a2b346508abf17c23ff48088bf7200e30bc7f38b0700161d046958f3919bd2e5e78d8cde9f1728345fb82031f153efe7df8b229f0734bc55acf6b1676318c5f08b23156a3e0c5818c771d5e2e747cb8a5b1c8630bc67b8f48985f2cec5dc8a6d153a318c5f0862b185e0dac2858b97183d2ad67cb8ab51cfa269c5188a0d16762a7480287df1942318c5f08acd01a6367c3158475133a2c2c33f9013187e37d46638c68956b39f44d38b3b153a40143ef8ca1159a2ad45598c071f4e2c2c809831d1f4a3f644aa8f97013e18ac67e8d789f4f2cec5e084751f4e18ac53b8af49cfb269c59d8a9d1942302c6318be1159a2ac45dc90071fce002c33b89851cfa322c7fc8f49156e301c47c8ce116152ade7fc8f490dae2cec6318be1153a2b3465090071fce002c6288ab1134e28c45068abf200a1f7c6058b99158e31a46ac8c090d3e307455b8aeb106237ac6b4831915353fe67cb8c0b134e2ac459d8bb9159a32848038c6317c22a747f3800b0cee261473e8c8b20262c2c6708c0718a234ac5188a0d157e40143ef8e8d074a3fe459d8a9d1d1a0e946318be117ee204436b8f3915293fe67fc8c691ab23304604869f183a337c1018ecc99c3332459d8a9d17322b1c5608f610b1238f46f58aeb179a36b46708daa9e372cec54e8c6317c23ce47cb4b27926e355255bca0d1d1a0e947ec8cdf1ff233024d3ca7714da2bd27fcc9a71ff13b3655a8ab71d99269e5188acd19422afc80287df18163fdc6ac89a7183a294459349a795962b1c7ff8f789fef2b2c5638ff69d9b20c46fb4f839f063dda64ecb5d19393dae53b8f6a951f2dec5474f6b9ed62bd45368ecd18ee269c6718cdd0aca077c74683a519123a8c78d8ecd18ee3dbc4d38ce319ba15940ef8e8d074a32247518c4715ea38345668ca1157e31ec7d18711084627044de89bb18722fdc38585571b7a3dda61ccecd18ee3dbc4d38cdd0aca077c74683a519123a8c7b58af514da38345668c7b1f46108c4e089bb18c62f845658ac71872337c6cf8cab039e403278dcb0d1e3637646558f7701a6367a6deccdf1b7a2c9c7f58c1ca01b33546388a33032a15ba6cfcb3b154e318c5f08d9e9ed72bd45368b3b154e3b3463b8f6f134e338c66e856503be328474683a51912318c5f08acd156a2acc7b58b0b201a32ac3158fdf161a106c28a899d186235e2806cecd18ee33742b281df1d1a0e946448ea31d9a31dc4d38ce31ede32845668f6b1616403463d8fa315962b1c7c38cd518e13e1e5c38ffe98cf2cec5df8aa70836319a7b5cf6b1d1a0e946448ecd18ee269c66e856503be2bd47c38cab14da34ec6ce8f1b18c62f842ab8c389b3b2bd469d8e8d074a32247668c771ede269c6718cdd0aca077c7c38cab16762f045368bc5154e38346508acd18f63e8c21189c113762e646318be119be073c6ce8b0d038e354c7668c77134e338c57a8f871a763a341d28f6f19ba15940ef8e0d19be322465581cf1a7e2b346508abf18f63e8c3888423138226f44dd86990f1e3a926a9cf771aa62d2c620800b1582311c6de858918422b7c54d4ea59aea3a946e18213164e35f44678c1c9b3b3a341d28ecd18ee3dbc4d38cdd0aca077c7068c8919562b3463d8fa315962b1c6ce8f770d3235d480a8cd518e136765188e8d074a3b3463b8f6f134e338c66e856503be383466f8c891956073c5668ca1157e31ec7d18acb158e36747b18f789f0f2cec5e08aa71d9a31dc4d38ce319ba15940ef862b100e11d47c38f77083637645864d3b9d9a31dc66e856503be3a341d28c891d452cee59d8a7715e927fe2388da09f2f29dc57a4a8f9bb633545c38c7096773a341d28ba7159a2cec5fb8a8f1f1e338c8028ca10fbe2afc6238f9701a6106c1d68f77161a36747c18dd91682))) (q (q (ReplayFast.packedGroup 6 0xe946448c8f0aca337463b8eaf1e5e3cd45234f13958e0e847bb8a3119ee0e946448c8f0aca337463b8eaf1c16400c2c58d8711aa02146a28b3919222e1c77689ad151f3cbc7044bd9962a3d9c5ec8aca9dd33ba471f4fa38b1e32827b7cb150dca32827d8c8031b3134c66988b2e9d632a1458a8f671f2e33dc1d28efd1d1a2dd45c48b871aea31c44638ae11d613a365b88db5120a27426d8cb151ece36c45654fc78e96324255dcabb1bb52c0e1128fd49eef33dc1d28c891d46359a78ec4c91b0d2bde044888b170e376a68fc2bd19212c2658a8f671596174c2bb8cfa94072c544488ca09a0f2a7c13189a51a0e37ea65eca2d170e361c6da8e95010929de53b860317762e4c5018cbc9b5320946484ee5940a3b9275dc45f19213cd65638cf7074a3224647856519ba31dc7578e0b200620dc79a4e39958e38e2784cead1abb309c59d4e69958e29e453d8e689d232c540bb8ca09cc7328472fc52319f532de77c89a095772e1c6484d67958e298c62a8f031be53ef60858c909c7329ec53c8e689b631b246d84fb798162c547b38acb01163eda657c723195d319e15e8f7897572b245864f0b9e162eaa7aecf5d15093c2e5428a431eb932465428b151a523bf46384a49958e292450e8cdd1756324279ac90d1c1133de58a8b0f1e653df664d8ead184e2cea58eceaf1639291e7218b3a9e5f276c5a14c919922159263dc6671ece31ea7a4cac718222bb4575858f0cb232847bd8abf183a13247a48f2f177a344c567800a9e5f3cbc5424f498b1e19646508aeb15da3dec55f8c1d162a1f7c5188c071e9219642c78ca108f2301c5768bf702da16145238a4d15d62c543ef8a43180e3f946618c1d19aa2eac372858f14663dac631858b188e28347be4a47874a291a7a4cd59188d32ce5218acd19653dee7bd8a84948f328458a8cd5150a2b1c5308c711d3e3cf46228ccf1c1a35d43fb86f5148d2cfe14786f5148f2f346e284870d52339464f8a93173d290e3338a43148e2cfc5768af11f212b363338cd51fca2cfc5768af11e8d3dae7078aaf167e3f925cecac7199e31146784ce3948a293c591cb1519f62b2a5a1cf0f16753efe7878b3a9dd72b1c5684f83984e298274ecb1507da3282698cd311d59403e5518dfa9ecb2f0c5e08e3d965e326c75649a393b6268a4d3c225179a2f0c16b8ad49a532c545618ca0a0072b1c58a8b0f1e660e946448f1919f1268e78789a29ecf2a1450e8f5d9dfa3d746504acb959631ea7cbcaeb15da335c63d4acb95923282750ca431ff62c547994eef942a286c2524f4794fa2d7e5218a471f2135be56f815d155a35ba631cc6315922d7c7a38a1d16163c5c7994b5f950a2b245618c7119662cfc77e4dcf9a4e36ac2298ba31b9d380e54f8ac90826390456f815d1bf52ca65308f4105a207a45944cd3953e08c46694cbb9976290c7014d59941a302c6ac4e079846381a621cb87032a310a704cc231c113ee64f18fb89de72d7c7794ed596be3b5276fca3d1dbd27464e88eee9dd329cc7744bf394d62fca586cc63161a3a82650cc6319423a82557cb0d0ae13bf665085709ad728346b54f75815e3dd2689caab1a25297e4e28a5e98db20146364fdb86de3f6a5b1ca9d16c53f8e7f186669fcf2a947f34faf954a3eba501ca9f140536963648da4963b2c7477e4f0d954a3c3258ecb1d13453ace67c8eb2967733e47dc4ea79d4e382a690ca7114e634825d5cfe5175632ca7bcca85158a2b247bc4f4b9fca15c47a58c211941318e6778a85950a2b1e5638c6317c22cec5cc8c47153a2abc5658f971ece400c28583191a522f144d38b930d1238f4773500396762b2c7cb8787155e2a746238b9918c62f845638bc5134e2e4c6f690031eca26342c48e3c9ecf3d9c5578b0d201e31dc6238f831d3938f61478eeb1c792b2e5658f67155e2c348078c771f7e2d0c5918eaf1c863e5c6718b9d1ed62b340698cf71e912b365668f67155e383c5868f351676318c5f08a9d1596403c63b8fbf1686401c7f38c3b1f2e2f5c7854aaf955e3e5a681c515164d358e4c28c8b1b552abe59d8aaf0f0e2efc54e8c4718c62f845668d6316762abc3c38a9d188e318c5f089a71726340c3448c651882319c61a8e391dce0b3400881c71f7a359c6f68abb05322b7c6fd4c67955e2e4c4d38a77178a2cec3c38c67177e2a746238b9918c62f8434483471992310465b8ee71cbe30fc7318793066200447858e911e3e35746f68f0911f6110c14c83191d7636a471e807f0762129c5848e3f05ee35da681c9a7178a2cec5578787153a311c5cc8c6317c22cb46aa8d030b12263471e81571a3d358e3858d631e16236c4368af6955f2cec54e8c6317c22abc78e8f7718ee2c0c7e38fe71d1a002c6648fb117ae2b347b78ce319422afc59d8bb918f63e8c1a48a9d18c62f847828eb5151e33327d8cfb11e263dac67b4f77955e2cec7b58b231d5e2e747df8e431eee3f1c67b8f48963b390c4ed8ea794ee3a9a789cb231e262c7469f8e0d03be159466e4bb3953a2ecc7b04aaf8e162f5c5574a8f980e071c5858d35151d3a3674683a5191232ac7f94b0395962d0c7bb8b02a01f3dbc7b38acd161a383c671900e951f17445658ac7151d3d9e7b38ab51f1e34ba7b3cf97156a3d9c53b8d149ecf3d9c7b78c771f06311a68acab51f1e) (ReplayFast.packedGroup 6 0x171c71988ef1bc215747ba8ca50441355e4f38e4e9ce33ddc2c28a311922392451383c69b1b3ddc2c28a31161e2c547b389f5149635ac74c82a71346400c6c685c713ce393a4facf77146239345c58c9096573e8c5018cab1656333c6254d8f9b1e27d46d04dff95562d2a580cdab16023752734ccf7074a3224647856519ba3df47348cbc934733dc1d28c89191e159466e8c77134537f66fe8a931bfd32f667b83a51912323c2b28cdd18ee3abc5234e6994063b6472f8e69000d284e67b83a5162a3d9c5658f7709862dd45e88bcd1aea30642038e4c93cb33dc1d28c8913d632ac6b349eb97823b6423a8dab1cd2001a6e4ccf7074a3224647856519ba3df276ccb151ece2b2c14e822519f5397e58a8e5f194134c667b83a51912323c2b28bc3176e34c272fc2d7162a3d9c56589a71cbe349a55dcbbd13493f1e7e38f77162a2aec7078a311cde23545a88c909577338c56f8c911eee06545c38fc714663bb43568b151942338c67b83a51912323c2b28cdd18ee3bf47798a5515762ffc2e883cd088a008c5048e9f163a3b647be4ef39f6e2ab467b83a51912323c2b28cdd16e62dfc5bd8f7d048a2ccc6398c5909822b04539cc65059a29ca737ca0d1cdd29ce1228aa9082637ea5a8ca3316a12ebe3948dfa94ab376c52a8d9a9db72ce47044ed997322c547b38acb15e62b7c5df8ed91c1a359a76ccbc719ee0e946ba8d3917aa1fdc64f8b951db23b6c0b28baf14e63bcc02389091b912aee58a8f6715963c4c7078efd0ba23a7c5798445079a2b7c5568abb0dea33dc1d28b4b0cee327c6ba8e0d1739327e5ea87f7193d2aee67b83a51912323c2b28cdd18ee2eec58e4c8199ee0e946448c8f0aca2eec5d88d309e272c547b38f971eee33dc1d28c89191e159466e8efd1596130c51883a11e26320468b858b1b0e021474a8d811d3e2aec4f58bf1162a3d9c7cb84c31596320468b8d811eee28c41d0858b1b0e021474a8e9311aa172c4f28a13197a32424f2cf1319ee0e946448c8f0aca33747be8b151ece3e5c8018f7714620e842618acb1902345c2c58d870b9633dc1d28c89191e159466e8c7713462c3c4f288eb17e236040428e951d2639c446a8e911aae2ee44758b151dfa3a7c7bb8cf7074a3224647856519ba31dc7578e0b2006297448285ff192232845c38eed1bb60d644c48ddf1c123c24161818f18e6388462c8be117b22a942608fcb169527ae7068d6695772aec7be8d351eee28c458a8f671f2e0e842c58d8711aa33dc1d28c8913d632ac6b349eb97b23ddc58a8cf7074a3bf42228d7517aa1fdc5a88c7115c2327c33b86f51fcd2d465c38e8d832a3bb255dc58b157534d67068b9c9427284c69a8f77162a3d9c2ff8c91170e3bb46ed8e8d13122d446ef4eb1970e0d647764d57962a3d9c7cb858b1eee28c46c380851d2a34d474c88d50b9633dc1d28efd197a34b46da8d571c6631c45ff8b6d17120ef435d8eb11aea34e466f82db118e14bc5eb8dc09b033ddc5188b151ece3e5c1d084c31596320468b858b1b0e021474a88d50b963c4c5e38cf7074a3224647856519ba31dc8018b0f1b023ddc2c28b151ece3e5c2618acb1902345c2c58a310742361c0428e951a6a3a6415388d50b96284c48789eb1d1a2e1c6484d819346279447585c71b0224142ff89d1192232845c38eed15ee376c5f6819513122ffc5ce8b1d19563df47068bbf126e3a4469c8d7508ba2f545ca8dc11cd610424f5cd5713d629746c64d3596ba3242640cb09190233dc1d28c89191e159466e8c771d5e382c8018d351e263e8c5e68b151ece3e5c73b8bc11e4e36ac57a8e0d173934d67b08b9d163a3cbc655811d1c1127fe8018b0f01da27fa7b0ccf7074a3224647856519ba31dc7578d67195602f45234a8f99ee0e946448c8f0aca33747be49ff81062792793cbc10d0e001c6648ce5154a3ebc1b58ebe95eb3ddc5188cf7074a2c5477e8bff08ea151431c8e9f1aea34e426485851ad611c40728e9915e939de67b83a51912323c2b28cdd1ef93e8e58a8fa299033c4c6408a031ced32067898b0919022f0c5e68b1519ee0e946448c8f0aca33743058dab0d0e001c6648ce519422d8c64d8f26990332047bb8a31162a3d9c7cb8cf7074a322477e8c4b199e383465586d71ab23a641538f1917fe0b5c02c81271d3e34e46ba84c901ca27fa640cc73190139de67b83a51912323c2b28cdd1ef92cfe5ef8d5a99033ab46138b3a9e332f0c5e68dab000e339454f8603169d3c9e5ef8a9f1ab62d3a542cf2715092b1e5638f1898f32b1c63c4eab9d562a12781cac71e053f065638fc09e5b2b1c7964f55958e3d52568cac715a139fe5638e7e9adb2b1c6b64c25958e309274fce9f1509323e5638c8e9c2f2b1c70b4acf958e2b3a638cc7115092e465638b90962f2b1c58b4e3b958e38ea667cac7199d39ae5cc8e6b14e63202789ca8509862c547b38acb1f2e3c4c68b83a11eee28c477e8d3f167e130c58a8f6715963e5c7898b091a2d2cfe59f8ac713f20e847bb8a31162a3d9c67b83a51912323c2b28cdd18ee3abc7059003161e16146b58e7711aa021469e8b3903aa32447b08a8e967f3a7c16b8b3f158e27e47bb8b1511aa02146a28d3d167207546488ca11ec2269c7aa8006967f31a45fb8b3e9ec3271c4d68d4716da3bd269fcac719ee)) (q (ReplayFast.packedGroup 6 0x32445c58a271c5a315c72b8395194a3c1a660ccf7074a3d144fa8137162a302434f8ca10a4633043438e8518a2359c6448e0d1956337c418895510462fcc6fb4cc1934633dc1d28d271f462cac6608f351cce35d46408bd115a928166938e2f8a463282718cb8313ea23545068f771462364c6c38c9116ba2e2c5b08e311c5e3bd433882b714092d865ae8a31141a364c5b083670f823b924facb151ece3bf456584c313ea3a7c66b8fe9180e3ef46d48d1714262f647b04a1399f6359c2618b151ece2b2c6d48d17177a2f647bb8a311c1a284c643800719ca26927f4cb151dfa27d474f8bd913463d9c67b83a51912323c2b28cdd18ee2b2c2618fe91a2e2ef47248e4d1e6a39445ce8b1d19563e8c72f4e4d9c92130c58a8f67159639345878a4b1fd2345c77e89f51d3e2f647198e989c932c3c58a8f671c9a292c2618acb1fd2345c77e89f51d3e2f647248a031cb22a3a726ce4d17163242726cb151ece2b2c5268cfb09863fa468b8efd13ea3a7c5ec8cd71eee28c467b83a51c9a30042038c911dda06545ce8f451c1a2aec5098bbd17b2261461d8c8b109e2c9458286f51b993fa666b8a0d1eee28c458a8f67161e3fa458a8efd13ea3a7c5ec8cd7141a3ddc5188f6715962c3c2618c7f162a3bf44fa8e9f141a3d9c67b83a51912323c2b28cdd15962c3c2618f131802335c58a8f6715963ddc5268b85080e33ec51f8e95162a3bf44fa8e9f19ee0e946448f77170229d469a8d75073607c47968cab16a2324274accd7147e2c547b38acb149a33ec7bb8b85010a3a5477e89f51d3e33dc1d28c89191e159466e8db51bb630342f78c9119422d445ce8f7d1c1a32ac54f818d096e22145dc8d391d2211746a28d0c9e2730645258f131f8e2dfc37a8f7d17b23f9c0058cc91d1931fe63f8c1914963c4c7e38ec10dea3f9c0058cc91d193b0667b83a51912323c2b28cdd16fe3df27f4cd931cde32445258b8b1dda1f0463fcb851c993a3667b83a519122c5465088851f5e3a3253acb151dfa27d474f86f519ee0e946448c8f0aca33747be8b151dfa27d474f8bd91eee28c47f38677187638dc61a884f1b9a078c53a8c9119ee0e947768bed18fe3fa45ce4d4599ca386251fcb85147e021474a8d450b96396c5bf8e671b6a376c2f78ec096c3283451882b71b0d321e76c8cf7074a32246038fbd190e36aa66bcb151dfa27d474f8f671596130c6088cd719c6162c68b8b61180e3ef47b04b6189862c547b38acb19ae162c68b8c111dfa27d474f8b611c92280c72c8a8e96c3335c6718a0d1e26130c58a8f671596162c68b8c111dfa27d474f8b611c663a627b0cbbd179a33dc1d28c891c6636ac23a8cab1739280e5f889a319ee0e946448c8f0aca337463b8eaf1c16400c5018e5f1ec2382408e8b1c9c93338c5068f1316e6394274ccb2b19c628347898b73179a33dc1d28c891b5611d46558b9c9c67001c6728a9f0dea2e7a5b0cb73182233dc1d28c89162a2df45b08cab199e313c72889a719412d865e68c111eee3d2423a8dab1dd61a1a728c00719ca1bd454f8b4a99af304458a8efd13ea3a7c67b83a519123d9c5658f77161e130c66b8a4b0caa345c7288c9116c22c54650852319ee0e946448c07173a32ac23a8e331a4d2d865b08989173a38346558bbd1aea3e8c5e88e989c67001c6728aba9d3333dc1d28c89173a32ac55d84751ac53a366558b9c965733dc1d28c8916553d1623a86991e89394658a8f67161e292c7bb8fbd192206545b049f5962a3d9c58789f509920dbc52549f59eee28345188b151ece2b2c26189f50c0e30647288fbd1e262dac7468c909ca328347bb858513ea2c3c58a8f670c0e292c80189a3121e393c1d08a311ad6172c72885c71d3223ac71982a71cb6130c5658c191c92391c74980ed1b4e02244ae88211b0232445ea8a2709ce3974652856e97ab28e460687b09d2728347bb85852006268c58789f5121e393c5188b151ece181c5258d6b0ada0e842e580851ca2171c74c88eb1c6630341538e9309862b2c60c847119ee0e946448c8f0aca337463b8eaf1ace38346558d7517aa291c5dd883f1e4e3c4c5b38b651a8e27a42618b151ece2b2c7bb89f50c0e30645068b0f1496400c4d1890f1c9e171c2c28a311ad63a641d088eb1c6630342388cf7074a35d45ea8bbb107e3c9c7898f0918e63224647856519ba2f8466c883f16123e8c78c4cd99a2e24145bf8ca118b23df42608cd893d31d1c7bb8585141a27a46d3813f1bc236a44778f1293d3033c0df89e89cb3268c67b83a51912323c2b28cdd18ee3abc7059003080627ee2368e089e4f2c547b38cf7074a3224647856519ba2b2c2618c071d7636a47be8d1716123c9c6ea4e519ca223ac4d18cf7074a3224647856519ba31dc7578e0b1eee400c4fd89c71c120b0c4da81c493eb3ddc2c28e491c8e283451889a3162a3d9c67b83a51912323c2b28cdd18ee3abc7059003161e27d45258d6b0742172c7288e59192236345f089ff1aae27ec4e489c71c9e2e747048b1d11d627c478481c518e606144dc89771efa3dd462c8f05194a24dc78381951955355e4d18b0f2006355c6488f771ce228c42618b151ece2b2c4fa8c19141a3c4c5b58eed131206542c28b0f149635ac2e589a31b1a27fc74c82a7010a3a4c72c83a11c92391c80188eb1b1e) (ReplayFast.packedGroup 6 0x27d47078aad1a2e2b7c6d88e9d18be37ec2098ca097d72c544fa8e0f1a2e36c474e8cf7074a3224647856519ba32846158f7c951b2c544fa8e0f1a2e36c47b38acb177a2a3468b8bbd162a27d47078aad1b623a74005898518be322c5f58adf179a37ec6d68ad919412fae68b8bbd130a322c7318bff0016317c19c8b1513ea383c5ce8e0d1b623a746078beb134633dc1d28efd1ece2b2c7bb84c319f6338c60c8a351ace36b45ba8bd1179e35d46508c71080e2d5448c89891bfa339c5fb84271186329c7398c570e7212dc6d78d7713fe300c6d14a8d9cea380c55d8cfa9c07345c5de8b1513ea383c6d88e9d15d62f346508e03162a328468b89f51c1e2b7c5568db11d3a2b646fd853b151a3692701cdad0d0e13d462f8e029acf2c5468b85231941398e58a89f51c1e345c6d88e9d1ece2b2c6d58d27179a398a7cbccc900163afa68bc4c3162a3d9c5658d171f2e27d47078d67162a3d9c5658cfb1f6e2c5465082451855359e6b38e0d19ee0e9458a8efd1912323c2b28f6719ba3df46948c711eee130c5658f9718322e1468f8a351b0a04dc77689891aea400c4d18c771d5e382c7588e09030a2fb44288e531d2e27d47078a0916a232ac7b78cfb19422dfc4fc8fb717062c3c5eb8837136632f45dd883f13ce393c6f28b711dbe1cf458d86ef1a7211746e0841119ca26926c2cd1f16fe28244fc84c3162a3d9c5658f9718322e147bb8a351706268c67b83a51912323c2b28cdd18ee3abc70590031cce2ce470489ab135a361476f8e2896a3347c5bf89a319ee0e946448c8f0aca337463b8eaf1c163ddc8018b51080604dc76d4c2b977226946158b629f2f33dc1d28f971a3e2c546508c89191e159466e8f7d162a27d47078fb7155a3e5c6038bb914e62f5c75a4a7395be29ca7e3c0891b313e5e7bb8f97146632427cbcb151ece3e5c7e389f51c1e2b7c67b83a519123bf45568fb7173a38346558f6f1d0a35d4650841317362c547b38f9717a633dc1d28c89191e159466e8bb9177634fc7be4bd391163bf47e38cf7074a32245ce8cab1c1a3a146ba8bd318e22e1c4fa8e0f15be32847798f6f1f6e2ab42098dfb059a31946728b3318e62c544fa8e0f1f6e2ab467b83a51912323c2b28cdd1d7e2d8c62d8f7d120a399c66d8db4973737ec74f8c9f0a753a167428b151dfa3ddc5c48d2918e226247764bd397a62c544fa8e0f1f6e2b7c7b788c7173601fc76b4e85962a3d9c7cb8efd026e1ab47428e9f15ee320458a8f671f2e1ab477e8e851d3e2bdc4458951026e3f1c4fa8e0f19ee0e946448c8f0aca2cfc5048b7f1cce34f46488ca117c62f5c5c38a551b6a2ffc3298803181a356c6398c4b18b2333c7068cab1a7235d47b78d3f08ba011c5ca8dc70826399443a4d5b962a3d9c5658ead1ab62cbc78f8b371ce9320667b83a51912323c2b28cdd19022ee45dd8e671c792cfe58a89f51c1e33dc1d28c891ace32ac7db8b1513ea383c7b78adf19ee0e946448c8f0aca337463b8eaf167e309c7218ead175e326a59fccbd162a27d47078f6f1ace383456f8f6719ee0e946448c8f0aca33745658f77175e326c59f8e750016317c6b7841b00d2298466f8caf14bd2ebe5568b271992319400582cd175e3afa57bcb8115ee3242742cd670d5a04dc58a8f671f2e3f1c4d18cf7074a32247068cab1d0a2bcc79a8e6719013a1658a89f51c1e3d9c7cb8fc719ee0e946448cab12463dbc6b782cd19ca3a12579cb1513ea383c4918f6f16e62c547b38acb15e62b7c7cb8cf7074a3224647856519ba35bc5dc8bbb0a76326c64f8ead1aea2cbc14d8b8914a93a1658a8f6715961bd473a49f5962a3d9c5658f77098628c44fa88d51d0a3e5c6d48b151ece3a147cb83a113ea23545068f77146233dc1d28c891dfa2f345de8fbd1ab2361c2c286d718223a7c6b38cab1e9211d47198daa9b53345c6d48e6e9f7b3a145de8bcd162a3d9c7cb8efd1f7a132474f8e33190e2e727decfbd1d76301c7428bbd179a2c547b38f97074227d446a8a0d1eee3bf45778e9f1c66321c66789e51a313a164fa88d5141a3ddc5188b151ece3bf45659003098630647428407171a34cc32a8da91c6134ce68b8d331ace33dc1d28c891dc632ac7d184751db22c547b38acb19f638bc0038ce5157534ce74f85851a660dbc34f8e311c5a315c6488e57072a289c6528f069c5f3b6458a8e2f1a4d3b8e2618b151ece2b2c60c8e85171a3ddc20389f5026e283451889a319ee0e946448c8f0aca337463b8eaf1c16400c7de88b319223b8c6c28e550b7a32ec5b48b5716aa382459c8e689d0b130c58a8f671596306467d89f511aa28347bb8a311dfa400c7428c1106de294452986551d3e345c5958c1119ee0e9458a8c071f7a3d145028bbd000e33944d24b2b96561b5c634869f1922065477a893d08f632947834b2b96563ddc50689f511aa28c46608c6910222fdc67b83a51e8a04dc4d18c891e6a399c6988d671c1a32ac6ba8cdf1f462f444188dab1d16213c37a8dca96572cac6e48d6719ee0e946448e0d195635d45e889ea9d0b130c58a8f67159630647188f7713ea23547d284c3162a3d9c5658c1919f628c477e90031d0a130c58a8f67159636a468b8bbd09862c547b38acb1b52345c76c8cf7074a359c7068d7517a2321c0038ce513493a1674f85850c0e)))) (q (q (q (ReplayFast.packedGroup 6 0x30ec5a58ba31dce0a3c7318e40969f3f1c6518a4513562aac37a8b4f15a2002a522ca2318f6291452083cf095a3e424d5ca7b135629e45248c771d5e382c65b4fc7944631ec5b48fab1f8e3bec5b48a2318f63eac6da8a491efa267c696878716d2288c63d8fab1f8e26d478a8a1d1e160e946448c8f0aca32441a48a39146e312c6678f7b1b322dec7828c58933f31cc4cf8c149a5b2da45118c7b1f5636d47e389b513563c5450e8f0b074a32246478565149232441a48a39146e29846138c451d5a333c6398c9b1ef636646968b7b11f2316465589371e093dee5528e0d1776288c63d8b691e2a287478583a5191217444018cab1ef635d26daca2318f62da478a8a1d19220d2451c8a3716fe029c6da49b59356292463b8eaf0c06390c05d8a609f8f288c63d8b691e2a28746488349147228dc5c08fc6935728744d589b5113e3aac78583a51912292463b8f2f1aaa31c44fa8c731896333c64886af17c226c45058ea3138a360a505ca0b188d26d65118c7b149227d46398a1d1e160e946448c8f0aca2da478a89b516f631645938a911ef926d65248a1d1e160e946448c8f0aca2c9c7be8c771e5e355463889f518e62f5c4da8f0518b12a465248c771e5e355463889f518e6312c66789ab143a3c2c1d28c891e0a24dc29f8caa964f292463b8f2f1aaa07a46384f7b9ef624dc5488b269e07298c62a8f031be535565248c791356287478583a519122f5c30282d119563df45528f7b1aaa2de434449ab9df6292463b8f2f0d2a1d6c6384f7b82ee00ac7bd4d9b944631ec5b48f15143a32441a48a39146e0f3447c8d9a951b180c5a54b6996d226ac5464d5d9d5a35725b4ca8d16d227346388ac3143a3c2c1d28c89191e15944fa8c73136a31625bcca7914f638ea4daca1d1922187451e8a39136626d2638ca4918ee3abc7058a1d1e160e946448eb295872a344e68a4918ee3abc7058a1d1e160e946448ac318e22de2561cac314762d4c5db8dab1a4e2f3c5fe4b7993563ace7048ac71d6529fe6a589a098e32a345b48a1d1492324409e8c0718e229fc5868f7d141e2ce251dcad10d0d2ff63a18f7a96a72a3450e8f0b074a2d4c5fe8a1d05ae3aac02c8b5317fe2a344e68a4918ee3abc7058f0b074a32442dc8a3914762de469c8d7516ae32647df4b799c1a333c6228cf097fb2ff45aa8d751c1a31e25feca4918ee2c725a9c127151a27345248c771df62d4c5a18bfd18f137fe05d8dfe951b3f9c5468efb16f232f46748bb71e82287478583a5191202f46558cfb158639d47b84b79997a287478583a51912323c2b28a4918ee324430e8a3d147231cc62c8bbd15862de45a184e71a8636cc5eb890d17d22f8c7be8d09154a3e5a7f3cead184e2cea77dca4918ee3abc7218b3a9ee32a7c7b84e75976e26146728c8b1ce933a665e8f411c1a287478583a51912324413a8a3b146e2ffc67480bd197933a665585451aea26b46744cbd949231dc7978a8d1d5e382c58e8b4313ba382465e8be114923bec5618fe715a2002a77dc8371ef932f65248c771e5e3abc7058b4313ba38244fa8c73143a3c2c1d28c89191e15945468b1d197a316477d8ca31e822ecc5be8f7d15862a9453f8bb7143a3c2c1d28c8917ae047475a8cab08ea2faa5d9ca23149231dc7978eaf1c162d0c4ee8e0913ea31cc50e8f0b074a32246478565151a2c7465e8c59176e3bec6518f411922082468d8bff106e04747be8cab14fe2eca65ec18f143a324430e8a3d14722de44dac9b51b653bee50e8f0b074a3d047068a8d149231dc58e8efb01e635d464488d9195632f45de8bd119f62b0c6d58ad10d0d3bee65e8a8d149231dc58e8f2f1e823abc7058a1d1e160e946448c8f0aca32441048b4313ba03b47048d1b023a27d45b98b7d16f232ac6398c9b19f62f5c62c8efb15863ad45f5ccc918ca2faa65eca8d149231dc58e8f2f1e823efc5fecbff1c1a292463b8eaf1c16287478583a5191232442dc8a3914762774704811d031e32ac31c89b717fa34e2546cf411c1a292463b8eaf1c16287478583a5191232442dc8275147228ec51b8a8d17fe016416b860b024e34e47558cab1aea33a419f8fbf1e5e32664ee84391c120d5464c4a8d94f229ec71d81651786180c5eb8f1e97d71a1c73a4cfb8cb2163c7bd4e0384ae37fa594cb2903d20b446114e75944636ac6938bcd02063872580c523053a349a5d9cbb30d1233245808687179a2f3c7208f7b053a3fc25d9ca7f17652c06511868919921a1c6d58b01044a390253fc89112ce3dea7a0ca6318aa333c6228f4113412b0e5118c7b148a29042e985771f2131c626683ed1ef52c3650e8b0d155e2b0c6384a81950229fc5c84e63896e2a7c75e4db198b63afa564cac914cf3c2c4ebcacd194129ae5358a6713ad33de67b8f0b143a310c6318cb319aa2b2c78b8fe493eb3ab46138b3a9f073ab41ff8f829e23326c6128f10962b163c32c8cb31941345e66e8b9d027a31cc64d8e6718b12e765ce8d17177a2c544fa8e0f1b623d9c5658e63000e339473a8e03157633ea731cd17177a33dc1d28c891cc62fac5468d170c1632f25f5ccab17d6268c67b83a51912323c2b28cdd18ee3abc7059003080627ea5f5cd17177a2fac58a89f51c1e3d9c5658e9d00163dda5f5cb151ece2b2c5f58cfa9eef380c73a4e9d962a) (ReplayFast.packedGroup 6 0x285450d8f21193633742b28c251466313e4e383590d893c8e3438b0108062c5c655856519120e947f28f4719ba277c4d38c77121a3c8a68ccccf1a3238443438b01121a386c4d38c4e9d973b2c6ba83a51fca3f0465689891ad935d65ce8fe71c1a32246ba8c8f19563cf42b285f519ba326a765cecb16422d5c7514ecb9c323ccc1d28c891d45386677f8f5b1e0220dc6b04e619c221a1c4538bc116c61a245378bc7040e2f3470d818d068e39843c78c65110a38647658831187e29ac54e800b10fa2e7a535ca6b14f238ea5e3ce1117822e646d685230e8639045e38ee894df29bc53d8e3a9adb32246568d6d074a2d547ad8fe494c7298c62a8e3a96af32b45ab8d6d9ada322465683a5171e3f9450a8ce695cb0d245ce4ae38fbe2e72576c8bf17392bc62dc8b9c9adb09d45ce4c4b88462e725ddc13d17392ca61048b9c9c87390c5944b9d973a311a546cce517762a32564cbbd0aee2d2a759cf471e15369e664800b178a15dc6d38a892011309e2e989a49b4f33240058689179a369c1188ee89c2338447568c27167538467088eb315920e946448c8f0aca337464d8c4b1ada2b440054d6d988e2ee45528bd714f229ec53680bb1ada307c33f84431bd9312e56483a51912323c2b28cdd189631dc7578e0b1df138467088ac9074a3224647856519ba31dc58e4eb3921a20dc7594c4b9c22312c56483a51912323c2b28cdd18ee2c72625c75b0d2a3ace56483a519123aca68dcce51eaa2d2c5f08d1a9c2338447568c271675380e5dd8e029c23311c7088ac9074a32246398c4b199e32ac647856515e22bb45718ae517322efc49b8aa7165a31645528cd11f2a2ac45bd8bab0a2a3ad43448b931dd12b967088ac9074a32246398c4b199e32ac647856519ba2bc45768ae515c6326c5738d17180e319c7ca8bc30c163754775868696f72dec6808cef145a3de2677ccef141a2bb45788b2306921f7c7bc8b5d104a2e1c79f8d871b26376c73782b7183a30645c18a2f1c4a27b44d78e9a9a0333bc5068ac9074a3224647856519ba31dc7578e0b15da2bc459187df14623de44128d9302da3be2596ca9d1c222b241d28c891896333c6558937165a08f41a38d010d122efc5748ae517ce29c453d8e3a965b08f45964aa784ae2bb45788e1115920e946448c4b199e32ac5538cd11f2a24dc5df8b991c1a323c2b28b23069233fc5588ae915c605945c98e3e99ff33fc78f8d750ec2251c5428d391dde3ec46358c589e3f24dc5df8f1e9f632dec3778fb099a324dc5df8ae515c6182c4038dd519a23ad278fc6031e3d2ca65948a6095cf28246258ccf15da2bc4591813d15ce2ed45048e1115920e946448c4b199e32ac3058eb715a21a1a75bc9f71d6d2b9e7ca8b7f1ef20af459c8eb7170e0af47088ac9074a32246558e0d15da2bc45918ae315ce3cf46198fe11aea3d545f68b95107e3e724fbcae515c637545928091175628c44fb4eb795920e946448c4b1d46333a4fbcaed15e22c8c3ef8ae515c6303c5928dd5182218d44fb8c07150a3adc5d54c6b95622a745df8b9915d22b94571823d046231ac12583f31a02332471f8339165a202460f4e119c222b241d28c891d46333c6314cef95e22bb42c5865519dd3bbe5788aed1ddd38466318aed15e238447ca8bc314462b241d28ae915c6333c7068d75172a374c5768af11c223e545e18bf116461f7c5728ae3172a049c5628bcb164a30440488f689ba7374c5cc8ab115a23852631cc4516752f2e56886869ba72b241d28c89191e159466e8f7c958b2f0c5728ae315ce2b140938dd50d0e13d47418c351796374a708caed15e22c8c6218f789447288c7088a8515da2bc46318f9517862f5c7bc8ac9074a32242868aed15e22c8c2388c8f0aca337463b8c631f2a0f7445f8ae515c63cf480a8c0717562d0c5548cd51b1d288e7bc8ac9074a32245768af11646323c2b28cdd1e7a17d47be4cd59d6a332460886871b59318e5768af11646310c7bc4e1195da2bc45918e1105ae3e546218f789c232bb45788b231c223e546218f789d67323c2b28cdd18ee3abc7058f2f1d653be653c8ef914f62682708cbc31c222b443434e1195ca2b8c31a8b249ed33da45d54eef911625846774f4b80161bd48044cef983a3062581cc931e2e2c0c4d54b5f95d62bc46104f8d973a1f7c7c64acb96be2b2a7a3cf47159535766ae8cef1e96108c7774cef8c2633bc2618e1119853cc66ae8f309f2b3e545654fab9f562b2a7d4cd5d1f51401e6ae900693ef27dc5654c219aba308260ccc1915952afe6ae8abe961735745854bdd8f1e2f726d3c577153e3afa5c4cbb11ee13ec65c48fb09e87171c7a1878d1b4d3a6e3ec837301663b2474d8ec49e2f2b2c78b8c6319aa3f9250ecb99154a384a4d5cd5d1e952b2e6ae866715952c8e5918d5d9aba26ac568800a935726ac6398a1d1e160e946448c8f0aca288c63d8dff176231645b48f1514922dfc7b38a45161a3f8c5568c910c3a28f451c8ebd17d2357c44d8c46935702ec4d54dff9ece288c5228b0d1fc637fc4d54a499ece288c5228b0d1fc629246ae8c9b17722b440058dff135529165eb8a45169e26ac5368aab1f8e328c37a8a2318f62da478a8a1d1e160e94644899d01a63bec63c8b811b3632aa522c9ab14da3f1c6518a4515561bd4511898d036a)) (q (ReplayFast.packedGroup 6 0x2e72621cc4317393cfe79f8b9ca02b40545ce4ed197763b42798ce111e613ffe7ff8b9c9fc738447f14e679776399a7d2cae31f493fb67f68b9c9e53312c7944d6b95c635aa7d4ce111f51401e708900698db31b45ce4ffb9ff62e72610ce1118413b867708b9c9c1b32fc7064ea39d463c0a641cc831e05386e7088e1a9c3b384470e4e419c22390270bce111c2d337e66f8e0c995732ac7814abf9c222afa715ce2b173938967128b9c961738445854d4f95c6353a6accae31ab134f65dd8d3c9a9b312c6a64a5995da2962578caf11c092ce65dd8b3895cb2b946ed4f0798963c1a6d1caed1b4536865768da09b2b2b8c6ca4d9395c6364a6c3cae31b0d31a65718c689b7736ec78549a79c222e744d38c9313ae2b7c7858f6b149a2bac5498a0715fa28a46598ae3188e28345138359184a159466e8c771f723c72659cf3f19663c5c612856519ba3df4442889115ba38ec3444afd9c222b8c62589a71926311c56f8f0b1ed6283457e8af915fe29345758a0713f238445ce89d715be3c2c7b58a93110a35247088ae3134e324c6238adf1e163dac5068a4d140e289c5ef8e11173a2b8c7858a271456275c44289a71926311c56f8f6b141a2bf457c8aff149a2bac5498a071e7a3ffc2c28d6b1b2630747d58cc311222b747e08eff0d1233246568c771c6e30d43438cdd1b9e15942a28b1697bf30942b28cdd18ee3bfc78e4d499e7e3c5c4488add1c761a224fcc9f90b0a32cc6b58bed144e262460e8d9319863eac50a8a1b1f8238646a48cad17be2f0c5ca8127133637424fcce1115be3c2c7b589f9184a15947914fb99e1e3ee2659cae31896311c2c28d6b183a330c50a8a1b1e0d3c767f28e6107423c724d3ce11173a2b8c56f8f0b1ed6311c5268aeb140e269c78b88251e7e39bc60e8cc313be2d0c63b8cdd0aca30941ac8cb31ac22b8c7088c2515be2b847b58c4715d6281c78b8cf71cde2c5c60e8abf194222147d78e3b0d11269e56889a6945338445ce8c4715be3c2c7b58a0d16ba281c6db89f9135a3b844e38a28934f275c57e8af90d0e269c57c8ba31e95269e4d38475177a2b524d3c9a70d322ef456a49a79c223c0c5ce89d70d0e269c5e38f111782290c56f8f0b1ed62bfc54c8a25163e2c5c6558565195a337479e845f19363ab4597875b1f063b4a5e3cafd15f22a4c442889115ba1a24664868714de2f1a788c9d715fa2be45498f11110a224456e868919921a1c5378bc69e2332cc5e08a4313ae2bf457c8f230aca309458f8b1708ea3c8456886869e432ef456a4bc19c22275c56f8f0b1ed62bf457c8a93140e3ccc5e08f211966358477f4f219e42313c6dd8f10989f312c50d8a15189d28967818b9d1d4628946414bc1910a2f044488add19921a1c68c847515a9275e4eb8f0a996738445dd8b9d188e2b7c7858f6b1b6e399c4fc8a0d15fa2be46598a431e023bfc6508b3918ee2dac5bf8fff15023c5a659ce1115c62eec6238adf15c23c2c7b58db71cce27e457e8af9149a281c7998fe5163e32cc7308e6f1e2e2a0463b8eaf1e5e2b447058687134e2c7441b8e0913ba2d0a540cccd19ba2ec47b887430aca261458b8c8b08ea2c924fccbbb15c6117c5108a0f17ca281c61b8e671fce31cc4fc8a4d15f22bf4612856519ba345c63b8eff1e663f946598e610c9639bc1d08f171b0e2edc3a184c919263dc462d800b130a2a046b88e791916377459289a717b927e65dd8ae3173a36ec61b845f141e27e46058a071d6626ec5718bbb173a281c22f8c371cce36ec5078be5140212fc32488531b0e090c15b8d3d16d62dfc5be8fed1dc2293c7158fdb0ebe379a527caf11d66293c5af89ab1942285c50c89d91f8238647808f5f11e6192c76e8c89136626dc72d4a0195c62eec5ce8af11d66293c503845f186e399c6dd8a0f17ca31a46c98243056e0dbc4028d3d16be26ac5be8fed1942285c50c89d91f8238647808f5f11e6192c64489b3136e07a472d8edc9377324c4dd8bbb14423acc7338b7316fe2df478b829d140211b45eb8db91c220a745108ccd19ba309c2b2800b130a2c5c5678c8b08ea3fc26dccc771dfe2c7479982d7121232cc6f58db89403308c0328b911e9526ee69e8b3903aa090c7808c231eb2361c4d589bb140229447138c129b731e4c3438db9175a2b526f3cde71d1e3b226f3c9bb1266379a72dce5b1336334c7638047192e3252512d015195936de22f8f0a9b772e745168c37141a2d6c22f89ad1dc226a4514cb6b16da28a252bcae31b26295c6344adb95b636ea706ce0d1e0539867088e611df928a65ce8bbb145228946db4cf19d3e38445858efc9e1f277c7874ccf904a3c2a765ca7d1e15398655f8b5f183938ee53d8a791c7534667088f5d1dfa1a1c68c8f5d1dfa2ffc34c82d71cc23b2c6678c4519e134665808d19178235b470d4d199c221a1c5808d19044a386a68cce111a321a1c5808d270e862b645318e110d0e323c70d8c89134e3d941d24a638aca3c8c5318f230d0e349c3a185f51ae9298e70d8d75134e117c7078e1915462b7c7998dfb074a14ec6448cab14c535b65e682251b553d9670c8fe49aeb3f9c68b8c469e473f9c66e8c9a9a3338443438b011a32089470d4d199a321a1c5808f231aea0e946448cab1c22323c2b286871c362f346d580bd19ba3d926bacc4b1fca) (ReplayFast.packedGroup 6 0x3c2c5648f171fc6311c6038c250aca2b1c4ed8cdd18ee3abc7058b871e5e3c8c4eb841315463f8c6818c65059a37ec56f8c2b1d652e1e64d8c231c1231cc2b28b871546311c76882bd135a31647708bb5140e36b46fd4c079e46301c64989d708263c2c5648f1715463f8c6238ffb146627147978aa31a0638ec34449c5938a313c4d589a71bf62a3416649c59e2e3fec7f189c51356269c6fd8e39059927167808eff1ac2308e5048b7f030a308a797cfe71e46301c64989d715923c5c7f18c4713be2c5c64185651ff6337463b8f2f193627145398eff13553c8e4eb8ac91e2e311c4ef82450dca2c5c641856519ba3c8c63b8f2e980f301c4eb84131fc62efc4918dfd18be154c48481f101d237125dfcfe7180e275c5648f17188e277c58b8c830aca337463b8f2f193627146648793177e24245eb8c3c980f3f9c78589d715923c5c7f189df180e403c3b08cab162e320c65685651e7a337415e8c9b138a319453982cd15d63aca807c9df13ae3c2c60384131fc6403c4eb89df1df22baa807cf47134e3be48074c07980e1b946558d4d19053be6166853b106a319471a8cb51792271477c8cdd0aca2c5c4918bd71b7d3be67f38ac91e2e311c4ef8c7719363cbc5eb8c83124636fa4e2cbbf16c52bae4eb84131e162a8c7f189df1bf637f45038bf712461c2c6558b17190632b42b2898919ba31dc7578e0b15d6271477c4aeb95d63ca46ae4dad859a33947b84c29985236b2564c9d708262b245518fe31c7238ec16686771bf62b7c55d8eb296b73c2c5ad8c931fc63dac6088a310b0a289c6c98a0d188d2d6e5ad8225053a3aca788cb5b1f523c447994a279fc63dac5138a0d188d289e6088a27171630447f18f6b0b0a28c46ca8a151fca39841d08c46942b3f8c7b58585142a286c783500793b6323c2b249db9f7e337463b4fbf93b63efa563c9dd19ba31da67ccac719f12d6e6238b5b1fca3ccc7f18f6b1e2e401c6498c6d145a3c2a636cfe31ed628346678c1113be364c7378f0b0c9239845ce8c6d0ebe02cc79f8ae496b72d6c5658c9296b7311c78b8c111fc63dac6678a0d16b633742b28b6518492d6e63b8efe96cb28c42c28d929e7f28b479f8b65141a364c6c38585056e2d6c6f38fec98470af469e4ea19d422d0a797ceaf1c162dfc5048f0b18660af44ee8b391e5d380e71c82cc95af3abc52349dd93ba3efa4efc9df13ae2b5c56f8eb31c06308c7f18c2a95af275c56b82451c052b5e7018aa313ae221456b8c4117ae317256bc9d708262a8c41a8fe31bf53cbe7978e089d6b3ad456b8eb89c5711d45804fb3953e2ee44428fb298e731cc7f34ea181da3a825a2c4c9168935ae51885851ad52e2e5198b8b0c0e38aa750cea1011239844458f429f1b20447c68fa5063a3eac6784e0f90223e32557caaf1c1e3a7c5858ffb1841380e7858e031ac23bfc7998abf14422b3453e8b1f13be33dc5648bbd1fc62ab42098ad51a0e37ec5ff8eb3183a0b3429d8fd519ca30045a58be1013a324c1ee8a5894fb380c7f38c9b19ba30942b24ad59592275c7f18aad0826341c6fd8eb3106a2f346458ad49c07100c7858e0313be3f8c2fa846d1722002c6238e67199a2ec47b84e0398ee380c4508b1c9c0731dc2018f2f1d5e382c4ef8fe308da16745c88a7f0016380a4efcf6b13be29f45de8b5d1e152aae32a8e6094fb29f47854a7f94f629e453f4a7d94fa3abc70589df1e662afc7f28aab1ed626bc5168acd202a2d747d48ef914220c446348d9314ae30247308c1d18960dbc55d84b70a4630dc6498985067235dc34f8c8b106227b47064a7d93be3dac63b8cdd0aca3c2c5ae8a7d15a2002a53ecc8f1ed6405465689df1e663f947d48abb14fa269c6a787f719263d646234d4f97a22b4476b4b5d945a28847f289af1e2e33dc61b8a0d1eb239bc5ae8e610622353a565c4ad079e2b2a4efcaab13be3a9c4f189e114f629e44d08f891a952aae7b58aab142e28546d08b3b15563c3c6898b3b15563c3c63b8cdd0aca323c7b589c718863c4470e4d1398ee337461285649b43324c6d08d1315a2002a6d0cda11e2d2aae7858fe51ed626bc5168aab0dae312c7308d59188d2aae7998acd1fca2aac5ed8bf1186e3d646498b5d200e062478b8bbd173e26146458a2513db2f4434c8ad49eb326bc25f8f59145a3c2a7acca0d1ad6364c5a2c36f1cc12d767998abf1fca30dc50689af16ba2d1451690151cde398460e8655173a361c15b8f5913da3bdc1af8ec49b4312fc6d04d139e222ef450a8a1715562f6c5a58d1317c2266c64988d9097e368a788c5d30aee2b2a621cf1718863c2a6d0c5d11f56368270ecbbd135e344c4c28ce51916387433b8f11193e35347854e1d9c3a3c2c4eb8fff1e7a148c5ba8cad0d322c926a6cf3d1959271e7b589af0dae271c2768d4d1a163f92625cb8b1ffd342e5188c47141a35646c98e611896342a4d7c10b1e152b261f689d69ac715dc6b18ac89fc73f8c0ae808b15963cca7f0c3591fc1308e12289d694cf05dc5334b9180ca308c5c84b5b945a30dc5068b5b1e7e20944d78d87056e3892572cb87104a19545724b299652346a7a1caed1e852d865718b609cdf2b8c7374f6b9c223daa5ceca2f1739327664e8b9c9f433e845ce4fe19fc22e72619cc3317393cf679e8b9c968b2d145ce4d519aa2))) (q (q (ReplayFast.packedGroup 5 0x269c6b58c9308ea3c846b1868709ea3a0c6548b03193e2f5c5e486d11b7d30a65de8abb0a4630a26b0cc731ac23bfa5c2cfe718e62e145338bb916c62ee47888a9f1562311c6648c4100163afc5a589a5098a386c4d38a8b14392d8e5b189d6970b326c6b08cdd0aca2e146124ccf999e3bfc7f24ccf95463dac6238ccf1cde2e0c7304c739fce31cc5bf8f1713be2b6c6558c8315463dac6db8c47141a383c58989d709c62f9458b85651a2e192c5db8b5b1cce2a7c62d8b89001626147408d7114d2348473f4adb95463dac56d8a2d1e152b6e7f38adb16d62dfc78b8b1515463dac6db8be5188e28346c98f0b18e6304456d8b7d16e62dac5bf8f17162a311c5518f6b1b6e399c5068ee113ae2fb463489d715b62dcc5bf8f17162a2a8c7b58bf710a6324c23a8bd71b7e032c7458b011ada3aca634cc6917ae1a7c69384750c16324c7ad8daa9a4f349c3438007195233946e088231626323c2b28a9f1b61364e6c98d8717ee1a7c15b8f0b1fda3b845eb867113ae2fb47518c25162615944118d171e2235e46eb8b889b572d147f24d2793ae349c6d58523179a3aca56dcb7f1e2e2c545518f6b1b6e311c5068adb15463dac6db8c47141a2ce469e8f5503aa3c2c6dd89a91fc22db464e4adb9a7a1044003824317ae3c2c51689d718d2361c5fb88531822324c23a8adb1a4d2dfe5518f6b1b6e311c5068b7f1e1634f459c8a2d1aa2090c7808e6f1b0e2aac7f24b8595463dac6678c47146239bc5c18e611dfe3f925c1caa31ed6333c6238b83170a2e7432a8b611e152a8e5518a211e152a8e55189d71e46308c4428c5d1c761a2262ecbd718b9308e7f38c23180e3c8c4eb84131e162b2478b8aa31fc6326c6b08cdd0aca30945198ffb1fce308c64d8cdd0aca30944ef8b17191e35846038f2313ae104c7858ac91e2e2a8c7f189231bfa0b3429d8c5f19ca2c747f389d708263c8c7f189df1846326c66e8565162e248c6fe82cd19ca313c37a8e62989f3f9c7858c23193633742b28c251466313c7998abf13ae104c7918fe313be2c5c4918dfd106a32d429d8e35191e32246b08c0715923c5c7a38c1d134e327c5e48bd71b7e35e45ff84af17de208c64a8b1315ae2d0c2ff88cf0f922bc258ecb1d1c323d545c08f3316aa3abc7058fbf1cc6062434a8a7e96ab3d1c4d38c9f195a26245aa829b17f62ca46008ba51dad3fee6498ffb1d42313c4d589a71c0637ea750cb1d1c323a847f24c23988e2b2478b8f0b18463b447f189dd18ee33746668565176230947b88c331722002a4eecac91e2e311c7858c23180e27747df8eaf1c1638244868ad6980f3f9c79189d70826) (ReplayFast.packedGroup 4 0xeb406984430632337c60f8ebd1f1a2e845578af91c25390e7f38e431fce382467c8e449c133f9c704883715ad33e637c883719f12ef67518ad100163f9c5de9009181e3cc46078a0f18223ea431a8b0b16ca3bf2721cc8f0aca3dcc4868e429fcf3f9c5dc8e3b0d122a7471c8bd71d6938e66238a7914f62a745dc8e3b0d1239fc71c8ad11e1a2a945eb8eb8954b29e45e28bb9154a2e64005823d06d63b5460f8a891516385450e8ad31c2d3c3671d86890b122f5c7864cf999f2401c7034ea399123a8a647cc89191d337e4ef8cde995732246554e0999f2401c7044fe799123f9c647856519ba326a77ecefd1d3d2b5e6448c8f0aca2b5c66e8c7696173cc422f8b0b1f523d72585cb0b1eb9401e644900699f333e4644cc8913bf0e944ef8aa31ed62e1458b8c830aca28c466e8c771e2e3f9c63989df170a2c5c2b28cdd19362ee45cc8f11153e275c4428891158230ac3448da71c813c5e6678f16970b3c445c28f17162a2ef47858b9913ae3ecc61586891b4e3902785cf0b1fce35847998abf18e6326c66e8565184a2e1478b8bbd162a3c4454f8aa31ed6311c5108acd18523f9c6b08fe518e6326c66e8565184a323c5c28f17162a3c445518f6b179a2f4476589ab195a2aec7d08985168a322c7158c92985330a47658c1d149a)) (q (ReplayFast.packedGroup 1 0x29ec5e28ea31c762634568800b1cfe3f9c54f8c471412390c53680bb177a38247f38c8f0aca3dcc4868a469c1338247228bd7114226746f68cab0836) (ReplayFast.packedGroup 0 0x14f22b442c8800b0f262f5c53b4a7994f2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40000001002040080042000004000000440000000040400000400000200 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40000001002040080042000004000000440000000040400000400000200 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have b4 : plus l z d 4 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 4 = true ↔ (∃ i,(z i).2.val=3 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 3 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j1.mpr trivial)
  have b17 : plus l z d 17 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 17 = true ↔ _s 16 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 16 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j3.mp) (eq.mp a))
  have b29 : plus l z d 29 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 29 = true ↔ _s 28 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j2.mp) (eq.mp a))
  have b33 : plus l z d 33 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 33 = true ↔ _s 32 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 32 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j6.mp) (eq.mp a))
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
    exact Bool.eq_false_iff.mpr (fun a => (j7.mp) (eq.mp a))
  have b67 : plus l z d 67 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 67 = true ↔ _s 2 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 2 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j12.mp) (eq.mp a))
  have b78 : plus l z d 78 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 78 = true ↔ _s 13 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 13 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j11.mpr trivial)
  have b81 : plus l z d 81 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 81 = true ↔ _s 16 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 16 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j8.mp) (eq.mp a))
  have b87 : plus l z d 87 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 87 = true ↔ _s 22 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j4.mpr trivial)
  have b93 : plus l z d 93 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 93 = true ↔ _s 28 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j5.mp) (eq.mp a))
  have b96 : plus l z d 96 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 96 = true ↔ _s 31 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 31 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j13.mpr trivial)
  have b102 : plus l z d 102 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 102 = true ↔ _s 37 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j9.mp) (eq.mp a))
  have b117 : plus l z d 117 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 117 = true ↔ _s 52 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 52 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j10.mp) (eq.mp a))
  exact peel_all [9,34,58,66,102,106,134,157,162,175,186,193,204,234] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b29,b33,b51,b53,b67,b78,b81,b87,b93,b96,b102,b117]) rfl
