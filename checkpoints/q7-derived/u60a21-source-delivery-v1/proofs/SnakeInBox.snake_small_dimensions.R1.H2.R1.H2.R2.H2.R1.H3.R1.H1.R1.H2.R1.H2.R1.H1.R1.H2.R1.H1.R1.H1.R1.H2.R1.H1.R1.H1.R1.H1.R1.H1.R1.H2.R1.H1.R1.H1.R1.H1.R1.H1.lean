import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 4211015)) (.fork (leaf 4309329) (leaf 4440525))) (.fork (.fork (leaf 1124119076801887445821395845190) (leaf 127008962797667)) (leaf 46843117578))) (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 24740957921293)) (leaf 24740152582149)) (.fork (.fork (leaf 469013799703) (leaf 107212249784323)) (leaf 67626341195803)))) (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 4227433)) (.fork (leaf 4555201) (leaf 871577492225609516479219892256))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 451026428647)) (leaf 131407143362735))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 124808731320451)) (leaf 140204578857083)) (.fork (.fork (leaf 411561599739) (leaf 4563499)) (leaf 4555191))))) (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 100615582834823)) (.fork (leaf 11545476112387) (leaf 118207768879239))) (.fork (.fork (leaf 139105067229307) (leaf 127004935774343)) (leaf 445254361817))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 29140078338053)) (leaf 457066963705)) (.fork (.fork (leaf 4276537) (leaf 673482905652448238364382052364)) (leaf 4391281)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 1138976170883411369896294056012)) (leaf 455456154355)) (.fork (.fork (leaf 4374801) (leaf 56154801)) (leaf 56138415))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 4571553)) (leaf 136905775440087)) (.fork (.fork (leaf 4211071) (leaf 112707257475149)) (leaf 50735906884))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 25 50 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(incC false 18 36 8 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 27 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(incC true 16 32 5 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(monoC true 19 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(carry (missingC h 33 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 46732801155093)) (.fork (leaf 4227417) (leaf 4309347))) (.fork (.fork (leaf 52228882915343) (leaf 53385567)) (leaf 629))) (.fork (.fork (.fork (leaf 154) (leaf 901291679798411096616602468428)) (leaf 96217938911367)) (.fork (.fork (leaf 113811198697607) (leaf 454113813233)) (leaf 58384669)))) (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 134702322065461)) (.fork (leaf 85214231748619) (leaf 4276581))) (.fork (.fork (leaf 53565813) (leaf 4276489)) (leaf 4555235))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 131404458745903)) (leaf 911196408632676376074215096368)) (.fork (.fork (leaf 35737416622125) (leaf 72018481422339)) (leaf 428072395559))))) (.fork (.fork (.fork (.fork (.fork (leaf 713101823203087120943374598160) (leaf 70922862583841)) (.fork (leaf 52615425) (leaf 4260113))) (.fork (.fork (leaf 109411004637315) (leaf 57809787)) (leaf 101717107974313))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 683387635040034771392100712452)) (leaf 52229017165851)) (.fork (.fork (leaf 99515801968661) (leaf 891386950410702958152473182248)) (leaf 49436541)))) (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 4342033)) (leaf 56531679)) (.fork (.fork (leaf 134704738771141) (leaf 66528037642341)) (leaf 414514750211))) (.fork (.fork (.fork (leaf 4588009) (leaf 48715557)) (leaf 1138976170883411369896697167948)) (.fork (.fork (leaf 132503030833297) (leaf 403641787113)) (leaf 1064700371882245078263190896686))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(endC h 13 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(incC false 29 58 10 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)) (by decide +kernel))⟩,⟨(monoC false 31 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 60, 36, 20, 116] (by decide)) (by decide +kernel))⟩,(monoC false 14 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩,(monoC true 21 7 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 98, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(incC false 20 40 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 5 (by decide)) (by decide +kernel)),(monoC false 10 3 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(incC false 13 27 4 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309349) (leaf 61028197523471)) (.fork (leaf 95117218521101) (leaf 4465183))) (.fork (.fork (leaf 400822870753) (leaf 1158785629216065251710269030484)) (leaf 4522491))) (.fork (.fork (.fork (leaf 56728311) (leaf 87421577519247)) (leaf 122606352326811)) (.fork (.fork (leaf 4227437) (leaf 4227369)) (leaf 14844816416771)))) (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 4260175)) (.fork (leaf 4276533) (leaf 4227381))) (.fork (.fork (leaf 53017886822) (leaf 95110776004621)) (leaf 4391251))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 4972590)) (leaf 4342025)) (.fork (.fork (leaf 53008689) (leaf 990414902064898750246649167888)) (leaf 123705863905425))))) (.fork (.fork (.fork (.fork (.fork (leaf 70927023824959) (leaf 80823165411331)) (.fork (leaf 53959077) (leaf 4571567))) (.fork (.fork (leaf 55531042021381) (leaf 55974555)) (leaf 66526426882133))) (.fork (.fork (.fork (leaf 673) (leaf 4440499)) (leaf 138005018599603)) (.fork (.fork (leaf 68725718556701) (leaf 4366867)) (leaf 51533949)))) (.fork (.fork (.fork (.fork (leaf 4276519) (leaf 4276531)) (leaf 397601252055)) (.fork (.fork (leaf 123709085573265) (leaf 140204444672215)) (leaf 402299445987))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 455858856691)) (leaf 1005271996146377638875499642902)) (.fork (.fork (leaf 122609976598687) (leaf 26940249612297)) (leaf 4473223))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [35, 55, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC false 11 23 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (dblC h 22 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 2 1 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(monoC false 25 10 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩,(incC false 9 18 3 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(incC false 12 24 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 67, 91, 107, 11] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 24] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 51157071) (leaf 408205746933)) (.fork (leaf 35738356228129) (leaf 836910939368709853920291733522))) (.fork (.fork (leaf 4374827) (leaf 4374811)) (leaf 4456879))) (.fork (.fork (.fork (leaf 452503003883) (leaf 476665144109)) (leaf 4276567)) (.fork (.fork (leaf 4391295) (leaf 469148033815)) (leaf 51541311568)))) (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 451160662759)) (.fork (leaf 473846227747) (leaf 4555257))) (.fork (.fork (leaf 1267728283084220674326203465856) (leaf 911196409186092210183895384112)) (leaf 18144022437905))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 460154348287)) (leaf 119307280490633)) (.fork (.fork (leaf 69823216672815) (leaf 4440501)) (leaf 55024167))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 37933755179011)) (.fork (leaf 4497955) (leaf 53332287348761))) (.fork (.fork (leaf 70926889525313) (leaf 51132727140421)) (leaf 134705544077493))) (.fork (.fork (.fork (leaf 414648984323) (leaf 4211027)) (leaf 54876693)) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 69826975031351)) (leaf 141304358985919)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 95119232573485)) (leaf 72019286728707)) (.fork (.fork (leaf 623) (leaf 438945358537)) (leaf 31339772813337))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 52058301)) (leaf 955748349207967563039883952259)) (.fork (.fork (leaf 464449839883) (leaf 50780193)) (leaf 123709890961617))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC false 23 9 (by decide)),(incC false 16 33 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 16] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (missingC h 39 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 68, 108] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC false 20 40 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(monoC false 28 9 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 22 44 6 (by decide +kernel)),(monoC false 21 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 66524279119913)) (.fork (leaf 70927023825015) (leaf 57629541))) (.fork (.fork (leaf 4407775) (leaf 137997233135739)) (leaf 4260177))) (.fork (.fork (.fork (leaf 1168690358751333830315790762072) (leaf 84122371432583)) (leaf 434515632827)) (.fork (.fork (leaf 123709622509781) (leaf 14844950634499)) (leaf 4227357)))) (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 44025258081)) (.fork (leaf 4506001) (leaf 1030033818471898054197563752480))) (.fork (.fork (leaf 4440533) (leaf 1049828770395719859609753681960)) (leaf 1109271653573455062324326301760))) (.fork (.fork (.fork (leaf 48682785) (leaf 452637237995)) (leaf 124808194449539)) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 56875785)) (leaf 440690401997))))) (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 4243789)) (.fork (leaf 132506789388457) (leaf 66528305913909))) (.fork (.fork (leaf 47832447049751) (leaf 140204578824415)) (leaf 127005875314855))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 827006209981051255601953849358)) (leaf 53778831)) (.fork (.fork (leaf 48895803) (leaf 4538831)) (leaf 1064700371882249584611865968782)))) (.fork (.fork (.fork (.fork (leaf 44532435656713) (leaf 13745036271623)) (leaf 437603017411)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 123710025179345)) (leaf 671))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 96210421899279)) (leaf 4587989)) (.fork (.fork (leaf 53823291506) (leaf 62125695688749)) (leaf 69825498701855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100, 124, 76, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩,(incC true 2 4 3 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC false 10 1 (by decide)),(incC true 14 28 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(incC true 6 13 5 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(monoC false 11 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)) (by decide +kernel))⟩,(incC true 4 8 4 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 133606032564323)) (.fork (leaf 423508435741) (leaf 54843921))) (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 4489647)) (leaf 396124676821))) (.fork (.fork (.fork (leaf 4391291) (leaf 54319569)) (leaf 135805189939383)) (.fork (.fork (leaf 58203051) (leaf 92919001325703)) (leaf 4407803)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 4456897)) (.fork (leaf 35738356211759) (leaf 95115071037483))) (.fork (.fork (leaf 88521357598865) (leaf 109411541508227)) (leaf 103915996749877))) (.fork (.fork (.fork (leaf 4260137) (leaf 51337317)) (leaf 4588031)) (.fork (.fork (leaf 1208302022488926717672722595944) (leaf 50870140998)) (leaf 1109271653573446052925511303232))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 931005867666333557036501631032)) (.fork (leaf 48856629288) (leaf 931005867666333557036501762104))) (.fork (.fork (leaf 57056031) (leaf 4473305)) (leaf 111610833232003))) (.fork (.fork (.fork (leaf 4424189) (leaf 114909770817673)) (leaf 1015176725534081272640691126410)) (.fork (.fork (leaf 127008828317795) (leaf 4571575)) (leaf 476799378221)))) (.fork (.fork (.fork (.fork (leaf 4276551) (leaf 4260217)) (leaf 4424161)) (.fork (.fork (leaf 4473317) (leaf 55630449)) (leaf 455590388467))) (.fork (.fork (.fork (leaf 54352341) (leaf 132504104607917)) (leaf 106114751766673)) (.fork (.fork (leaf 4432411) (leaf 4268551)) (leaf 62129722466349))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩,⟨(incC false 26 53 9 (by decide +kernel)),(monoC true 12 3 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)) (by decide +kernel))⟩,(incC false 8 17 3 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [115, 107, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(monoC false 24 9 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 100, 84, 52] (by decide)) (by decide +kernel)),(carry (missingC h 34 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 104] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(incC true 16 32 6 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 99513654485043)) (.fork (leaf 68727597867061) (leaf 120406926254107))) (.fork (.fork (leaf 861672762837928402911926779932) (leaf 42280214599)) (leaf 131407277777123))) (.fork (.fork (.fork (leaf 54860307) (leaf 26941055115281)) (leaf 68726792233005)) (.fork (.fork (leaf 106115691372719) (leaf 103915728511021)) (leaf 4522465)))) (.fork (.fork (.fork (.fork (leaf 65426780774423) (leaf 18143619719177)) (.fork (leaf 105015105871919) (leaf 112705378295877))) (.fork (.fork (leaf 55614063) (leaf 124807791796355)) (leaf 95115071070253))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 130305886871629)) (leaf 965653078595662189055595044870)) (.fork (.fork (leaf 57105189) (leaf 4325715)) (leaf 38655893521))))) (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 56498907)) (.fork (leaf 583) (leaf 423642669853))) (.fork (.fork (leaf 4227337) (leaf 441898509007)) (leaf 85214231765019))) (.fork (.fork (.fork (leaf 727958917284660587363893002246) (leaf 4505987)) (leaf 569)) (.fork (.fork (leaf 47421063) (leaf 96211495673871)) (leaf 5218911)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 62129856700463)) (leaf 4243763)) (.fork (.fork (leaf 58384665) (leaf 4489645)) (leaf 74225826193411))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 66524816023605)) (leaf 35737953542169)) (.fork (.fork (leaf 52232104501263) (leaf 113810124972175)) (leaf 48142047))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38, 62, 14, 110] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 27, 43, 59] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 24 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 3 (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(incC false 26 53 10 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 23, 3, 51, 83] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(monoC false 3 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 11 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [35, 47, 7] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)) (by decide +kernel))⟩,(monoC false 7 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 1158778375661147563935220793428)) (.fork (leaf 405386830573) (leaf 1158785629363652716749034913876))) (.fork (.fork (leaf 58384741) (leaf 123709085573325)) (leaf 461765157637))) (.fork (.fork (.fork (leaf 109412615250051) (leaf 55810695)) (leaf 54494462076)) (.fork (.fork (leaf 457201197817) (leaf 16084304263614980227)) (leaf 41877512257)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 4456873)) (leaf 414380516099)) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 66526963769429)) (leaf 1163737994057491022557568221270))) (.fork (.fork (.fork (leaf 4325757) (leaf 54155709)) (leaf 123710025179297)) (.fork (.fork (leaf 58022805) (leaf 53025075)) (leaf 1049843277800734667185996234792))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 135804653068439)) (.fork (leaf 4555177) (leaf 85218258296859))) (.fork (.fork (leaf 136901614280873) (leaf 881482221023039860632889884708)) (leaf 99513654485013))) (.fork (.fork (.fork (leaf 455724622579) (leaf 95115071168557)) (leaf 1247920940039705215139034103928)) (.fork (.fork (leaf 4276565) (leaf 123708011454617)) (leaf 1124119076506712518494186946630)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 4260119)) (leaf 940910596906454227163330347068)) (.fork (.fork (leaf 121510062301325) (leaf 22541666164743)) (leaf 4456945))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 29139004497941)) (leaf 120407194820635)) (.fork (.fork (leaf 4358441) (leaf 643)) (leaf 475322802985))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(incC false 14 29 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 49 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 17 35 7 (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩,(incC false 20 40 7 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 80] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 29 10 (by decide)),(monoC true 2 2 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [111, 123, 75] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 70] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 29 59 10 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 55777923)) (.fork (leaf 4588027) (leaf 61029271330831))) (.fork (.fork (leaf 70925010280529) (leaf 4309289)) (leaf 4588001))) (.fork (.fork (.fork (leaf 38118957065) (leaf 41743278143)) (leaf 767577834835439090877182820374)) (.fork (.fork (leaf 141304224751841) (leaf 4211019)) (leaf 4358451)))) (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 106115288703145)) (.fork (leaf 55530505150469) (leaf 33538661785629))) (.fork (.fork (leaf 846815668756404478286534066198) (leaf 51133264076869)) (leaf 56892171))) (.fork (.fork (.fork (leaf 4325665) (leaf 128108474425541)) (leaf 70926889607285)) (.fork (.fork (leaf 50601672770) (leaf 112706183602251)) (leaf 1183547452611514839356069757022))))) (.fork (.fork (.fork (.fork (.fork (leaf 49092435) (leaf 130305886822477)) (.fork (leaf 85214097530891) (leaf 437468783299))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 7147429601283)) (leaf 405252596461))) (.fork (.fork (.fork (leaf 467537224469) (leaf 66528440148023)) (leaf 645)) (.fork (.fork (leaf 55528894341157) (leaf 123709622460577)) (leaf 122606218076311)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 1228113899115955198964373520496)) (leaf 35737953558581)) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 45099130993)) (leaf 136901614280857))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 846815668756404478836625522758)) (leaf 4555181)) (.fork (.fork (leaf 693292364427837485998026178580) (leaf 1064700371882249584611597336622)) (leaf 452771472107))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [47, 55, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 127, 47] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC false 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩,(incC false 14 29 5 (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [108, 104, 80] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 47781555) (leaf 47245819920)) (.fork (leaf 123709622509721) (leaf 4374849))) (.fork (.fork (leaf 140203773452463) (leaf 53332555735117)) (leaf 53330676293649))) (.fork (.fork (.fork (leaf 95115071037477) (leaf 56335047)) (leaf 4407759)) (.fork (.fork (leaf 4489679) (leaf 625)) (leaf 97318390243373)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 390084141765)) (.fork (leaf 871577492225609516479488393248) (leaf 4407779))) (.fork (.fork (leaf 397735486167) (leaf 40266702889)) (leaf 452368769771))) (.fork (.fork (.fork (leaf 4563499) (leaf 26941189365801)) (leaf 57088803)) (.fork (.fork (leaf 51353703) (leaf 138005018534011)) (leaf 132507191861423))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 54483429)) (.fork (leaf 4424129) (leaf 1188490447982663666200514658400))) (.fork (.fork (leaf 112706183635021) (leaf 39058595863)) (leaf 653))) (.fork (.fork (.fork (leaf 4506029) (leaf 47782756376)) (leaf 47235773)) (.fork (.fork (leaf 64328477483107) (leaf 136904835915945)) (leaf 1242968575382764907674482425974)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 4456929)) (leaf 80814775779332)) (.fork (.fork (leaf 4276503) (leaf 127008828350631)) (leaf 807196751205625974773244248070))) (.fork (.fork (.fork (leaf 56367819) (leaf 123708011454623)) (leaf 4530727)) (.fork (.fork (leaf 99509359501333) (leaf 140204310323383)) (leaf 26941189365777))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(monoC false 5 1 (by decide)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(incC false 4 9 2 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC false 9 18 4 (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨⟨(monoC false 24 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩,(incC false 2 5 1 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩,(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 51, 3, 99] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 68725987057741)) (.fork (leaf 4276535) (leaf 18144022454287))) (.fork (.fork (leaf 123708011454609) (leaf 135805324288227)) (leaf 413038174977))) (.fork (.fork (.fork (leaf 47514288148) (leaf 851768033450251791294456725528)) (leaf 141304358772929)) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 141303956299993)) (leaf 46440415236)))) (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 1030033819615609698666218192928)) (.fork (leaf 47797941) (leaf 109410601984131))) (.fork (.fork (leaf 135805190037703) (leaf 4358523)) (leaf 1049843277800734667185996464168))) (.fork (.fork (.fork (leaf 4424193) (leaf 432904823479)) (leaf 40669405231)) (.fork (.fork (leaf 112713566101581) (leaf 4358443)) (leaf 4522419))))) (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 18143888236557)) (.fork (leaf 473577759523) (leaf 141303419248833))) (.fork (.fork (leaf 4538769) (leaf 101717107974297)) (leaf 96214716899343))) (.fork (.fork (.fork (leaf 141302345490649) (leaf 38521659407)) (leaf 4407731)) (.fork (.fork (leaf 4530727) (leaf 53332287348821)) (leaf 123709622067353)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 51878055)) (leaf 106114751783085)) (.fork (.fork (leaf 49665945) (leaf 57990033)) (leaf 140204444672231))) (.fork (.fork (.fork (leaf 4407727) (leaf 1084492905179650891422031331382)) (leaf 1084509830362490931464203714614)) (.fork (.fork (leaf 123709890896077) (leaf 4366867)) (leaf 18143888220177))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,(incC false 19 39 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 9 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 108] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)) (by decide +kernel))⟩,⟨(monoC false 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 0 (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 128] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(monoC false 27 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 15 6 (by decide)),(monoC true 29 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 103915459813421)) (.fork (leaf 132505178595533) (leaf 130304812884013))) (.fork (.fork (leaf 4424185) (leaf 140200686117023)) (leaf 4342043))) (.fork (.fork (.fork (leaf 99516876496949) (leaf 141304358985967)) (leaf 50796579)) (.fork (.fork (leaf 132506789404841) (leaf 62126769446957)) (leaf 55433817)))) (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 409816556279)) (.fork (leaf 4424149) (leaf 58384767))) (.fork (.fork (leaf 123709622493337) (leaf 57072417)) (leaf 112707257376845))) (.fork (.fork (.fork (leaf 4374829) (leaf 679)) (leaf 45501833335)) (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 5021876)) (leaf 4276563))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 66526963769431)) (.fork (leaf 58384761) (leaf 70926889590881))) (.fork (.fork (leaf 119307280507017) (leaf 466060649233)) (leaf 103915996995637))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 58384719)) (leaf 137997233119347)) (.fork (.fork (leaf 58384725) (leaf 827006209981051255601953849414)) (leaf 50944053)))) (.fork (.fork (.fork (.fork (leaf 772530199529286403885239697432) (leaf 121510599237781)) (leaf 4227373)) (.fork (.fork (leaf 53205321) (leaf 4489713)) (leaf 53582199))) (.fork (.fork (.fork (leaf 476933612333) (leaf 906244044492249402425136169006)) (leaf 906244044492244896076461097006)) (.fork (.fork (leaf 4522431) (leaf 54091759734)) (leaf 49272681))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩,(monoC false 21 9 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)) (by decide +kernel)),(incC false 17 34 6 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 108] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 41 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(monoC false 22 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20, 12, 60, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 74] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 51, 63, 23, 119] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 55 [53, 51, 63, 39, 23, 119] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 3 (by decide)) (by decide +kernel)),(carry (missingC h 58 (by decide)) (by decide +kernel))⟩,(monoC false 13 4 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 409950790391) (leaf 4424141)) (.fork (leaf 128108608643271) (leaf 53332555702301))) (.fork (.fork (leaf 53926305) (leaf 72019286777859)) (leaf 58384685))) (.fork (.fork (.fork (leaf 34636831121435) (leaf 53328528777233)) (leaf 114912724033613)) (.fork (.fork (leaf 422031860505) (leaf 792320313167227029817276104736)) (leaf 87421577486363)))) (.fork (.fork (.fork (.fork (leaf 49616787) (leaf 442032743119)) (.fork (leaf 4325725) (leaf 103916265447477))) (.fork (.fork (leaf 50599947) (leaf 26)) (leaf 990414901474535384244131266576))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 134702322327605)) (leaf 98416693764227)) (.fork (.fork (leaf 65424633258023) (leaf 1109271653573455062323789299776)) (leaf 827006209390692394298373619726))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 141303956119745)) (.fork (leaf 655) (leaf 1228113899115955198962762645616))) (.fork (.fork (leaf 4391269) (leaf 85214097530899)) (leaf 4399639))) (.fork (.fork (.fork (leaf 460020114175) (leaf 472235418401)) (leaf 4506061)) (.fork (.fork (leaf 106113677861009) (leaf 127005338443943)) (leaf 141304224751809)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 4391257)) (leaf 121509793341517)) (.fork (.fork (leaf 54663675) (leaf 1143928535577249675704961974350)) (leaf 1143928535577245169356555534414))) (.fork (.fork (.fork (leaf 67627952005219) (leaf 945862961526514563876414799934)) (leaf 62129454227497)) (.fork (.fork (leaf 641) (leaf 1208304440598833875863278780520)) (leaf 65424633258007))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(incC false 17 34 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(incC false 25 51 9 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC false 15 3 (by decide)),(incC true 7 14 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC false 20 8 (by decide)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 59] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 70, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 4374825)) (.fork (leaf 4538777) (leaf 137997098901595))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 136904298930391)) (leaf 122608365592731))) (.fork (.fork (.fork (leaf 50198970428) (leaf 1242968575345848894931856703606)) (leaf 58186665)) (.fork (.fork (leaf 131403384971431) (leaf 130306155323469)) (leaf 4268551)))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 1193447346517305449837751713954)) (.fork (leaf 402165211875) (leaf 50042823))) (.fork (.fork (leaf 132503030849709) (leaf 35736342749209)) (leaf 123709890928845))) (.fork (.fork (.fork (leaf 136905775456473) (leaf 62129722662957)) (leaf 70926620958785)) (.fork (.fork (leaf 4325729) (leaf 134705544192197)) (leaf 48185458718))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522399) (leaf 127005875364007)) (.fork (leaf 935920755438411884356153589818) (leaf 127005338427527))) (.fork (.fork (leaf 4456959) (leaf 4506059)) (leaf 926053502972486242928262037558))) (.fork (.fork (.fork (leaf 4538837) (leaf 4243755)) (leaf 46732801122309)) (.fork (.fork (leaf 4292907) (leaf 85221748859011)) (leaf 96218744414255)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 1044890913106860332580175134758)) (leaf 4227449)) (.fork (.fork (leaf 453979579121) (leaf 66524279136309)) (leaf 53332690051153))) (.fork (.fork (.fork (leaf 66527500640313) (leaf 4489729)) (leaf 4456961)) (.fork (.fork (leaf 4342091) (leaf 61027123585063)) (leaf 460288582399))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 29 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 119] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩,⟨(incC false 12 24 4 (by decide +kernel)),(monoC false 17 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 51, 43, 27, 123] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [52, 44, 28] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 55] (by decide)) (by decide +kernel))⟩,(incC true 19 38 8 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 52074687)) (.fork (leaf 4407711) (leaf 29139004465157))) (.fork (.fork (leaf 99513654485029) (leaf 4440541)) (leaf 454248047345))) (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 950815326183454880137596502112)) (leaf 139100905971885)) (.fork (.fork (leaf 42686259806) (leaf 4358445)) (leaf 4301323)))) (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 4227421)) (.fork (leaf 70926889525345) (leaf 47832447000599))) (.fork (.fork (leaf 31339772813353) (leaf 802244385921482852506127581188)) (leaf 4596271))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 112706183602245)) (leaf 35736342749201)) (.fork (.fork (leaf 66526426865689) (leaf 1049843277800703140339202981928)) (leaf 1168690358751333830316596461656))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 140200551833775)) (.fork (leaf 4522457) (leaf 132507057823917))) (.fork (.fork (leaf 40132468775) (leaf 49059663)) (leaf 55958169))) (.fork (.fork (.fork (leaf 402433680099) (leaf 1134023806189564056888371396682)) (leaf 1168690358493065901385463300184)) (.fork (.fork (leaf 4440475) (leaf 50960439)) (leaf 54335955)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 139104127590573)) (leaf 69826572574767)) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 4522453)) (leaf 4473301))) (.fork (.fork (.fork (leaf 4325659) (leaf 53614971)) (leaf 439079592649)) (.fork (.fork (leaf 57613155) (leaf 4260135)) (leaf 467805692693))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(monoC false 28 10 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 58, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 2, 98] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(monoC false 12 2 (by decide))⟩,(monoC true 18 5 (by decide))⟩⟩,⟨⟨⟨(incC false 12 24 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100, 124, 76, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(monoC false 22 8 (by decide))⟩,(monoC true 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(monoC true 5 5 (by decide))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨⟨(monoC true 27 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 4440517)) (.fork (leaf 100617059360903) (leaf 52480950366))) (.fork (.fork (leaf 4571561) (leaf 49485699)) (leaf 2431034422976244434814670925645829369170640906))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 43354087511)) (leaf 136905372803303)) (.fork (.fork (leaf 70925010313297) (leaf 4424089)) (leaf 435857973953)))) (.fork (.fork (.fork (.fork (leaf 51501177) (leaf 437737251523)) (leaf 131407143526567)) (.fork (.fork (leaf 130307497500845) (leaf 1163730740281207899548793618518)) (leaf 419212944143))) (.fork (.fork (.fork (leaf 51809779796) (leaf 49256295)) (leaf 443509318355)) (.fork (.fork (leaf 4489725) (leaf 4260209)) (leaf 742796666782183246296282071052))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 51140685)) (.fork (leaf 140204713140347) (leaf 136904835899561))) (.fork (.fork (leaf 44964896879) (leaf 133605898084451)) (leaf 52435179))) (.fork (.fork (.fork (leaf 42817151055) (leaf 70926889607277)) (leaf 58384717)) (.fork (.fork (leaf 95115071037453) (leaf 99509359386645)) (leaf 55827081)))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 4440469)) (leaf 4309317)) (.fork (.fork (leaf 48322293) (leaf 67626072694811)) (leaf 470758843163))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 46977351692)) (leaf 4407743)) (.fork (.fork (leaf 137997098901619) (leaf 140202699514015)) (leaf 4235779))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (missingC h 46 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(monoC false 14 6 (by decide))⟩,(carry (leavePort h 12 (sub (by decide)) [14, 15, 9, 5, 29, 45, 78, 79, 73, 69, 93, 109] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 40, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC false 25 8 (by decide)),(incC true 4 8 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(incC false 23 46 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(monoC false 13 3 (by decide))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(monoC false 23 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩,(monoC false 30 10 (by decide))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 8 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (missingC h 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 4506087)) (.fork (leaf 58384693) (leaf 69827109511223))) (.fork (.fork (leaf 106115288719541) (leaf 54712833)) (leaf 4260161))) (.fork (.fork (.fork (leaf 68725987057693) (leaf 4555189)) (leaf 615)) (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 4243741)) (leaf 1267728283084220674327277207680)))) (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 55990941)) (.fork (leaf 49527799858) (leaf 657))) (.fork (.fork (leaf 4424109) (leaf 409682322167)) (leaf 4571547))) (.fork (.fork (.fork (leaf 53598585) (leaf 50467438656)) (leaf 4440531)) (.fork (.fork (leaf 688339998553290462583100424198) (leaf 34636696870927)) (leaf 43488321625))))) (.fork (.fork (.fork (.fork (.fork (leaf 131406606491847) (leaf 53401953)) (.fork (leaf 70927023611969) (leaf 4292877))) (.fork (.fork (leaf 95111044505613) (leaf 478275953455)) (leaf 931005867666333555936184696888))) (.fork (.fork (.fork (leaf 47961801) (leaf 4538829)) (leaf 668530540958600925356459376646)) (.fork (.fork (leaf 53795217) (leaf 2163392811492445440261135065858036871672676356)) (leaf 48317141)))) (.fork (.fork (.fork (.fork (leaf 141303956250857) (leaf 64328208916533)) (leaf 635)) (.fork (.fork (leaf 1104319288916514748262704726078) (leaf 44531361898505)) (leaf 26939175854089))) (.fork (.fork (.fork (leaf 42145980485) (leaf 475188568873)) (leaf 58006419)) (.fork (.fork (leaf 50763807) (leaf 88521357615247)) (leaf 117110136316053))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 3 (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩,⟨(carry (missingC h 24 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(incC false 17 34 5 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 27, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [99, 111, 119] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC false 6 1 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 6 5 (by decide)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(incC false 8 17 1 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 40] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 24] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨⟨(monoC false 21 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926084186193) (leaf 4276579)) (.fork (leaf 141303956250817) (leaf 47380054034))) (.fork (.fork (leaf 4440523) (leaf 67627683438643)) (leaf 436126442177))) (.fork (.fork (.fork (leaf 53332555800661) (leaf 1010224359954776731096469012504)) (leaf 54303183)) (.fork (.fork (leaf 444985893593) (leaf 42334217674757)) (leaf 72018749874179)))) (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 91818415939715)) (.fork (leaf 101716973658265) (leaf 55531042086981))) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 134702859460661)) (leaf 4571537))) (.fork (.fork (.fork (leaf 4227393) (leaf 141304358969585)) (leaf 47978187)) (.fork (.fork (leaf 4407767) (leaf 97318390292525)) (leaf 114912858317003))))) (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 1188499817268455153417690808416)) (.fork (leaf 56908557) (leaf 1105924))) (.fork (.fork (leaf 52617515) (leaf 861672761804897222335639683100)) (leaf 53332287299617))) (.fork (.fork (.fork (leaf 4522401) (leaf 59930430972003)) (leaf 4391279)) (.fork (.fork (leaf 141300197695649) (leaf 15971647750865510403)) (leaf 62128917192781)))) (.fork (.fork (.fork (.fork (leaf 127007486173319) (leaf 792339658304644129070137147424)) (leaf 4309265)) (.fork (.fork (leaf 4243837) (leaf 53286355050)) (leaf 53152120936))) (.fork (.fork (.fork (leaf 4456857) (leaf 4555249)) (leaf 48699171)) (.fork (.fork (leaf 53332555767837) (leaf 53331750412305)) (leaf 141304358969537))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 64, 40] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(incC true 9 19 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩,(monoC false 6 2 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 20 false (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 14, 110] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 96 [92, 80, 128] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 115, 67] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (missingC h 51 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩,(monoC false 10 2 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 49393565744) (leaf 138005152948451)) (.fork (leaf 631) (leaf 426595820325))) (.fork (.fork (leaf 139104664330421) (leaf 4391293)) (leaf 1158785629363639204299945443412))) (.fork (.fork (.fork (leaf 46732801187861) (leaf 57252663)) (leaf 1064700371365736244199323451438)) (.fork (.fork (leaf 4473321) (leaf 4325753)) (leaf 125909315919971)))) (.fork (.fork (.fork (.fork (leaf 95119232770093) (leaf 4440565)) (.fork (leaf 138003407855771) (leaf 138003542139035))) (.fork (.fork (leaf 807196751205662003570263212038) (leaf 119311441764563)) (leaf 4456953))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 4407687)) (leaf 134702322458677)) (.fork (.fork (leaf 53330676293663) (leaf 55040553)) (leaf 472369652513))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 51714195)) (.fork (leaf 4211023) (leaf 4276569))) (.fork (.fork (leaf 4506083) (leaf 4260111)) (leaf 140204578889919))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 51132995575837)) (leaf 57645927)) (.fork (.fork (leaf 575) (leaf 105015105904783)) (leaf 4506089)))) (.fork (.fork (.fork (.fork (leaf 49289067) (leaf 136904298930389)) (leaf 1228113899115955198964373258352)) (.fork (.fork (leaf 4276601) (leaf 4489633)) (leaf 53331750412365))) (.fork (.fork (.fork (leaf 57285435) (leaf 43433863553039)) (leaf 43432789811215)) (.fork (.fork (leaf 439213826761) (leaf 106115557138605)) (leaf 53002939))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 23 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(incC false 28 57 10 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 43, 51, 3, 99] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(incC true 27 55 10 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(monoC false 26 10 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 71] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC false 13 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 5 11 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(incC true 2 4 1 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 58384695)) (.fork (leaf 1188499817268455153417153937504) (leaf 58384705))) (.fork (.fork (leaf 4342099) (leaf 4522393)) (leaf 141304224555201))) (.fork (.fork (.fork (leaf 4309257) (leaf 4309251)) (leaf 141304358985975)) (.fork (.fork (leaf 4391239) (leaf 141304224686305)) (leaf 4506085)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 139105066262651)) (.fork (leaf 1059748007188411278803332268172) (leaf 4473257))) (.fork (.fork (leaf 4325683) (leaf 112705378295821)) (leaf 911196409186092209084383756336))) (.fork (.fork (.fork (leaf 4489723) (leaf 4292961)) (leaf 56171187)) (.fork (.fork (leaf 443643552467) (leaf 69825364418639)) (leaf 4309291))))) (.fork (.fork (.fork (.fork (.fork (leaf 1267728283010415679234809266304) (leaf 131403384971311)) (.fork (leaf 4424105) (leaf 1262776220732490710621275799678))) (.fork (.fork (leaf 136905372803241) (leaf 140203773255855)) (leaf 653673446877058986333161201670))) (.fork (.fork (.fork (leaf 53420589164) (leaf 1247918824308831417896466317432)) (leaf 4210987)) (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 400688636641)) (leaf 70927023808625)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 4243757)) (leaf 103915460059181)) (.fork (.fork (leaf 92918464454791) (leaf 1138976170440675999679115264076)) (leaf 123710025162911))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 4342045)) (leaf 4325661)) (.fork (.fork (leaf 29138736029701) (leaf 118211393151111)) (leaf 96217938927759))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨⟨(incC true 8 16 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12, 20, 36, 68] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 53 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(incC false 11 23 4 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 53746059)) (.fork (leaf 52212482138) (leaf 22541666164741))) (.fork (.fork (leaf 94018647187587) (leaf 58384687)) (leaf 4407719))) (.fork (.fork (.fork (leaf 4473219) (leaf 53188935)) (leaf 35736342732817)) (.fork (.fork (leaf 4227457) (leaf 46574649350)) (leaf 139104127393965)))) (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 35738221977645)) (.fork (leaf 101716973494325) (leaf 473711993635))) (.fork (.fork (leaf 69827243728991) (leaf 58384753)) (leaf 48588161060))) (.fork (.fork (.fork (leaf 4506097) (leaf 4374793)) (leaf 134705812644067)) (.fork (.fork (leaf 53332689936415) (leaf 4325653)) (leaf 400554402529))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 1228113899115955196763739390064)) (.fork (leaf 136901614297269) (leaf 48497367))) (.fork (.fork (leaf 4571585) (leaf 70927023743041)) (leaf 58383297))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 139104933028021)) (leaf 29140078370853)) (.fork (.fork (leaf 136905641205941) (leaf 53331750395921)) (leaf 851768033450220264447797690392)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 97318524526737)) (leaf 713101822022495500225963294736)) (.fork (.fork (leaf 4489697) (leaf 443375084243)) (leaf 69823350956087))) (.fork (.fork (.fork (leaf 114912723574861) (leaf 122610110881991)) (leaf 69827243532351)) (.fork (.fork (leaf 1005271995260933923337441165334) (leaf 68726792429613)) (leaf 5021748))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(endC h 22 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 0 (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,(carry (missingC h 17 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide)) (by decide +kernel))⟩,(incC false 11 23 3 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(incC false 9 18 1 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 32, 80] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 114909770817679)) (.fork (leaf 18143888236565) (leaf 737863646672391243276268879882))) (.fork (.fork (leaf 48453926946) (leaf 141303956250849)) (leaf 822024830477183337389646970892))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 4456911)) (leaf 99517413531813)) (.fork (.fork (leaf 4334095) (leaf 53221707)) (leaf 4309293)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 4243813)) (.fork (leaf 123710025212113) (leaf 140204577906811))) (.fork (.fork (leaf 22541129293831) (leaf 52642485)) (leaf 599))) (.fork (.fork (.fork (leaf 4227409) (leaf 85218258280459)) (leaf 123710025179351)) (.fork (.fork (leaf 56187573) (leaf 4243781)) (leaf 57731139264581))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 62128917192721)) (.fork (leaf 55073325) (leaf 831958574674898568059785117712))) (.fork (.fork (leaf 66526426882073) (leaf 78624276406403)) (leaf 53942691))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 54893079)) (leaf 464718308107)) (.fork (.fork (leaf 990414902064898750246514917392) (leaf 649)) (leaf 4342019)))) (.fork (.fork (.fork (.fork (leaf 4588007) (leaf 49649559)) (leaf 54532587)) (.fork (.fork (leaf 4473237) (leaf 1084509830141125496230477217846)) (leaf 1084509830362490931463398277174))) (.fork (.fork (.fork (leaf 4587983) (leaf 68725987057749)) (leaf 53332555767885)) (.fork (.fork (leaf 4374813) (leaf 4555261)) (leaf 1010224360840251973481186525208))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 19 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48, 56, 8, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)) (by decide +kernel)),(monoC false 15 5 (by decide))⟩,(monoC true 10 6 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 4440451)) (.fork (leaf 1228113899115946189564484649072) (leaf 464584073995))) (.fork (.fork (leaf 38790127635) (leaf 4260151)) (leaf 87421443301511))) (.fork (.fork (.fork (leaf 95119231787051) (leaf 4587991)) (leaf 1010224360840251973481320841240)) (.fork (.fork (leaf 124802288099427) (leaf 4440571)) (leaf 54680061)))) (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 134702322573365)) (.fork (leaf 4432411) (leaf 56924943))) (.fork (.fork (leaf 42682916941) (leaf 50064736314)) (leaf 4325755))) (.fork (.fork (.fork (leaf 4292893) (leaf 911196409186092210184164016176)) (leaf 52822711)) (.fork (.fork (leaf 131403384741935) (leaf 1247920940039705221737177874552)) (leaf 99513654550581))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 4227345)) (.fork (leaf 101716972740661) (leaf 51129505521691))) (.fork (.fork (leaf 134702591025205) (leaf 30239321546759)) (leaf 136905372803301))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 17044242358287)) (leaf 99509627953173)) (.fork (.fork (leaf 140203907735727) (leaf 70927023808609)) (leaf 113811198828687)))) (.fork (.fork (.fork (.fork (leaf 4260183) (leaf 817101480593356630685620125706)) (leaf 80823433846787)) (.fork (.fork (leaf 130303739125805) (leaf 1257824460501553204927940493436)) (leaf 4440493))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 140202699579599)) (leaf 140202833862815)) (.fork (.fork (leaf 4588017) (leaf 443777786579)) (leaf 88521357615255))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 8 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 70927023825007)) (.fork (leaf 4473335) (leaf 70927023824991))) (.fork (.fork (leaf 122) (leaf 931005867666333557035696324664)) (leaf 140200686117039))) (.fork (.fork (.fork (leaf 52828443) (leaf 4473271)) (leaf 4309319)) (.fork (.fork (leaf 4522423) (leaf 4555241)) (leaf 1178595087991454503742496538716)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 58384765)) (leaf 52883652708)) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 4522495)) (leaf 70926889394241))) (.fork (.fork (.fork (leaf 50419701) (leaf 1143923699357457876775989264462)) (leaf 87420906365063)) (.fork (.fork (leaf 4235779) (leaf 35736342732825)) (leaf 172))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 70926889590897)) (.fork (leaf 841863304062539150880236142612) (leaf 4456903))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 48722395174)) (leaf 4596271))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 4473299)) (leaf 128104447402121)) (.fork (.fork (leaf 140204578660475) (leaf 577)) (leaf 15976151900248694787)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 1119166712108022117865006071876)) (leaf 51138609226)) (.fork (.fork (leaf 4358513) (leaf 97318390276241)) (leaf 106113677910169))) (.fork (.fork (.fork (leaf 96214717030447) (leaf 4211043)) (leaf 45631544647683)) (.fork (.fork (leaf 123709085556881) (leaf 66524279119897)) (leaf 4522493))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 1 1 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩,(carry (missingC h 49 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC false 19 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (missingC h 18 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩,(carry (missingC h 36 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 43085619283)) (.fork (leaf 1158785629363652716749034520660) (leaf 138005287166179))) (.fork (.fork (leaf 43756789853) (leaf 132506252353741)) (leaf 4276521))) (.fork (.fork (.fork (leaf 99509627953189) (leaf 767577834835439091427274178582)) (leaf 4571527)) (.fork (.fork (leaf 62125695672361) (leaf 87421577420827)) (leaf 51894441)))) (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 871577492225609515379708264480)) (.fork (leaf 4473315) (leaf 53975463))) (.fork (.fork (leaf 96210421899303) (leaf 4473337)) (leaf 30238650343447))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 116008879808643)) (leaf 411427365627)) (.fork (.fork (leaf 14844279480323) (leaf 4522395)) (leaf 85221614641283))))) (.fork (.fork (.fork (.fork (.fork (leaf 1030024147065341137164166103072) (leaf 66528306044981)) (.fork (leaf 16079734143533146123) (leaf 112713163448397))) (.fork (.fork (leaf 4292987) (leaf 48934106603545)) (leaf 4407799))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 400420168417)) (leaf 70926620696633)) (.fork (.fork (leaf 4587981) (leaf 445120127705)) (leaf 57269049)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 470624609051)) (leaf 123710025162959)) (.fork (.fork (leaf 7194383321030331514884) (leaf 35738356146207)) (leaf 871577492225609516479488393296))) (.fork (.fork (.fork (leaf 435992208065) (leaf 4465183)) (leaf 4440573)) (.fork (.fork (leaf 66527500738601) (leaf 141304358904033)) (leaf 14844413698051))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(monoC false 27 10 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩,(incC false 18 36 7 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 96, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(incC false 11 23 2 (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [28, 32, 60, 64] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(incC true 26 52 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 59929625501773) (leaf 4358465)) (.fork (leaf 76425118900227) (leaf 125909316690019))) (.fork (.fork (leaf 4538779) (leaf 1025081454921766890906921844766)) (leaf 67627683438675))) (.fork (.fork (.fork (leaf 4407763) (leaf 5014111)) (leaf 49305453)) (.fork (.fork (leaf 100617059377319) (leaf 767577834835439091427274276902)) (leaf 65426915254343)))) (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 466194883345)) (.fork (leaf 665) (leaf 4456849))) (.fork (.fork (leaf 4424177) (leaf 139103322218709)) (leaf 4260105))) (.fork (.fork (.fork (leaf 54696447) (leaf 70926084087873)) (leaf 105015105675311)) (.fork (.fork (leaf 68727060930605) (leaf 97318389293101)) (leaf 4489627))))) (.fork (.fork (.fork (.fork (.fork (leaf 397467017943) (leaf 114912858316945)) (.fork (leaf 4227429) (leaf 54499815))) (.fork (.fork (leaf 4407791) (leaf 762606125262424593148619816980)) (leaf 4456927))) (.fork (.fork (.fork (leaf 846815668756404478836625522710) (leaf 133606166782051)) (leaf 132507192058031)) (.fork (.fork (leaf 48051224604) (leaf 457335431929)) (leaf 96218610196615)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 132506252353743)) (leaf 792339658304644129070137081888)) (.fork (.fork (leaf 51407077454) (leaf 118209782145159)) (leaf 135805190037671))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 13745036271621)) (leaf 123705863954577)) (.fork (.fork (leaf 136904298930329) (leaf 58039191)) (leaf 698225385127853240133640929290))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 54] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩,(monoC false 13 6 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [44, 35, 59] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC false 9 18 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 0 (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 4555265)) (.fork (leaf 437334549187) (leaf 140203907735783))) (.fork (.fork (leaf 653673446877058986333161201668) (leaf 100615985504407)) (leaf 51944013910))) (.fork (.fork (.fork (leaf 4399639) (leaf 141304224751857)) (leaf 35737416605737)) (.fork (.fork (leaf 461496689413) (leaf 72019286745091)) (leaf 792339655980340863884071403552)))) (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 57826173)) (.fork (leaf 1223161534459014884902752075886) (leaf 114912724082765))) (.fork (.fork (leaf 118208171532423) (leaf 411293131515)) (leaf 250))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 53328528793617)) (leaf 139103322218701)) (.fork (.fork (leaf 911196409186092210184164016208) (leaf 137996964618331)) (leaf 68725718491165))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 4571545)) (.fork (leaf 99517816021045) (leaf 99517815234611))) (.fork (.fork (leaf 55220799) (leaf 43891023967)) (leaf 70927023743073))) (.fork (.fork (.fork (leaf 54139323) (leaf 99513654517813)) (leaf 68725718556749)) (.fork (.fork (leaf 52254933) (leaf 140204578889967)) (leaf 56351433)))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 51129237069837)) (leaf 1267728283084202655529647472768)) (.fork (.fork (leaf 136905775554777) (leaf 76424849481731)) (leaf 473980461859))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 42951385169)) (leaf 639)) (.fork (.fork (leaf 48731943) (leaf 46173003905)) (leaf 4227441))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12, 20, 36, 68] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 107] (by decide)) (by decide +kernel)),(incC false 18 36 6 (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 14 4 (by decide)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 6, 46] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 108] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(monoC false 10 4 (by decide)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 141304224768245)) (.fork (leaf 931005867408065628105368862776) (leaf 141304224768237))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 1188499817268455151218130681952)) (leaf 4473241))) (.fork (.fork (.fork (leaf 601) (leaf 54628696190)) (leaf 127008023044231)) (.fork (.fork (leaf 4473239) (leaf 4292891)) (leaf 24740957888517)))) (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 4522489)) (leaf 69827243729007)) (.fork (.fork (leaf 107211712913411) (leaf 131403384938543)) (leaf 96218475782191))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 96216999387271)) (leaf 69823350956063)) (.fork (.fork (leaf 403507553001) (leaf 4505991)) (leaf 1247920940039705221737177612408))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 140204578693311)) (.fork (leaf 130) (leaf 418944475919))) (.fork (.fork (leaf 18143082831881) (leaf 1109252612881106658073752371264)) (leaf 579))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 226)) (leaf 408474215157)) (.fork (.fork (leaf 44) (leaf 139104664461493)) (leaf 4325657)))) (.fork (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 50386929)) (leaf 134705007239381)) (.fork (.fork (leaf 53330676293661) (leaf 123705863954585)) (leaf 1138976170883411369896696709196))) (.fork (.fork (.fork (leaf 131404458746027) (leaf 56695539)) (leaf 4292939)) (.fork (.fork (leaf 4325697) (leaf 4260167)) (leaf 62128917192783))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [107, 115, 67] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨⟨(incC false 13 27 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(incC false 23 46 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [8] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(incC false 16 33 7 (by decide +kernel))⟩,⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(monoC false 19 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 122] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 119] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 69827109511255)) (.fork (leaf 118208171548823) (leaf 99509896421429))) (.fork (.fork (leaf 25841275035655) (leaf 4555259)) (leaf 130304007577645))) (.fork (.fork (.fork (leaf 4260207) (leaf 4334095)) (leaf 4309361)) (.fork (.fork (leaf 4210971) (leaf 4538849)) (leaf 463241732871)))) (.fork (.fork (.fork (.fork (leaf 4588023) (leaf 49076049)) (.fork (leaf 593) (leaf 585))) (.fork (.fork (leaf 48930482233353) (leaf 139105067032699)) (leaf 55056939))) (.fork (.fork (.fork (leaf 470893077275) (leaf 69825498701903)) (leaf 55253571)) (.fork (.fork (leaf 4456839) (leaf 64328745918563)) (leaf 136905641074869))))) (.fork (.fork (.fork (.fork (.fork (leaf 123709890961621) (leaf 757673105447744466510940487698)) (.fork (leaf 112711552868493) (leaf 4489631))) (.fork (.fork (leaf 49796268086) (leaf 16084238292916330507)) (leaf 105015105904687))) (.fork (.fork (.fork (leaf 4227425) (leaf 22541666230281)) (leaf 827006209981051255601953816590)) (.fork (.fork (leaf 57662313) (leaf 58219437)) (leaf 35737416605713)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 1267728283084220669928156954752)) (leaf 68727329169461)) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 62127843434573)) (leaf 4391287))) (.fork (.fork (.fork (leaf 395990442709) (leaf 53689057392)) (leaf 4407783)) (.fork (.fork (leaf 31339638497305) (leaf 1010224360840251973481320742936)) (leaf 139103053717709))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 0 1 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 5 (by decide)) (by decide +kernel)),(monoC false 12 3 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 27 10 (by decide)),(monoC true 30 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC false 8 17 2 (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 132505178579089)) (.fork (leaf 105015642808479) (leaf 408339981045))) (.fork (.fork (leaf 450892194535) (leaf 51697809)) (leaf 469282267927))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 125906229502117)) (leaf 4301323)) (.fork (.fork (leaf 96214716899367) (leaf 67627817787491)) (leaf 50403315)))) (.fork (.fork (.fork (.fork (leaf 112706183602189) (leaf 4424081)) (.fork (leaf 141302345244833) (leaf 841863304062557166928214392852))) (.fork (.fork (leaf 67626206978075) (leaf 130306960629963)) (leaf 91819355463811))) (.fork (.fork (.fork (leaf 58384681) (leaf 1208304440340565946931072008296)) (leaf 51320931)) (.fork (.fork (leaf 45636067449) (leaf 23641312026627)) (leaf 990414902064898750246649135120))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 478410187567)) (.fork (leaf 50026437) (leaf 7129))) (.fork (.fork (leaf 747749031476021552104815771662) (leaf 47596229)) (leaf 53332689952847))) (.fork (.fork (.fork (leaf 69827243663423) (leaf 132506252353681)) (leaf 4391267)) (.fork (.fork (leaf 137997233119323) (leaf 30239724216359)) (leaf 4391255)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 58384657)) (leaf 49633173)) (.fork (.fork (leaf 42334217707533) (leaf 140202833862863)) (leaf 5218380))) (.fork (.fork (.fork (leaf 405118362349) (leaf 4407683)) (leaf 99509896388659)) (.fork (.fork (leaf 120406926319643) (leaf 135804250415303)) (leaf 681))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(incC false 16 33 6 (by decide +kernel))⟩⟩,⟨⟨(incC true 13 26 4 (by decide +kernel)),(monoC false 26 9 (by decide))⟩,(incC true 25 50 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(monoC false 19 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩,(monoC false 24 8 (by decide))⟩,⟨⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩,⟨(monoC false 17 6 (by decide)),(limitC h true)⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(incC false 4 9 1 (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩,(monoC false 15 4 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (dblC h 37 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC false 14 29 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 123] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 56711925)) (.fork (leaf 4506031) (leaf 4571583))) (.fork (.fork (leaf 4571523) (leaf 92919001391241)) (leaf 663578176264681548157429039108))) (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 51517563)) (leaf 5014110)) (.fork (.fork (leaf 70927023349823) (leaf 51675545682)) (leaf 831958574674898568059919368264)))) (.fork (.fork (.fork (.fork (leaf 4276549) (leaf 39192829977)) (.fork (leaf 419078710031) (leaf 4489665))) (.fork (.fork (leaf 140202833862871) (leaf 85222151577731)) (leaf 49930502200))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 467671458581)) (leaf 121509793849421)) (.fork (.fork (leaf 141304358969569) (leaf 58384737)) (leaf 4538755))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 133)) (.fork (leaf 83022322917507) (leaf 56515293))) (.fork (.fork (leaf 138003407790235) (leaf 1238016210762704572061983604852)) (leaf 4210959))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 4407707)) (leaf 4497955)) (.fork (.fork (leaf 464852542219) (leaf 1124114240803434059977488121926)) (leaf 4506063)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 463107498759)) (leaf 132507057627309)) (.fork (.fork (leaf 4292909) (leaf 69827243663455)) (leaf 69827243728959))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 1138976170883411369896697168012)) (leaf 4342049)) (.fork (.fork (leaf 22541129293829) (leaf 123710025113807)) (leaf 8246941245443))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 6 [5, 8, 2, 14, 38, 70] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(monoC false 25 9 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (missingC h 40 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 48, 56, 104] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 2 (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩,⟨(incC false 23 46 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (missingC h 27 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 22 44 9 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 67, 35] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123710025212121) (leaf 128108608643239)) (.fork (leaf 58399683) (leaf 135805726941411))) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 4456951)) (leaf 1188499817268446144018875940960))) (.fork (.fork (.fork (leaf 121509793849485) (leaf 440556167885)) (leaf 4407703)) (.fork (.fork (leaf 647) (leaf 461630923525)) (leaf 121510062301261)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 70925010083873)) (leaf 100615985488007)) (.fork (.fork (leaf 56548065) (leaf 70926621089889)) (leaf 85218258313243))) (.fork (.fork (.fork (leaf 55450203) (leaf 136905775440055)) (leaf 1143928535060736335292688089166)) (.fork (.fork (leaf 96214716899371) (leaf 48158433)) (leaf 68727732084845))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 4407751)) (.fork (leaf 4243835) (leaf 106115288703129))) (.fork (.fork (leaf 35738356211743) (leaf 990405230067978467210733617168)) (leaf 47601309))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 688339999733882083300511727622)) (leaf 98)) (.fork (.fork (leaf 70926889607261) (leaf 141303956119769)) (leaf 668530539777937239348428750854)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 55417431)) (leaf 55401045)) (.fork (.fork (leaf 105014032031895) (leaf 4374835)) (leaf 106114751766697))) (.fork (.fork (.fork (leaf 50976825) (leaf 4292929)) (leaf 133605897429091)) (.fork (.fork (leaf 408071512821) (leaf 53762445)) (leaf 53957525620))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 70] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(monoC false 7 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 54] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(monoC false 4 1 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 23, 71] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(monoC true 15 5 (by decide))⟩,(monoC true 15 4 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC false 22 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 57, 113, 121] (by decide)) (by decide +kernel))⟩,⟨⟨(incC false 16 33 4 (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (missingC h 57 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3b4433580f91da633c41b34ed3901619ac5ff86f501f229647564ed19d9219ac07c8cf506cd3b3e4058ec985423b3651082f517723b2c7668cb9197a3b22766cecd0722242c510841705ea308c0548dad0c013b3609d859b15563a4c65b8b0b1b4e36a43008c230fa6105c4854ecb997632fc764cc631d262c2c763c99515553b1668e8c2a9d870ee425885529d8318bc4cf4ebb9d2a31bc74c8ebb0ad60ee4231832903ea3ac4437818f1d420d3c36b83c89d7f0b244c14eb78a92376475b4ebd95c63aee40f86851d7201241a7818f0dfa3ac42a98463096215ac1e48e7908153ae655a87471662267c7574eb7990e01043c48eb58f5a33c41b34eb38a121802758c1d30b4a1f743178eaf897638cc1484ead8f5a3a8c6eb8c450c020bd40544eab85ee0212754cbb51d493a9e3e58ea5924e147a751cea319e20d9a751c7ad1baa0d9c6798c229d4339c473a8e9f8a7235dc49b4e9d9af235f474dc5391cde24da74ccbe71d2f2d3c74acc6f087d3a4e42f87149d2321dc34b4e8f94921a5a746c6530d2d3a2e0fc86969d132d5c34b4e878ee21a5a742c9350d2d3a0e29986969d03013434b4e7f986e1a5a73ec8370d2d39ee16e86969cf31a5c5d2823a9cef1a5c1bd823a9ceb1a5c2c0823a9ce71a5c547823a9ce31a5c120823a9cdf1a5c23e823a9cdb1a5c2a889769cd71a5c07e89769cd31a5c60389769ccf1a5c40989769ccb1c2c3dd4e63857a1eea730c8dd0f75397e26f87ba9cbb01ec3dd4e5b98ba1eea72ccae512ed395e37389769cab0a544bb4e53897a25da728c05712ed393e61f89769c9b20fc4bb4e4b881a25da724ca1512ed391e30c89769c8b2eb44bb4e43930a25da720c58b12ed38fe45689769c7b25dc53e857e9c7725dc1b4857e9c7325dc4b3857e9c6f25dc613857e9c6b25dc414857e9c6725dc500857e9c631a5c12f81209c5f1a5c24981209c5b1a5c01081209c571a5c64981209c5325dc4c084769c4f25dc2c484769c4b25dc09584769c4725dc54c84769c432f4c3dd4e1f87c21eea70ec9e90f75386e2f487ba9c3306443dd4e1795f61eea70ac6ff0f75384e15687ba9c23232c3dd4e0f89aa1eea706c0710f75382e25987ba9c131eec02583769c0f1eec61a83769c0b1eec41a83769c071eec30783769c031eec0d883769bff1eec58c83769bfb1eec39283769bf71eec16d83769bf31eec47883769bef1eec27983769beb1eec04983769be71eec5d183769be318b40904def83a204826f6c745024137ae17f81209bd324440904de78a2204826f2c0b10241378e5e181209bc31f6c0904ddf8ad204826eec12118322a326edc12107de2a326ecc1210bf22a326ebc121160e2a326eac1210e1a2a326e9c121130e11da6e8c1210b1a11da6e7c121025e11da6e6c121153e11da6e5c44f0f75372623b86690241371e23b820b0241371623b8b6d0241370e23b87870241370609c84769b7f2aa423b4dbd8d5e11da6ddc26108ed36e664a84769b6f228c23b4db588be11da6d9ca6b08ed36c623b8b01000136be23b82b7000136b623b84db000136ae23b8077000136a623b88510001369e23b8427000136962e5823a9b4705bc11d4da195be08ea6cfc6df04753676145823a9b3712dc11d4d9980a208ea6cbcc3b0475365641d823a9b27102411d4d91812e08ea6c7c7bf047536361bf823a9b1725f411d4d898b0a08ea6c3c23b19561a5a6c2c23b11661a5a6c1c46d0475360611d8b970d2d35fe11d836f0d2d35f611d85750d2d35ee11d8c2d0d2d35e611d83fd0d2d35de11d8a090d2d35d611d8a230afd35ce11d86270afd35c611d81cd0afd35be11d8b2f0afd35b628c83769ad703041bb4d6997960dda6b3c7e906ed35961d383769ac726b41bb4d61971e15fa6afc7ab0afd35761b2857e9ab7258c2bf4d598afe17fc4bb4d578afe1c4c4bb4d55858a15fa6a9c57f063625da6a8c23b03262a326a7c23b15fa2a326a6c23b0e022a326a5c23b055e2a326a4cc8506ed351e0ec83769a8b2cd41bb4d438e9e0dda6a0c30706ed34fe48c83769a7b145c1bb4d3b97920dda69cc7e506ed34de1d083769a6b26941bb4d3386ee02543dd4d3186ee2e9c3dd4d2f8f7a0dda696c37706fa1eea695c37712f21eea694c377024a1eea693c37715221eea692c3770d321eea691c37704861eea690c37700121eea68fc37719521eea68ec37702361eea68dc54b06ed34661108a8c9a2f2e0c5464d1592b62a32689c561151934460868a8c9a1f30545464d0d91ae2a32685cc5b1519342642a8a8c9a0f10ac5464d05951a02fc0904d038fce2a32680ca8d1356048267fca8d0296048267eca8d0d7e048267dca8d0942048267cca8d0066048267bca8d18f2048267aca8d088a0482679ca8d149a0482678ca8d0cb20482677ca8d0bf60002676ca8d033e0002675ca8d16120002674ca8d0e220002673c37708221eea672c1c106ed338e591837699c31cdc1bb4cdf85de0dda66ec90106ed336e280837699b300045d78a8c99af00043e38a8c99ab00041c38a8c99a702d40004cd18fbe0002667c02b000133364388000999711040004cc9948a0002663c00115ae11da662c0010db211da661c281000133060008a0d08ed32fe0008b1708ed32f6000872308ed32ee00084f108ed32e6000809108ed32de0008ba108ed) (ReplayFast.packedGroup 6 0x24dc7f38fed0ed21d1c29c85a51ce6118c2b5840aa0cb2ac46928396a0c739bc73b853908163a542b583b908c612c42d285530dfa1d1a830c8b1049d417e03589cea0bb1a546db8372a0b735247888c0d057141667498aab02763b442de892918ce1c6c08c8b9302622a6a82bcff7184541565ff866b0b7a414e4948a9b18ce04c438d8b930231414665c8cb7153604c45c981190e36319c49485bd1da23bdc2cd873d16161f4c827cda70c01413637a893f06cd412e191904998ce1c6c08c8b93208f04c454d502d936e0bcc3b38dcb1ece1124417902d046d40268048cb2a08b3f442cb836700aa3524788890d057140b623c902d0459410e8138af4a083126c239503f886640f624081a5161d40ee7ba8adaa0733f6c59987a518993ace7c88a889d9733047598ecaa06f3d3c1c989a709cd40d6228884309921bd45ff893f111a3a8a80fcfbd1c22063480f50338ece2a22818c82f045940be6d58daf1da940b65c08254a057372c1fd902920262e42814cdcb1cca165c1fd89dea04f11c465950259c22372c7138e231722404c5795023938e3002810c9831f1a407e0f38a76a03b3e5c285890d13061ea43198054a0372b6c7cd80e6a033062c2f28718a02f126c292501597021202809cc01138e329a808c67b0d45403e41789dea01b2644752500b938e0a22804c4710031401e24485e5001d40161b987a9200732cc800c471193d3ffe6d88daf1846330467c8ecb0c023b742848ea3165622347fd88429ffb016c47f84c1070a36ac6d78ed504560bd477b85bd1252319c38d8119172604c454d4ee799e233cc3d68c23111a3b9a7fdcbff0de93fe6764866b0b7a08aa7fbcc4505e93b3e1158acb041a3b3a7face371c7612ec1488b3102893fce29c83c91d2a3fc61dc84b09fdf3f9c49b4ec19c6e38ec7604fed86520ee425885530dfa2b8a7f5c5c30ed214e27f4c29901da2944560892518be306c34287471dda1694231856b09c21d5c2d98883127205e41c24fe798de21ba74ace9503e93a5e74b80d89fcb29647674ec981f23b22766caf11d993f8e42f8b429d4b0c747524fe1819a2f5a7efc7ef075d3f764da85b49fb705445624fd98d9209f27ebc4a700753f5664188889fa7113452b4fd18cca081a7e7cb6b0f053f3619f893c9f9715140794fc997f2201a7e3c3cd13ad3f162eb817c9f87130c02e4fc1882628627dfc62103853ef659287389f770bc44824fb98a0602927dbc13715493ed6355825c9f67123c00e4fb1991e227a7d7c45914c93eb633b821a9f572dec3cc4fa986a625527d3c55902093e963388ea89f47084c7544fa196ee3aa27cfc78f1d513e761a58ea89f37252c7544f9990be23ea7cbcea90a3a1eea710ce211d513e563628ea89f2709e47544f9189463aa27c7c0371d513e3663f8ea89f1722147544f8988963aa27c3ca551d513e163308ea89f07080c7544f8187123aa27bfcea9131a3a9a7becea90b263a9a7bdcea9026a3a9a7bccea915463a9a7bbcea90d523a9a7bacea904b63a9a7b9cea909163a9a7b8cea900363a9a7b7cea9191a3a9a7b6cea911363a9a7b5cea908ae3a9a7b4cea90cea3a9a7b3cea9125e1eea7b2cea90a561eea7b1c85f01453d863e18ea89ebf217c2f884769ebb230c7534f5b899e3a9a7acc0651d4d3d5e6248ea69eab211c7534f5388323a9a7a8cea7007a0dda6a4cd491d4d3d3e753888b06ed3d365fd8ea69e9720247534f49879e3a9a7a3c9d91d4d3d162ec8ea69e8705fc7534f4195da3a9a79fc6f11d4d3cf614e8ea69e7713147534f399d5222847534f379d52116c7534f3594ce3a9a799cea70cf23aa2798cea7043a3aa2797cea716fa3aa2796cea70f363aa2795cea712ae3aa2794cea90ab63a9a793cea7020e3aa2792cea7181e3aa2791cea710323aa2790cea707ca3aa278fcea70bde3aa278ecea718ae3aa278dcea7068a0dda78ccea712820dda68dcd1b1d4d3c5e75383611d513c562b68ea69e27044c7534f11983a3a9a787c8211d4d3c361f98ea69e1727e47534f0997f2201c08e4f07924a2b045288f058a820272781c9d107093c067548a1f094629fc3f58eff80323bf623886369d333a6474a8c6f00921b5c1dc83c9065207d44378e9c9dc3269c7538d491a8a3aaa76ec4511b6236bc6d58edd127e308c37a8cc11d96210c77086009def3b3c764866b14b22ffc07c86f5188a3a8a77dcae3103e1a147768e3d1c7638dc37e85531df63a546378e991c7a38ec19481f51dd621bc2058e9d0ad60f2423186d70b4a0d3c0c78ef69df70ee402484b1069e0f240c78ef99aa63b0625d8ec105213bde31782909ddb2ad471d8eec9deb0cfc49e8e251c522af2779c7690b853bc618082909ddf2ad4776cb3105213bae74a8c6f1afe35ec19481f510de3a6a774cec919fe33f467b8ee919fa33dc76e83669dd3308c6ea83670f5a223407c4ee797fe3b9637a8c449dc73a4c5558c631a0233fc04184e516161804611899509923b8659585089dbf321c67b878906cd334e66982ce9dbb3b2422880f9127e223437a87ad188a375c17a8ed49db71d1c37e85531aa60124258834f0792063c71c8ed98c5e0a4276bcb7b0f320daa76acbb91daa32dc65c8b0b0c0202a42cd4ed59d262aac09d899501522c2c65e86009da73a54637832903ea21bc7504ed19d92)) (q (ReplayFast.packedGroup 6 0x24547aa8a791fae3d047ef8fb904c6118433e835703462e147e88fa70026144c4a381d50c6229741f48c1108e612d42c18dd3163e44147b78f711ee63dd4096868b20e204543ff8407064629bc60981bd18ce009446a871b028628bc08c87d9123e2e4c0e789a904ae134401884ff13c207fc5b98535008a05c43fa81bb0c8a23ac85083850982201432e86c1062e317c8698e990f26427c3a385a50456435447f82ed20aa3afc7668f8d12c9441676781d507d211cc67b8fa70d3e1ee41db84690646319c38d81191726441486b8c5f21a6436465d895319723474615836d0a5e1ed467b8f090c6230442c18dd3163e098c230867d06ae207438388530ea20e9435e81ff0a6a05c43b0808d0f660cac34d87971b06361c5c28d1f1a9233348698e990f26427c3a385a50456381c514855f08763a643b2879317ea427c3d0874713e2169446a8429017a16bc63b8775078612e447b90d5070a388c7128e270f822ea427d83ff152e2a0a703d0d502e60e147038999165a2114712812d09f61cc43e08ba903de18542778587116a20c286cce99187a1e4c716909f08161d1c60d85a504561a1486a90d8a20b23fc0988a9aa20719ec42b51019bb63774739853915c63a541dc84b1129a231c180829121ff2d3463684691daa43cc17a50fd9c7638f41488ae31d320f243c9909f1dda1a1487c8c5f21ad43ee61c8f7f107143e64fb8c1b1712102c1348e73060214e487bc8c71d2a3fc44a650f59b6236bc85690df1dda1a1440f84e10eae16cc4418339013943ce6ec8ee715360ecc3e2864108d613ac878c96b140543be6a4873516423afc7c58f8d12ca3b3423490ed97fe19ac2de8b4721d7022454d81a713121a3c2b850e98b66220c19c809ca1cf33c46ec87ad15363f944c485bd0d1e2d1c872c571034e0222871c49b03a943860f283ab006a2d9c04e50df9ce614e4761cae31d2a3b0c37e50dd9d9e41643b384692093412419150db9d9e0c8c633871b02322e4c67b8cf102622624590868f1fd215c420581a71bb202243d68b470b7a3f9286cceed0709435e02d8925158229442a0809ca1a738e473c8ed308160ee460d80490d0a1e4c84f8eeea1ab118c08882bf03ca0eac01a8cf70dd243546788dd90f5a2a6c7f285bd168e02240d385710d1e26248698734a1ab102c2b584e10eae16cc44183390139434e0bc8b67013943467cb8e210561374e6e98e291c5e39ac1224f7d9ef23df470550cf9f9a25b45f480db0ae60eec2108c911ade35cc6ba8f35138a3d047e78914a14705145c450a588c6044415f81e5075600d43be8cf71c6e0e144e886e9037e429455a90cd081615ac851506d9aa6356474c834f21623ac467b89f71712051483689f7171205142318111057e07941d580350efa33dc4e886e9037e4334205856b09c21d5c2d9888306720272836c3851c760a44571862f16621bf44cf906d0aa543366ec8ddb1bba39cc73b8a9b0a7224dc57187c51fce11ac3b4896b0b86280c44b84eb0aa61bf45988291169a31b42348ed50c820bd41d98ee6a197426467b88ff05da415485e89831d9a102c710903f12c943267eb8b60a18f2f3c862cefd0595430e4928ac114a2430447f805b0a820272860d09909fe24945608a5120b236ac1c284c10a82027285fc1d509360a9a85eccf11bb21eb454d8fe5026216f485dcb93217324a408c871b18cd42de3428c1aa16b102c3178c1b2167267c34250b1831e2b8a857c1d50936119281fcc1b114e01545038b7918aa40fc3d450ad99e23764855c7ad21122a6a702ca3d0a4e29bc01281430fb2073c26889e116e61b440ae80d3042210e41eb812d054a381431489fd177e15942d18359092a2292854c74300ce178c3c58d751ade352467b8f7f1ed63ddc3ff8483025a304c25688d50fea10a432280bd11d616bc43e8b5d17e20a3485382d50872034c3688b7313c213440e787d90286009433f83590aca27f4623839503961f0427d8731185e18542c3846ea14f06ec08882bf013a0ce444185b30eae18e427081bd0ad6026c20587c11c6215dc27d838119594296342881f214713843ab85b311060ce404e50a19c46389471387c1175213ec61783810019427e37e8ae2a13b38dc1c2822b0dd223fc82c5099a11e1a9454d509b9ab23a643c98d5313ee2e2484d89f7171209a46ac8e990f26354c180909915c5426e5718291213238cc48981450975426637e88c71d722534836c685112e306c2e1840b1ce639dc83650979fb6168284accb71f6a0562849c6ef1a922c0c479909185722f04697508f8f62423661482cd10ca148c767508b98c62c2a844cfe50b7a24a4633871b02322e4c09888ff05321ba439a858f131211ac347896b0ae2280c0d384eb011207a43ae8bdb07660104446854917fe060c37a903516563b2c6118c4505ea40bc1c25087837a027459f8541210b2b0452850838cf608f2840c4e71305404e7088dcb1c6238ac809507fa086417a83ec47115e941ee2f2818aa0f3269c02a50319b9640c283bd0230df1404e41786f7202608b283acf5514f141ce7b28236a0e308dc234506f9c760a42836c539126e3f9c3b4506b863241a654d824f13122a0282cd059196e2c2c2cd8ed10b7a24a4633871b02322e4c0988a9aa0cf361427c5063903e1a1455a8913118e302464585c320c6) (q (ReplayFast.packedGroup 6 0x32ec4bf9095070602647e68fc506da14bc41187b501b615cc1dd84670842068c4a98c0d1a3e352467b82770d86332c6668fa71e32433c1ef8ac30f2e272465c8d1d185625b45f48bdd0f660cac34d8cb71f5233c452985431f5e23e44f38cbb12fe42541c18fc50ae60eec3eb8881192230347e88d1f1a9233dc3618ccb1e323f4c5d98c051b06354c6ac8d6f1aea3a6479a8f371e763d048649097220a08ac880822b1aa6356474c834f21623ac470990cb214a12ec8368c5f2185432e47f90cb18be4302880c9cf0f26426c84f8c5f124a430456088ff14a2016c07688050dd219741c286c11b5e36c471b8e3b018e42b425d829110b2102c59890a307e1441653d8cb91a3a30ac3d9832b0d3633dc3cb8d83196e25b45f488f91f5e33c465d8383199635d478c8d490ae60eec6488d6f1e6a3d0479d8f3712fe3f347dc826308c219f41ab87d7181a347c84b91051c26397c00981732202427465c8d1d18561ecc195869b19ee360c6a98d591d320d3c8588eb108c627dc84d8b89028a40fc85a89131cbe384c68e8e731cee14e449b8ae31fce231c3b48c090b86298444b89c30aa6039c37e8eb9166229d414880550ace14f45038513217e417a85ac40b0ad613843ab85b311060ce404e503f99ee40fc37483851b5e36c471d822b052242b485a503f845623fc67b909920b241541768da71b523b344c190ad12ca102c60d8685133e38847098eb10c5e229c14880550ace2de462a8513215e1ea284ecc5f218608aa880cd53097638dc1c291011cbe356474c834f1aea35bc6a98b8512a6352467b8ccb199a33247d38f19196e2b8c25d818f1c6e3d9c758822b0d16118c84e881d0e0e316405e830d08521b8c46a8e4118261ffa84ec5af10fa2d745f8828d213a42646a98d591d320d3c0c78eb1181a3f4467b8da71b5240fc6a98d591d320d3c0c78eb108c635d45c289531a9233dc8548115214e0b5470284831b5238dc7198d751ab204044a88c11071e31ec1008598a07f1ba447f82ed20aa260c7668e2112ca42b481f840aa13b427485490a7022a0b5470284831ba23da408085550f2a0fa41aa828312b2382c6e18f5ea203426462f84ff124a13045608a510a820272882ccb91a3a30ac3d9832b0d3633dc3cb8d83139e426c62f8925158229448828925158229446d58385213213fc260854101394416115905911fe016c2a0809ca19f2dd47ec90cf1e12360c4e28da300f236547e78d55122a355c7ef8f551e8229e45868fd7220a08ac86e88ff220208ac86e88ff1c02397c709822b19723474615836d0a5e208c6aa87b306561a6c67b87971b06361c2b983bb034630347e88cbb21ea437447f8cf70dd2434473c8ed315c6102c1dc8edb0b4a118c2b584e10eae16cc44183390139434686e879719ee3a641e4834f2162074c1cc8c9b21a243bc0bc90e1057e04441af84630816169486f8746a1a3397c70990dd0f2e3f4468e90d111fe1ba467b90e903a60e6464d8d1d1a9233dc67890df08160d7c15f90e102f21cd4590858f1d7e11ac4b58a0309d619041d9903b1cbe384c0eb90a11f2e384c0eb81e709a61eb437c8af5111a30442af8bff0b8e18dc7668adb12ca3dfc06250a189a642fc05b503b8a723a541dc84b10aa61bf457150e98e8e16942318111057e43840bc873521ce102c2b584e10eae43a2868c4691eca0dcc45c8cb31822157c36d8af513da01ac2698a070396434470550f5870a36c471d8e3d205e308c1488ae31d320f2417a834f188a42c437a862f0b4a118c08882bf21c22ba40df90f5205e0bd46d890ed0e6a0a648798efb09c21d5c87450f588d23d9487a840b18361a144538eed00aa1bf4503855300d612c437c8af5077230442af8e950b8e32cc29c83731f2e2ccc81d4e0198be435a880c9cf21fa0e1437480ed14a22b044928c5f13ee434c5c48e99079209a43c9909f0e8e16942318111057e07941d580350efa27440df9101081615ac27087570b66220c19c809ca20b32e468e8c2b06da14bc4118f19199635246068953196e25b45f488f91f5e33c465d838312fe02648678d551aae347c66685730776119c7e680db0f6a33dc78489c508423f3c48a8f5514f23f5c7a08fdf0f660cac34d87971b06361c13184610cfa0d5c40e8707170a332453d91051a3e34747098e5f0026144c0b981d50c620fa46088283054e06542c1806b09a6325c50381cb0a1a13ec4fe87c10aca0d6433f802502861f6417e80670bc61e2c4478f7d0ffe304c46a8429017a16bc43e8b5d17e2374c58f86e10e5e161c2378c2f11d643440968e0b0c8a3dc45f0869ea20b273c8828dfd1bfe38047018e0d1c1e1a2c09689fd02e611a44c1856518b20d6448f867f135200940a187d9039e13444f08349111e26f40f784ef21423b3c1918c670e3604645c9825705da33dc37480ed14a22b044928c5f21a608ac74c8793213e1d1c2d2846302220afc0f283ab006a1df44e8861d21b62a6a850c3851b56388c7128e271c5238f411587c1175213ec58f8e9920b220c445a87931642161c84f8fe90e5e102c3708e2d17e230f424f8b5ca20b3b3c625818919723474615836d0a5e208c78c8ccb1a9230344a98cb712da2fa447c8faf19e232ec1c1897f0132433c6aa8d571a3e33342b983bb08ce3f3406d87b519ee3c244e284211f9e) (ReplayFast.packedGroup 6 0x442e60d8c5ea21336746d28ea69d5336c46d78cf70d0a3aa4856840b1836317c4928ac114a2150404e4ea98d0a207c27090ca9d4f14144838ea7032e3aa2883cfcd0509381e776906d89c21a1440f50f99f6a32dc7d48cf11972272468e8c2b12da2fa452985431f8a332c13b8cc91a9215cc1dd870905722b0c36190cf10224322877cc9b1e470e6487fc1d3216342c41a78e9980923a6476983b8a16f35247dd8ddf03ce260c854cf3b0e2d395e68f91050b4a1d1c5718edb0dfa0ee474b87931d2a273c29c909702823e5c7328ae11fc2292c0738f9b15b6171c6088693023e3e3c7c98f95130611a44b2861d21da3b32874c7470b4a397c7098fdb054e432c270881f0d0a229c77780550ace281c03550a59bba376c4f789930b323d7a864c79707be08ac86e88ff2192429462f89251582294407686e91c020e12864c3df0456437447f805b196e32e468e8c2b12da2fa447c89e71f5e33c465d838312fe02647e687b306561a6c1b6852f104615cc1dd87d712a630343cb8fd11a3e33dc6c18d55219232e468e8c2b06da14bc4118d55196e25b45f488f913ce3ebc6788cbb07063ee42b983bb08ce30343cb8fd11aae0f7c11590dd11fe016c68f8cf7199a3e9c78c8cbb21d23a641e4834f216243647eb8e4d14f20a447aa862f0b4a395c67b8db1205e42a46118ae305ea102c62290f50dea0a6439a90ed08d209cc04e80e70a823a5c52884b11582154c49286fd18be3bb485b4e57870a1ba487a840b21be3bbc34290b4a19343248748e9907920d3c85881d30732326c84383850dd2395c86e8ddb1bba437c3a385a508c6044415f81e5075600d43be89d1037e43fc47f86e90eae16cc44183390139395e205835f21ea0afc2d281e50e8e18bc1d58291006a2d346368e570efa2b8c2348b0b1e063b6c37e859b07723a5c3c98ed11d2a273c2de8539212e05045a38f971cca2b847f08a4b01122a6c07381a71f3615c456d868f0b8e2624608861d0d26260c7c78e4d0f6d432665c8d1d18560db429788231aaa355c3d9832b0d3633dc6c18d870456437447f8fb912da2fa450d857307761f5c2338d1f199a3c648648fd71c9a29e484b82911e463cac4e78b271f761b2c87788ff00b6201432e86c11a3a388c7148e3d15c63a641e487930dfa3bb434290f918be249418b8ac1037a294487d80ed096a0a641f48b2103aa099c4c184971c1e02da877c3850dd203b45288ac1124a317c8698e9907921e4c86a909f08163bbc85b50c9a1ba23fc67b90c91c7a39e47698ae3070a102c1dc86e921de4412864d0dd11fe347c67b8e9907920d3c85890c90792347c67b8e3b21fa435c57189cf18be425c0a08ae11fc241b46d88daf215a437c7768685103e13843ab85b311060ce404e506d8816306c3428eed0dfa154c25883b91d2e3a5407385391f363e5c7328adb02d2171c1f48c110c8e1a4c4968b9aa1930e1437490d5081644142d287470c5e0a4472b8ae31db61bf41dc8e970f263a544e78539212e05047cb8e6515c23f840738f9b1736432456d50a59aa6356474c834f21623ac46be90dd11fe429483684ba9c03354c71b84bb1afa437447f805b20da317c4928ac114a2150404e508799ee36c471d902f2152308c14882f508163bec3178c4509c2169487a82990e6a40ec2ee89651e0e317c60d88a700aa0ad484350c98d26271c2e3510588c615ac27087570b66220c19c809ca1ab437447f86e91bb6377486f87470b4a118c08882bf03ca0eac01a877d13a206fc86590ff89c2207c34290ff1ddd42d640f90b4a1b333dc11590dd11fe43a474c834f21620f247098d5700b632ec86c8e5315c60a4431785a521aa33dc6d8902f2152308c17a840b188a43d437a82990e6a43b42348ebf1836317c78350d5870a38fc37486a121ea2e04205879f1bb6377486f8f5f1dde1d9c3428469103e435487350d99c26355c11590dd11fe016c67b8cb71d320f241a790b103a60e6464d90d919ee38ec1488ae30c5e1694854840b220a38ec6d58e5f1fb61a144538eed00aa1bf4503855300d612c415386f915ea0ee41f48c110abe3a5430585c7196614e44768f9716663d9486451059836317c4928ac114a2150404e50d9870a1ba486c8e5f1c263f6c86f91050e8e0fa42d282a700d6281c02a809d114e380419c50d988160d7c15f81e5075600d487a85a50c5e0a445a68c6d08d22c2c2cd8ed10b7a2d1c0448a9b034e15c434789890e6a05e45b3809ca1ab138439a90db8eae05e42d990a1910624e281dc54908a20ecc875d0eb0eb93afe7b28e5f1fb61a144538eed00aa1bf4503855309620ee474a85391f2e2ccc20d86f915ea30442af85c719664322874ce3d1cf23b4c571838508160ee437490f521df3b6c2d250d18052015287ac4630ad642d627087570b66220c85a4e01903e381644184e1214f1d5c2d950a99b6236bc85690df1dda42fe342881f09c21d5c2d98883216b0ce404e503f9dde29d402a509d86720272860c4b11d2e039a861cb8113c5432e3ab85b311060ce404e51018e6a2c844c489830d1e079c2b887ad034e3f9404485bd168e11a47b28f8b06e5441665289ef1bb637747af8c6d1c7d432656d8f7506e5433e1ef8ac30f2e27245c28cb91a3a30ac4b68be917ba22443d9832b0d3632dc7d48cf114a6150c7d788f913ce)))) (q (q (ReplayFast.packedGroup 6 0x1ba447f9113223a3834234832318ce1c6c08c8b9302622a6a88ed11d0455448e4e388e4a24313843ab85b3219941067e28fcd17660a146cd8b74a1d3384c2b38e4b0a26438c874511d91fe447482090f8a23f39cc73c853907922b8c74a83b9096225344638913156a1a1440f84e10eae16cc866c883213943e676790551d9a43e44b2511d91fe44746d38da92199447682c822aa0eb432c270881f1dde1a12870ce731cee380429c893715c63ae4882cfe70dfa3b663b485530b86225a729c4630ad613843ab85b311060ce404e4e018d0a207c27090caa2132ad4825c8c712253fa6858838519ee3e9c84f8fe91aa635f47588463209639cc73b90cb0a7224dc57184e11fce207c3b486850b863ae444b8d9ca097102c2b584e10eae16cc441833901393fa66aa8cf7199a3c647f48d571c2639cc73c90cb0a720f2457184e11d2a437c40f8685156a3bbc4898567118e144c60481d519160fa43fc904b21d13fa620590fd21ae16947f44d9d8aa61bf284fccb70dd223fc8898dc10455444e6ed8ddd2225435e8588d571cbe384c7ed862f0522159c57185131db6075474b83e9054e412c0354fe988c615ac27090caa0973f5c29e8a791eaa039a6e0cecf1b8238348255113a15a08aa823d04717254336847908d11fe257c0ea83031536377c3528131085e0bb411790b7049d43f67918a0700aa02740148339222315ac70251199f2e2b6a6e0cecf20b2415476689651b820fa423990f89b8336a46d3899312be166430d8ddea1f33acc825d04b08d13ace7b28eb2a21b42c465b8fa919e232e44e48d1d185625b45f48a530a863f1467b83df0456437447f910d070a1ba487c8e591b82446420582910c5e1694231856b09c21d5c2d988830672027287cd10d1392332c13b8cc91a9232e468e8c2b0ae60eec38482b9170a254c3cb905b21f242c41ef822b21ba23fc1c286e919ee44446a98d7d1d62118c08882bf03ca0eac01a877d13a206fc87e90cd156a1a1488950fd881615ac27087570b66220c19c809ca22343bc74c83df0456437447f83850dd203b45288ac1124a317c65b8fa919e232e44e48d1d185625b45f48a530a86332c13b8cc91a9215cc1dd870905723f443d9832b0d360db429788230f6a234406d889117ee286c27687d708ce10840d18c911a3e33dc56186c313ce32ec7848d831aaa4354205835f18360afc34281e5075600d43be89d122223a6486e88ff0dd203b45288ac1124a317c67b840b18361a147da8fa91fb2368c03c8d9b1b2a43f486b8fe8a22344448778cf704560e1486a840b06be0afc86e88ff0dd23f1465b909f1b2636746cf8b7505262dc488490b11fb6118c70085a51ca63b62884c56b09c2432a84fccf704560e146ab90d5081643747da8fc51a92332c6668f19197632dc84f90ef2162397c7098fdb06be0afc47f86e91f8a32dc7dc910921fa2dd47dd8d990d960a4c7e68167122a3f7c7aa8f4118d23f5c88285a50c5e0a442b38ae3016e438476d81d502f20ee41f48b211d2a0a9c4c1853903ae134a84fd09f21623f6c86e88ff0dd233dc86a840b1b4a365c86b8e53052218bc2d284630ad61384865509f96ea0a4c7e68167122a3d5453c81ed1e6a3c744275111a222364c0a089cf0f26427c72b8e4d1ddd444674c80ed14a22b044928c5f18361a146ab822b1f8a347c6668f19196e44445ba82931f9a395c0b38fd720ea2452887cfc500f2443c0a0511b9d321e4c84f51199f82376c6ee8f5f1036304463d8778a22f126c1d1506195361f146ee8ddb1bb241842348767064e3b5412782f511623b9c2b891158766069c044875ca0c32a6c3e28cf11bb21eb47f285bd1bba376c8798b4705ea022476a81a7087a41842b85113903e138486551119d323ed46d28d9721fa05047f4c9cf0f26427c7778fe9169a31b4436873508d22c2c127858f0b3622c476885710b7a3afe0d38089168d435e8778cf708160d7c15f88ff0dd238042b584e12195380679190b11d9e397c7098d4908c600a42d280550c5e281c1488b4d1c9a11a4870806b064605e41538c670e6a2c841f4871b03aa046405b906b210143f67dc8ea6a1ab39e486a83c8a21b0f7c65b8fa919e232e44e48d1d185625b45f48a530a86332c13b8cc91a9215cc1dd870905722e144a987971fa2416c3d9832b0d360db429787b5021e036c4488bf7143613b43eb84211a3e2b0c36189e721f23a648588ae31f4e08ac86e88ff00b63aa477686fd0f2638f471d8e371c4a3f1467b8cbb196e0a44317899f0976354c7848d830792437c2058efb09c22a6c88690b11c6e38ec148862f0456437447f805b1d52267c25d8d53197636c4611902f05ea311437a90fd1fb240bc17a8ef70b7a24a4633871b023238f47da8fdb13ea38046d18d9b0792435c6d88daf215a437c70390caa1af3bec27090cb05321cd48768469064e3a9c1278a8113122a6a87ec22b21ba23fc67b8d8300f243f44e7510da21a42c471e8d53079238ec148862f0b4a08ac81782f51dee16f44948c670e36046465d8db11846311437a8e2521ba23fc7da8fc5196e384c86582990e6a43b44c4846915020c9c127910916ea0a4c7e68b711d4e059c6cc89151fbe3d547a08c691fae435c75f910aa21b273c84b814115c2365c6c9891516ea4434149510f9b2e2dd2886cfcd02cd) (q (ReplayFast.packedGroup 6 0xf2285ad0b1223e2b8c71d8e37199609dc6648d49197234744e48c2b0ae60eec38482b90f2e33dc0768a511582249462f89f7171242d46a98d7d09763ac4148814521ea2cc420586fd1ce639dc2a98539126e225c7f38ef2a16b42c488f8dab0456416447f805b1c7a443466582771992352465c8d1d139230ac2b983bb0e120ae44a9879720b6279c65d90870791447e8588ccb04ee33246a48cb91a3a2724615857307761c2415c8797034633dc36189e707be3ea47d38385223a447c6a98d7d1d6243d42058e731cee14e449b8ae31fce1da42e188970aa61bf475c86852169447e8588fa71f520f7c4f386c304ee34744e48cb9185615cc1dd81a3070a44748868fcf196e33c44b68be914a6150c7e28ccb1992352438482b912a61e5c7e8905b0f660cac34d836d0a5e208c3da80db17ba1f5c2338d1f19ee2b0c65d8f091b06447c65c8d1d139230ac3d9832b0d3633dc6658277199235242b983bb0e120ae43cb8d831976254c1b6852f0f6a3c248868b85196e3ea4678896d17d2294c2a1905b01b622445618fc1208244942d2874721d2443c8778f2306be0afc270870f0ad6185c0149120a24b44942318111057e1384387881f0c2e229c890511fa23e3f3484a8bb321c220446aa906d2192059c1158d9316e241842d287470c5e446c1488e4d10da4364852506199ee118c87a811108160afc83081e51cae06fa836d0ef1aaa3e9c1c2911d19ee33c46668f19196e41b488d90df081643d41af85a5057e07941d5803515c608ac76d8dc107723a5c74a85391f2e399454d8e5321fa435a729c9cf212e05047eb8ae11fc2292c0738f9b15b6171c60888b91152394c0bc8b67013941b68368cf70e8e169487a840b15360e142318111057e33c46ec87ad114e01541158fe9013941b640f84e10eae16cc4418339013942960a089ce9caf0eac4e880350ef9394e59089831c1e3e3c8808688a1c3272466582771992352465c8d1d185615cc1dd870905722e1465b8fa919e225b45f48a530a86036c4488ac320813fa60f283ab006a0ce45b3888302f216cc39a8639131206f434782b50ae225940d38ecd01122ffc3ae90758766223288fd11f0b4a1d1c86f840b221e43bc791835f057e1384387856b0c2e00a483a511fa24a118c08882bf09c21c3c40f8617114e41d602a8309219f06f404e8639067216cc4415041a19e410288ec6e9223a23fc86e822aa1d3102c86fce7921be0f22887c7570b66220c19c809ca24b1d5c2d9888306720272890c055013a0c2419c81bd1106427e31c85b2a21b42c44e48ccb04ee33246a48cb91a3a30ac2b983bb0e120ae43cb8fa90d86279c1ef8fa7221a427c6d58e371c7608ac82c88ff00b63aa477c822b1b56416447f805b1d523bb481782f51dee16f44948c670e36046465d8db11846311437a8e3d1b5e32e468e8c2b0ae60eec0d18cf10792437c77d84e11536432c14c90890e6a2c843d6903b21da26242ee8469150225947b28e0d1f222a2423983e912be07548938302a13f42c48868cb91a3a27246158cb71f5233c44b68be914a6150c6658277199235242b983bb0e120ae45c2879720b61ecc195869b06da14bc41188910fae119c0d18d1f19ee2b0c36189e707be3e9c1c2909f223a44846a98d7d1d62118c892840b0ad613843ab85b311060ce404e51219f4e0f7c4f38385223a33dc6c18d551f8233dc8908fc11cf20f2486f910f21d241d2887d10f223e273a890c40b224233dc2058ccd1e3243f486b85a508c615ac27087570b66220c19c809ca243443c4e7911b0e8e1694231856b2241427e8588385221a32e468e89c918563ea46658277199235242b983bb0e120ae43cb8cf713ce0f7c7d3909f1fd2354c6be8eb121c2394c2054fe9a1de32e468e89c918560db429788231a3e15cc1dd8cc904ee1c2482d8fa91996352415c8fd10f2e254c5c2910d19ee0f7c4f386c31586119c7f483851f4e395c65c8d1d139230ac1b6852f104635543d9832b0d3633dc6c18cbb0f6a3c241c28cb71f5233c44b68be914a6150c06d889117ee15cc1dd87d70842347c7398e790a720f245718e9521be0ee43a384b10b4a118c08882bf03ca0eac01a877d13a242947068e0f08d2380455a89130456231c873894d0c3a273c4c18a4b00f20502852c3b909622b8c8528079139e2534463891321962ad483650a5877212c45718e2d1a3e42941f48f7d21963f5c2709097103e273c342894d22113df61dc84b11a3e347414184e9046a432c270881f0d0a229c55a80551226231c604894d1916273c3fc909702822b847f080e7010e2cb40e58f7d023e3dbc7b88e0aa14b3ea465b90a51f5e44a465b910f212e050414983d915c2364c7e6891502cd44a64e7894d118e244c55a8685103e13848654e5788160d7c15f81e5075600d43be89d119ee102c65c8d1d139230ac3d9832b0d36332c13b8cc91a9215cc1dd870905721e5c6c18cb71f5233c44b68be914a6150c72b8079139e446c3a385a51ca5395e74c8cf7081632e468e89c918560db429788231aaa1ecc195869b199609dc6648d490ae60eec38482b90f2e360c7e887d71a3e2b0c36189e707be394c2d287472236273c84b822b1fae395a893d0b7085e093a892ce731cee14e449b8ae31fce1da42e188970aa61bf475c8685103e1384865511d9d9e) (ReplayFast.packedGroup 6 0x28cc89dc5e5000544e63f58af71bbd365e7ea88871b2e09ea85fd0bf19e2376486f87ad15361d1c77685a504560e142318111057e44d402a88a7103e13843ab85b311060ce404e5137930607f427351359fd20272899c1e5075600d45b3809c9de710d4173511d879242b657184b11b3942467f087029d7b1d5c75e84e0a10f39cc73c853907922b8c3b488c71df3170c88fcc8b181141c67678fdb12520c8c2de84691da23d9470c83350b36106c5858af51482157c6599070a1b7138486d506d918e2b8a896d12d20da3c646648ccb0d8609dc88f8ef919ee279c1ef8fa90456426427f90872122370462f90d0a10f3c646648ccb210e0eec4fd90ad1ad63552856cf191992332c84383bb001633dc77c8d831f4e0a6c3ac859521262fa4301822b215a102c84c84ff21a2317c60d8685156a244c47489fb1f9e35246788d2f0e561834195864b0be60ca482d83b91fda0e1488e86e91de6371c6f98df711fe0bb471c8a9b15c6416486e90551aaa0f2476d88c71b5243e476685a518124224659896508c6229c64587ad0abe15ac02a87f9193e237c57b842507ce408430b80e703fa3d544078f069de733dc11590ad0816426427f90d118be306c3428ae31de63bba898ca510a8143d623188a70ad6015427082b5167e06f2897c1d7210142466a490909e0f3d1c4344fed9c7a3bb47f683c8a1a3434478384c0a1a30e146d5905911fe3c1c02d50ad9bb637748565095a1de3c8c1af82bf03ca16cc3f6875705ce138484a90d10ad544b60768a511582249462f906d1e32332466586c304ee447c77c8d4919ee279c8968dc121231c843069090a25b3c646648ccb210e0eec4fd8fcf1a9233348968f191992332c84383bb13f63be46a4912f19ee3324395860d0656192c2f9832920b60ee46aa90f501da2944560892518be27dc5c4826919e237647398e7921be1eb454d853907922b8c3a387690b4a170c2318c8b0222302415f88c712260c0455a8291045629d471d8055070a3fa404e50f5881643d42d28edb15c544be6978d6b1aa944b67e589530572066c2978379195e3d746aa512b926e290c498506d9e32332466586c304ee447c6a48ccd20da3f2c4a982b90e12066c2f983bb0a5e0cac4fd83790e5634bc6b58d55225335bc6b98004a1fb069423c506da23e09dc36189e707be3ea483690fd1aea35bc6a98f191992332c77c8d4919ee3e9c14d8759212616545f48603225233dc30690d91b82317c89589251582294484c84ff0982150404e512b870a36ac11590591d52016c47f51299a5e2f0415c819b0e4214bc8648dc10922170c62f8f35112e3cdc2a9912919e244743748dc71be623fc1158a9b2132416486e905509fe36a487c8ecd098242240018965100a1eb41aa865d0c3628cc36080c5062e4422894c3851b5636bc6d88e371c7608ac25d829115c6416485686fd11fe102c598912900b543f687e8d6b1e32332466586c304ee447c84383bb13f63552894c145100a2e2432e83f10d82216406351099ec206f2893c6851836317c4928ac114a2150404e4e539582294484c84ff0982150404e4f7d9f92374a824d0491d9d43f666582771992352478c86c3223e34bc395832b0be60ae427a83bb00161834325906d1df233dc56189e707be3ea47d38d8321fa274c5c28f7d211a23cc5f4860319e244743748e531b8e37cc47f8fd904562a6c86e8131217a426482c90f9045e0bb46d4847321120fa43d6895f03aa449c5e24e539d9e3f144798be90c0613d41dd84531ca53df61c28dab1c7a08ac1e490591fda23fc7768ea900b543f66648f191a921b0c88f8d2f09ea0eec32f8cf11f5232e465b854321af16543ac829a9ca735246788cb7223a1ba46e38df311fe08ac54d90dd20b24154098909921f236a47668b9305da11cc001908912ca04641f483550f5a1c6c4c98a330c36319c2cc83231f8211a45ba8f911b4a365c5e786fb210141b678c8cc919961b0c13b911f1df2352467b80ed14a22b044928c5f20da3704390860d05722f04697506d9e32332466586c304ee447c77c906ca20b35f47398e770a7224dc8828ae29b8327dc5c48d531d5e35f486c86851836102c7398e770a7224dc5718a43118e395e4988c0915aa2982757c26912260c040a28eaea1b343242e188970aa6354c75c90618dfa2b8a864c64b0a5a1da45218e9c9df335246b687971c0334bc15c872b121e17ca836d11f04ee1b0c78c8cc9199635248368f19199235245e08d2f0c1a192c67b8e0108163be43a385a508c615ac27087570b66220c19c809ca0db0ae438485f307760cac4fd872b1a5e35ac6aa50e18b863a6e296876914863a6a84ac8e71c2638d41e484b107723a5429c8f9720722ccc7d0912183162b6c887c3550ff53af667b8ebca1d33f0c46d51259642410686e90f89de73fb437e83c90aa639c47f58896a10f352438484f521213b667f683c91ce23b64571510d939e01e484b4ef99fda0f245718e711db31bf476c8538a16b25344e74e019ce639e429c83c915c61da42e18c8b1812231c4898ab51c01447e8588cf7223e36ac6d78db11c6e38ec115905911fe016c85a90ad08163c1c62f8c1b0d0a3be4858911f0456332c13b8cc91a9232e468e89c9185615cc1dd87090572254c6d5905911fe016c88689e7197638f43cb905b210e))) (q (ReplayFast.packedGroup 6 0x13fc7fe8cf72226102c75c86851836317c49291a1958229442a0809ca33f2b048ced09909fe3ff452885410139466e2cc861b1bbd4666710918ea2af39c48ab8e3ea3271bec57b908120f2260a8abcd491f2e3e846ef8adb231e455a8cbd0b71536377c098842f211a093a80dcd4907723a5c1948e95203544be1158d33213213fc7fe912f0a82027280dcfe70a7239bc7cb89371bbe406c7de81e7232d406e7cb9081226e3f8480d518f9f7a465e37d8a76a25f444c89784e10eae3ffc234914912ca383467b840b196e2944560892518be306c3428ab513620b9c8cb8f1119c2352467b911308163ffc234914912ca3e44528912f09c21d5c4d882e7231e1c8415c8fd11866383484c84350f4a42541c286e911fe0bb482c90411b4e36a42398cb307d2157c4af8c9f15ea31347f090811c423ef48c98ddea32f273c88d8eed16620e1437488ff21ba41648208da71b5211cc1f4899312be0a4407185990c36377a8c9c6fb204142563d28435212944be7ff84691c1a426467b840b1a92453c2b58efb0c96118c1c28c330b4a1ba43a3914d11fe0bb488d9041139e32cc2af8af521620a442b3833515c6134c76d8fe1225e0ee28c8ccf72226102c84c84ff1ffa201432e86c1018e21641f88b8904d202cc8a489650c963a848c88ae300de397c4e7894d01fe464c18082911c720f246458e651fd546467ff84691f2233dc8c882e7231e150404e519594a22b044928e5f18be46144e75193918e2b8a8c7ce0d1eca29448c78ac10d022d344928a8918be32cc8c2855f139e2bd421a833500d54646325914f09c21d5c4d88a510a8202728c7c64b1db22944560892518be306c7778684a31b3a842a986fd15c5462e40f856b0d0a102c55a8ef9122546267e5847a9d3b0ca474a8fe71d39461e6a990b108c6207c2b586850816441475c4ef39f9632ba8c2c64b1d4227dc5c48269016625348c28e731cf214e41e48ae30ed201bc2e18ef2a30b102c60d868520db2ad483689129de7322c07f5183a306220c3f68ef2a3070ce404e51819aaa360c411871d048d45fe33d824aa2fb18744c150959c4638947138eb122b616fa8aec7ed1362220c3ab893909c205e477d8384a20333dc86f840b0b661d5c270856b08c616948a69175057e07943f682e70c72446c7e88d49139e384c3d2910107c606f48bd82911c722b8c1e48edb20c645741dc510199ee45d415f81e50fda0b9c3d28e1321be102c2d9875709c215ac23185a5229a43fc7918d4919e2015488090951b39440625d82911c722b8c1e48edb20c60ee474a85391f2e448481c8b3315363dd47cd82a715ea062c07383e90abe0d542928cb3001e410459091371f7a1ea434485b92202392c566517b99ee437c205856b2162118a8bcceed0d09436e86d8384a2ef1d1c2d2846319ee45d415f81e5075600d4678833916ce220c2d987ed0eae0b9c270881f0ad61a142058eed1bb2376c6ee8e2d1c620e143d68a9b02f21cd4873898908d21a3c7068571034e02243ae83b31dce223417a8bff1daa3b343b389651d6611cc1f4852502b61a047775175822243bc231840b0b4a437c3a351739fba24b28b8d0ef057e07943f68883067202728b7cac1124a317c60d8463114e15ac02a84e1147245b63ab89b105cd42b674b87f91da642b41e44d9d9b3a2b8a8b5cc5516f218fa8b4cf4120d5459e7068468a2cb2a6c4c4868ea2c7039c29c8e950ff1418644b855320c1458604384af18c94496892809ca25f3a548978538a2bf240c7c0512599ee102c87782bf03ca0eac01a833916ce220c2d987ed0eae0b9c2708efb0ad60e1423181790b4a1d1c88d9125086a273c6b190b0a24b16cc3ab84e10ad6118c2d287472236453487782bf0c7206f40f287ed05ce3c446708d490e420ae47e88c331a6633dc8928d630522273c71c86811c262b8c1e48edb20c60ee474b915ca24b16cc3ab84e10ad642c4231515d9d2a14e47cb8fa322ba1be457a8c110abe171c6598adb122e075c0739125226d45766a4806b189a14f419a915ca2433e5c7098b33224240e28aec1d708d2039c8248b21226d456e80b880ca2b31d5c2d98883067202728abcfe12101455636e847101f5454e8a98d771af23a842a98cf722aa39dc73c893707922b8c521852d0b86322c60488c712262ad4342881f09c2432a8aac40b22aa1bf457151558e8e1694231856b09c21d5c2d98883067202728a9c64b01da2944560892518be33dc6e08cf7229e13843ab85b311060ce404e4ef99cee39e449b83c915c6290c463852d1df145462e18937148614b2750c64b06520ee444b84b10b860f24296876914863a8288ec5a521fe1d1c25d8e352239453e76c87470b4a118c40f856b0d0a102c55a908712253ac62f08e09030d44a67e59128a11f1a94847508d845e4232791cf2300513a6674c87929d9f0c8c76750b1a1623ac2877d0ef06bd43fe87f87dca29b42c4317514b84e6106c82183729e0b2bdc5e750f5a1ea2b045288f04a2930a6439a903b19763b342ee905511fe1ba41c28db120ae40ba74dc64b1d3544ae8958ad49feb354c7fa4ec1a162354c76051479812322c1e44fff85321cd42c7846b12d6280c2758641209243b41d988ff0dea1ba41c2902f1fee3ffa8a2c38522871ba447f514188e21b7289fcf9116f238543f58a89227b) (q (ReplayFast.packedGroup 6 0x465c659855f193e22e460885c70e523294077899320b23c446708d490e420ae47e8914912ca3e4465b8d871cc2377a880cd8300160eec0d5830b2202009c82d81f11a5e34743a48ddf1a924664730898321023a1487b8716a20308ac7ff84691c1a4104659855f193e22e460885c708e60fa43948ca501de07544c9911321ba45244b28f912201435611590591b5633dc65b8a9b1bbe04c430d9199211a16644c181530952360c1279125048e1bac736852f1caa208c71f8d571aa93af61ad8748a24f0eec0058d82a1ef151c48e5183956a1a12880d197045641647e88fc719c2352478c8cb71536377c098861b23323984846898321021c5c19e8f3b0e3e093c01186eb1a5e3a2468e8748a2af093c42091249cc336ac6a4861b23322a6c2cc898302621c5c8468f3b049e44943758e6d1caa39ec71f8e6122ad45de0f38ddea15312a4854512593aa093a8bac6ef1f5635244778721231f2d0413282b8a01b1bbc806515382d634ba729cfbd16f229da896d12d0dde3a944c88b59139219544e9827715861b0c7d489e707be3e9c6708f111a9233dc78c8e53225a1bbc752899116b2274c13b86c31f52279c1ef8fa719c23c446a49153231e35e46b48d9105721c241dd89fb1aa9463e8c78cf7230e13843ab85b311060ce404e518f845633dc8c78cf722ea0afc0f28ce11e2235243908c33057244948bb91012236437c2059183139e358c87b88830b661d5c270856b2162118a87bc339013944068808d6321ee220c2d9875709c2207c75c8684a1ef0ce404e51018e8e16942318cf7220245d415f81e5110616cc3f6875705ce138421a881f0ad6273c342840b15c62ad47398e79122614e487b83c8a2030ce404e5177a2ee027467b90df081641848569175057e07941d580351a660ce45b388830b661d5c270856b1df6118c1c281792202358c8585177a2ee0272892d125224e437c73c83c91ce614e474a83b909622b8c55a8eed12262cc41c288c7129a437c3a385a508c6044415f81e51ce614e474a83b91d7a358c14890d5139e159c709809d075600d47188e2d06722d9c44181790fda1cd417390e7086a11a40ad8f65066a07ac84182369d7b3af42d9888306720272893c685103e13843ab85b311060ce404e512599ee102c7888ce11a921c8415c912507c6449c8b882e71472027402a83391e464442893d1251a66449c6ad8d63225e02747ae8f1119c2352439082b907c633dc20590ef057e07941d580351fa211d46198cb706722d9c44185b30eae13843878efb0ad60e142318f2302f2169402a87350e8e453488d8291139e38e47098ae307923b6c83183b91d2e3a5429c8f97224240e45998f751f362bd40c5907101ce157c1aa8c671966003c38c871b2082021c08c8b21098e44dc30b8fbd101e19443449169086d44be67b840b21de0afc0f282e70fda220c19c809ca24f027467b840b0672220c2d9875709c215ac8588462a31f192c8a784e10eae16cc44183390139454e6708f191a921b0c89686ef1d4a26444e48d2f0c1a454a729d1130816394c6bc918f1af233847888d491ad2364415c8709077627ec6aa518f9a5e23cc395860d17d20cac8c686030be60ae46c6822b21323ffc8a484ff08d225947fe8e0d1f22463c37483851dda449a8c7d0991a9223fc1769059208242046d38da908e632cc71083e90abe257c64f9197231e377a729ccf72226102c729912f234e1ba41c28ec10d0a306c62f8925233d44be8978d63234633dc889840b225e358c80d86e9070a38dc25d919f124a317c60d86851c76267c8a68290a0373c446708d490e420ae47e88c330456426427f8ffd1ffe11a48a489651f2238348978d631a6633dc889840b11fe0bb482c90411b4e36a423988b919660fa4608855f12be171c64f901b223a118c2b584e10eae46947ff84691c1a23fc86e904108e60fa488990591b4e36a484c82ed1866257c5718d33229225947c888b91822171c7888ce11a921c8415c8fd11966157c64f901b132613fc7fe8cb7013a15045288ac1124a317c8d480e3233546a66b18cf70816306c3428eef0dfa154c25883c91c6a12ec4cf914d0521469617389b114a2150404e51a38c96468a729ccf719c2352478c8d2f09ea23cc30683bb17d2002c5de8e531b82317c4928ac114a2426427f8ffd0a820272729ccf71b0608ac3258ed919ee444c20590991ffe452427f846912ca3ff47b28e0d1f2246447ed909702823f5c7f0865714960dcc659855f193e394c3a385a50d0a229c7768055070a1ba417689831c422de43d44e539836317c4928ac114a2150404e51a7845633dc47f91a704563ffc2348e0d11fe410423983e912be264c82c8da91b4e437484c84ff1ffa45244b28cf7230e13843ab9113196e394c6ef861b0b32038c8d24e5384563ffc2348e0d11fe410423983e9222641646d3895f21320bb46d48c33232e3c446708d490e420ae47e88cb30abe2bd464f88b91822171c3948ca5083a36ac8a489651f22354c8588d7d1ab234cc67b840b19e2394c71f9157124a317c60d909b114e377c73d861b2352464c83c8fbd1c42079c53b5079944e42044c185db20f146a670689cf08920d6c2698fe1017642028d3cdc118be249472951a585ce02744d89130a343426427f91a11ff9394e82c8dab1ca60e128d1ced92132) (ReplayFast.packedGroup 6 0x1543fc80e70d763d4c7834f05914e040c1a8805521ea3c128c7d10104560f7c8c790dd11fe1ba41c290d92339463e8969093220233dc889840b0456426427f8ffd100a19741ef8fff08d2279c8a489651f2238347b28fa7151211cc1f489ef231e377c32585210eb63d7c173814d124a317c60d8dc11fda1a128c7c3df04563ffc23489e7229225947c88e0d1f4e3d94544847307d21494880864b19ee444c205909909fe3ff4402865d231e26846ef8df1216e389471386cd05ce44440a68fed1d3942de4f3822b229225947d391131bbe37ac1ef8fff08d23e447068f651512426423983e9132627bc880864b09fe3ff467b840b196e3d7c2cc9171124a317c60d8dc10d0a453c76c8ab509c22cc43ab809d0a8229444d882e701c60a428c7c3df04563ffc23489e7229225947c88e0d1f4e3d94544847307d2000c1aa8a331966157c64f80ef083a27bc880864b213241c467b9113081613fc7fe912d1f56338454d8ddf2332260c888918f03460fdc1dd832b00160f042718d83168242dc11583851ebe1ba447f8131211a279c8a489650c36054c6c3864b1db21d1c2d28cf7229e0f7c7ff84691f22444c2058fa719e2464443584dd1496467c4928c5f11be306c453805515ee2f3c18a8a27084a3dac7e98617224a2dc44e6518f9a920f7c1158fff08d238344f3914912ca3e447d38f65151232cc2af8c9f2226377c8cc909920e2260c2ca8759220233dc6708f11231e3f1c700822b1ffe11a48a489651f2238347b28a8908e60fa4659855f193e22e460885c70e523294077899313de192c67b9113081642dc7e88d492226377c8cc822b213241c48548a9b19ee102c27f8ffd100a197436080c710b20fc45c4826901662b8c03783dd070a3d7c374861b11fe04c48469125049e39b437583c908aa4354115909920e246644c18d4921021c5c73085471b0e058474d89c301cd380615c870916060eec5f4800b0c12360c0a990810886292c14d871ea31f08ac84c907107be3ffc2348e0d13ce45244b28f911f4e3d945448cb30abe327c8cc8983220233dc8968fab19c235245a0885b0776002c6c181532102292c8c850d98c9643647f6519d99ee444c20586851836317c4928ac12339424e7d58ce11e22352478c8cb913223a9437790931d8a15cc1dd885b0e12463a849c6ef1f5635248498be918c22d0413286b51c013a76492868522153fd67fa83c919160a446048de9918e0c028b8cac114a2150404e51119b82317c4928ac114a2150404e50b79fda1a1460d8c5f124a467a730c22b213241c48898cb7070a3d7c37488ff1cc14406115909920e20f7c7ff846913ce45244b28f911c1a13fc7fe9113225a3e9c7d58ce11e22352478c88ef0e421834619917516820ae47528fc7132244046c88d8d1a5e05ac8409177216e1adc55b90dd11fe1ba41c28e251c4e3bec27091112332377a85bd11322ee08ac7ff8469229225947c88e0d1eca2a24659855f193e444c8cc8ddea20344b47d58ce111de2d04619860d0e420f7c1158fff08d2279c8a489651f2238347b2911305321cd47d3910111fe1ba41c2902f05ea3bdc2de892918ce1c6c08c90b722e21adc54484731966000c1f4855f06aa03bc64f8a331bbe44846f18de91f7227547b58314a2e3444c14c8735205e0bd477b85bd1252319c38d8119216e3bec2708e271c4a3f1c7ff8469229225947c88e0d213213fc7fe9171156e0c9c8889120a2e33ffc234914912ca3e447068f651512000c1aa8a331966157c64f88b91822300423983e90a4a03bc81782f51dee16f44948c670e3604647888ce11a920ae4889909909fe3ff414c87351e323bec27087571c4e388c7e88fc71536377c4c49199150245c40b58d2f004e3ac28b8c9831c4e38947e387171e76093c50b89d51ed60c546f389bb05ce26c45289170a20308ac8899059220214846ef51019e22100c78c8d49220235d46b78f351d3a35646a98fa707be279c1158fff08d23834820800306aa28cc659855f193e22e460885c708e60fa439480ef222630cc8cb905921ba338439082b91fa218348a489651f2233dc20591a702d634bc69991a1124a317c60d86851d7241843fc8a9b1bbe04c430d9199211a260c2548f47224a093c0738f691ed63db43758161018a39ec58a8adaa34f444c1158fa707be279c7ff84691c1a410423983e903aa437461991971e22100c78c8d491aea35bc79a8cb30abe327c45c8c110b8e1ca465280ef132641646d583850dd2338439082b91fa218348a489651f2232dc8d38d2f1a3a1d2454d8ddf0262186c8cc8e61211a260c7448f3b0dd6093a838c29916420bb482c86e91b560e12890cd491536377c4c4912fa3322a04854824ea2231d5c23283e90a4a16fc17389b114a2150404e50a9a152260a85bd0b71536377c4c4842f1502093a8b8c541013943de75c8684a20308ac82c9113220214846ef51019f4e0f7c4f3822b1ffe11a470690411966157c64f847307d232940778993222630cc8cb90dd229225947c890d51f4e0f7c4f3822b1ffe11a4706904108e60fa40ea90dd222630cc8cb8cb30abe327c45c8c110b8e1ca465280ef132641647888ce11a921c8415c8fd1225a3eac4778b410c1a33dc8a489651f223c6465b91011f4e0f7c4f3822b1ffe11a4706904108e60fa486e91131866))))) (q (q (q (ReplayFast.packedGroup 6 0x102c14c8735225a33346708d4919e23c6457190d91fda3b0477683c922361bf454d8553131212c43478a8107723a5c2b8824f06523a540d38fe701121d741d98edd1d42264475286ef1fae38347b28ccd19c2352478c8cb90c1a08e4545910d1aee35b449b8d2f1a3a3b141b6852f104642247ed86b31b1229e46aa510d88ea2a2c2be860d13223a943778fd71c423d944f38ccd1f4e33846a48cf71e3232e429c8e6f1cca24dc8868e6506ea1c847108ccd19c23c446b38d6b139e12ec0eb90ff013a15045288ac1124a317c60d88a700aa41145038adb22d63ce47d18fcf195e43d2886cd2f0c5634747628e0b172a13345a883ed11b644347eb8e211f1609cc0eb80e715b63d046018f391efe10dc7e787eaa11338844e780bb1cbe0d6c70581cb18993fb63428c1b18be24945608a510a82027286cc8050cba1b04063885907e22e245718ff50b8643647068f8b1eca327c2af8cb315c60dcc7eb8e3d1c7638dc306823915163fb48448d791dda0f2488d86fd0aa612c474b8ea71ad212ec4cf914d05213a9e69783bf212e273c13980e71ea629e425d899f229a0a427f6ca8b1066282c3068ae3100a197436080c710b20fc45c48ff51c423e2c7068f651c7a38ec4548c9f001e30442af83550db6171c31b8cb303160dcc5448fd71f6a0c9c55b876d21123b047768fed0792446c85686fd15363f9c2a9898909622a041dc824f1d2a14e4737893707623a9c68f8d3304de13740ce8291139e45340eb85a5013a31342a0916f14a13a9e69783bf212e273c1398e5d03ae039c7058c4d18060be47538adb1f5e3dfc18a50d9a1923a842a986fd1dda4222855c9831c4233c481090aaa1131a1460d8c5f124a2b04528854101393ff66998e0aa25f444c47f822b21323ffc8a4919722024374838846912ca260c7068eb31f1638842398cb307d2157c4af8c9f22ee29da892c9e707be08ac8928d391a8e350c4c88ea50dde44bc67b91130816426427f8ffd20e2260c6708f111a9242246bc879705721c848c68eed0d0a306c62f8925158229442a0809ca11333dc889840b213213fc7fe90890e4243643428c1b18be24945608a510a820272844cae32202465c7ff8469229225947c88e0d19e22a6c84487ad03ce46644548c110b8e444c77d84e11c7a388484c84ff1ffa33847888d4905723f444a98ea91d823bb41e4911b0dfa273c2a98e5f096202741dc85411d2a294429c8ac103ae2cfc56d8fa3037944be115909920e2260c880919722263ffc234914912ca3e447068fa7070a1ba447f904108e632cc1f4855f12be327c8bb91991bbd44961158cb707be3ffc23489e7229225947c88e0d1f4e3d948cb9101224a257c1f4847315121d9c585859b1da216f44948c670e3604643d3855f02163d7c1938465225a424c24c8cf72226102c84c84ff1ffa201432e86c1018e21641f88b891fea170c5719101232e41c47ff8469229225947c8912f1866432475085530dfa3bb48ce512fa25e2a6a778cef104d13aa684c84ff1d523ff2897c2990e6a35246789089131244bc3d651019b4e36bc88051979b5236c4880d14520b144961158cb707be3ffc23491250ece2c2c2cd8ed10b7a24a4633871b0232437447f86e9070a0c9c8808e0d225a424c24c8cf72226102c84c84ff1ffa201432e86c1018e21641f88b891fea170c571912d212641c41ef8fff08d2279c8a4896505321cd46708f11232e389c7118f911f563524477872118662d0415c91211f8e057c7e888a9182230047585197a1923a842a986fd1dda1a1460d8c5f124a2b04528854101394496892919707be08ac7ff846913ce45244b28f911c1a3e9c7b28a8908e60fa44f791131ebe14846ef5197a24a465a782c5c30a5a1da45218e9e9feb2b8c71e8e3b04d2225c2a986fd1fe94496896822b07be3ffc23489e7229225947c88e0d1f4e3d9454488b9182230048808ce11e2244947138e231f563524477872116820ae47e3815f1fa23ac2892d0d919ee444c205909909fe3ff43428c1b18be24945608a510a8202728cbd12d21260e1437488ff07be08ac7ff846913ce45244b28f911c1a3e9c7b28a8908e60fa44f78f5f00060d545198cb30abe327c43f80ef132644047e2909920e213fc7fe8cf72226102c7d58ce11e22352465b8a9b1bbe04c430d908d0b32465c30183f718662fa41958b0309c60ae45a08fc701aa2f8c8928d79231a1d1c2d28f0521a144963258fc10c36000c1aa8a331966157c57a847307d221fc20591251582249462f8c1b1b82461476c87470b4a229c02a8af7179e02742128541040246547258e5120bd449652885410139465e7e08f911c1a35248cb9199215244941278f6b0dd6031472a8bef0401463e7e182baa1a3306c62f90d0a20308ac1ef8fff08d244048c78d79231a45c45a68eef233945c61ef89e71f4e44b48c79093220235e48c691711dda46728b8c22b1ffe11a48a489651f2238347b28a8900060d545198cb30abe327c23983e90e5203bc4f78d79231a1d1c2d2864b0652426483884ff1ffa444c6708f11070a3d7c37488ff19ee102c6a48a9b1bbe04c430d908d22e2249462f8c1b0d0a229c55a89131e0a0ae45818be90c0623a48cb8d851af246645718983118e30248549125049e3dac73686eb062a03141e48e7b1fba2bdc7e78c8b02c2) (q (ReplayFast.packedGroup 6 0x22a464f800f1f8e0fa4608855f06aa107439485c70c6e0c4c0c58a27062a05540c08f7f05ce03544e78e5f20be2b6c20d85671cf63f5c71a89aea0433bec27091589d832b8c29c8e95077212c4760838502f224e444185b30eae13842b5918708c644742d24ec19c7a3b041e4506f9e46229c2b5906f21b5455e7688fe50b361eb458586fb2136186c2408bcf170210b2837c5a5229a41ba84dce0f03ce466282fc9cf189a417c7f08fd701153bbe71c8eeea1a7253425890d3079235f484d4d1f99ee102c89280ed14a22b044928c5f1a3e33dc20590ef057e07941d5803504560f7c753846920923ef47109125225a279c7d38fab19c23c446a48cf111de1c843068475196a0ae482d810307c61bbc75289911a72383c5a0833d01e21bb48ab9061153640843778ea51c1e264467b840b21de0afc0f283ab006a3b3c633871b023233846788f19196e027419c8b67110616cc3ab863909c21c3c0de8efb230e3d840ed8199070a42b48a7861702f2039c7f3873521122624407868f150245ec2b88fbb0762069c1278089168e16f47688fe50b361eb458586fb097e394c8cc5021813a0ce45b388830b661d5c31c84e1037a3bec7b0838502f21cd459089890d1e15c40d38089168e16f47f287ad0df640847f487ea9a3f3aa43a385a508c615ac27087570b66220c19c809ca2d73ef4710863b01760d6c3448c4d22df41ec00751098b7a3f943d64e53862a3fa677e8c9ea2af1d1c2d284630ad613843ab85b311060ce404e4ea7a21a2ad4489822b224a03b45288ac1124a317c89689e707be3e9c6708f111a9233dc7b28e151d4e37646ed8ddd1c5638b486f8a9b0e8e3bb42d2838508c6044415f81e5075600d477c872120fe0ae48ab8cf701da2944560892518be2ad44898ef908ea437c3a385a508c6044415f81e5075600d46788dd90f5a3f942de892918ce1c6c08c8ae3153639e47398ddd1bb638547b28fcf013a0ce45b3888302f216cc39a875713121384387868f103e15c445381a700aa02241f384251fd21d7430b8351076614e48c38ee71d2a447c1e482f50ff2418c76a80e70ece3d5c4078a892006394a8abc09d06722d9c44181790b661cd43ab863913121384347881f0ae2229c0d3805501121d741d98ee705ea3b548ab8d3913223a943b386ef227e254c884515791de38547b28fab16823f1c8b0876722ad3a9e115912501da2944560892518be44b44f383df1f4e33847888d4919ee102c87782bf03ca0eac01a8ea722de446c8308a9b1d5223bc3908475057202747e8833916ce220c2d987ed0eae18e4270870f0ad63bec2318f23070a1694858805502f245345bc8735131245ac70a8f6519ee33c47e783e7084a0ad430b81bd06a2453c8568fe701ce42247ab880f21ea1eb47f285bd1252319c38d81191502394c64f855f19663acc1b983271fae093c7a08436a2d745ac70a8fab132234e45a08d1f1d662d34148516b9d4a1bbc8ba89531a8e06f44e78f61140e45ac86287ea9df3192c6e08ef91aee421a83fd0df0e8e16942318111057e07948868ab512262b8c4638e791ce6449489683df1f4e3eac6708f111a9233dc47787210572416c08186ef0a723a9474a8991077234e45a08fc710d62f8c8ac84e1230e0f24258894d139e027419c88830fda0b9c72f87a520fe3bba729cb791f7a388472987a920d63f847a088689d5337048c64d1f96f23f1c7108cb30006157c1aa8c9f059628cc729916b179e37ac4e78d1f01aa0b9a858cd532161447676d911ca2df33dc20587470b4a118c2b584e10eae16cc44183390139347e5bc8fbd1c4211cc659800307d2157c1aa853f12be327c1658a3314ee45845e78319098e373c7d78ddf1b4e05da753ce15224a03b45288ac1124a317c67b8ec51b82463489287470b4a118c2b584e10eae16cc4418339013943d670a8dd51bae079c8cc8465193e0fa42af89ef19663d7c3b38eb29d8b43bc15f81e5224a44b41ef8fa71f563384477872120b61bbc75289911a722d047e3886b17c63b1488d9113139e1d5c270856b08c616948a6809d0672220c3f682e71cbe41163d2829120ff273c7b28b4d066a41fc5445089a30e24dc73a83c920c62b8a8bdcd8701ce33dc8c38d4922f627347aa83bf0116356c6974ec58e8e1694231856b09c21d5c2d9888306720272886d1250d0a207c27087570b66220c19c809ca2af2a2481382caa153260c6a18f651f5635244778c33168242a47e3824f03e621047068a8908e632cc00183e90abe0d5407782cb1466021c0628fe11ed642047dd9156a1bf2b8c73c86fd21be154a879cae9037e376c87390f30e6a0bd476ec179205e0e126e0cd791b813afe2b88ebf08d13fb6319863ea1b3126c07750df9cee437a889d1250b66220c19c809ca1bf437c6bb8d79126e0f247f3910589620ca41dc50dfa20a437a77bce871cf5447e55a8b3112260a4471c8ae30792447c46350ab8b4a45341485149a25232bc8568f5701cd42667ad8caea25f18dc6598bcf1b7a2a22892c3df1f4e279c8928fb30a1644bc374838504563ffc2348e0d213241c44c18f8b1eca36bc6d8914912ca42ac64f855f19662a24193837309022e04587800f06aa062c31b88a91822171c36d902f05ea3bdc2de892918ce1c6c08c8e3d1c6e389c02d80c9121a342c5e88cf72226) (ReplayFast.packedGroup 6 0x33c465d91751bb2376c86f87ad18462a6c3a3888d0b4a0ecc231875d0222022415f81a703ca15c41d5868f006a262439a917b16ce02728bad175225a424c11589e71d4e259489280ed14a22b044928c5f07be3e9c67b840b226e3aa454d9021070a02747888ce11a921c8415c810319ee102c87782bf03ca0eac01a8ecd20aa3c645b381790e6a2c848769153208a11a289bd1250e8e1694231856b09c21d5c2d98883067202728bac22b13ce3a9c4b291751976376c6118a9b1d9a2ffc6788dd90f5a22341d990df0e8e16942318111057e07941d580350eba02240d385710d1e262439a917b16ce02728bdcae902f206fc1c287c5205e11ac17a896b188a280c2ee84eb1d6e431e0f48bdaa2eb33848968cf7224a03b45288ac1124a317c20591751d523eac4778b411f8e30cc830911b218e43bc15f81e5075600d4849822b13ce3a9c4b28ecd20aa0f7c7d38d49013a0ce45b388830b661d5c2708efb230e453c1c290ad1d863f9c0bc89370e6a2c848bd90ed1306273c23481531c26397c89b908101ce3f848a5517599ee102c89287470b4a118c2b584e10eae16cc44183390139431e67b840b21de0afc0f283ab006a44940768a511582249462f8c1b0d0a44b44f38ea712ca3b3411583df1f5633847888d49218e3aa4477872122ea2d0415c8fc71fa241bc670912d19ee44940768a511582249462f840b18361a148638ea91c1e3eac4778b411f8e446c7de8e2121de0afc0f289e71d4e2594766822b07be3f544358be3139e444c23490ed0e6a2b8c8ae86fd05ce154c3d28e5f1d82075c626818b06aa058c00786890f52079c644506fa0de3e9c1ef912504562a6c822809ca0df11a4876873515c641bc37e80550aa63b0414d86331ca60e140bc8b670139394e7078fbd1c4236bc6d88e231c4e3ac44068c0107d230444af88a922ee1a22822ccf7081643bc15f81e5075600d419c8b67110616cc3ab84e10ad63bec791838500aa05e439a8ead9eca383c7de8e211d9a2ffc6788cb9196e40ec4c485dd0d1e15c40d380890eba0ecc228888d127e1eb475689e503ce166c53b8b0b193e1d9c8138a88a227446c67b9125081643bc15f81e507be3e9c889875709c215ac23185a5229a273c72f809d0672220c3f6904505cd431e67b840b224a1d1c2d284630ad613843ab85b311060ce404e510d9f7a388453b84af0d113a9e115912501da2944560892518be44b44f383df1f4e33847888d4919ee3c64753809d0672220c2d9875709c2443486f8ea908163bec39090ef0ad60e1415c82bf1e46079431c83ab006a2d9c0bc90c7224a027419c88830b661d5c270910d21be3bec1c28cf7081643bc15f81e5075600d45b381790c7215ac7918f1119c235240768a511582249462f8ea90e420ae4753822b13ce0f7c7d38d391a86394c4c8898308e6000c7528b2107d20d54377905912be28cc82d89531b4e36a46ef8055037a2bdc30d8f610629431e84990c702060d4402a81bd22a60ad47b08b21208241248b350c79e2233848968cf7224a03b45288ac1124a317c8868ea91f5623bc5a08fc72126027419c88830b661d5c27090df081615ac23190b11d863b647f3893720c242b454d8efb070a43bc15f81e5075600d45b381790e6a26243478571034e02242d2914d0fda18e46a4872105723f44791870f08ea30cc88d8ea70456279c1ef8fa7196e431c5909059209243746d38da908d23d947068a891d8a11cc659800300aa0fa42af83551326257c43f8af51466377c57b85210c360c542cc8bcf1ec23f3c1f38425037a039c30b8f57101e417c06a82e701c60a4282fcfc1139e397c82f85670f4a0802863cd4919e2260c8bd8153139e420489b8e131cbe3f8422180e700aa0f9c8a58469168e16f47688fe50b361eb45858af70c36431c31f5041a0b241046d38da908e6000c1f4835512be28cc89c514b9eca452a886d125013a0ce444185b30eae138440f8ea7221a2ad4489822b01da2944560892518be44b44f383df1f4e33847888d4919ee33c478c87471dda3bbc68f85a5070a447c1e48463114e04442b582bf081607946ec8ddb1bba38ac7168e73217a3be41d587ad15362b8c3908c33006a3f9415c8b670b7a43cc0bc892908d21cd45908c671312260c38d868f1a8604642b890931502069c044875d1c1a454c1d9907f0a72418c77380551d2a054c17a87f9226e3b5407383e7215138162388a869e07102c87782bf03ca0eac01a877d15d23c0c49c8efb1c093b0e7378e750a723b0c1e4517ba2f6260a83ed07d150d394e6988d4313062c84820517b82a6292c84050898936107268fcd531d71454e619860d1b1a36448a990809d4f08ac1ef8ea708d2347c86f90f30e8e16942318111057e07941d5803516ce027268fc3df1d4e11a4115912501da2944560892518be44b44f38fa719c23c446a48cf719e232dc20590ef057e07941d580351a3e027419c8b67110616cc3f687570c721384387856b1df6118c79183850b4a01540bc87470e6a41847548a9b11de1c8423a898905721a3c2b881a701122d1c2de8ed11fca166c3d68b0b22ae186c7e88cf7081615ac23185a50e8e446c5bc90b11c423eac6788fcf07ce109415a8617037a254c1a886ef229e42b47528fe701ce26448448f571a72383c0f3909b0a42361c4078b4108ca))) (q (ReplayFast.packedGroup 6 0x3ab444187350b661d5c270856b08c616943a38ae320c23aa454d8375117626243478571034e022474b912519ee102c19c88830b661d5c270856b08c616943a39061223642fc87782bf0c7207941d580351d5a1cd4753890d00aa342c2858fb30456279c1ef8ccd1f4e3c446a48fcf215a0ad44b28ecd20aa43b45908469130640747b28e151da6157c65990449d2f3a5c6ff855f0c6e383423490ed168e3b342de89651da23f945e7859b0f5a186c5854e979af233dc205856b08c642fc1e485a50e8e1bf42a984b11d2e2a6c88d8efb045632dc85284691eca42ac2af8cb3090e0dcc5448e4d1c7e112463e89cf01ce359443d8ebaa15716943a3911b1a921e9c76990aa9bff37fc6bb8d7919ee102c2b58463217e0f242d287470dfa154c25883b906523f9c49b911b0f4e327c1659049140e0f544e78d651d763f8443185db1d2208a44c18b2120b2369c6d48ddea09333dc205856b08c642fc39a8e0d08d2412477b8ea59642260a856d099037942fe2d2914d217d42968248d771a9233c439a8b2121da26244c18ecd0d1e38844b28571034e02245a385bd1da23f942cd87ad1616186c5e786370abe327c83187a9126e43cc7f390d386521fe275dcd791a9233dc8338f591d7543ce6c28fe1109a315407389cf1ea6359427c4ed39c42361464f81b30f52418c7f0884d18aa39ec4e78ed31aca1fe4879500599ee102c791856b09c21d5c2d988830672027285fce39052143ce8338f5301cd42ae4c18b2120b241548558da71b523b340018ddf12ca0d5430d8a33179d418e71087a9034229da7f6cea7019224346858bd10a163ecc115912501da2944560892518be279c1ef8ccd1f4e33dc6788fed1bb2376c6ee8e2d1c6239cc73c90bd21be1eb454d853915c61d1c74a85a50772118c08882bf03ca0eac01a917500aa418c86f87470b4a118c08882bf03ca0eac01a8e730a723a5485e8f1119ee3f3c04e833916ce220c87985b308d21d5c7b284e1103e461c8a78685223e42fc3258eed133e1fe47e58375070a32bc0bc8f5d1eae2c8425d80e713062dfc63e8e211c2a4012831c09d06722d9c44190f30b661fb4234875709c2207c8c3914f0d0a0f243258ab520da3bb48318a8b1662434c1c281790e6a2c848ab898913061a3c7108571034e02243ae83b31dce223417a8bff1daa3b344b2912f0abe327c19287a91fc231544e790a51fb201e4173829101c60c8436650a5939e42946b18eb89fdb449467b840b21de0afc0f283ab006a3fb4756809ca25f3d948975157a17a1cd459090e7130638542345175a1be1d1c2d288a7103e13843ab85b311060ce404e4ead86722d9c44181790b660e143ab8efb09c1416e7cb85971cca2b6a7f6d12501da2944560892518be33dc20590ef057e3a9c4868d0b0a163ecc11589e707be33347d38f1119e23fb48308ea915360dd404e8339110616cc3ab863909c215ac2318f2300aa416c7078ea7121a33dc2059125013a0ce444185b30eae13842b58f2300aa1cd47d383df13ce08ac54d8ead1d4e243467b840b224a027419c88830b661d5c270856b1e4601548c3914f1fce118c77d90ef057e18e4115873501da2944560892518be32dc7d38ccd07be279c5e880c91fda2a6c4c4868f0ae2069c0448ea906ea4184685850b1f663c44678917522ae16948a69061215a0e1467b80ed14a22b044928c5f08163aa454583750c1a2a6c830911b21de0afc1158f1119e243d43d68ea51f9e0f9c15a914922693a96752913f0abe32cc7598b4d05213a9675285950dde45dc64f855f19663acc5a68290a2ef38846708d491e3232e488687a90c763f844268c55126e039c8bb89cea2af11a45a385bd22ad3ab64b28ecd21da3ab4234505b93062c8482c9055209204c476684691726259408c91750e36319c49485bd1fca1eb430d8bcf14660d540018e0d215741242348f6520aa3b344b283731d66393485550459512393485551759f9e0f9c15a914903793ff61f48ca51c7d45de6be8d671a5e1acc68e8c2b15c208c46aa864d0add44fe4c88e211eca1e9c56c8c9f221a1ea424c863b0c9e3f8462a913f126e273c6e684dd22ee42946e18ffc9fdb33dc20587470b4a118c2b584e10eae16cc441833901393bde8768ecd12ca33c454d89890d1e15c40d38089168e16f47688fe50b361eb4585861b179e2cf431b83e90abe1ca464f82cb1dee39ec2cb8fec9def388428a8a35045140767b2890d00aa142c7d989831c4238541b9847319660fa42af8729193e40748868ef70f513a9e4f38ea712ca44941ef8ce11e22352467b91751a72350c4c88ea50dde41146bb8d790f2e0ae4390918d0e8e1694231918b09c21d5c2d9888306720272822cecd17fe08ac6788cbb208a37646ed90df0f5a308c54d8747111a16941d984630eba044404482bf034e07942b883ab0d1e00d44c4873522f62d9c04e504593223a94377822b1d9a41547d38cf7081643bc15f81e5075600d482280ed14a22b044928c5f19c233dc82d87210c9637048a784e10eae16cc441909ca08b2a6c8228a9b19ee102c87782bf1d9a2ffc87687351e0606fc3e2846b12d6280c2758641076611444468549127e3a8c2ee8c4505ea44cc76e504588d2027419c8b67110616cc3ab84e11df60e140bc8b21208a260a8bac9e71d4e25947668bff0456) (q (ReplayFast.packedGroup 6 0xe12750c8971d42170a8a1d02f0709331e66391431d25331e6d783849fef08ac6d38ed1a03a16f47684e938456369c82c4ec79d8e3a4a8c3cd791b02461a822cef1208a1bd2778cef11fee331c65c8eba9de333047698c229d77318c76a4ed39da63aec0908b3908ed3aee75d8a8d149e048275dc00116c611da769ced31d7600043bd84769d772a3422381209da704840ef8476a06b3f7c1b84ecba05e0bd46d88daf108631145958ecb184540ee6d5901d1da216f411551019eae0e743214eb99fae2f328c5cfbd0f51403e7138e23201d3b6e4cb8b4b007139367138e251f8a1b32771cfcb1c52388c0cc8f9f142144764db8767217942c62d290b1223a2b8a85ecfb71eca3eac85e8a7ea17f387c7d5801915ea1ebc1cd806aa23f1f142354ed99b0235fc6bd8ed89feb3ee45934ec99d920d9a75acdc51b8e1d227f2cfb1062943e67a781531a6e0b227ffcdab070a1ba447f8fb104563ffc87c8b2908d1381e703822b0b7a3f943d68cf106cd3fe61158dd90b7a3fe47f28eb4a11b04c48464ea99fbe3ccc7948c689ba73f245498dd29dbf372c72f8e1f105e08b420d90a5a1860952757c9231ee62f3a8c6cfb300c13706622873ca0e338347088a9b20e203b45288ac1124a317c4fb8b891b824634776822b037e1f14235896b140613ac0f48bdb1d5e33dc67f8d01214a3b7c75485c3030616f47fa911f070a1a1440f90bf09c23b8c3ab85b3110624e40bc8e4d0e6a369c6d489890c02308c34787d30ae2069c044875d168e0ecc2348e970dea311439e83df10493abe83880ed14a22b044928c5f1b82361c757864b06520ee45718edb0b4a118c8c584e10eae16cc4418339013937066c08dc09d5f41c40768a511582249462f8e77231a3abc2058c1b1d721a12828cbe911e634ba8cbc08309ca318c7f14e9b9622181c1dd852f061e27fc16480851a2234246814ee98e3a181a757d07101da2944560892518be27dc5c48ae31cea0f2485285c3191630244638eaea0e32a6c14c873513121a3c2b881a701121d7411583b3211e383c7068e131c2234c473b8d8720e23ffc774898308d2170c75090a51d36102c57191971b56318c1c286e911fe41441ef8824a32f465c88082990e6a40ec0c1903516563b2c6118fff08d23d0c68d8f4f20b23b5447f82f51da6016c3748c45104a20141c286f51d76197471d86c1018e21641f88b891de2231c4a689cf04e23594042860317d223cc6ff860107be318c76a903b03063b4c4128e93155614244ca82ab16153ba654d82990e6a26243478571034e02243ae8e7707663ba47068fff08d238446d58c63070a1ba447f905107be2092774d0591dd223fc205805b0dd220141c2865d0d82031c42c83f11fea2e2277bc9f718bd3a464928ac0a093346c1674ebb8a163a5a860d0c1079142160768925210939367748a9b07661d7404481a70ae21a3c4c4873502f20e1285fc81f09c21d5c2d98883127239dc662838502f208ac39a905911fe1ba40768a511582249462f8c1b08163ba485f8a9aa1573f147128e27076942966bd8d7f1d3542b67db90aca01f397c8074dff99aa3364697504599ea3a5c0ab892918ce1c6c08c8b9302622a6a769c05f0c46071c76584c918453bb63a385a508c6044415f81e5075600d43be8ae913a224e41c288831dda16cc3428757103e138280ec13b0b362aac5858cb71d2543b66a98ed99db243267618fee9d43432475050558dd20bb2775c5c31a96353c6bd8d7f1dd63a6c3fc837501ce3d5c11f50bf93120ecc88dc68f21cb43943ae4e578a7224dc5218e569d2f114449f83669d5319ac7648366a0c3359424e8140a1e738847de8a76a25f389c7118e650f9e277a7f8cd811dd63fc41e4506d85321cd274fcdab20b208aa772ce211f7a06345c64ee79bba376c6ec8451206a3b9c59583671d9624fc7728c229fcf022c7958a3a9d2b39dc73983291d2a3f9c74f50bb826242ea873d08f1535455e2f284889c0f3b2433585bd045542f68048a88a15b287c7594eab9a923ef469b8f470b5a3aaa8bdc5791eea2e6a802cfbd1e9e401289accd318160b1a756cfdb1cbe0d6c05d8c4ca2eb3f6c72f835b178e3132802caad1e8a1c5a7f6cf651512402476b5123a2460a22753cea7121a342c2858fb3045644944f383df199a3e9c7888cf719763fb46bb8d79200a376c86f8c230e8e169423191750222015415f8ead1af2437c3a385a508c635dc67b8375231613843ab85b311060ce404e4ead9d5a3f3c0f283ab006a2a6c6ed8dd9226a0ecc3ae8089034e15c434789890e6a027419c8b67110645ec2d989650c720ad485651359f9e33c43d68ee7111a0bd45ff902f1d9a0e144b29135056a4262756cead21be1d1c2d2846302220afc0f283ab006a22ec85e809d06722d9c44181790b660e147038756a17b35e473c83c91aee39dc49b8fe706520ee42588a9b19e237643d690df217a38b47158ddd1bb6352439a91571642439c4c4898308d21a3c04e85710672069c44180890b661d743ab83b309c23b9c446881f05ea2ffc3428ed51d9a447c83689650ff2253489790f30abe0b2c4314eada31613843ab85b311060ce404e50059fda3a9c4868d0b0a163ecc115912501da2944560892518be279c1ef8fa719ee33c465b840b21de0afc0f283ab006a401402a809d0672) (ReplayFast.packedGroup 6 0x4b664878400a5af243c27e52d5921e04ca969c90f0a1d4b464878068a59f243c50252cd8e3a208c6aa4f358e3a124479a52cb8e3a0b4a964c71d18a54b1e38e87b4a58b1c7407452c38e3a027a960c71d08294afe38e80d0a57b1c7417252bb8e3a2a8273dc1a5141e39ea8afc1a522bd382e0d285c51c154ae60d28816a56f069465852b5834a2cea959c1a50f014ac62f2880302e938fe2f282531c7d4abe2f281651c1533162f28bb719893d7e2f289591ebd4ab62f28752a557179453652a98bca014a953c5e5083d4a962f2854ca54711c42438e3ea54311c43e88cc4a53f11c40858f5ea53b11c4189529b88e229a294cc47112f54a5e2388336a52b045c0da8d2e9a07045c5188d02a2bb045c1f5915ca527045c6125291822e20b2947c11705814a3608b898a9b072f5454a8d82a5172f5458e8d2ea5132f5417d528797aa209a942cbd507f1377e34e86831bbd4a0e34e850719894a0634e821f1ebd49fe34e8c1ea4fb1a744e0527b8d3a2da293cc69d18a1422624d802d211149de24d87291cf549d624d85cf02e946de24d841d236d49ce24d895f1bbd49c624d8993198949be24d8266a4db126c104526b8936049a934c49b10fd499e24d85fca4cb126c29f52638ffa0c3c68152618ffa114a92fc7fd160949763fe8800a4b71ff432f52598ffa25c292bc72d08fe360a92ac72d003e3cd2833c72d05c6419a929c72d16064572928c72d1091493e3968baaa49b25941a183d2a49725942a485dca49325945ff8ecc9b83308c41284c9038d407661188251b824072923c9c7163639ea922c9c7002e38fa7c0c9c717623e02921c9c70db6382a920c9c706ba377a91fc9c710363d7a91ec9c7143948ee4e38222a473271c41e5139866244e291bccb5227148d65099066a46706e483352319176419a917c1291b0548b61238d82a4571a6c6c152298ade3552913c4031e69489616f8d2ea44713d469752218c1a34ba90fc19b22b948762f9915ca43727cc8ae52198e12457290bc72122b9485659b8d02a427077468152118c6a340a907c26d211148362d49088a4172aec8445209836639ea903c4051cf548163088e7aa40703ac0ba520195b2382a8ffcc4f236d47f603691b6a3f7089c6ef51f98f4e377a8fbcb871bbd47d60538cc4a3e71e7c7af51f194c230228f7c269171147b652880eca3d7055c22851e98a92060a767cc671d9d3f2e3118fcaa3cf2cac7e5c5091d8d42fe7ed90bea0573eac81551359f6e44d276dcfd51db540967d59024a2033f7c8804ead9c263ab2830cfdb20c145867ea9160a12b3f1484a50999f9642628f2cfcf0211478e7e7855ca3c33f6c62651df9fb623128eecfdb1095476e7ed84d2a3b33f8415851d79faa021a8eacfd50865474e7e285bea3a33f144dd51cf9f6622528e6cfab0d19472e7d58b90a3933eac3d751c79f5629fa8e2cce70c3d470e78b8960a3833cdc07a51bf9f8e31aa8decfd7075146ee7d984caa3733f3c3a551b79a0a289a8dacfb3008d46ce7dc8aeaa3633ee437551af9fbe190a8d6cfcb0c2546ae7ef8972a0f33f2c0db51939f96101a8cdcfd510c546a67ea8a36a34b3ec428d501b9f6203128d1cfd50c7d45a67ea8c649d133f3435c4f699f621faa662ccc50b3146867ef8c68a34f3ee40e24e619fbe1eda86acfdf023d38067e7879ca33f3f5464051919f620f1274ecfd504f544467ea86c6a16f3f542524f079f9608fa8b8cfdf086d392e7ef8868a32b3ce452f51859f8a153a868cfdb028144867ed86b2a33b3f8426b50879fc201ca862cfe1119d42a67ea8886a0ff3f5401c4ef99fb6266a68fcd5714f13bbe7d58b40a273361c4e6505f9f8a1e32762cfc516e943767e28948a2cf3d9c05050419fb601aa729cfa70ce53b067d5822ca113361c63950939e9e424a84dcd050c363e3429081e70df6426c513908908c9462e710918aa1f33ef487c4ee59c363b928aecd4905713bae7e58eeaa0933edc82451999f1a4662831cfbd20c53ace7db8eb29dc33ef477050fb9f9643ea8bdcfdf22f5444e7d88eae9ec737347b150679ea2419a7f3cfdf1fcd41967ed9064a03f388480f50ad9c2e42b2837cf8d2135453e8c3914e9da73b4c272514b9c423e348c550819fb6106a89acd1b1e9244d28a9c5e71f56389c71187f32055443e0de8b3f1581416e6c28e271c4640a482d910f0a9940862f2875ea26f3ec43d78019091211c42f286370e322f3c6f68a36a1273ef4042831f0e2d3b767eb89ae9dc73d847714e979d961bd474b83b3045544567dc89d49dcf387c4178dcb1dad3ade7dc85d4a28742ec47f8a9b05321ba439a91431d6e262417a81830d1e3b9c2b89115045540ce7b28fb705e640ca88dce5f15e540068008a869d6f2a6c75b8989223626e2899cc9f1d4711c449d504f958e34dc802508b8c2e2b0446f8924997b3f140ad501d8fa60e442cd901d197a32e4845501da09e4072863c96b140613ac8635149806a0eac74ac1e521630afc877d0ef0222118c85883b91d2a16948a48746a11f423c54d509d88c615aa85dca9b21763fe28bbc859227f031c781c6c121cf19744028e939d2613fc8734eed837e37fe6ff8eed1db23c0a8a4ced9081537fe86f8eec9d27016c47f84c11d25416682c88ff0dd236c41c24ed1845636a47685059845636a482c4e939d3e)))) (q (q (ReplayFast.packedGroup 6 0x4fb676c8746a7d735046a293d71d7d4fa640a86bb24614f9e7c98ceea7cb1fcc8e353e38c764c0a9f0cb4d19dd4f7e71c914ca7bb268c86053db99ee33f483a8ec8a7b312a498553d79bfe4592742ce851d1e4752768cdd924ed3fde81d8ff71da248fa9ead0d520fa42029e9d2e924922eec76453d19c261e9482053cf9c261e948f053cd949609c486453cb85e62ca49258daca7933a4c748881f221613848a190a721994f1e83a8ec8a19f4ba476450b1a162094486753c5908207cc5948f911c1a4f0421793c4a763331c8a2904527624e7482c90571d764f1c82390b8a78f4ba48928ec8a78b3acc7b584732787436488a53c19c1a1d9c7c88b2925f24efe89e8fe4a77b4bac76653b3a7663aca9ddd14720954ee615a93b7a21e3a4a9dac7c9216d4ece9388472a7633fec82390b925d14ebe8069345015e41429d6d2eb20994eae6b39220a7534b8482653a1a5d64e829d3ce0d274b3e4c82e53a3a2124ba46788ec8a7433b349cc9248a73f38447c99032a73b32ec65f939b98c64bca9ccccf120e945de77b91771d2247b48a1539795c24cda9cacf5d266d4e4e24e92309e0b192c78253919aa64b7c851538f9fd635f47f7538da29a4b729c5d04721714e268f6937ca70f30cc32592931fd6434c0178f5324694e16031900ca2574284765936f190e33dc97351f1a0964d769ae8d811afe35ec8f891471ce239d48955383a5d633dc7664fa59f4a026c3569078a70335446a58d670c554dfe67b92e91d914df614c91450e6a4dee8758e96a6e74dcc7f9537999ee3b249b78cfd25c2413476590a120ea4dde39a90eaa6eb4394850936ca6d335fc6bd901da1a6458c9b9ce6f1fdd4dc69b78cff19fa33dc9b8937319fe33dc6ea82a90df640746ff936920994dce1a692e1209a36b29b8d36f19fa33dc9b8936f190e33fc67b8dd5031a4b9c80e4dada03a36b44128843038d36b66d48dad1da94dc69708ecca6df447c863536d8e6a45929b5d2e124954da687592eaa6cf16ec30d91c71dfe3f929b2cf8b25f14d8e7c58e0d064e0c649b0d2f9200643ca74bccf71d2d4d7e975904c9fc7340467f8ed3058e3f8a9aecd7f1af6192c870535ba6b633fc67e8cf725d641d46eb8dd51d76413482b535b99ee3b2289bcfd515ee44da7e5c0830c022c2c61188250686277445e8fca9fc7318c0418fe29e03385c7d88f009fdb385c7db8feca1eb3edc7c590f4a05b3eac7db902ca3cf020c3008b0b184613248f3535981061804585882500be3f2a9abcf4f1f7a12a438b516b9fb6384c8b550139f56397c80950399cba384c81c4d1f9e36243c0088d1ea6ab347448787b318554d4e78d871d1942347a9a8cf1d0e3a234442751199b0a06945f59118a69f3c7408b8aff109d4d3668e8117046230aa9a5cf1d17aa1c1442753499a3a2f545ca8c2aa68f3c743fe8075109d4d1668e87fd0ae630aa9a1cf1b0e5a22ac68f53419e3a1cb426c884ea67f3474396896d18554cf66c289c70b8e44628cace67138e224c8ca533b9cda271c4a88100a6733c6c1268d1ea66f3c6c11c8d1ea66b3c74159884ea66734741b68c2aa38733a45c591c2a66336141de9118a65f361406e9118a65b36143fd91189d5f0aa47d889090c363aba880cf4d220145d65038e1322e94cae6e78faf07954ca67348fdd0ec945ce7349172a64f3f047128200a64b38947e08b5ea6473f642fa4cd39a363edc66950379a8a3ef481b53219fa638b407b4cd799ae3ea43bf531f9f821b9298ecfbf153943a66a890e8a31f35448c7531b9a963f4453153199a963f4410c53179f820a4a98acd711fba19b2989cfd11c561cea675cfaf19d60e0a988cf4f1f7a238a987cf4f1f7a0212986cf4f1f7a139a985cf4f1f7a0b22984cf4f1f7a1c5a983cdcf1f5e1742982cfb502b14c0e7de8e210d114c067de8e2117194bfe7dd82c2a5fb3f6424b52fb9fa638b43c252f99eca3edc54450739f6e41ca97bcf651f6e2e7282ecfb71eca417297acfb71eca0dca677cfb71eca1a52818ce1f1f5640c27e1ce271f8638c44ae4fc99f9233bc6184f639e2e11c41758f62a5e7020c3008b0b1086479a978cf17138e23f47b14f0999de3c227cccfbf1c463e62763cc6316162ee476352ef9a660c4449051679aae17943999166a5db355c23882e922cd3bb654d824f1dda1f14458508d95364234127511f95363bb488f50f188d243c427586409d9f11a476781190e3541d611590750f594426884822aa18f431c11552eb84560ecc22852e9845616f433552e786ce25943c485dc9d9b0d9c4b2893f1d994b961b387890305441688283c8a1ff12ec02a899f14e9427625d840b21fe4272971c4bb00aa43fc45350b3a16612ea851d0a3097544fe2058617227e306c03e4f2388160154791856aa11f102c2d2909ca217442c2055177a2ee0fc420550e7837a0b9c8738b3f02993c0e78183170379427e0de90b1213d3a5674a87ed05cd45261c2809d22922d9c0bc5055870a260c82a908ea1430e148508178a5c301043d6512ba25614e2869d0d301cd43be877870f0c2d44c646f86169d2702748988e929bd32b8c6f482909d332b8c4e78e990df9412e8258ae2a5bf2cc4148514da29a0a4296ec0550b4a229a8bec055156a29d26ffcdff22f935564878c211aa934be487872b1a5d4b6e48789331985) (q (ReplayFast.packedGroup 6 0x512c87f91471f9e3a7c7658e9725d64eb4a1c91e91bb237946f08de728123374a1194391bb23beca2592eb23d2502476593ad1d2e43fc7e78e9f11de502c6a38d39201a3c0ca168f0b24961bec75294510531508e3258ea11b3a45e48858e9123da0a6475286fb13ca492c8be8f0b18e202e4a11913f21a63f4477a8f8f24a6246c630917f281634c46a39303084642d2a28c4e1214e4332781cdd91df6138474f8ecb1c7a38a47118f0322f24e346ce8e9913ca2bdc72f8ea524960a64a22945523da3f444a98ff3221e3e8c59994509e07376474f8ecb1c7a38a4711910b1d2247b414c8ea50df62794925917d288a51546ce8e991fa2254c7f98e5f1e063e8c0eb9451a1f6450499850ffa7fe3a7c7658e3b1c6e36046a99391283a453486f8d9d22163a8474888ef23da0a6439a916521ca4bac9d6943923d25024a058d431a723a9480686fb24963c2c4f2942d21fd502e66e8cf519e636c46d58eef225a502aa25d44b1db2437ca28941d22163a448f682990e6a4deaa28d44b1b3a437c71e910528a23b0c7f7944f21ca459439a90770531507e6b39096a8b334dc0a9930ca0ef3bec27090a72199504e76c90df1b3a38f47f991051d863fbca2790e522ca1cd414c91ed1d22442c88f8ea118663bec2708fcf1e8a424c6a28d3d1d3243c47329117271a051c05c910f21821f3c7c99412a22f36c46d78e271c46179c81492a523ed513e6ce8ea11866437c77d84e11f9e3b2c7148e23275a50e4a1d8f0b0bce0634a278f452126348c69b8d45242e403474c8fd112a6372c606882f28364e3407d8f03228243eaa27d0a71d3e3a948668298a8a338f4a258d9d220a3a8486f8ed91aee3fbca2b94511df63a847e78e9f1d96389c711944f21ca4eb4a1c943b28aa37842f38de7031a37fc752829923da3a446e5882f1cbe50dc579938d101a31c488b9076a8a33a64a288d6521ca3a7c7658e3b1c6e4eb4a1c85e7031a37fc752829923da3a44a1b938d02064e4c7ac9388a8a3447c8638efb09c23f3c7658e3d1b6236bc8b293d70e6a06341a68215053247eca1791ed256e3a44885938d028e31c405c910f226243047cf8ad11f1e1f8c81a50779dea44c2a27cefb09c2429c8b28735219a0a62a2bce3d1b3a44146bb8fef223e3a8486f8ed91f9e3b2ca2b8d251a6234dc6a28d3d201a3a644178e5f289e51549d690f128a641dc9f4544fa23e431c7508ecb1c7a50ec87290f122ca1cd414c91ed1d22442c83b93e9289d515e6ce911f218e321c7508c331d96515c7e89451261e4c347958f291e8a48c46968d6d242e403482692e7158e0aa497054579c7a36748828ea11866437ca2b94591df61384a0f545985321cd48b290e528763d1498793cd105e3a62a2bce3d1b3a44146bb8fef223e431c7508c3321be3bec2708fcf1d9636c47148daf1c46515ca2c8efb09c23a8461986bb261e3d14a1d90e522ca1cd4a0f8298a8b34e343c885e7287249cca1790e5096a13a47a2916521f64c3c39a8fe10532475c8f6829f1d22443c5239130a8af437c76c910b1d2247b414c873526f551563cb9444a8a736c46d790e522ca1cd414c91ed1d22442c9c685e722ea430c8fd5077a20a35dc7f78f391ea643044d18f9304e64f52a28ce3d1b3a44146bb8fef223e431c75090df1db23b2c7f086bb279a3a64a288db11b5e41dc87291650e6a0a648f68e9122164e342f391f720f645d283bce1f1d96389c71193ad1e16485c6738ce506b620bc72f8af320ee4782a28d43b21ca459439a829923da3a44885944fa71a51363c885e7285d50ee76592eb28720aa4925544ba2f2207c27090a7289650ec715944d22f2207c27090a71d3e442c866937ca89b3a448f68e9f26fa45e49e4544ba2fa179c9bc93c8a893155ca23cf5b246151167858ce5242d510e6b69230a8432be460582c6a2573ca490b5441a61e34f48b28ebea87745e440f84e1214e3f3c7148e2328760a648f68e91288237646f082a91bce442c895814718e23c0ca109130a88345e440f84e1214e4de49e4543f9cee39cca1ed431220950ee8bc8735286e3a448f691791d3e4df49e45431a8623fcaa1ccecb286a3fea9bdce9f286e3a448f6937d279150dea1b8dd926f6442aa1bcecb1ff645948729435a0ea33c49d65433a2c6434ca18cd771fdd50be64392e7249633c497051359a6a44d2a16cce5181a485aa15cd37158e4c32a14c6bb0886509e7f78feaa84b359c89054239d3e4df48a18fcf1c52388c0a38c711e0644fca10d0fb1dea445c25a541fa14e4332a0ece3b1c6e5012a0dce271c46397c4ef5419835e3ba4a0a89ff261d505e5e093aea82b192c35d844321c1504e7f990c1122e3e6c1399411a67a1a4c86a540fa2f238ec71b86bb088643b48a690b2a10b421414c540da1ca4baaa05ccd123cd50266d8902f1b564d666e08cbb197e33049ac54079aa6453487f54059aa64e268a690b2a71b38ec9c6506da3da41b48b24f039df6138474f8f03221e4e2488554039192479aa00cd3902f63bba9c8d3ff1c7638dc9c8517da7fe38ec96f917ca7ff3a7c77b91771d224e229fece291c463e8c8d653fba3de38ec6f453f9a14e43329fbc32719dd4fd677690e526b54fce6eb8dd5247d4fc671990b2a7df4dbc6438cff19fa33dc76692e11bae375475d92e720ad461e8c38ec30e8d) (ReplayFast.packedGroup 6 0x3a766a68d4b1d3950de74f8dff1d4a0a648f694371d213b6676c945722c9513e765917921be3674750944f28d633cc67a94711f8e51b4a3a940928de379c6f1947713ca1bec9c68be310d63a64a3c8efb09c238f47128e2723da45b48e89473212a24ac5a48f132186443c75687cf248d51e614c873522ca43949759403249551de6f18de728ea3f1c8bc90df1df613846ce8ea108ea507477a8e9f1d9638f47128e271d4a4f5c14c90e523da4baca3b8cf519e63b2c57b9403249551de9c68be310d645b474c91d10f4a384c72f947312562d247998f291e263c2c80590c3221e492c82091e11dc63f5c7f091af218151bea358cf122f2437c77d84e1214e3b2c7fd907521ca459439a90cd053151d68bc90df1df61384a0687350532429c86654739cbe38947138e23212a47447e8892b242e408c6738af2a8db51c47e3946b289e45e486f8efb09c23674750941d26f23b2c71e8db11b5e51b4a048b4b02be07c49c68e9928e627945bc84af23ee47eca17907b288a51547e889531fe640e472e91191f46439aa39d44f22f2437c77d84e1214e3a7c75290cd053151b667891791b3a3a849bc8c8723d250349708dff13ca1bec9c6924d19a33c2ca165471a8d633d4679944f22f2367475088ef28e2337466891791b3a3a845cf88ef21be3bec270941d223e38f48828ef526f2321c765946d1bca51cca168c0d1e263c2c8548d971fc23fbc761849d18ea3a6486094750df638747c7924d24964c0ca0592eb001e34fc83d90f104e6397ca3754759d3e3b2c81d8dff1d4a4f5ca06829921ca502c8f692eb1a6234fc887924b1d7e3b8c1398e5f06b62b7483d91daa8e751b48bc90df1df613848538e9f271a279475290cd053133468068d391dde44b466882c6a8e345e486f8efb09c2429ca04940d0e6a433414c546f86b6476aa36ccf122f2437c77d84e1214e3b2c7fd907521ca459439a90cd053151ae76593ad22f243948b287350532437c77d84e1214e43328acd3031fc24342899d1332361500e6d88dab280541de13993f6a10b4f5c872544fa2f236747508c331c7a5074882944f271a503c842945922565024a06873528b60a62842d17921be3bec27090a71d964eb487291650e6a433414c545ba2f2437c77d84e1214e4332a2cc103181a3b0c80694591fdd513ea27917921be3bec27090a7283a2bdca2d946125d643948b28735219a0a62a2dcecb28b64eb287fd179283a518497590e522ca1cd414c90df1df6138485390cca8b745e487291650e6a516c14c544fa2f2437c77d84e1214e3b2c7fd944f19e241d487291650e6a433414c544ba3ba410c9fb544f9d964eb487291650e6a0a64a279178a8cb3d1c849930f1fde00bc7614ef59d3e3bd467b9465289643fc842943921ca41dc87f881f09c2456283bc2990e6a4592842cdd9031a421287fd17921be43fc87291650e6a41dc14c50ffa8ca512c8bc90df1df613848538e9f2872063475290cd0531512ea2590ff1de9504e885916528af3a448178734a1ff33dc9e45085a2164214752502fa3da0a62a25d17921be3bec27090a7289645e486f902f21ca459439a90ff053140be8bc90df1df6138485394651d3e50e44f28ea5219a0a62a25d38d289643948b28735219a0a62a25d44b01e2437c77d84e1214e367475094651dea33cc74f8ecb1b6240bc975943923d2370466e92171e16492c37d8ea5219a0a62a32d4651dea507467b93c8a8cb3bd467b93c928ca45e486f9457282650ec87291650e6a41dc14c544da6f2513476554659dea33dca3293c8a81b47a48b2940ca8d3430c8f054659dea512c8bc90df1b3a3bec75084e1214e51949c6820501e244aca0491e925d643948b2873528cf433414c512b9866350c66e912b261d51968bc8ef528ca45e486f8efb09c2429c866546585321cd48b290e525d650e457b9460a8c73f4435692171e26443aa30cd9d1d4230cc71e910519e63b2c6d8902f23d2492c6e08f0b1e8a350c66e9217261e424c6c690c8a0db203480b91d09e07408c4724ef59d964eb48728ef51e0645e440f84e1214e43329c8d391283a3b64748906c9e073b2c9d690e521be459477d873509c20a6485390cca1ff3bec27090a721995176525942384e2509aa25d44b2846517487f945d19e24de48f492eb25c243946ec91651df61cd42708299214e433287fccf71c7a4ffc9fd90ff228e3b2ca048d4319ba502c477885b11c231847508f03250e367487292eb287251849258af722fa5054987930d1e52494c0818c0d224e054c8065461a50e33dc7858f4524a64c3c8498d8d1b05517e9e6930ea8bb3b2c9d690e528ba517c8bc90df1df6138485390cca8bf207c27090a72199517614c873522c93b6676c90df2215516e86f8efb09c2429c866544fa1be3bec27090a721994de688f90c6a847508c87293791deb0a6439a9164a6f338f49ff93fb289643fc8a3942321ca3c0c5cf8fcf1d9647b4748937922f2437c77d84e1214e43329bcc81f286e4f242708dff1a9a33dc6a58ed926de429c64393791bca37846f386fb13ca4b9c8be8c71017241fc89893691fc23bd47c7891b22fe383c981540393ce500a9bdc7a523a544fe32b849d157e4072a28c8d921a13c0e9ff93fb1d424d746ce916522f21cd414c91ed1d22442c7398e771e09508e71e93ff27f6))) (q (ReplayFast.packedGroup 6 0x466c2ed8e7b1f464462a54d4a90c093c0e7138e231e063ac2a5dd17928fa437c77d84e1214e367475088ef1f8e5294a068735219a0a62855d17929363a64a3e90df1df613848538d9d1d4223bc855940d0e6a433414c549ba71a51aca4d91791b3a3a84a3e94bb201a513c8ad938d140e397c86f8efb09c251ac74f8ecb207638f481c915b271a281c72f947d22f2437ca358e3d056a500c97590e51c26518487f947ca8c34f5ca4683db29623ab49035039a21e47b414c8735281a4594a0490e525d650e470990391a86518281ccea5291a079c1a3860507b640e49808ead2102528c0078c9f240e34fc9538efd0b2e4cbca388ebf283647547ba8f7f249637e46f68def1fca15ec18154bba2b64e34503917921be51ac74f8e3d1c4e388ca5d8e13293652f4a5d8e1322b63f3c9c68a071cbe51f48bc8d9d1d4211d46198e3d283a441486f8efb28d640ec85c8db11b5e3a44a5c83471286408c93d8ddf291a430c472917523c242047f78e7b13422adc7eb859723aa44642d58ded1e723dd47b68f9b226244548609465101e37fca5a9170a97b47b414c8735281a4594a0490e51a724baca308ea5291a0d1c1ed8eb11d5a523aa5dd15b271a51aca4d9487a2f23674750947d289e4e3447790df1df61384765948728fa4e348bc90df1df6138485382b528064bac87291650e6a433414c5487a21e47b414c8735281a4594a5290e504ca4ee497594452495500e67a8cf31d9647a492594032811519669b9464a2b74e34503947d22f2456c8918e92a2b74e34503947d1c7a50748bc8d9d220a51ac7138e2322b6281c8bc90df1c7a250c81190c311ca45d4a43515b9d6252e42cb91ed1fe60a646bb87351fde45948ba90e520f650e438c915aa973281c72f90df1df613846ce8ea11c4e388c7588af319ce518aa4ed49d2295448e6ce8ea1289e339486f8efb09c251ac7148e2328c6448c88754b7873e0c14a1854a1a9424412a5acf4120d1522ea45924aa9673b0c98681531fdd52c602794af9f464cbaa56d17921be3bec27090a71d3e3a948668298a247468c89190faa957468c88c8b0ea953383ca465461a8fa4e348bc8d9d1d4230cc71e941d220a5194a459460a94f2c3c72e8f9b223142aea0481f12949528e6ce8ea111de437c77d84e12812528c0af916d1d2540e61ed81eb22f2437c71e87a5207242ac5779206a89f3394a2754a5a81234e4a51d40b281152865998bc72861527e7f091791b3a3a846198e3d283a441469b9465261a43040a9839f1fdd527681e91a8a937372c4b78e1f22f2437c71e949b0fe6454c8e588af04aa401c93b549ba2f2437c71e8db11b5e389c71191f71bbe4a9483d902922ea481a803d0c322e95266a4c87f303ce401c8e55499a2f2437c6d88daf23ee47ec8ab90152396169c9805007a00e4c0289bc96f1c3e3eac3f99136a1db359c8bc8d9d1d422a2c71d8e371a7645348598ae11eaa4cdc8908ef914e2137491890eca92f2b849c4536b90f648c2a48d1791b3a3a846198e3d283a44149bc8ecb28be52449b55135a2f2367475081af1c7638dc88b9134a92b401c8c554939d1646a2a48d3cd28554dee70f937b019e07ac80891caa8fb51f48bc90df1df6138485391650e6a433414c5485a90a4412a47c597240d52368bc90df1b6236bc8bf8ddf03ce4c02a45c3e7218152268bc90df1df6138485390cca90f468c2cb8e7aa90b14543199430a8bf3514a2f54838ee621ec864515b8bb646a26f1cd4528c9445e2e69388a8fb43949d68eca9e073c0c8d1543b9f16462a77ac2991d49514e0818d65246151be7e38eb0a8d751aca378cf7279151ae8bc90df1df61384853946b22ca1cd48668298a8d750748bc946b28a63a6471e8d9d220a3a846198ef5201a34eca1d945f21be3bec27090a71d3e4394a1c818d1d4a433414c544d8cae1274864545f9e8a517aa1dd45322f23a6477a900d1a7636747508c331c7a5074882946f28d650eca26947d21ca4e349eb940f1dc251649868f2b1e52054c90b8fef1a5a4e4c7614ef5a2f236747508e3d283a437ca37946b1dea3c2ca2a942d1fe6445c9c64ef59dea43948bc8d9d1d4230cca298e9928de51aca26947d271a4f5ca168f291dc13bd68bc8d9d1d4251bca3594392876179c785942d2719514ea37945319ee4f22a29d46f28d636c46d7917921be367475094531dea3c2ca16911b068e40446ef8de31f4e40c277ad45322f2437c77d84e11b3a3a845cf8c331c7a5074882946f28d63bd4a1d90e522ca1cd414c91ed28fa4f5ca079459215242dc7e3866f22da52049bd915b22355206619942d1e663ca498793111a4a3694a3fd3e9219151f69bc8ecb031a0d34a175453a2f23674a378cf119ee51ac7658ffb271a179c83a85e721ca4e4471e8db11b5e50fc8fd911728a639eaa3dc7971d8551ce84a876328e5425632b849d284d51ce8cf90a90f922054a1354798176075c2119432a8df3b2ca3793ad21ca207c27090a722ca1cd48668298a8ef50fca094de7a5d6492aa37cecb275a45e487291650e6a0a6486f8efb09c2429c866537b9c4a389c067937aa8eb34dc7a2930ea237372c7138e23105e446aa36cf11242d51c667a8cf32805513e7898953242d51aea35944f19ee4f22a35cecb275a4394a27881f09c2429c8b28735219a0a62a2bc5eb1de5) (q (ReplayFast.packedGroup 6 0x1cd414c91ed1d2245b43ad91d323a229cc7e983d1240e42dc89887cf16aa443a876cfc71cbe47843d290ed05321cd4a06940917c65292876d0a7219951668bc90df1df6138485394b3219a0a62a59d47d22f236747508c331c7a50748828e9f1d961cd47529165281e4394a599459275952ce8bc8d9d1d423a7c76587351d4a4594a0690e5281244ac9d654bba8fa45e46ce8ea1151638f4a0e91051c7638dca5d8e99289a34eca59946b21da3844814948d03d645e4a5d8e99283a51f471e8d9d220a51347508b9f21be36c46d78f8f231622a4920906d1f9e42a47e890391c9a3a4a836c1eb22f2507471e8d9d220a51348368e4d1d2552cea5990c0a07334ec8bc8d9d1d422a2c71e941d220a437c7f7920709ba3e6c8688d33265d40a68768e1122f2437c77d84e12912432c14c547ba2ae471aa52d16d1d2543b68bc94bb1d3234eca0e947d1c7a3674882944d1d422a2c71d8e3721da51aca52917929763a64a3d8dff1c1e52340f590df0e6a0a648f6941d28fa38f46ce9105289a3a845cf8db11b5e3e3c8c588a924823934903906d1f3639947e7932f1fa242a2876d4b32181393669d8d9d1d422a2c86f8efb09c23b0c8308fd911b245b45fe875b1c9941b600391791b3a3a845458e3d283a441486f8fef240e13747cd90651fae4352a3dcd3b28fa45e46ce8ea1151638f4a0e91052936054c0fd8fef20c23b0aa59d14d2166358c5709120a977435ca3594692975432663a8b5b21915226a0e91790e6a459487292eb28fa36747508c331c7a4414a35903b21723a7c7658ea51a6e503ca4d9475291212a479b8f291e864eb4a1c90691d7e492ca2c87f3064e287c90b8ce7217951a67098e5f105e446c8128943073651a2a5dd17921be3bec27090a7294a1cd48668298a94b45e46ce8ea111de3b2ca069165294a43949d6545f9fa241fa897cfa3225e1f3c952932ca95f3974a56cf9b2679518e8db8464a9174b1c2fb5123a6f645b2a43d17921be3bec27090a721995226a3e91791b3a3a846198d37281e4c3aa4fc8152461378e85390cca93751f48bc8d9d1d4230cca07930ca2b720546b68c7522b551f68bc8d9d1d4230cc4778e3d283a4414a358e271c464e34a3e949b290a528474c8de31c7a50748bc8d9d271a526ca428e9f293e3a94a4482989bc74034a5b90c11bc652649eb8dff1fe64394a06943928161fcc708902aa96f52dc882515b9ea648c2a4dd47d271a45e486f8efb09c23674750941d1d9638f4a4d8e9922b6521c806944f2246522c8bc8d9d1d42507471e88d3218252647f98fa320b5522e88791ed05321cd48b290e525d650e470891531fe65154a4c948aa247521c806917929363a64a3e8d9d1d4223bc89191791b3a3a84a3e9487201a513c672915b29363a649c68c3321be3bec270941d1c7a4414a359463221e234c8608de3295a383ca4694991fe63994a5754999ace1e5c9b5cf5326d5521e8ad917929363a649c68d9d1d4230cc71e941d220a51ac74f8ecb290e372c1fd8e112932517ca359487271a0fec6e58e11293245e4a4d8e991a7636747508c331c7a507488294bb21ca4f5c9e6947b296552eea359487271a0fec6e58e11293245e4a4d8e991a763674a0e8e3d2872454c7f9947b2959517e8f682990e6a3a948b2945f1bc6439486092eb07ce492aa43ce9322f24e34a3e949b1d32521ca5d906d21ca459439a829921be3bec27090a7219951ee8bc949b1d3235948ad947d271a36747508c3321be3bec2708e3d283a44146f193cd21824c3c4698f2b221e0d44918506d9b3a3a8447790df1df613847128e271c464baca1c91e92812529466e80d528c645b475881810eb641b2a43d15b22f2526c74c947d271a437c77d84e11c7a50746ce91051d4251ac7658e271c46513ca43947b295a386c87690c11f1e234c1f3918b221e003c8f692a5053240a439a8ff322ca51548728de6a1db38f4a0e91791b3a4414a4190eca2b74e348bc90df28d638f48ad8dcb07f640e49c6915b07f6372c8bc949b1d3236747508c331c7a507488290df28d636c471d8daf1c6e3c0c9c6915b07f645e4a4d8e9928fa38f4a0e8d9d220a3a84a358e9f1d9638a48f682990e6a459487292eb287251ec7528e1b22a63fcc6bb94551fde492c2ed949c9e073c0c708859729323fcc6bb8fef215650e48fb91fb1bbe43948ab92ad256e18149eb8ed72352378ca488a1f1d1643048de917aa073403471491ed05321cd48b290e5287238443f990ab22a6472c8ab9204a15738443f985db239646a48088604a8f7339469d8c33279a4c3c9868f2902a6485ca3d8feea2b745e4a4d8e9928fa367475088ef22b645e4a4d8e9928fa4e346ce8ea111de437c77d84e11c7a5074882946b1d3e42ac81c90ab22f2526c74c947d19e24e3486f8efb09c238f4a0e8d9d220a3a84a35937929763c0c7e894630d5a165c6968cdd221e3fcca048d771eb647a47f7923125d64b842ed93cd21ca46a4a5493d6a07347b414c8735281a4594a0494a521ca33747e380d528723c0c7e886ad0b2e485c7f98f331e26359491890e7279a060475294a92351456e8068e29224747b414c8735281a502ea048d4703e2502a714d1791b3a3a84a3e944f19ca4e3486f8efb09c251ac71e8db11c5236bc711912328c6443c59690fb0b9205b48058ddf11ca) (ReplayFast.packedGroup 6 0x3fcc73f9024a6f33f848bc8d9d1c7a5074a4490c1201a520474c94971f8e383c88f8ea126f2321c7138e2323d24b949758cf319e233d497081e726f63fcc7408eb1068e45fc83790f3249a3e2c89a90f0a6f73d4ca295481a20a075c05d9430a9370c6487954979c7638dca4b8d63229a42caa4bcd3b22f236747508a8b1c7638dca4b9120a7fb45e46ce8e3d283a52eca43948921823f84a3e8ea115162e7c88293ff27f6451c71d8e3727fa3a840eb94b328f14ff674c8d670ec6456c7618fef229a42cc5708f55272e41944ce8da120fd522688287e30e9a50c2a59d15b1fe5521ea43900d29663844a448299205f45e486f8efb09c2429c8665487a96651f48bc90df1df61384a358ecb290e3f1c3b18a250da63a646e586b5205e372ca5d8fe128fa45e46ce8ea121be3bec2708e3d283a50b4a278f331e2e48c47f98e81201e03ec8a093fd276d40be81793aca90f45e4a43949b22f250747658d9d1d4238f4882947d29763f84a439481275a43948b28735053247b4a598dcb209a437c77d84e128d6387c417937b22da517c3f991cb115e329c811900f1d023fcc93b915b27b9521e74f8ea5290e0a62a59d4b3290e0a62a4dd49b1d3152eea3e917921be3bec270946b297640346f18fc716961d8c51286d31d32516ca22940d0e6a521c14c5445a812372c8178dcb1c3a437c77d84e11b3a3a84a358ecb25d64eb4a1c94452496452c007915723962f64a52545ba2f252ec806947d1bc61d8c74c86d31f8e437c77d84e128d6516c6e5902f28fa51aca5d8de31f8e403436991790ec63a64a2d8dcb2246397c35a8d9d1d42437c77d84e11c7a507476593ad285a513c79993e91fe644bc8878e92a8b752cca2d8298a05f43948b2937b0e6a45b48175123a2f2437c77d84e11d3e3a9414c912323d9378e8bc90df1df613846f190e522ca1cd486582989bc738f4a0e91791b3a4414750947d297640346f190c122b63b0c7f78ff3219251a4a3f8e1b1b9651ac76592eb275a50e460694452496452c00788a922ae402c3f9902110ce472a6f1d46928fe386c6e5917921be51ac6d88daf1f1e462c00788a922ae49043f98fa7238d51fe8bc90df1df61384a3f90e522ca1cd46f18298a8ff45e4a0e8e3d1b3a4414a3e947f21824324a5d900d1d423a7c76593ad23a2520477a547fa9764034a3e917921be3bec2708e3d283a36748828ea11d3e3b2ca3f94bb28d2372c806947d22f236747508b9f21be3bec270941d1c7a4414a358ecb1cbe387c41790ed21ca45949eb937b0e6a503c14c948123da41348b6945f0fe6472c65382552046430c80791e11fa20d6ca05907ea1db3b2c97591791b3a3a84a5d900d28fa4eb460694452496513ca1c9469105e387c72f8dcb1faa437c77d84e11c7a5074882946b1d3e4dec3f991cb194e0954811900b247a430c8078ee323c24c4c887835b23da3fbc14c9021281e3a92a3fce99289a526c75293d7053243948f692eb275a50b4606944f288a3ccc887924b28a63e7c7718ff302da39943e79118a817263c7f7545f9b9651f48bc8d9d1d422e7c86f93791b6236bc8fb92e1254a0e2ca2f900ea8d352ec80691791b3a3a8447790df1df61384a348e99281643948b2873521960a62a05cecb25d64eb48f4940aa937359c8bc941d28fa38f46ce9105289a3a845458c331a8a526c98790d11e56368ca3f5469a976397c806947d22f2367475090df1df6138471e941d220a51ac7658e1328d252342e483db21da51aca348e132976397c806947d22f2437c77d84e1214e36747508b9f1c7a50748828f8f231622a464f8efd1b2e51a48bc90df1b5e36c4a0e8e1328d63e3c8c588a92482079c64f8efd291a0f6ca5d8e5f201a3bec27090a71b3a38f439f94af1fe6481c1ad91db1f4e515487291650e6a433414c5455a9764034a3e91791b3a3a84a358ecb25d64eb4a1694551e2e492c7f28f691bda06b49064d97a2d63fbc92394af1f4e3f446cb8fcf21ce43948b28735219a0a62873d47d22f23674750946b1d964bac9d6942d288a3c5c7b4924aa1db43048ad90c91d863fcc7f790ed1c7a50748bc8d9d220a3a84a3e94bb201a456c7618fef1fe6432472f90df1df6138476584350e7e4cbc7d190e723a543b68f087a523a64086806947d22f2437c77d84e11b3a3a84a1690e71e2e51663e793fca3a74eb487291650e6a378c14c50e7973e3034a27907f131e439aa34d4b3053247468bc90df1df6138485390cca9032e7c606948120fd52eea3e917921be3bec270946b21ae52ec7e391d128d2389474c87f722da3a4a712cdcb1c2245e486f8e3d1c4a389c0679025239639944579011240e405c53991d2a3a352eca3e917921be3bec27091d128d6435ca2c8e0f22f25074a3e94bb1b3a38f481090c1291a0d1c7e38e271c463ac47e883db220a43247508b9f21be3bec2708ecb1cbe43b475691e119ce481c3d287cf226245b4887866f157242da898d1ed05321cd48b2940d21ca50249d68be3242e3c4c87351d19d3221aca04940d0e6a432c14c50ed9c1e389c7118e5f15e60d1c4a1917f21864c044d091e0a043435ca2c8e0f29763f1ca3e91791b3a3a845cf90df1df6138471e941d220a51ac7128db11b5e389c7118f8f2316003c454917f254a41ec8108eb11fa249048768e99289a21ac3fb9409281a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x431e88f90c69def3bdc74891ed22ee4df69be9406998332fc65d8c6319824bca6f4ccc720b253faa96d2d7091954d68539535214e54b4a988ffb214e37a46058c6315f2253c7698fcb19f24db2a9ad24921421cd4a9a90a721421cd4a995535a0ea459487253bb9aa64eeaa99ccf122ca43949758eccaa6333d49bad37526bd54be82390a11d494db683a90e521424db2a96cef1129e503aa95c2990e6a4592971d2e325ba3dde719914ca97b34dc9bf90b91f0a3e4c8349369095252f2a52d01129493af60408ebc9fcb3ddc7f255299e7a4232a53cea11fc2438481c91a3294e42d2a24cd6d2891549e9109525850e412281cc64b21fe434c7379038aa47372c2f383fb2395508e6a2909328464c3a970caad25c1512e7c2944aa7b33cec9ec4d199a8e42547778d1920fd54864d18f04aa3f3d1c849930f005e449aa8ed019234542be8578748a6af3cec9ab551b994e3b9a8ffcefd23fd54668238eceaa17542c9245133a9363e0c8994e4d84fe3932a8bce651f1a18cc2cb914b1152327c99e8efd2a2b3dfc7f254a983ae42d28ccc1e723323e34a545513940e42027bdc2a91ee23dec9b3536183ce06349b055118156303490f550f8552502aa86cf552671542e82992e8a21735ac910506d9a6e41b29e4d3c92216451440f84e1214e433283cd4331e8e4c3c8499078aa1331f45b29244aa0f34d47a18ac7261154167279040aa0750047779075225a3b22a28cd3b28a154065638e4ca7933a448f69145280e4f22a7fd39d1d7553f667b92532432180ca43930ea6c3384417987671f164d82a7dcf7f265d53e69ce8ed4a05b1d9c17989b71c22372c417902d206253cc4579073066a3ff2a7bd4e7261d53d6813801929e153ce8138019136e3b02a78c9b7239153be70d89b728f6526a81ecc55140e44d481e914a9bd337a464354ed88861aec89354eb96963bbaa74ce0d25f1539e0d183f7268a34baa72d1451d153a3e154861b1c2202042908f9128161d9c8198df908e6438c8db8e8f0e91538e0af85d31ddd46b67c391ac9ba751946198fef279a43e29c7cd79271d41e60179426a35b21047f2526b994e402c457926b235a374c83c54e19c2e06347c59062a30334e47828a8b10d6425489090651aca358c26e9180a9bb3cf4a6e54979afe35eca4b54df8b2e52b2a6ecb6f2091536e94980caa9b30bdc1c993c6a9af167428593c6a147397c72bc567208147be6bc8d7d1cae47ba6f4d11f218d47be8f78d531bd2412c85154d5932e24349e353a9827a02ac9d452e1a5c22eec82650eb8e6a43ac9d054d39c1e3e34834906b2936365e64f8efd1d4646947b59028a6af12a46cb9356a9a33dac80d54cf85524f6aa66c76725f1532e37d93daa73b4e746609056a99349a486c92712362395499354b99c2252e2a63d0e526bd53166e583fb298222bc8e554c3a7b6375c6ea939d1da9428e71990a2a1bb035486e54c1852e1bcc8db546393ca518c886510ba80e442c8298ff8a97f0bcc4db8dcb1c2240cc88e902700322b4c76083fb239d4bf64b4882f10ce4bf48fa54b582d64142a32cea11b3952e61798f8b223952f60a4930a9bdf392475b54a3869a528c8e354719b960fec3c88ed6a947455c7c6800f21e543fe7f5802f21a551eea3d800ea5fb394497e5491a28a52449245461a1c61d22a01ccf1228a3932814c841205152a67f48fe4a6773c7499d538ba716439a8ded05321cd3a2e7fd9491a7164ba2a4ece0d1c532ca4759c7671d653c0e5948eb29c9b414c88451e798c6479a81cc1fd22a141b679d9356a05310f488a5131965243d2a5dcb291c1a186c3b394bb2225458e8d483d5233544a67508375112e44a477990991eae458c73890c099cf35bc6ba9226a3a707f47f7548f9cbe4202855c7f31b9638441fd91cb20221814855948f2345439e9748ec8a8bf3e44a2f5455a612365e45f930aa81724247088f9122394e769ce90569dff0aa44848eaf1dfe471a822d145208a503c7fd904721724ba2a07d39d1b59501e829937ea6df4dbc6438cf725cd4ffe9ff8e3b1c6e501a876c7d528113bd674f917921be3bec27090a71dea459439a90cd05313bd68729438a3a338248ed50219ad64cda756c3e3242d529630291d4a8d751ac74f4ee59b96386c0f387f32396095480a90c31dca3ab4a52547f9ed64452a34ca1f25e943266b59394a25f443c8f6549b9f06526a891ca1f215a1adc8e354a583ae3c12a22c657093a449aa2dc65709ba43426f1c5150c663c129eecf271e4a4882a23cea1288e3fcaa2fca1f217944d67158e2d23a943764e988d921b949368219080a0ef384c85c8f371e8e3cec7a190d320d241dc75f4e7f9f9e43ea712cee7214a42029bccf452611504e6ec94129d2f2f1c5998f04a8273a5ca0950079c3e0fec6e58e3d1c4e388c3f9902b239622bc12a90071da13a164ef8e851bf602daa4bcbc71666509aa3bcff128ed43863258271149643829f4cd6d27d14ff63258d45261e424c13890e0a90f09c45259126a97744f47594e9f903e13848538e9f219a4df49e453879ada4e1a9b9d10508861aec9b9547d9a7a3d0c849546ba8d63b2c71e9179283a437c6ce8efb1d421384a3e94bb1fc2521ca4490c127fa4034a408e99292e3f1c43587f726f25024712916d23da0a6439a916521ca4eb4a1c937b0fe6) (q (ReplayFast.packedGroup 6 0xbcca9c9546aaa3318c93e8e1f1cee376482083db210649e4808927f136e551c636954f1212554476092831bf2210497f8748aabf37746ed8ed5273a54ec872916522921cd2862cf55266e328ca28555ba16255a2a9cd0091d8155564db8c6321064044aa38ec11212553aa68d4d12365559e9fd90df279243dc73b8e731cf254f48a3927d1c3e460c96f956728663d546b5955323de450c7fc8ddd1bb6452439a916521ca54ec66090571daa3aec85893370ace26dcaaa8fd7078e420c8138ebf07b600641799538aacf38b4715853d1456475c38c82cb20f638148ee8e4f22f5514684f90cca39f452475255059f224bd2a2bcf15002a3d5c55c9456a4fb437c9e490f727f6372c93e8e7921be4f24a9e943f216a554c8a391ef15161d1c8a18ff91cee39cc6ee8ddb1ac654147e383fb10ce4b7484a90cd2292427c74a87351eba4594872953b1982415c75d90b1266e173475f8f93239e51448065505a28643349fd8e7921be4f24a9e943f216a358caa991ef1bba376c84f950527f6372c93e8e7921be4f24a9e943f216a3fe46ee8ddb0b9a452439a916521ca3afca9d8e171f26330482b8ed52ace0bcc8138019136e3b02a82d5052729473e6ee90e52a7633046ed90571daa0bcc70b8e731cee42548f78b9f289217ac7f58fef223a263c7d9907eaa0b0944a828c63253e03eaa82ce311c563efc6518eb0a2ab358c69d8a8b035e173477c832f077e412466493dca8bb39dc739945ca4fb37746ed927d27f639dc7398e7921be4f24a9e9147286650fc85a955321ee318c8f7914321624e5a93eced5273a54ec872916522921cd2ab5c77309ba3be2aaccfeb0ee63fbaaa9d3fb1cf2437c9e4953d228e50fc8f78a8b0e8e39dc7398e311c5e38acaa9955918c655aca19927d2ad655646e595531c6238bc715882f1cbe55a47df90fb22aa277a93ed0b51ac64e5c5708fbf090a43ec8068add1a764a947588fc707f6448455f92dcaad34fec73b8e731cf2437c9e4953d228e50cc7aa91ef2ad23f5c81089b71f4e404aab4d3fb1cbe20bc70f8e771ce639e486f93c92a7a451ca19918325be55a472f882f1c3e3d546e590df2792460c96f91ef1ff238c471583db0df2420c81186f7204245241e3873522ca3afc52082f320e555a62b39040aad74fecaac8dcb21be4f248c192df1cf254f48a38e2f1c5637647ef8f9f2ad614f470f882f1cbe55a472f882f1c3e14f46e58dd915ba17240b6915720f649f495b8db3210254141b18a2b1f2a473aab4d1931ee63d849ea9479145655a483d8e56aad3058c45b91cf2ad25412ab5d55918c655ac7c98f952ab555ae9fd8e7921be4f24a9e943f216a3e7caac91832aa64b7c3a38e2d1c5655ac80590c51c5e3e7c71591931ec23c5caac90df2792460caa992df23de0b643a38ff92172450c6ec955f2ab2318c426955b1bb252faaafd2dd2abe55849d095651fae17348a490cb0e6a459475f8e1720ba44ec45b91ab0b8226fc877906918e23cfcab150c5aaba22dc95b913b161e559c8628e2f1f3e38ac8c98f611bb2557cab095652741431696e83fb23ad55ae9fd8e7921be4f24a9e943f216a3e7c8c192df1cee39cc47286930bda55ac70d8e172aba43148b48fb30f2254faab5c69321be4f247cf955918c6460c96f956b1c922d9481a956d0bda078c6538e771ce6555aab6d0eb22ca452439a556b8bda1a4c45c81e3194e3e7caac8c631cee39cc82e90d52aae556aab4d0a51b65559e7fc8fd70b9a452439a91651d7e385c82e5565a7f638bc7cf8e2b23263d8478b90fb1f7e554c6b1955918c6437c9e4918325be39e4a9e914723de30cc16c8ff9217242ec8a18e771ce64cdc79594232292432c39a8ea522ca386c8758a4116ca33bc89d88b7235617044df90ef20d231c4ab1cc9d23215586872916522921cd2aafcdd92abe3764055813d1d9241d4872916522921cd2aafd3a121ca45948a487349b67472c6d98ed6aabb40d472490d4a2d338b471583fb22d143ae7fc90eb1d7d555e484955728e24312aadd55b22921cd2aadcff922ca43ac75f55599bba376c76a939d2a7643948b291490e69541629e8e1f105e397ca8291aaaa9f43acaa75557869a3d844848f68aaab47bc7fc8f5520423f5c1e395471d7d554e86f90f72791550e85d8dd90e6a3a94aa1916521ca5362aa8ce1b069a24248e4554f9ff23afc8b291490e69553632d8f9521a9552e0e49474a1d73764605914921d5552685d91491d49550e8f78c331cee39ccaa155479c220bcc3b39072aa8b24243c894f0aa8734dc83c55419c6238ac6e589deaa7f4fec73c90df279254f48a390bb2a7e55048a48ea4aa8347bc6198e771ce63d0ca11553fa23e47bc6198ff91cee39cc6ec8ebf21e24f5c9d08f45284554f66a990f6aa773fec6ec9434a3df3bdc9fd8e791cee39cc78291ef228d4e5e6b18f55272d54e67608e09208154de69a83c729b954ce7c7884d23153df672e91e0a28322dc86a53e39c1e4f8a94cd29922823df487d540f9de2503a9b6cffb2a5e42e4974540da81a50227e5d08f1b3a1d1a857ce151f1642bc9814dada2124ba46eb8dd51ff633046d6905726c23b52979ccf121cd501e96e8e39229945dea0191452715412e66390591daa4e748a28e8aa7ff354c9ff92e327914fee77b93fb2792412c8c14e91990e) (ReplayFast.packedGroup 6 0x54eca0793c921be1d1c8a18e57253e397c57a908118aa4b745f19541219955669fd956722921cd48b290e52a76503caa88e7921be4f24a9e9147287e47bc5458e771ce63f5ca848e57286642d4aac8d47284934669fd8ddd22921cd48b290e52a7633046ed90571d76559ca079503201a55447c58cdb1cf2437c9e4953d228e47bc5cf88ef228639dc7398dd9219a3a9c84f8ec90bd6346483a50eb96f254caa52c64f2401464e7178e2b1ec23e7c0cc9192a28344ec8a05541a7a23a527d7d30303ee476aaacce771ce65562a89ce5f2a254a7e86f93c92aa2395c70c8ddd1bb6409c82e929ea3cb22e497a555fa3de2a2c890955f1ace4032a6acdd929a93fe66ec86b10faa4f1aaa8d5511ff23afc8b291490e694dae6b2936aa8af3774a9d8cc11bb6415c75d8f1519b647bc1ba8dd928ae41048068ec92a06265c83a55699c6238ac7df84851d6155466ee8ddb2aa23aec9ce953b21ca45948a48734aaa3559c1ef940f2a7643948b291490e6943de18c9302a97f3d541e38485266d537669a94dca6b34d6475d50919cee39cc5ad8c75284d540e69c8cdb23de23bc6ec9502a08324347565567a7f639e486f93c92a7a451c7fc8e771ce637746ed95671f9e4104872953b1982415c75d9091286652fc75f90f71e9647bc23a8e771ce63d541e391af22e2364c7f78feb1b16333499b54bfa1be4f248c194bf1c664b7aa5fd3fb1cf2437c9e4953d287e52fc85a8e1f1cae377482090e52a7633046ed90571daa0bccaa895051172408c3a390b31cbe55a272bd183066a4b7aaa8d3fb1bba4104872953b1982376c82b8ebb21be37649d08f0d1cee39cc73c93c92a7a451c84894331e9a3b54179943f297e42d470f95671f9e460c8f782d92aa238244db95470ece4b7c239913b2106409c22e83db0032471c72b8fb312de46448f28faf0a6e49c2aa8d3fb1cee39cc73c90df279254f48a39091286641048728dd927423d346ee953b1982376c82b8ed505e650fca5f90b51c3e559c7e7918323de11d43a3955121be4f248c18e3325bd55468598f5525be290483984732276420c813845d07b600642b3955123b625bc7f091e51c9614dc7ee9274aad34fec8488e7921be4f24a9e943f297e42d46ee904121ca54ec6608ddb20ae3b5441795691f7e5502848d0df279243dc9fd909121be4f248c192df1cf254f4a1f94bf216a377482090e52a7633046ed90571daa559c8a18ff9294a3afc87593fb2082439473c90df279254f4a1f94bf202642d2875d0cd1bba54ec6608ddb20ae3aec7e791ef06ea437c3a38dd918164e841f3819925ba49f484f54a5936e14f4179939f2106409c1ed80191cad42469fd90df279239e4a9e943f297e20bc85a5551936e395e70f8ec11c12395a809cddd2a7633046ed90571daa26dc7d39012a97f4fec6ee904121ca54ec6608ddb20ae3aec73c90df279254f48a391ef15161d1c7fc8e771ce652fcaa88ebf1a8242446b194a5286643ac96e909522421d8c8aa900ca123437c87b93c8a94b33349cb50ebaaa2377482090e52a7633046ed90571d76559c1f390eaaaa34fec9e490df0e8e554496e8ddd20824394a9d8cc11bb6415c76a82f31c2e3f6c73c953d228e47bc61990bb1cee39cc7168e2b1b960fec4db94a50ece3b0400c825522ae409c95c871920664d9484891d51e6e3ecca1191ceaaa34fec6ee904121ca54ec6608ddb20ae3b54ab38fcf1cf2437c9e4953d228e3764aa894731f6653646e594b92a9155469fd8e731cee39e486f93c92a7a451c84a8ddd20824394a9d8cc11bb6415c76a82f31c2e52fc80689b70ece55448a490c52a8600648139364aaa326dc1798e17273e409c00c90c4aabf34ec8f78a8b21be44846b190f6a18b40348f78a8b228643346e58ec11f8e219c83288d91d2952fe9fd8ddd20824394a9d8cc11bb6415c76a95671f9e39e486f93c92a7a451c8f78a8b173e1d1c8a18ff91cee39cc6e5953f286652fc9fd8e771ce639e486f93c92a7a451ca9f94a5286552fe96e90951c2226dca5f8ebf05e63e4c9cf911d219a409c7d9801928e63b048068fc710ce34ec8cf8e9511b2263c8309426a97f173487b54738ec639cc73b909523de2e7c6ec90a928e630349e3553f95c243daa52ce1107f6372c6ee904121ca54ec6608ddb20ae3b54ab38dd907ce2dfca528fb3042a54fc7c994beaab708548c55041a2ca452439a555990f65562aa9c5eb213d49f62428f150bd63d7477954a59c5a38aca528db2aacf437c9e490f72ace49f470f95532792460c86f91431c6238ac6ee8ddb25be159c6e5882f1cbe1bdc1a389432502430c63191e12082030caad5567a4fa20bc9fd927d2aa639e486f93c92a7a451c8c191ef228639dc73990f725be35acab38fd70a7a4314a195567a792437c8c192df24fa159cab390df2792460c96f927d1c3e557c631955118c649f470f8e771bb2395472c8dbf1b7636e493c8c6324fa387c73b8e731bb237ec7048ec1115e006412a90d921c6499c77e902721864ae43a4954723ba553c889834d23b24bfc7ca94d0a4f341041ed927b2206420c93c901124fe41cc76091c92a9e37e41a6874925fe3e1ca685551aaa237ec70489b718da55541ed808f24064774a9c89b71c3e39dc6ec89091d8222bc871926724e21d244208c4125fe108c9945539aa9e))) (q (ReplayFast.packedGroup 6 0x504c86392eb2aa24e3492591371bb24b9495a90c3115e3b7484091dd1cba0d6c93b51379f2a0f9c89b9438a86344144d18917286152fe6b594be9d77387c6ec901528d63eccab38ee69bb351ac7d98db11b5e09548e487f323f5559e70f946b1f6636c46d788af22ae559c98081e723ed559e71e8db11b5e075c05d8ed124e5508677d84e1214e40eca108e112ace3e9c6ec8ebb21c9559e77d84e1214e3b2c7458ea5219a0a62a10cebf22ca1cd486682989d77459439a82991df6138485390cc9bb33b2c9758dd91d7650849258f8d25ca095480a901f28714b96a358fb325ca4722739cd3320494b963f994389def3bec27090a7207638ec71b8e9f219a0a6439a9165222e3afa863d03b1d7e43c49eb8fcba8d654ec765549395ea41ec7028719292645eaa1ecf9b1cba4f52847cdd91d760b1a74dcee913fe06a47a78e9b296a4c2a6eecddd1aa6423c9ef943d1f95529e6ee8fcaa7f7529c9fd53a9a18e4ea281fd03f1ded42ae6ee90aa9e47377467e83931e4550be863942ea23f377440f8f2327da4b7284ecddd213942d685a93faa6bb4d749fd4ddf9bba377a8fbcddd23ed49ce6ee9272a1e3447c87851f99bba47e273dcddd1cf548166ee9204a413377490452079bba481a93bcddd24ed491e6ee9246a3f737748fd4e919d224b92920cddd248154f66ee908ea5cf3a449735147a28e4fea77dcddd1df539e66ee863c9d773b2c679935e9bb33b2c67a935ea827447c765946b207638f475f90f128264e449eb94a1271a54ee17b935ea71f45346b190b2a9534fec75094a91e095206a4081d701764e3a6f3d53b1bcd415e6b38ef8a03b35e46be901caa7751ac76580ab26bd5546a358ecb17764d7a86fcce919da489aa63cecb28d6072405593d7298d504e88f903b1d7e43c4a099438a5c3431ca3592e11d9537766ee90df22f23a7a864cca32191376e5a992429bbb37746ed955122921cd48b290e52a76330482b8ed50ece4fec8a4873522ca439486f8dd91bba54ec6608ddb20ae3aecaa88e79279254f48a38e732ace503c85d95691d4a535c73b91ef1866350c83c8f931d4e3b2483a89e72742336c76a943f11de1d1c7168e2b2a06395c7778d171c1a4c347818fe128ba50a489d90b525ba1c6450391d6aa074fec8a4873522ca439486f8dd91bba54ec6608ddb20ae3aecaa88e79279254f48a38e732ace503c85d95691d4a535c73b91ef1866350c83c8f931d4e3b2483a89e727423b543a38e2d1c564034706950328563c0c7e38fe1285244ec96e871923ad395e9fd95511cf2437c9e4953d228e39cc6ec91490e6a459487295672a76503c85d95691d4a535c73b91ef1866350c83c8f93287e1d1c7e381f1169642d496e8e191cae4a7c72f8a2b15ea42028ebc3e723ad55a69fd95691f8e55447c58e151bba452439a916521ca54ec6608ddb20ae3b54ab3940f1cf2437c9e4953d287e1d1c6ec91431f663fe4a6a93a125ba2ca481e90b52a7e003c89d876725f1450e9fd95691f8e55447c58e151c42559c8a4873522ca4394a9d940f1bba33046ed90571d76336c76a8f651cf2437c9e4953d228e50fc8f788ef0e8e450c6ec9503201a2cb428681cb0ece3e9c4f38ea725f243349d08ec9117244ec841907520165564921800f07b6515c9fd95511f1638546ee91490e6a4594872953b1982376c82b8ed51d76559ca0795691f8e540c3b38fa725f222e4805900d0a1a39e486f93c92a7a451ca1f87471c5e38ac21a8a39216a4b74a398e7f1a31515e74a94e31a8e42d450392dd0716515c8f78b9f1cee39cc7178e2b232643eca198fcf2122467aa2bd09f28ae51e47d75569aace452439a916521ca54eca078ddd1982376c82b8ebb1bb255a44f393a0aad34fecaa88ddd22921cd48b290e52a7633046ed90571daa2ca470a9567281e39e486f93c92a7a50fc3a3956927f655447c58e151bba452439a916521ca54ec6608ddb20ae3b54ab3940f1cf2437c9e4953d287e1d1c8a18e311c5a550485a81f110d60354866900d25ba3a543b383211e0611cc89d9017001e32f44d0910caad355a47d994d525ba40f485a8d472a7e003c80a913b161e541489a8fd71fc2557aab4d3fb2aa238547108ddd22921cd48b290e52a7633046ed90571d763b54ab3940f1eca39e486f93c92a7a50fc8c19503201a1d9c78188b908e644ec8419017001e0f6caac9569108a311c921916122921cd48b28ddd21ca54ec6608ddb20ae3aecab3940f2a064034aa88f8b1c2a336c8f78a8b11de450c7188e2d1bb2351c6b38eef219a3a9c7d48ec920ea538c74a8cbd1fb207dc8ac5161a16a428c96f5569a7f637748a4873522ca4394a9d8cc11bb6415c76a95511c2a3aecab3940f2a061d9c781908307b644ec38c88b9201639e486f93c92a7a451ca1f8747228638bc7168e2b2ad23f3c87d916125ba346485a8e5f210251e455c9450aad34fec6ee91490e6a4594872953b1982376c82b8ed52aa238543b38f0321060f6c89d800f1172408c8068ebb1cf2437c9e4953d228e50fc8f787471cee39ccab490df2792460c71992deaad342cc9229569214642d4a39939725ba43aca19553fa7f6559c8a4873522ca4394a9d940f1a8e554470a8e7921be4f24a9e91471cee39cca99943b28663f84a9f955eaa8355447c58e152ace452439a916521ca) (q (ReplayFast.packedGroup 6 0x3a148bc8e9e9c4f372ca358fb31b6236bc7138e2315e640941a387f31bbd5546aa89436a3fb47f481d4e859d0a39cc817900d1ace40ec71e8d9d220a51945458e3b1c6e519c87292eb287247a4a38948520de47f464f917f28123bf46a381f123520f9c860948322422b848a690b31d3d51c6765946721ca4eb47428efb09c251c42e48ee329f639cc8178ecb1d164034a3390e5275a51ac68594391ace40ec7068e3d1b3a441477d84e1214e433414c8ea5279a50848a99446a9f7443c74954719f4e4044765946721ca40ec7428e731c1a3a2c77d84e1214e51c4a108ea5219a0a628d4c60520763e44a358fb31c7a458c8d485db1bda12ac596920729f646929c7d03b28d63ecc71d8e372a0a4e3c75c51fd9c1a287ca514e859d0a519c8724e85a8723a14876946721c93a16739902f201a359c81d8e0d1c7a3674882946528d63ecc7138e231b961fcc1fd91532a463fcc4578ca722ae438c76890230e3202047428e73205e40ec70691531c7a1fcca9188af1da2176c8ab946b1f6602048fe8255202a538400c902721c649946ce900d1ace4414a328a8b1b563e4ca5b90ab145a4c1c19393f7178a3f5c7ec908f1a8a4fe2847cecb1d164f5c872908e9d0b4304a418f5324623f447424e739d3e4e3473990e522ca1cd414c8efb09c2429c86653a9a8d63b2c9d4942e9ce740ec7068ecb1d1650e477b8de71f96287ca518ea51ce60a62771d02f201a3674a328e3d1dc63d84860945929323fca9f2cdcb27c9528e0f38dcb0fe6528a817d02f1d3e51348178ec3284243948b2873505323bec27090a721993b0e7ed8d9d21ae3a7c7618ef520763834a358fb31c7a389c7118f8b03ce5214879948d1152327c1a3860503c23bf494b8cef0bb637b49038e650b2e3ac499e8ac91efe469294bd46b1f6640ec7068f8b1dea079c879800f2276078430288a91c7a38ec71b8fa7252e4d8c9b292f51c121adc75c91230bb6537c9035297a8d63ecc81d8e0d1f163bd40f390f3193e4a5c007913b115238847b28e3d1c7636ac71b8fa726c64d9497a86b70eda3ae49578e65248e176c8fc4ec39d963a2c75282991df6138485390cca89b4e3477b90e522ca1cd414c8efb09c2429c8664e739df6138485390cc99df51ac7d9903b1c1a3e2c0f390f3001e44ec71d8e3722c60f9c75c92f519de09d435b9462a24751ac7d9903b1f1643cc64f92971b5647e6a319163145a4c1a817ce9f207638347658d9d28d63ecc71e8db11b5e40bca1c91f923f649048729027202a329c6e59123285e4ea4970938d27ae5214a1d502f9d3e40bc3f98e9f1c7a3674882946b1f6639cc7f0944d29064e3486083e7215539ce81d8f911c1a372ca358fb3143e471c00c902728d23f5c65390231d3e435c69d8e3d1b3a4414a328a8b1c76389c7118e371ce613748a68fef21663b0c6b18f59246244847e8946e9ce751ac7d990651df23f1c739502fa05e445ca358fb31d3e435c3f9903b1c1a51946ce8e3d1c76389c7118e3707f640aca9190251fe6329c69990231d623f449188f59229a42ca817d38d1bce43948b28735205e0a626f3cde71d95531e765946b298e492c97392eb05ee421288bd46b1f663a7c3f9903b1c1a38f46ce91051d963a2c7138e231fc251349e69483271a430481590ab2a463e4c45782551da240549f193d721ca423aa09cf4726154fe69e68ef8a8cf3bec27090a722ca519c39a508fa0763e4c77d84e1214e51ac7d983e721da433470b829920c63a92885cf1b22153fa67f491a4a81b07c489051a9a8d63ecc71e86052352468c2ed8597240d43b6a358ecb25d64eb48f490ed24955086a358ecb25d64eb48f4850b28114e3e1f391631bda444a81dcefb09c2429c81d938f28423bec27090a7281a3bec27090a7211e43948b28735219a0a62a06d40d0e6a433414c538f9d7e459439a90cd0531423e15583df211d3bdea358ecb25d64eb48f4890d2811508671e8e9f283a45e46ce910528ca2a2ca108fc71c7638dc41783fb1d324e3477b944d271e38f474f941d22f236748829421105e3a641fd938d289a3bdca328a8b1f8e3bec270903b1ace44846a08ebf22ca1cd49fc8298a71f403469d938f2241554676592eb2aa2492aa10ce9f22f240eca1094131d32445c75f91650e6a0a6477d84e1214e433288bd179283a38f46ce9105279a3514a328a8b186606bc71d8e371e864c2c88b90491ba63b0c6b28ef922422fb4806914d04ca42cc7ac9230a22f38ec71b91169ba73514a328c33279a4c2c5458fef1ba6368c82b900ca82745e46ce9465283a3e9ca358fb31c7a504ca509431271a43046e58ee7194e408c807911b1d0252caa09d42128263e9c77d84e1214e4a7476e941d22f2367471e8dd91aee3fcc7cd905a9dbb4e347e590e522ca1cd48668298a53b387c7d3946b1f6638ec71b8e5f1dce006412a929d21863b748404dd99a7a3d0c68d8e3d283a45e46ce910528ca3d3c7f78ec31bb23f5c9728d8b1b12431a972d46b283a45e471e8d9d220a3fbc76194651f6638ec71b8dcb1dce329c811900f22363f446b692311eb2453485950c7a18e44de66c8cd52441431e8bc94651a36437c0d78cd31c7638dc1638ccd266e45348594dd99c3e37641ad90c323b9389670f8e5f1c49504e70f91791b3a50847de8fa71d9638f471d8e3721e2) (ReplayFast.packedGroup 6 0x3a846ce8f431a7a48f483e8ee913fe4ff49879309216a3f8481c8fbb182e1b54907553ba5ba54eca0c5341860a3e6c7ca83e72ab9401e7508e331b393b2e77b8ea126ba529c27090a72a623bc2a7fcdd71baa53faaa6c3e72a9940169af8cc0a07f4f2480681af1d4235ac7ce90b31c663672a32c1af1d4248f4a3293c91dee40fc0d78ea126ba192ca43907d22a2529c7ce84e1214e401496e8ecb216a401c74b934121fe0f9c6ce8c170daa14f48bd88b7219a41eca72938d1c7a380c8ee5341835e3a8483e903f290e192c7f5935d197632e47a18d3d1a363ba44ff92cf03523d3c98593d9158e4d049098f1124aa363c74d5465a7923bdc65d8cb91e8634f468d81af1d423ba44ff935d259e2c447a7900d2666338c9128d331ada35ac6b39465224e37dc85a8e71212613847ce91471f66429c8598fa128364f2477b8f431a7a3ba44ff90931f6606bc55685b707264c2c96e9039140e165c9fd83e7219a5242a0dd21305ee142c96e8fa71d2e165c99790111dce4334a72940ea47b4f246a993f19f3a4fc46ce538da14e433482c896f1d8d546e78892549d9706bc81f94870c963a8483e8feb252243847659228a00b32ec65c8f431a7a06bc9ae92cf28320e4c17b9212a00f06bc750935d207e41f4a43864b1fd632ec65c8d3d259e3ba48038ecb1b1a401477b81af1d424d74a5384e1214e3ba44ff904f219a5242802d2131e223384802921e9d9735a465d8cb91e86346c0d7935d1d35401e9489228a00b3bdc0d78ea126ba529c27090a710c24014a8590cd228941f66d79146a90f39bc7389151228d40fe7a18d3d1dd227fc0d78d772126054c6fb900509c240fc9e481af0c963ba44ff93911afa3a846bb8daf228e434c588935d1e8643e4a4390b51fd6367429e94ed1f3a4b747cd8df709c23f847ca83e721aa41f48034daf9c72367281fcef7214e542c8669144a00b32ec65c8ee913fe06bc9ae92cf200a2eec90950079dee384c72e90a7210225bc866905929ca3b1aa63c0ab28593a666bd915b1d42529a7e4cd4b1aa218aa7e1cddd269f35ec6bf94269ef73bc46608d3f078e3d2c66983df23cd4eee6a68d4b22213a167428e39213a4eec6a990c126d2529a789c9531e263bca84ed3c91c7238cc859909d1fe23e72763d40f273a0f7c1558ec6a32f3bdc8b290e5286a3304778940f07be0aac8cb4e9b9a6e3ef474d54c58bce16eca624ee5905e06347725367855224249b351339c1e0c6489951999c1e1bec8cc511d85e6384488e4edf9f563f6c76f4dfd921237f47bd4d0199ba41029abcd3726ad54466728f0b2a2151a67c88e1728d1479e76991e6a9873404a614d759aea4d3a9a8cced26a14d066ba9340a69735d49a553359aea4cd29a3cced268d4cee6e8933a9b9337247e14d739a9e35cc7e44f099ae6353c78452df9d0a3a6496f4d9d9d0a367496f4ebb9d321d1a7cecd9d0e8d41de8b29076a9fb3514a7e50ab8bce42aaa58c605296150f648b943ca8973834a2550bd9c2e42f29f2ce1127c9528e70794a29c4b20bc712554d9f3a5532851ce132145538e66f94e2a0533e1c8144eff8b763bfaa2fce1728bd516e69d945aa0833c4c820555b9c36556a756cf131d594dee55f937aa8a71274a29512b8a1644aa9f0ce0d27c14e4e6b29392a067385c81953d99a6e4f62a40d481112d50ee70a943aa937383ca4d54af922e52ba9b8cfbd26e14d9670a9364a7373bc49cd53dfa7be54f271ec9a3182e1b548ef907d22f5524ea4991dca8d70e7c1f38af70bb61c648b15115921a485aa3fd47f203550d6a1a8ffa9b9f373c6e891149eef54f47bb909ca7134f2471a8e39271140eea9e874727be3fcc6ce5465a792192ca328feb0e8e451c71a90b29bef192c9ae914ea873389c87391651d7d389e67891651d7e44226d8d39704a24ee2742d18327933bdc9e453919e8e07f487c53f79c1a3e149fb54b1954e52c48d14ef79dee4e447428e5f1b62389ca1c8f971bee3a1477b903b1c2e51ac7d98e3d1d76287c77388af21c63b4486b87f306b6020405b4ebb9d763a1477b946b1f66531c803903e9b633a1477b903b28d63ecc6d88daf1d96490450f951aa8733aec7428ef728d63ecca1c938d28723a1472f93911dee372c81d8e171f563d94a358fb31b623e4450f8ee71fda329c12a9023247a490c86183270fe6401ca0d832d2676478474093131ec23c0427b915ea71b531c803903fa07e4e34aa854399d0a3bdc81d946b1f6636c46d78ecb143e3b9c93988ae9d973b2c75d9439285e439497093d69d773a1477b903b1c2e51ac7d98db11b5e3aec50f93a920764e4477b8dcb1c2e51ac7d98e9f1d0a3bdc12a90152acd3a7e3f991caa75350e49d490e5207e3154a1d924111513aee74293911d763bda742ce851d3245e474f53919dee3a141fd882f1d324e448bc917d21ca3f2c6f3943723fa50e281fce3b207d3bde77b90e51df6138485391650e6a433414c503fa07e4e3476c5391a7223a1471e8e99216a45e4a3b4ef79dee409476594211d163bec27090a71ce640ec8768f911c1a3bd4a358fb31c7a41bc00788a9193e119480a913b255a3bf47118b0f1f4e4e3c72f8a0722d6491c2cb95171bda4752739cea5219a0a62812d38d1d3d50761ad92469d0b3a14a0e8e9eaaa34394aa84e239c7a18cc28a8ed09d0b)))) (q (q (ReplayFast.packedGroup 6 0x367436a917b116e44ec83d907723ba4ba47e3896f1ff65004a075233a16a43846b29232a71b4ba4693cffb281d51ae87292eb1d99553666d940e9a5343949758ecca8334f249078e8f1a6e535c0d78ea1247a4d74588912720fa4544a328f9d1dd24b3c7a794191dee4f240d78ea128ca535c91e935d294e138485390a10e6a4594907937520fa454487292eb1f3a0bdc28592dd073e34a4aa690e1216a367436a853d182e51ac9e48ef7035e3a8491e907d22a2483c7ce82f725ba0e7c285946529ae4d74a5384e1214e428439a916526ea439497583db0df22bd48418e0522f60f9c92593a127a6503c9f98ebf1c3e4172a35ccc31c0647744b7946b281d5066a0c81af1d4248f483e8ee913fe4a448708d651a4e4ff2a0cd0b529263a6c96e941528323cac79492331a5a487aa49cea10a7a367274dcef7035e3a849ae94a709c2429c850873522ca3a6c77b93c9073e06bc750935d294e138485390a10e6a45949ba8f9d1a66380c72d90b31e360d6c6ce86d529264e34774807f03523f1c4b7940f19ba41444e48eeea71b47741ed8af5210638149f0917b1d7e0f9c9c64e9b9b3a3bdc1cf937521ca1b5460b8cc307b61be457a90831c0a45ec1f3924927424ba49f98ebf1c3241729c6d2e92491524e9ba90e525d651ae7fd924b286a4ba4a358ebf22764f82661ce1323b5553677b93c91dd227fc0d78ea1247a4d7458891271d1e34dca6c907d22a2483c1cf94a709c2429c85087351f3a192c948930b246a34cc6b48d65216642d4838835b0cb6476c1ed8af52106381483b954d27a553667958d89261534a60d78ea1247a341c9ae8e8f1622449c9488f4f10c210c425493471a523d649144d29a52234a40d4520f9d1e34dc0d78ea1247a4d74588912720fa3ba44ff864b252206a47a7903921a64f647a38f532a3e4d1c9858d11207e341c6858d29a4aa34a491a503f9dee06bc750935d294e138485390a10e6a45948728ecb162240149314e8fa07e3a3a674cfd7035e3a8491e907d1dd23c6c5709225216a34c472f8e97210140fe0d78ea126ba529c27090a72199349e7959234a8eb53fc9d153759f2a3e4c9248ebf25d13a3e77b81af1d4248f49ae8b11224e40346b68ee91d964ccca6b907d22a251947a78cc720b24514745950b2a3237a49ce8e0d1e32338c76a92250ece350c7ff940f11723a3c92054d7a79206bc750923d26ba2c448938f9d19da535c7ac90072165535e0d78ea1247a4d7458891271dd2535c78593751e163d140d78ea1247a3ba44ff81a916223d3c8369475268e363492a8d27243d4dd6806879719ca487aa6bcef7035e3b2c750935d294e13848538ee913fe4b3ca6b904f26e9535e9e48ef7035e3a8477489ff1e8a48f483e93fd216a4d74588912722a23e7476594a709c206a47a7900d29ae4b7481f93092622348481c8ce924c6483c7878f0d18c6412c8f6910f11a65362907c1a919d2281c0d78ea11cbe4b3c92a93350d0e483c77b81af1d424d74a5384e1259e1ddc7e788d323223c3c786910f18c647b4825520faa763672676cef7035e3b2c750935d294e138485392cf155a2eec9bad21326ea3302674cce919da495281fcf4f03523d1481f920f035e3b2c750923d250a4a449148f1b24aa33a46618ef7035e3a8465b8c6320964d74a5384e1214e4332661c76b198540fe0d78ecb26ba4b3c5888ced266a09fc931520f9e323c3492a54d79ada06bc750923d20fa4a44a0a8815246953665038e5f1d423674a9dc53d1c79519677b93c9035e3a847ce935d294e1384853923d20fa3ba44ff8d3d1e865194850873522ca43946ce953b273653fca6c92dd29ae51f49fe930f22a242d47f090390daa14f49078af92741483e1f3917b116e41ec8ba54d79dee4f240d78ea11f3a536496e94652a7653fc6ce923d26ba529c27090a721421cd48b290e520fa3ba44ff864b29ae503c9078d0917764e8481f93c91dee5194a9d81af1d4248f49ae94a709c2429c850873522ca4394a7f920f17764e8468594d7281e3ecc7ce94d925ba4a449148d9d20fa192c9678e6f1fd635a47ac92331fc240e487083e7216a387c4b7853d292540fe8a88f05207e06bc750923d252248a47a18d3d20fa3ba405689ff21c2358c2e6930b1b463be281fd0b5207e4e448698f9507ce387c4b7853d287940fe69e8d1b035e3b2c77481a91e9e4ccc81f9050a41f4f2477b953b035e3b2c750946529fe48f49ae94a709c2429c850873522ca4394a6b940f1f663e74a6c92dd198236749758f431a7a41f477489ff1622498c6888aad26163b347f0903921c23e541f390b51c3e25bc29e943d1e0a524e60b9492a9b33bdca32953b29fe06bc750923d26ba529c27090a721421cd48b290e51e8634f483e94d9283154ee77b93c9035e3a8491e935d294e138485390a10e6a45948728f431a7a3e7483e953b1dee3fec0d78ea1247a4a449148d9d26ba529c27090a721421cd48b290e525d651946318f431a7a41f49678b131dd227fc32593ad19e241d49f98693241e361c8498f051776492c9a0903921a64c2c7aa83c71b3e4682907cef7035e3a84a328c631ff648f49ae94a709c2429c850873522ca43949d68cf120ea4fcc6eb8dd51ebe4a4491492eb20fa4b3c5889151224e176c6b48f59241e342c5dd9233249651ac81c520f835e) (q (ReplayFast.packedGroup 6 0x48f483e80ad252206a47a78d4521c2359c8908ab3217d52ae85a8b332926281c81c90d31e8e52ac6cf8c0326164d1c9148d251a423d5499c9255090a328c68391c2a8d34f240d78ea11f3a493496e8ee91d9642f4999900d247a41f4a6b8d871e0a4a440d48f4f28d2339483b8b33216a35146b390511e3648a283bd3c9217a4034a348ce5035e3a8491e907d29ae361c7828f9d249a4b742cb8e6520ee3bdc9e494691a0e42f48068ce519e606bc3258ea1247a41f4a32935d294e138485390a10e6a4594a6b8d871e0a33b47ce924d25ba45cc8698f472072165c7d98ee91d964ccc9678b1303523d3c79c8fa121663c6c6b5925520a24cd46a28c03216a46847258a0719d23f3ca8e5077a67a4cb437c9077279206bc750923d20fa535c6c38f05217a39947748ecb266640347ce81a91e9e281c28690b522ce35146b3946b216541de83b8ee9035e3b2c85e9333201a3a8491e929103523d3c6a28d67217d41de85a8e13210152ae8d08fe71e723f3ca5550bfa45251ae78d9050a8d33bdc0d78ea126ba529c27090a7207e34148669176a49b0e4c17b903ea2e74dd47cd8e65060a165ca5688b9147e1a4c73090d507ce28b492492e91d7e4f849fb9172a17b3bdc9e481af1d4248f483e94d71b0e3c149ae94a709c2429c850873522ca439497594651f3a3ba44ff864b16224e448698f9b217a3f84a7690e125ba42d472e9493249a40fc682904f26ea51a47d9859d28d60f9c826943921aa503c7028a1f12de42faa34d3c91dee06bc75094650c9648f483e94d71dd227fc9c890d326ba529c27090a721421cd48b2924d207e413c9ba90e5217a438485a94931f3a2c44a7692dd1fc2361c7828f9b1a6e4bac84994691dee49340d78ea1247a41f485e90e1216a4d7432594a709c2429c8508735116e44ec83b90e6a8d343541f38ecca49b4f2477b81af0c963a8491e907d29ae3ba44ff939121a642f487090b52926361c7828e5d1f3a2c449ae94ed25ba3f847cd81531a6e529c27090a721421cd48b290e525d65194942924d1dee4f2467981af0c963a8491e907d29ae3ba44ff939121a642f487090b529263e74588935d29da4b747f08d871e0a3e6ca5384e1214e428439a916521ca4baca328fb31776142c9ba94691bae3754907924b27a6503c9ce8ebf1c2e25bc76a93cb29e9493684993791e6e3ca49268cdd24363f44a56869321aa0f9c92593a11d4e53fa926cef7035e524c750935d294e138485390a10e6a459487294691bae37549268af7241d493687292eb24964924a07939d25d2387c4b78ed51d7e493482e54f5a9ea417285ed3c91dee06bc3258ea1247a41f4a6b8ee913fe4e4486981531a6e361c7828e7126ba529c27090a721421cd48b294651f3a02b487c93d9261a3cdc7a290bd1dee4f2469b94d702a63ba44ff930d21f23d1479b81af1d4248f483e8d871e0a192c9c890d31f364d74a5384e1214e428439a916528ca3e74056929119e234141c98d130b3a4b741828e0909ba44e47ee8e8f1fae3be46b192289c1342d4a49946b07ce435487388b7227641da85ed03f05ee142c96e8305217a3f5ca4990b509ba3be46b190b318fa3afc71392e927a63fec1f390ab281d42f677b93c9035e3a8491e907d29ae361c7828f9d207e0bdc96e83050a1633cc7d98f9b26ba529c27090a721421cd48b290e525d65194a348dd71baa483c92593d3281e4e7485c8ebf1c2e3b5483493cb20ba16ec0f988b92276409c85e88b70032382486a94f10fe24cf2907cef71baa375c1f390d5116e001c7af91030c363e9c88954699c4e50d49d0940f07ce4504a344e8fa1ca4bac73088b722763a3c826943928d2503a747d0e525d63b32a6bcef7279206bc750923d26ba529c27090a721421cd48b294651f3a41f477489ff16223d3c8a8912729ae3a3c69b920f283236349ec941b035e3a8491e935d1622449ca0c8d911b1a3a3c69b907d1dd227fc0d48f4f1d363bdc9e48e8f1dd227fc0d78ea1247a4d745889127283236349ec946529ae529c27090a721421cd48b2920f20fa454487292eb1f3a33c46828ac7285640dc2ce92dd1d9a3bdc1cf90a10e6a0f9c9198d9d16ca50e274dd03f1a16343498693fd1e4e52d2a0dd0b51346524ca0d93c9035e524c7508f9d1a16040c74d92dca83740fca1583930b3a51ac96e83e7246748cca0790e722ca42e475f906928d2058489d88b722f548ce8b290e5275950667478d37035e3a8491e935d1622449c83e8ee913fe4b3ca0c903f158e53649198ef72792506481f81af1d4248f49ae94a709c2429c850873522ca5194a6b920f26ea41f48a88f9d1346524ca0d83930b3a4b74a3583e720e20d6c6ce86d522f622dc89d907b27c2477475f896f2719506e77b81af1d424d74a0c903f29ae529c27090a721421cd48b290e525d6506c77b93c9035e3a847ce8b11247a4d7481f8ee913fe3a3ca1594ed25ba34dc5639309241e41f48a894d7294e138485390a10e6a459469483e71b3a3bdca4989a31d424d74a5384e1214e428439a923d20fa192c36a8c1722f622dc349913b20f6330c70191dd12de41dc9748ff71ff65534631541b9d9a3bdc9e481af1d423e74588923d26ba3ba44ff8e8f285653b496e8d37158e4c24907949320fa45444d194a709c2429c850873500fe192c1f3907106b6) (ReplayFast.packedGroup 6 0x10bc9b391c6a7873bdc9fe84e1214e4334a724f6b887a10bc30d8e111b960aa4484936727c940a67088dcb1dfd46b621791ad1ed640a29b3d367115e3dac9e1503f9dee4ff427090a7219a45da951d0b925db4a149d15225a7fa138485390cd1f49493e8068d3b200e3c6c7ac8d69268602b49278f51201a127477c9067077e27ac9128ccf2639487e1e3900699db3a8491e907d0fc61d3478255119d422d946ce516f9c1e0d6c9f1916f23b537466e68dd11f01410e9f0904323b542ae84192029d53358c7aa8ef91d524682a8fcdc91d613aa696580aca7ef0b847cc51f3a5564a9415188c10f463722a5acae1200d53662e690069e633bdc9fe84e1214e428439a916521ca4bac8f48ecb07be0aac8f34cbf9dee4ff427090a721421cd48b290e525d647a47658af9197d342619a8d9ca9274f247508f9d247a41f47f094152072438496e90b51c26397c50394932101342e8068d371e9e342c68490671e6252d4a6c542b872650aa7d6d34311d13e9677b8cc720b25394a7c5281a242358c8035521922e5482a54cfdb1d4248f483e80bb295149ee48690cea333186c8cc51199e220bdca1651739c724b7a7bbd0db1eed4fc69f893c8a1b74f246bd93f0a00f4f2475090071f3a42ca6c0cef71b02354c8b28f7721b53a467488ecd209a2be46058ef123cd38d657c8cbf9816479a9fecea126ba529a948d2e91ff649244f3940e9b333afc6cc90e6a7334bac92592491d9a53fc9cc4ce599e633e476450dba1b61cd266cc2150bce4a2c85c8d8527ae43949ed8cd9214e453c2705147912e48f48a34cd99dee54ba945c5e727455016a0293c89fe350d4a074d7b912e35ec6bf8ff11ce239d4a135253912e4534a9e8ff11ce239d47e14f2fa16a3aec7f8953c9bef3bdc8a28e8b1bd13c9e6be8d871efb3a84782907c9c7f3bdc5038e5f1ce22ccc2cb932d20f638fc8408e471ef935de9868ef71b4616dc6bb900d1e9e3c9c61983f70c063a847658df725a642d42708d6721a2429c1328ab32142539c39a8f191e5e459492990e521793c9e9e48da30d9616dc7dd8d7d1aee361c6bf900d1e9e51f48498f2b1e4e3ca47a28f472516336467a942d19ca4a44a279217216a3f444ce8bc124423aec9a6953d25ba13849fe873522ca32fc77b91651afa35dc6c38e351cc63fcc8608f9b22e652dc997911918fa49ec0b68ecf1d7e389c823906925d2375c6ea914524924a048f683e72052443c7b58fa4997f42cc99c92df1fae38e47f991732181336677b8a8b1afe403466c900d1a5a338c55990d1217a43948b293fd0e69336666c8d671df2488489b8fd72692484465d8cbf1f5a318c04190bd23e6439487890fd27ee3bb266cd3c91afe403475d93fd25be1cd471991652166439488590bd19b24d2465d9210a5173bdc7938d771afe40347508ecb1bee42d42708d67214e428439a916521ca4a448028d03242648443a0935521a22acc9455379997632e46bf839305ee48426cccebf1c4e4ba46eb8dd51ff653e2764d35f1d9241d4942cdd71baa53e2967d00d133a326483f53c78bce4f1aa32cebf21cd4ff677b8d7f1d7654f427090a7214142f69af94ff278d4a468068d671e52339494893450fae42f490c5291a01a33946b38f291e4e4a2c94a921b0e8242f613290d0a6674ccc91254d79e9e06bc0d48ee91d4227fc91e907d1d96535c85e900d26664a449fe8ef727924a440d78ea1247a41f4a6b8d871e0a39949ae94a709c2429c850873522ca51947ce8ee913fe2c4496792851fc253b481c8d9925ba3e6c2cb9173140e4cf49bc86f91d514a1677b93c9259e4a440d78ea1247a41f4a6b8d871e0a42f4732935d294e138485390a10e6a51947ce92850b223ba44ff864b03522c447a7951f27924b3c94890bd201a535c0d78ea11f3a3ba44ff928521564b74a888f371e5233b477b81af1d4248f483e8d871e0a245c7cd8e651ce234c490f850d0e7e52bc99886f90d264bb48ed8e611c9e4a8a90fcd311a4606bc750923d20fa361c78289171f363ba44d99081287a1be47e7933d1fa24ed490f903e99db4c342db903f19ca33b2a88cef7279206bc7508f9d21564b7491e907d29ae361c78289171f364b3c94890bd1cca40349ae94a709c2429c850873522ca519477489b313fe4c3c9888d310b6e369481f9511181a4dd485b907f1f9e3f1c9ea551fa1a63d1ca8f93111a42348c6988d430b6e1b2c81f93471fee4034a888c0d243e3c447d382169fef4b742cb8b33140e420437c8ff7267a318c79c951aa7fb42d46a290e11ace4ff49868f270b6e4144672903e9fef45941ed86f921063fdc85c8ebf27ee41a2676cc0d243542ae77b81af1d4248f483e94d71b0e3c1448b92cf252239949ae94a709c2429c850873522ca519477489ff0b2e45cc50394af1e8a1be49878ea99a624202967cef727924a4485e900d035e3a8491e907d29ae361c7828e7126ba529c27090a721421cd48b294651f3a4b3c5898ee913fe192c9428b111fae524c81c90d31e8e547c9888d231a8616dc6cf903f23423aa47f38f5524363f3c8598c0d08924b7475f8e2716664ba48558d26a5234f240d78ea1247a41f4a6b8d871e0a42f4732900d1f3a4b3c5898ee913fe192c94881a916223d3c7d98ced249a4b742cb94691fae52ac77481af1d9642f4999900d1d42))) (q (ReplayFast.packedGroup 6 0x426c30d85db15923c148d28e651efe4cf2a9ad3c91dee53bc81f8ea11f3a4d1c96e8de3221a383c9128da91b4e4ff4270953516f2452c92088a8a5534f2477b94ef207e3a847ce934725ba378c8868e0f244a36a46d393fd09c24aa4886922518c6302c95552a9aa6a2de48a5924111514aae77b92ab244a53bc8868da927fa138485390a10e6a459487292eb24963b1a955d3c9207e383c7508f9d268e4b744f28de303ce4c0400792ab25524a948bf88a9244a48f483e909b0bb606047828dc90b2e399475894b1267a39147cc544583ce279498054efa7923a847ce934725ba40fc10a9225136e378c7078da91b4e372c1fd91cb115e095480a930103ce49ca898d047203f42e48675347a68e4ff427090a721994d1e77b9177268e40348868d35207e3a8491e907d26ba407c77290b529b244c492492e9217253bc58881a91dd251149279257015a137477c8d63200d53be77b910d1d4240fc91e907d27fa13848538ee5216a53646e5818d244a4034850873529ba41a47d394eea26344349128c0b18c5407e81f9225268e2424a5153479dee4ff427090a7268e4334a725347a21a48946d48ec69bc73a8491e8de320f9443677b903f221a4ff427090a71f163b3c82390cd2289443677b910d001e44ec8ab9347207e383c9128c6327fa138485390a10e6a45947d394cd1d7e4ba48678ffb1d4e503c0c693e4a21b4f2477b8ea11f3a443496e903f268e079c6828e0f247a4ff427090a720fa192c80f93031fc252a467690b521a652d4898900d1a7648946318cbb1d964d7443592810fae3a9c9315131a19a4112886d03f268e079c707910d001e4aa489d915722fe44c491285211d4248f483e952320721d9c82e92f91b6a518c2ed8f051cca165c319932f1f423e8c6ce8f991c8e47cc6fc90aea0733bdc9fe922518c6138485390a10e6a459475f92e91ff649244f3940ea2633bdc81f9347244a44c47679047228a4ff427090a721994d1e77b9347228a4ff427090a721994d1e82390b925e64422a49d33b1f014d9e484940ea07f3bdc81f936720a94ece7068b2927653dae7c38f6aa6cf4ff427090a7219932fe6e5950ea0130bcc19a90312012551a81fd03f1a0a32fc9b39493268e192c750923d20fa434c7a39039201a34dc8a8903f1a0a4d9c3258ea1247a41f4a4990d320723d1c7a7922518c63c6465d900d1d964d749c881a30c0627fc93192cb1e2249547aa9006a2a3521c8a88d1f01024c3c7d99274a68f192c750923d20fa434c7a390391e9e48946318f1919764034765935d1f0a3e449a381a30c0627fc68f92632596521c78892551eaa401a9a3cef70c963a8491e907d21a63d1c81c8d3727fa138485390a10e6a4f64987906921724f4a68fc64b1d4248f483e90d31fd63d4c9128c6307ee401c6b48ccd1a3d495692a91a118064d1a93accbf1d4248f483e927522761174519908308e648943b3852125262ca430d9113278249c48db8f7f1ec2272c70085db007e05547828e65265d4a4e87190d90c963a8491e907d21a63d1c81c8cbf1c1a48943b3900d1a6e3d3c2908d0518c63c6465d8ecb26ba401c6ce8f552526068c1fb860313fe498c9658ce11e22468492a93471806454489382251ad21d2468e8d2ea5273bdc3258ea1247a41f48698f472072403469b922527fa138485390a10e6a4f649c8930f22a24f4c85c9069097e4a4a93ace0d244a1d9c7d392f8a5272f948d85493a00e3a8481f8cbf292642d4806923d1e9e34dc91287671c1a4d9ca888f9320ba11cc813801920fa43849499275290e13747cb90e31a663d946828c631ac63be46858d1d1bc2480293acef721c648942908d0518c64034750923d27fa138483e864b1e0a3fac0408d650e9237e468e8d0b25023be47e388d91b3a1b5493a8db901c63b048b691ed1d79342e78c8cbb1d964d743eb8bbd24c6338482852939d4248f483e9293201a21cc81f8cbf26ce3e4c91295111c1a417423990e31d42524c85a8d33204e3d947cb8de124014a4e78282251b39378677b93fd09c2429c6e590cd1d7934ce750923d20fa438470692250ece403469b8f4f0a4234146318f1919763b2c9ae864b1a6637ec6f087491fb23be43eb8bbd0e82498c9498ce120a205ac9868d0b1cca3faa6f0cea1247a41f40408e651e093af69d89044a9274894a888e0d1f26417423990e30ece1484750923d20fa524c6fd8e5d1d7a3c12a49d521244a54447068f9320ba420c1ed8ea123b6159c6ce53679dee4ff427090a726ce42e482390cd22894d9e9fe84e1214e433481f8fd7197e3bdc8a292e91ff63a4c9b393c9244a318c75090cf1e2233847068767201a34dc29093fd09c23e7491e8ecb26ba551c1798dcb08e6420c813950f07b60064a8593d3292640c47609523238e3d1498790b51f8e219c96e8de1034653f48b6810324e2497c93088d9224e3f048c78ec4a6cf4ec4a0755219d4248f4a90907ca78725bc2f394f09d8b263c7624cbf9dee48942908da91d4232fc7eb93c326ce4ff427090a721994d9e8a2951929b242d47d38ec7206220bc6ce82552186428a65fcef727fa13848538cbf219a539265fcef727fa13848538cbf219a451265fd00d1a6e535c912852118c632ec6d490472a3242e47a18cbf29ba412476392e9249242347d38fb51c22372c154861b1f0e) (q (ReplayFast.packedGroup 6 0x4e7476a8de91e32354c8039109219e35246738f492a324d848a28e8b208e42e49488de89ae7451482390b919e2439a96ccd53200e3cdc7c78ce71e9e4d4a8c4cd5325be3aec71990b29f43398c4578ca704aa430c8ba927716663e8286fd14d2a793c3e37d906f193e3a8c77e8fa7235936369e48c331a6e3d145dd92171b1a4c3a950cf8902c239829bbcdd71baa3d7a6e3cdc71b86490a92ccda71b5247da775d0a709c23bac7bb54b1a0d64c0a775d0a709c23ac46a98fcf084a28b4184909f228e3baca9e914d294e44147428f5d0b563f349fe837522921cd48b290e525d652c49cb8f2f2942496485384e11d62354c7e78425145a0c2484f91471dd654f48a694a727fa3a14a5893971e5e52848a4873522ca3d742d58fcd06ea36149bb8fc3201a305c9508f0f21be462465c92d91ae6522c8c752599fe6461c7f792591d62354c7f994a10e6a3a147ae93fd08ea3d347878d9322523f5c1e38fd11cba45942b38cc307b61be483d9083267a1c647ba93e11b323afc63192e913ce3fec693940f12de475292cd3991e2a44a48c48d7324b222749068f5d06ea3c4c766520da41a3f5c1e38fd11cba1cd47ea93fd1866403498c8e130ace4e4466183db0df2420c8bf933d1eea4f847678e27208e511475254b1a2921cd48b290e51d62451c775953d229a3a147ae8f1b1f9a4ff423a8375035e0b646518d5f04a252c4806920d2202318c7a68f0f230e3f8443d8d8d005e33948b88f511e5e3c1c9138d7304664d2ca6e87cd1b32464419a8d0b1f4e3ecc44c8ea51d16413e712940ea1bf318c78d8f5d27fa3d447428f4d21be3c3c8b290e51ad20dd46199395225246247eb83c706a235cc6cc90bd1732342c67d904f25b63a948298fd8a5b33d7485384e127fa3c6c7a88f0f2a7a45347428f4d244e437c7ed8d69294e3f541ba897505b232dc65c825113ce4e5489491891fae3f441a88d7304662e64348934b25b2243c29d52d9a5b2340c3439317237e46447d98d131a1e417c74a88e723ba40648ea52a1a1ca4bac75891471dd654f48c394a729624e6478a912906a23b329bbceb1228e3baca538557194644a48a48f151e1e4dda906ceb1228e3baca9e914d241a384c7e18d851aa6529ca5091051fde3a147ae8fcd1faa4ff423a83751b263cdc7948f411e9a3d2ca589129231235cc92c889d26324a842b390e521e23bb419a8a0728954a8697593a12732492c9428fa71d4e14dc6368521052e503c9508019278552c6128914926ef4ddc9cc4eb19c7237267bb8dafa4a63672906cf77241a38e49298daea41b3ddc6a993fd1516451c7978eeb1ac6529c88290c11fde4e5c570956b19464032775ceeb1e2a3c3c9f74fa19f42165c99e4fd9996e4ba47fd9474a6b3318c6eb8dd526b1349e974928b1a4d51f6a9e914f230e3fba772d165279206bc85c8ebf29ba41a2836d3c9186641b2a74cda91b4e444c873861b1b7a3afc92088b929d154969128ea125d23feca3a8ce3247a521c73893fd09c2429c83e93a321ce4a147888c0d2a4a503c77290cd228a4d4c82382f724364a1c816947d1d9d549687392e91ff651d49fe84e1214e433489252a59d423422685cf8b27c6400c9f0503f9cba40fa940c0b91c95410e2b39042a2c725bcaa24ea98daa36729dbc8d3276d477e8668ecf228a411a701d10723714e1e8548d1322213a0e86a8e832355495e750923d20fa48949ae9487270e495a802d3fd09c2429c850873522ca43946799004a3bb477470191dea3c7535c7a194d919a53c16750923d20fa0e7c1828f04a9df4ff427090a7219a52428d2c7911fe147fe30d85bb23fe3aba9c6cebf27195306457801921b24a6e77e91acaa6b3e4c9f052a99f1e4f8a6f1c4491c3242029a3cdcb223940fe84183db207d55ae69d956aa07f0cd470c856723b54db69fe84e1214e54bc9b6903e9b2746bc6c99170a21b44ec9b253439eaa12149a153c9a1ae4892703c6fb1c0d501ea0393c8aa633bdca9851779dee45da825cef720954b8e97193c8a6db3bdc9b6552f9dee54baa84cef72a1140b677b902ca9cb3bdca7254039dee500a822cef72089524677b9490a7e73bdc9f952dda5ba4f22850cef721413ff677b8ffca48b3bdc92250b3a1664f227afcef71ebd452677b9148a47f3bdc91f53b19dee4ec28a2cef722894d4e77b9054a1eb3bdc87a505199c633348288f2d26a540fe85c9285274548969e48ef71d4248f47ce907d27fa192c8069225207e383c8868d35268e4b746f192a92a6a14840f389e52602281c1ea88a9193e119480a90b51d464a6ca608b0f29b24694a7794871cca4aac26e94ad1eea3e847d190d31b3a42cc8f18f4b0ee63aa463691631fba300c4078ded2362423484591ed228953be77b91a5221a3a84a7792251b5248f49fe84e1214e428439a916521ca4bac83e864b1fd64a046858f492549342e9e48ea125523e749a392dd2a6a281c85a8d651ea24434a6c8d05201a34d49128c63015a342c7749524a5034f2475092a91f3a4d1c96e9535140e42d4325923d20fa3fac6b28f050bb64434a6c903f1c1e27946f181e7260245fc7e3900d1a6a4a0484b887b1fb2434c90686d51b394a969258ec6a557399499e51a5a79240fc7078ea11f3a4d1c96e953513ca378c0f39301193e3bf445492a907aa489491e907d1f1a) (ReplayFast.packedGroup 6 0x3d549c45365a28a411c85c92a31e6e3d1c7a08f4b26a64234a8c8e0726c94e7673a8e7127394a8e74590472545366675884e1214e428439a91651b313656454943aa737428439a916521ca4bac8f48c6319ca4e6a9acd3591fe1370e8ab8f5f1b8637148e351a595ee46929bbc007220622dc57b93770c36444aa0fce711cea3df45458d671a8a507c8908d9504e247c26a9ce711cea43fea1991d321fd473630d85bb222628cc8ab83fb1b96473280ec50b20d94e765ad8c7523e15116007944523ed47c67f78feaa0774f24619910521824e447f7534f9cde39d47f9522f9cbe20bc840523da47a30cc7a7900d1ace3514849930f244209c49a6922ea0fb4d3c83e4fc39f8641f28c1d23d230640ec2be8fc8a307207c8c1864b23e2453aa43d23d290d50c691e9430a1ff43fc83e54bda0fa3cdca5e5423a84641f283cd07920f9525ea4b907ca30341f491e9180a9db48f4a765373a47a4dcaa19d43320f93a5e74b907ca1c3438483e54b7a47a52da89fd13f20f9522691e9488a90b48f4a425415a82a41f2a14d42920f9425684a907ca94348f4a504ff3a47a3fca7f5cfeb20f948a691e9228a59b48f49664d55a47a35526c1d23d1b0548b691e922ca20b48f48825351a47a4d42915d23d2455451e91e922ea1a7434c83e50c1a47a4302897d12f26a533460558cd099cf3e6c7328597265946263a68e0f26053a167c190f6a6373d1c6a1930ea76b1f249da8a25233d510e7a99442aa5b2a14078931d2a5a4c6a741d2a91f1e327c7028e82a6cf4d7c9b393bca6d341f49b48e85229a54f26b8c9b71dbd35ce63192e91ff635cc924547fa47a40ea83ed23d112e41f26acd407248d3df67be923da47a3564a3f8d712312520470e8ce7228e4e7480e8d531eee138485390a10e6a36049409003280a54a4a0795311e6e3d2c7a68f411d9e3afca1c91ad20d24ba48c59249193e242494d5531a502318c6a98f7709c2429ca9890e72172411c8669144a5373a8c94d55299ae2462480194052502318c6ac9147273a40746c090e51ff654a49d65003a502318c91e8d5928fe35c48c494811c3a339c8a3939d203a360487290031aa63ddc27090a727fe4a046318cbb28fe35648a3939d203a360487292eb26c23c3c6be8d59250248f4a3f8d712312520466f89091c4935f67a595311d214ffe8669176a007503c7fd93ad25d254c479b8f4b1e9a3afc8d6905d200650ea787d28118c651fc6ac9147273a40746a98f7709c2429c85087351b023b3c75f943925d2439ca988f4d1e8249247879068a503354c7bb84e1214e4334a7c4d719aa63ddc27090a71ae23e9c94093ff1afa51fca4d8e1b1da2369c6d48c631af2452c00788a9193e455c9208efd2a8a186c8898ac9213535c686694f89af335e46b88d59228e4e7480e8d811e9a302ca9894649af335c46ac9147273a40746c090e525d649247669529aa524ba26bed47f1ab2451c6be8d790a2a509aa4dcce71aa63ddc27090a7281e3a2c86691449da3339ca3f8d8121ca08544f28ff09ae3339ca3f92f32172411c8a28d531eee138485390cca84f18cca1352819ab2451c9ce8d81227e4a046b88ed1273a35648a3913f1ae2354c7bb84e1214e428439a8d812936522c75f8d99121251fca5193a29da349249748ebf19ce360487292eb2496503c768947f26c24e82a45d47f19ce522c8238d6f2289522e85c92f3a5e636b2a4dcce71aa63ddc27090a7281e3a2c86691449adf354c7bb84e1214e43326b8cd59228e4e7480e8d53200e11d46b88d6f1e9603948d05529aa623d2c75f51ad99ce51fc6c090e525d6337c925940f031a4e82940cd59228e4e7480e8d53200e11d46b88d6f1e9a4a0266fcce728fe360487286fb069a3fc2a75ccdf29d553e6663905929ca53e2673cce72096354c7bb84e1214e4332a98cf191aa654c48034ce79b0243949758d53200e318c78c8ccb13ce339c631947f1aa63ddc27090a71f1a3a9c87390b9208e43348a24ce79d9a35247538f3719cd51fe6a98f7709c2429ca3f90cd26a544f689e94e8a8ff354c7bb84e1214e51fc74590cd228951fea3f8de91aa63ddc27090a7219951fe7a78d59228e4e7480e8f471aa6401c78c8ccb19cd501619a8449280938a6714913b24b154c66a48f1119cd37066e0930ea737479ca98939a9b8334449854ed59b823b529ced39d28fe332c631547fa8fe412a822d1191d4935ce4f3940ea77f4ba47fd92ec9da3360487292eb24964a149d050f79c1e43da9cecd531eee138485390cd273951fe6a98f7709c2429c86652d99d8e0aac1ef8ed29e931b541cf917aa73b331c82c91451d164e7476a8f4926a637a478c8d53200e3d3c6738f452a16356479d908d10823d0ca8c81f316524b6482390b91c1a38a445c847322764364519947f07ce4b8c8bb90e7085e338417b91b1242e058458a82d71fa24aac768547f998e41648a28e8b273a3b54420947f085e45da7a4cf49277e45147458de91e324b646639059273a3b5482390b91aa6401c6b99109219e35246739045208e42e470389091c36462c0078c9f22763a8c77e939f235a54a4a8c50459d4e41127a4d1451e92411c85c8cf121cd365e42083191b2e526a9dfcd59228e35f46bc87e30e9a509a9b2c841165207cc9df93649e93451482390b925d2492466390591d16))))) (q (q (q (ReplayFast.packedGroup 6 0x1c881901b0c364e8aa02ce711cea4424a198f95280a45cc7348e672356030c81a50f59d62138485390cd22894426884929b1d6213848538e711cea3df461990e721ea381c3aa93b9280e403475590cd26a543d675884e1214e43d48669144a1eb43d494d90e71d6213848538dc125364ba47fd8e6d1a1a54647c8940522e638649768b291fae4bd4813801926ca3b9ca074dc1a19a4d4a87ad29b274639b468692e91ff64bb487a8eb109c2429c86650f5a28a546459490f4a21339b46868eb109c2429c8849519219a4512884ceb109c2429c8669108a7733ecc94d92e91ff651d47388e751efa4e8c8738af71e2250b4a035109a5364ba47fd92ed165250148b98e191f2239b47eb92f5227628cc7359353221233c48734e6ba5d23fec9768e071cd539b694d92e91ff64bb4a0291731d6213847368e6727723f3c6e08f651f22386459491b31c42381c73581e3085a3e0480a8f6122963a4c8878c551572501a8d9ceb109c2429c8d990cd228946ce94d92e91ff64bb46e08b29280a45cc70c8f911f6e3ac427090a71d6611cc86c91b31b2e370494d92e91ff64bb4594940522e63864759913b14663e447db93b91f9e4acc7ef8eb109c2429c850873522ca39c473a8f7d1866354c884827f19e24c447d994e89b2f43349a94dc1a7723f3c9598fdf1d6213848538e711cea3df461990cd228a54646e0929b1d62138485393b91f9e43348a292e91ff6546497694751ce239d47be81af1f1a381c6cb908d29ba4034a5f93889b834d4c6a98d3d1b824422959cf371e8e3d047a592b2a2134a6c9748ffb25da4424867902926ca503a9dcd29b25d23fec9768eb109c2429c85087351ce239d47be84751cd24ee4a03939d1b0245c48d78f371e823d2c7578eb109c2429c866929b25d23fec9768b29228a4d4c84691b303e6443419d4eafaa323b3c75290691c0e210421e9132a5674acc94d92e91ff64bb475884e1214e43348a29353211a546470388411652444a735d1130c364e8a959ceb109c2429c21692b3236643348a251b3a5364ba47fd92ed211a54640f991b2a7734ee49c453659fbe39c473a8f7d1866354c285931aa2e33f7c7388e751efa11d47a38d53235d4ee67aa93b91fbe4a6c75884e1214e39c473a8f7d08ea3a4c866914529f245c494d8eb109c2429c86694f91eaa4ee462093651ee64e8c735891b22063aba8b8d08b22e24a6c9748ffb28ea3d547388e751efa203c7f78feb1ad2333499b51719fce45c46a98f371e824d4c8468e071b2d4d967ef940522e64a6c7388e751efa11d49b291af1fc2354c9a98f8d1c3a381c7f4914aa7734a6c9748ffb28ea3ac427090a71ce239d47be93b90eaa109474990cd1eae422c744880f27123fbc12892811fd53a26a7c91451fbe50148b98e711cea3df423a8fe722e23f846a98f371e823d2c9b29353211a54642d88e1d229607cc007913b25f1501694d92e91ff651d47388e751efa3ac4270940528663a246d88e711cea5014a19952925364ba47fd94751efa473480691811ce239d47be8a8b2ad6358c9c451819fde3fac9bd90e69b63501c6d893889d134a6c74493a2a39b39c473a8f7d271212149cb4e899ce239d4a0294331d1254a494d92e91ff63df4545907d239a501c8c0929b25d23fec8149284a303503c8c0940d2019473694d92e91ff64a1457b91cd2536439c9748ffb250a186c7388e75280a50cc744952928ea3ac427090a721421cd47be8a8b18663eac6a383df281a4034a5d95311d9e5464a698ea50a1641e28e6d40f12124732a06cd471ace5032a02d29b25d23feca0293b127fe366494d92e91ff64ffc94293b1280a54a47388e7520fa42548d6900d230240a4a074d99a80e4b64a0fcaf725364ba47fd9285121247329ffd29b27454ec6a0293b1280e3ac427090a727fe4a6c75884e1214e4334a7c941f27454ffea8c90cd2289507e57b94baa7635014a94929b25d23fec75884e1214e39c473a907d276239c473a9095280a54a494d92e91ff63df45458d670ec64484a0f8d4727fe503c6cc902927454ec68069181281e38449d890cd29f240a471453b19d6213848539519219a4512a02ceb109c2429c1f390cd280e4514a02951927624a6c9748ffb281e3ac427090a7219a53e470b950ea80b39c473a9095253653e48a295291efa06bc73491ad201a5374a02908d26a610f44208e072265543e65f8e28aa534a6c9748ffb2a52543c9d8940e9d5f4a6c9748ffb28ea3abc8738ea7281d4ec675884e1214e43349d8550f9d6213848538e11219a372c8a294f92a32543c71453ffa5363ac427090a7219a4bcc9a9529b9d62138485390b9208e43348a251ad9a82359c7388e751efa2a2c3b19529224154b66e38dcd24e534361e39388aa633d04a988d0d1ac64e22686ce891a7639c473a8f7d08ea2a2c9c48f1b15c23d549cb8ef9224246bcab583bf1fde3fac7a8936b24423434667952caa633a2469d8eb109c2429c850873522ca439497591e91ce239d47be8a8b1ace4e245708f552042448424281f126b154a62e69388a5b34b64a075423a84645caa02cd351ce239d47be8c33035e3d0c98580df2091400e7388e751efa4ba48678ffb05ee51d46708eaca36739b4734884123653a2673a8e710ee621ec8f84e6b9cd239ac20786f31d114a066b493369b03) (q (ReplayFast.packedGroup 6 0x339aa5acea1243e42d49fe84e1214e52d46a0950d296a4ff427090a725e642e482390cd228954367679047219a4512a5acea1243e42d4a5a92251ace4ff427090a72a1a2ef48039343219a37daa86d50d275e3c9479692cb28763a8490f90b5296a48946b391211df232646cd90071f5a4682a86d43b1d42487c85a94b5244a359c3a091211932543480353afa7fa13848539295219a37da965c64b290e3fac96593af27fa13848538f51252a43346fb53afa596192ca438feb1ea650ec750921f216a52d49128d670e8248d41329120a52b48946718f191d42487c85a8d6727923b2c9a69294a5974b2c9fe84e1214e4bcc85c9047219a4512979cea1243e42d46a28d4727fa138485392f3219a4d4a965c64b290e3fac96593fd09c2429c7679047219a4512965cf531ea250ec750921f216a52d49128d6727fa138485390a10e6a459487292eb23d24f248028ecb1a3635047a592cb1d42487c85a8d411a363d449128d6727923b2c58893af03514b2e669904923ce338c665933325963cd48d0838d26a150ee750921f216a192c3b9887b2875419e750921f216a192c32b849d2877521c7f553a5aa22369c6d493a52276003c8fb943b1bca4c0a6d9d2e9277e349c7fd8db3281d50467cd87c9276a41fc7e78fd128214ebe9d79066a43f4ff427090a7243e43348a2521fa43e3a8492b929b07b6546495290a31b39487e325921f2a42434ca548fe11d423e7474b92dd27fa1384853882f24f64ff427090a7219a451293dce8b208e503c85c927b28ea3c6486693531e9e3d1c6a19417261d487e90f925727fa138485392a523bd495e7508f9d24ae4b7474bca071d2e4a6c1ed8e5f1d42384c8f085671b39495e94d83db1cbe4ff427090a724ae384c866914529ae411c41790b923c254941ad8f7ca9af4164a728ec6a43f384c94d83db1cbe3a848ed85671b39495ea5493fd09c2429c92b8e130c9654848698f4b243e4ff427090a721421cd48b290e525d647a49e490051d96535c69e8cd32092479c7da8c0b219a41647d2914529ca3b1c823950b136e42e490c9525115e3df4871835b1d0e2f1292bd0cd26a5505e3019417282a495aa0bc60303464f249128ecb282d4a6e94d93fd09c2429c8668fa4a5374ff427090a725364a1c90d8e1321064ff427090a7219a45147ff87672a314a1ea8590cd2289486e94d8c6320224ff427090a707be43348a294e52a164864a07515d9b52369c8bf914b0df6377a90cc82f1212486294dd08318c64ff427090a71f4e302c70990cd228a54643b392a520e548666e58e1f136e3b02a0ad22519c64014765935d282a48645e086b525363c448ae921b01964a1ca7f529ba536498c3e485b720fe536c9865219a82a3d3c9128ce31e324f2476594e7261a4c3c2db8f292446303490c921d268a34ba94dc1a3029e53fe83f8da52619488e9128ce31e324f248028ecb26ba498c9099355244547c67c7874d23153ac67e18f76a7371f8c9f14fd9a276003c45c8f9b23120c64a49501fa03e3f649cd8eb109c2429c8f894ff219a45128f8d1f125364bcc80fceb109c2429c85c9047219a45128f8ceb109c247c4806901f214e43328f8d1f12546451475884e1214e43328f8cc6323e239c473a8f0b28663ac427090a721ea302c7679047219a451287acc6321ea3ac427090a721421cd48b28e711cea3df492492e91d7e52fc9c451f1a1ea3ac427090a723e23ac427090a71c724334a724e399ce239d478594331e9a3e9c94d8eb109c2429c7be8c33281e372c70b8e391aa643347499145136e36048138019238e40c47d994229b03385c7a68e711cea3df46198eb12066551c7c28fd7211a360414780b904d64c44a03908b1f7653147264e399d62138485390cd26a547c6a8590cd228936067388e751efa11d46c091ae9e173c2c94d8eb109c2429c8f88c631c723ac427090a71f2641148669144a08b372c94d9047217244748678d27208a501a71cd4ff228a3ac427090a7219947c6a0790cd29c93c2e95191451d62138485390cca9ff43d4a858c0b2a31407e80f90f51ce239d47be8c33228a4d4ca018e8b2a162eec7a28d3729fe3c2c8498ce11b1a47c2822d0f51d62138485390a10e6a45948728e711cea3df46689399208a542a80fd145208e407a94dd0f51d62138485390a10e6a4594872929b273223249cdceb109c2429c9cd529b9d621384853929b219a451294dd0f513ce542a87acfa721ea4a6c9748ffb28ea3ac42708e711cea3df471c8d9d25da3c5c7b093a321ce406ca07940525364ba47fd901b281e51d497690e719c23d847388e75221250cc75884e11efa0f9c74994072082443aa02d405000e4ddc88194071cd6340477b9047217234146bd93df09c2429ca638d351a6e34e47678dad219a4152a63cef71d16411c85c947521ce3c449428d7b27be13848538ea1201a531ca16950b05ee2434a0789092946433482a4d019a0250a4897501ba5364bb49d18f611ce239d488494331d6213848538e93219a443c80d9003280e0f9ca0f501ba5364e8ca519352a85333847388e751efa30cc88c82f72852403490b930d0206054c8f852ed9ce239d4884943325364ba47fd92ed1d621384853901b03320f9c74990cd280e443c9d1900323324d4a80dce711cea4424a198f9525364ba47fd92ed280a) (ReplayFast.packedGroup 6 0x3c5a287f12a664cc47c993e108e649a48418b4d145a089436a920314724c92998d24726623e5c7cd8dc51cc248fc4df8dcd292546d68da91d5197a169c5a9900d270a13349004cbd997a167c09f8aaf294a403282cd01f1f263d9473086d5137e491c7cb9492a663407c45b83f52662491c7cd8e60a663407c4df8e4f05ae4bfc3a48dfb2662491a663ccc720b248faa86d09f1e2a54327f5ce8b2a16279ca074f7da94e1382a86d511214e427c2708f5d2a7a352c77952f39b9626dc1fd8ec09f4b318c9748ffb2492279ca078d271f4e0feca784df788ea3a82782ca8b1d4149ce5cf8ea0aa230dd475053af92ea3a82869c57d1d4152d66198ea0a43f20cc7505225835e3a829fec8ef1d43192c75093fd244a1384853921f216a359ca5a90d3275e54449398f051bee433466390591f4a451482390b9274e3834979913b2a1a3df4a228feb276e4d4c7a88f5b0aae438494a92349bef4ff427090a7219a37da7bec64b296a434c9398f05275e544475088b72a1a45ec7548f7ca4e73a847ce92dd27fa13848539273219a37da939cfa724e64ff427090a7244a3c646719223200e54bc83392251d42487c85a8d6727923b2c7a781c91e8a53daa97d0cd26a5488e7d3864b296a434c9d795111f263d949118d3125ea22e4239913b001e54bc7108ced26064e949f18de51efa3994a968fd8a4474894750921f216a359c91193451f6633349128ce3196e419c750921f216a1d8c9d78fb70c9652d48698d671d964d746788393132e394c12c85910d4e4a3492f928924a24d0c8a390d11fd601e473290e90c563f448508ced295a3652850d3fd09c2429c8508ea52715488e9119345244a338c78c8cb7275e3edc750921f216a359c9e48ecb1a92243499992bb1ca5401e32594b521a64ebca888f9319da385497a913b001e4c0c9d28de524b24ff427090a7219a3e92939c64b296a434c9d795111f263d94698952f25ea388467688b908e644ec0079303274a4f8c6f28f7d1cca371c9398dcd1fb154be750921f216a35149d793fd09c2429ca9790b925e54e9632594b521a64ebc7c98ced2315488e9118f4f0c9652d486993af1f264ff427090a721421cd48b290e51d92433c85c952f1c1a33b49d25345999648946718f19196e419c750921f216a1d8c32594b521a64ebc7c98fb71ace4f24765935d268a401c6ae94e720ce3a8490f90b5244a1d8c32594b521a64ebca888f9327fa138485390051d964d747a78d491ea23fac7329487242a192c7a88feb290e4f247328f251e3e3d3c666922519c632dc7d390671d42487c85a8763296a434c9d795111f263edc6b393fd09c2429c95d92bd257e4b0496292c725921c7429852c9a592394c982919f0c963d447f594871cca3c9478f8d491e9e419c750921f216a48943b194b521a64ebca888f931ace4014765935d251e340ca7587c929c63ea468a8d17263e469c701864b1ea23faca438e651e9e419c750921f216a48943b194b521a64ebca888f9327fa138485392d3075a504467690509c0743446cd8e03029e0eb492f92d121d218ac7e885eb1e12441c9b68ced1c2a52b48f2536da75e3edc9fe84e1214e4284752936d2a16138485390a126a63a948f69519211a45b4845876715ce2fcc9d9519f8e82032c86880791b46366c6d0931f1fea41fc8cf85eb23723c248838ceb282233b4828521593664854a088ced219a4d4aa73d2952666539c3a080cb0d221dbc46683332686451c95d90d11aee394c03c8d9b1b423a9c98f907f233e488c70185eb2372092479a871d0682470279ad3511e69380e3e49067296a48949da8e031db541468669352a68b3c648338ea1243e42d491287631ace4f2476591210fae2ef4056934520a24fc29d7d2251d42487c85a8d6727fa138485390a10e6a459487292eb23d23e749e490051d964ebc68d8d4129b23ba49fe84e1214e37b49d7864b1b3a362460591e327fa138485390a10e6a459487292eb200a192c798903519b246948cd50359f4e192ca5a90d31e0a39942cb94ad11ca199c4548f9b2662381477e8e6f23c64ff427090a721421cd48b290e525d640d4a85924b1d4a4b6470d95329b133fac6c48ea1243e42d46a08f51252a48946b394d9199a4ce49f84d9d8c9652d48698f05275e4ff427090a721421cd48b290e5200a3b2c9ae8d9d1e5a35247a88feb1cca165ca5688e52646340c6828f31181652448d283e723460fec7f85491a7fa138485390cd29214c8e750921f216a53646a092251ace1d048908c992672401a6ced2251d42487c85a93af29b235046b3929518161d048908ef919322b3c2b192250c9652d48698f051d42487c85a93af29b2359c9e490071b3a4c8c99c8f271e7239942cb93311c0a4d04a774deda19a37da774d2dd0ec6419c89087d7177a02b43a093451dd237b47928cd323ce41449f84ded9d42487c85a93fd09c2429c6a09295219a37da701c1231e12380a8cdd24b25b140d67ca83e7206a468c889919b17be21e46f69320a3c73a8490f90b529b2350468d92251ace4ff427090a721421cd48b290e525d647a49e490051d963d3c87091e31e86479c671929529ce158c3a0930b22423be4965cacf1b464c8a9d7d3fd09c2429c7679047219a45129a1d2251d42487c85a8d67102a48d47ac9006aa1b192ca5a90d31e0a))) (q (ReplayFast.packedGroup 6 0x3c6465d8f4f02a6037c0b595012262411c7888ce121724884966930f1f664f4c9e295192092356c6ae8d8f244e35d49144d5d9ab635549155527a01a0c0c6718dcb21c622bc7d391c720624bcc7d992dd247a3aeaa01d145208e42e486794b5228a411c85c93531a6e4c2484694e529f2500c7b593d29ac33a849128d611aba549a966cea102d634dc78c8f4f226233849108f1102a6362c9169351244e358496653e5a96a3a84825914529f23c649a98f4f29ca4df49f28d3726ae42349b0945502a605ac8988f1119c2446417b8ee12442485c9878d9129da48b497793511ac2489a9f2d35320964514750900d2232411c85c90cea6c338447a28f432a16546471482a927895156a5a9454a6a74d4ca72904b29f245148bb818d26c254649f28255202a41bc605950aa7cb3e9c9f254e5a0965394a079125228a439c82390b89a133424840504b98c6412a86ecf951f2643c49de53afa75e429c74a84e12a7a35346a890dca48b407c8608f9c9af733dc9af4d57a03e433c85c90470e6a3a948b2903b1b93433c8728ebf26be503c7bb901f136e3724750901f18c640342428d6b1aae3d3c6718f19197632e46a2939724424da49a4939f242222e489d8d7b248a54249f84dc99e5e40246e451f79a8a47dc8068e7d18c63f849b794b91ef24f5c6ff8f7721a649cc78293af1d4240343b18c63090a338c6b5862b1a8234c47378d852702453c7f7939726d23f5465d8cb9196e3ec47ca8fa71ca6096496a925b24ba497c8748fc5131e01e4888907f20ca3f3c7d98fd71a0a484c66b9185262e3f3439392371f76389c30d911314662cf489d926d20ba4bec8ff938c9ef335fc7bc84851eed44f65948f91227a5332a87d0e526be543aa5cd01f201a1d8c6b38e6f18c6338c7f79105294e3f242428f76a6df407c9398d451a8247dc80687631cde3f849b7900d18c635fca5c8d451a8247dc3a693d7270e3a8487292eb18c640346718cd11e22485c9ba924b24923ecca0792e91b964d1aa5cd3692416437c242909ca6df3fbc88294a71a9a33dc9dd907f270e3ecc070936f277a503c8788dcb29714e1e86790b9208e45247525347a23a3afa713d0e51c4e4d1c7f8550faa1e503a682d2731d423e546d48da71a0a1f249c3907f1f9e344491b8fdd2356377c00351f79a8e47da8c1d01f1d4235ac7f08fc3073e3cbc88f876323063d64a4f50dba01a2d2c6318cdb21b634bc7e48d6b1eed436e7508c63201a3f848ad8de9222a2d2ca3f91f71a8e436c0eb90cf2172411c8a48ea4a1b7436c75d953ca3ef318c7f091f7201a44547459355219e245c9b48de92172411c8a48ea49a5f403463184851eed4d568069115219e42e48238b4b19b63c6465d8cb921b654f49098ebb26aa359c6978f4f22923a92745cfe11d1547de80f8e6f1fc2318c67e8997199a529c4f391051fde3de48fb9369122e3cbc6a493fd296a407c7828fe1201a33f48fb9369122e3cbca068fd7132e2d2c6318cdb1dde345c9868ccd1ef237fc1ef8d05202e3834a1c4d499a92542a8fbd3fd296a3f844cb900d1696318c66d8eef1a2e4c3467e8ccd1ef24f5c8728dff07be3e9c4f3953d1a0a36a46d3920b1d76384c9d091f7287244ec7595017a7fa52d47f08c6319b63bbc68b930d19fa33347bc8dff07be3e9c6828da91b4e47dca1c913b2a09482e9058ea09ef3407c750874d03ae4da4797920ba1be4e5c84e4e8b8e9a075c74551159d42336c6068f11222937a6a5a86252635436e80f90d319c63cbc9c0848521b53a2e9b48f05203e3a2c7828cbb19723e7475d8d7b281a484c5708d549d1754f4797940d15c2436a6a4d4b51fb6351c6bb91491d494c965708f769bbb37747bb4df3978a37cc3f04cc7998e441284cd51106a24262663d34f1fdd407682387351f163e14752901d20d14e366a38d4127194fc69f88f9d2a1a4b747c9900d1ad638349f08b4d08e6420c87183db240642d4663876318c6338c2428fc9294e138485393250a4235246a38d45219a53949a99361281d35267508d05201a35ac3b18ce3090a3f2465d8cb91e3643348a28d49244234749a483032422079c88c9352a64b49646635205a03e003c9cd81e7231248126a4cd4923794d36750900d1ad61d8c7e48f1b20423cb47ac934c998f3e747c993e11172331c9f991490e6a451c27090a72199480e80f85671cbe480c8ed5147aa7a459487293daa69b3a84782900d0ec64884890934d0cae451a7e4d0d31f91480e48b89a324095436a8693f11f3a3f3c46983e724064c948a28e8b2a1637a46059518aa1b407c45b8f492a1a0c14902550d916e3d24a864f7d937e3ada9dbcf9b060a4352a86d01f19ce4812992d325216254348665325a64a529c27090a721994c969ad93ef1fc62be48785203a03e3e4c1f38a2d11a62dfc45b8e0d27c22d3445c84732106409c93480192406234c9f88f9d18c64c9412890b1276e4df47be532598c63e4c9f09027003238341f388d31f9e543486691451fd60bcc9795203a5e241647cd82d7240a089490193252416033c1688dcb1f4e3b02905d01f116e2dfc7c993e11172234c1f392f120b20b5c7cd9205044a11cc9348a2d21062d34901932515de482c6858f7927e6405c8138e0d1eca1c640b191b5203e3e4c9f088b927e611cc8719027169a38347b28b7f116e) (q (ReplayFast.packedGroup 6 0x52d439a8ecf2a3235848344f7fa96a42d4aa554c39af6530a6d7cdaf1eed45065b295351f26234c8a04f69946622dc7b48f7f2ab9335666a92c32639335666a8c43238953e62e68f76a413407c1ad9208a3eb186c59491f4a6a70bcca785009936e40226b0d3d91d4933267508d63201a34ec78c85cd199a4cdc6648f2b1e5a35828bbcea52a3142d680f9373134e42d29f2ce1d1cbe42048ae83daa9cb53949f28de522ed5396a5a901f29ca372c9f28fbb26a653e48a28f3b205a3e9ca728df9201a4f949a994f9228a45dc88294b51bd637c40408dcb1c2226dc8e391570e32095486180191dfa329c7dd8f3b28163bfca8a8dfd2a3234f498594551fc24b747f083fb07ce47542cb90fea5bb4b746ac8f971b0a399495592431f3a07dc5258ebb0e7e4782882d3d3208e42e2816d3092622351469e9519223a3e4c81690b522ee4414860808123a535666ac8ca69bf353949a994f9228a37e4a8c8f7327ca10bc8bb4f73a11a372c7b94df9a7ca45146fc94b5244a53949a994f9228a3cec9f28fbb1a6e4c2c7f089b729ba3f5c7d38edf296a489482591451816542c7d394dd1fae4df49a9922b1f724f947dd94e529f23cec69b93091f66515498589b71c2242d475d92dd1b96407c7f091c7115e00649338e0525fe4d3c746802f1b6d4bfe80f8fbd25fe40ec1f38efe9bf342342179176a7cb52d49128ea1203e53949a9904b29f2451479d89b71e323d3c708937d27ca37e46fd8d1d247a360c69b935720da4f644398fb31fc23dcca8c94dd2456302c7d38cc91fae542c8e39221003209546c58e052186476c85a8ebb1fe64d3c96e903b1f2a0f9c9db4d839d4248f4a729353209653e48a28f3b27ca34746fc8f191e9e40346718d8326c2546469e910b244235b45e086b51816542c8599177203e3ecc70889b71212471c12a90c300323bf44578eff0c363f3ca8a91b71fa64b8c7d091751c7e39ea971d27325c61b2c4308f9d22224b72859cea129ca4d4c82594f9228a3cec9f28d831e32403467193612a3234747a78d3d22164eac75d90b31c664b7a7b9d06d1f66502c9e9904721714b8e69e945525c54d867d98df928164d84a854d83a03e4d4c8258f1929ca53e48a28f3b27ca34748068ce3275648f46fc89b71c224df46c18d3d2a321d9c179902d1ee653949a9904b29f2451479d93e51a3a45dc7508fb319c63c642f3952b1a8a3aec96e911923793dce8e3940b223a22bc00c950b1ee63dd487190271e1a37cc8398e931c8e443c7218ffca21f3a8475d953d09c2411c85c90cf242e513c7e8926b221d360ea5a8ea1201a338c78c8cbb19723d3c9109093261e4c246c58bc104fe360ca369210a7573a847a78d45275548f6a729353209653e48a28f3b27ca37e44db8e11211a10f491e904b228a4234a72935329f23cec9f28df926fa4b34a018fb3136e3844a8091311776542c48494c1238d4b36a5a8d371e764c3c9669308a47b3e9c91e95272a16302ca8c8f85206611cc87e94f321b2438c93788671be645dc25f94c92362035c41592fcaa573a84a5a901f1e9e4884849930f1b16359c7ce90b526e64b72a93d4f929ca3dac8bb523da0965394a7c91451f4e42344db8e11238e0064813923d29f2549ca72523daa1640cc6059518a0673e1481955279ed645da9b0cbbb219e411c85c4f3b9e764d8484653e5a7ca5394a7c89b7228a4d4ca93923d25ba54ac6d9906d1f6653948a294f9136e4f9491e92dd2a5636cc9a995271ece2424a72914529f226dc9f2923d25ba54ac6d991c90c3645da8e4d225203e54aca729353209653e48a293e52a4e48f496e91c9136e38449be8dbd1c6642cc889949d276611cc7289460a22754649159537216a43041f3911314664a9c6628e510e9136f69f2923d25ba5394708904b29f254ac9a991452a4e47244db8dbd2a32527471494bb276611cc21290e324d246dc99380430e913d9e83693d3208e42e26dbd0c107ce45ea6d9c3fb1b6536f69a9937d25be48aea5a93d904e2292c915552ba9ca412ca9590e529f245149f2923d25ba3eac63687671b7a36dca8c8c0b2a1646947b355159eea54527b3d01f1c22372c97988af0032095477e8ffd1ece398c7058f6f1fc9472680f8e1112de472463687672a32302ca859545115e3e847fe51c9a96a407c912896f136e38446d9906d27b23ecc7f091c9115e095487190c30e92159c7fe8e5b2102378c7eb94dd2a314726aa291c92a160bcc60595189b6738447d583031b96438c45790531b6548f6a9394e5209653e44db93531c224df491e8ebb198e53e48e88c6d22994746a5a92252a4e4d4c9ec8fe120da3ecc9be94e5209653e48a2923d1d7626dc8e8901f1fc25394a7c89b726a63844a0e94b529f2539417989b726a64e4492282731dbd50767ce8d85005e49149cf88b908e6438ca0e8748a3a35464a6e8fd71f4e47442b3914c998f331c636914c998f0c0c87188af1f4e40c28e8ce110e92438c45782a723a2471a7ced01f1f3948f6a5a901f247a31b48a6523da47a4f641388a4b1f3948f675089b71e3232e4708900d0606338c6e590e3115e48f47d98fa7238d3e766638f9ca4574894a6e85cd1aaa48aaa93cea127ca539482594f9136e451478c8cb926a638449be908d087a549c825914529f24d4c9be9403296a3a849128d37211a) (ReplayFast.packedGroup 6 0x32fc9244dd59c1a32fc7144ed58a16433a82cd05924893e1e9df8c6325d2279c7538f87249136369749249277e318c8738f1119c23d149e98d371b1a424c7ce5195805e3e72720ce412329421e7a494311c4946768ce8e6f210d45de7a58f4722ed55767a48daf290238742b3916f23b63ac457a8f9b1c0a5572a88ce5f1e9236bca408e1d0ace45bc8ed8eb10df241eca568ce70f9e447ca88909e9baf3fc46eb8dd51da93f8e7f1935b19a643c283ec6330a2a41f27cfcf9f11a65572796cd3b28b64484910c49d1f39425e3f1874d20f944b68a48734a6eb4b64605924b22924bac39a916521c938f65038e5f14563d2471e917b1f861a4c2cb94ae9e9314f46d753b7a27622dc84193b6aa130f9ca4e88b92276420ca8488b7276f4edc9038f491b5d3bbe7778f2f299641749ba5203922e268c758505d9c2637947c9905d2276420c1ed92031b5d4dd663183df13ce532c9ba916522921cd29bad3751d7e3a9c8674d3999fa529c9b9942a9da714f472f908123b61cfc60b94af248d3bbe631911f1fb63bbc85a8ed31a7221ac89690cf2172411c8a48ea49da7447c6318d3910d6336c78c8ed31fae3ddc6b19097077e48846668f2d266d3b4e88f8eef093a195c7ce953d18c621ac4f38fdb216a3b4ca658e831f3636bc83e8c6d27361b54112800f25624ebc8664e839c1e447c777849d0cae3e74a9e8c6310d6279c7ed90b51da63f84a658e831f9e3a747d9918b193e381473092b7223e21ac7418fcf1d3a3ecc7328e0f231645fc9978c9f1c0a398400788a9254e11947418e211b52369c920852103ce36bc6368e551c9e26fc3e78749267637d47c092711ec54ade83e86d51b5d4ebe07193aea4e3186c2d892709d0736a46d390d51d06001c11a92b724ee45fc8c481e723f53bbe7bb8c6319b6447c4358d39225a532c6b1912129f2279c7eb90d10caa3bbc7d38fb30c4a437486790b9208e4bd475f916522921cd2741c7e31d054e4e40a9392a5eb383497a84732276003c83191491d49418e83191f124ed532e631936929964da488f94011f8e2f8c97c85ad16b631d47ce953d19fa45248a552f9a23e37a47098c6307be279c7d58e5f2292433439a8e9522ca3e9c97c8de52a323afc7528d73290245741ed93cea5f31cd48b28e5f1f564f441ed908325f2546475f8ea51ae652049f2540198c64da488f8cdb280248ec2d69149229548ee6318cdb223e50049b48de92292452aa65cf2f1eee33349cb5481a902075c05d907d294d541624290209da734e48968fab1da63e2c7c693bd07be43c2769d0cf27ae43949af93bd1f224b6475f512d99b644b44868eeea297318c4f3873522ca452c7698ea52a163e441ef9518a2971cd48b290e525d647a463189e71d4e433c9de935f2172411c7528e1d22965414a658ebe9da743949758fab1f163e34924924b25d24b6475f54cb9ef63ddaa82cb292a0a379619a8daea29738746318cbb197236a46d388b92276003c80e930322963794a658e78a03b075c05d9246a803265ca005023a706529c9b48d391e8e408c987850b27794be63b38e0d25f2527492492e92172452439a901d22ca43949de51419f3e45027afcc6301063b4c7af5023a6d2416680f802f269d3d466d78ce70daa3ac299ec27114963e7284ed09d294e54f43b3900d1a76358c99e909d1ac6318c7a88d851eb237749188ccf26d22d943b38e0d27ce43347c986d51fa244ec45b9059227622dc45c9023247648e471987671c1a1b547c990ab1e92398407193f72a3d4166730911f1f3e27ac84f533d9fe63e7473284dd1df23f5c57093691f2654d47cd88b9227643f499e88b721aa398482c8e5511ea4964978852123e9333e6b1900d1a763c649cb8ae1199e3be41df92209e0b3d54570887b1bed5036782940ca03f407c81d53b5a4e64ed2a5ad4b52635504ea5a9412a887510c7504cd199a23a82ab5cf052ad54f66a5a93d89e5f407c797536ba6d63a829c8d4b5272135dea5a8d76a77749cc9dd542ba96a50aa967d273259d446688c8ea09ef748947bd5137a26e3a82a18d01f28615126a248ea0aa23544493e5021a0423a82a5fd4bf1d4143268648ea0a72f4e5c7505537a44a54daaa5d4b52a9552f6a5a94bca903407ca4054dda44a5372a84d01f2a114d5ea5a93569d5b3ab47505507a96a541a9b9d01f26e54f769ee8ea0a8b73c14a2d54b7a03e52daa44d01f2911521680f9484a6f74dec7505441a96a51029f4d3e91d41514ea298ea0a8034ff4a00515ba2b63a82a16d42d1d4144ae8958ea0a89f513c75054a1a03e528274ed2731d393fce80f8ff2a72b4e547505337a66e3a829c9d3931d41485e90b8ea0a16342c4a7250f9a96a43e2849d4b52125481e80f9206a4ef407c93b5247a03e491a866d0cd29c9434e8699380a44f489c7505231a4623a82910d2211d413aaea5a8eaaa0c33c148305049a44a4122669d22519a53b86a5a8ee0a06f52d481b5311a96a4c42987d4b5261d4c36a5a930c9bef37dc8d7530ba96a4c2a984d4b52611487e90f8ff49fcf37dc7f351a19bee4682779d5111de544469399110a16f49cc85b4f07aa223c1a725cdf71c95434678290d0a2433c1489050a9a4e642a283fd27320fd419678290649df33c1477c50979e0a425a777d3fd1ddd35866648f76a1571b5485593e69d9f)))) (q (q (ReplayFast.packedGroup 6 0x45948a48734a2ef435c8bb8fb7294e50c49b49497223e3a64a3f953d1f3a5284a408fe12292528c9b48e99269e411c39a8ea522ca3d1c6f494f1262216dc6d2907f181a355c76454f187260bdc6e48ec8a2ef4efca518e13294e50c49b49497223e3a64a9e8f9d29023f8482391490e6a3a948bb91651bd251048728ebf1f660e4c0e482f71a7a4d7c9de8ec928aa503c48486cb105e53c483491572982496271ad2eb23d23d2c69a8f77297e0f1c6318cf519a638d2a50ce6528624da4a4b911f29023f847e386d32942447c36993d107b63b04872916522921cd2760d2eb23d2447c5a58fc71d823394a51940f223e411c63193ad2232452475253d19d2a4332a50d4a127a2528c9df90471fae37948a487351d4a45dc8b294411d7e198c69e8fe71b3e5152a50ce95219933966728dd69d83384c8088dcb019e3e9c7605497a92e5284a534cf19ace35140a49120a08738646f28daf2406410a766d2eb1d9a492c9248cf1250a41d267accf519f642f27c4cd3b1e8e052498581fb1df14a8643692a11f1221747b68f7c9fdb372c1798feca1f3292c87c4d2d84e2359477c520982a63e72a57ce131172420c81394af07b64822918c8d3276d38d667291e6a99b44ec7d394cca3374d4c8cd51fb9b4e36a48fd5353a6a633d46798e34a42f4c3c9868f2b1e52054c7ce8103242e34b491851b182c246c29a9d1e926a645948a48734a6a743949754ed39e92435445b869320f63b4c6d74ffb96b63e72a51d0b9277f4efc63194a325d23fec9a992911f1a503c75390cea9474d4c94893bf1212528c9d14d8da13e4332948d3bf18c64a446c6937f1d764efc9d185bb1f4e40c49d1935303ce363475d818d1c36329c12a9015203a4c029bfd37f2a7a138485390cc9b1b363427090a7219936369748d8d249233849a992e91b1a49247c693bf18c63feca078ea721cd36369bf953d1b1a4d4c9748ffb277e318c7d38ccd13ce503c6e590c3248a3e3c9d193531c364efc0c685bb28f6462a6c6d3bf18c64dfca9e94a726a652249228ccd218533869df93531212528c9d150c3a72e3dda9a9d353219a429c270937f2a7a430c75d920b248a433485384e119c24efc6318d8d201a4ba492495191ff6279ca078dcb1f264474945911f19a2439a910c657244154669bf90cd214e1384a9e90c31d764efc6318d8d25d233849248c0b229254647568fb10e6a3a948b28f451a8a09c475f93d3261d3ab67528f9d27a635145258d76a18736349748ffb19c249249df8c63201a279ca078fa726fe433485384e12a7a20bc4db903104aa430c7bb8daf1d5a428a9a9d3bf199a318a6c6d0cd214e13846d793bf18c64dfc86690a709c254f46708d8d22923a949a995191fd6385c7d38d27248a402488f8b65148241cc81380191f494d4e9748ce124924efc6058c629a4f4dfc86690a709c254f46708d8d22923a94804911f25d24924a5393bf18c633344f38c0b1fd6349ca8c8e171eee36bc9cb8ebb294225bc19a9353214a4772804d37f219a429c270953d19c2363480491491d49402686690a709c2402497493bf19c249246058c62a01354647bb90cd214e13849bf94a724a64efc9748ffb1faa3bbca0782f321ae38444db953d1b96402475d8d6328b63b0400c8255204e4ae4aa3939f1c8e467489f909ca8b734ec7e3886728b63a547ce88d920c133869bf90cd214e1384a9e94a7277e318c67091491ed2447c7bb911512123a0c8f58cbf214e1384a5f9245269a35ac3b185cd1e594d368438eba997f32fc9df8c632232433a65fcea5197e54628f5d1151d064efc4848ce118c6433485384e11eee12147b4911f19c64dfca9e94a7197232fc8f594bf269a49148438ebaa3d74efc86690a709c23da488f914919c2318ca8c8ea52232439a65fccbf27454d362e68d412699445686690a709c23da49df92e91ff6503c88a90ce9ed34dfc86690a709c254f47b4924523d647a49748ffb22c6503c8a48f771ef652d479b8f911da952d69df8c6325d23fec8b1940f1d4e439a76ad5191d4a350c76a94b5212646527b4d2e91ff6458ca0793bf1f2a318c75390e6a2c733849bf90cd214e1384a9e91631d763ddc94593bf1212318c9bf953d294e494c2429397248a3e541f394b71ed2455c1fd93bf1c2255128b1d3bf19c24dfc86690a709c254f4a538c631c3e52844b7916304aa430c78892531d5a4772788d0cd214e3ddc2704ead890a3f5c29e90211eaa49128eec56723b933869748ffb277e318c6708f911baa503c75390e699c343348a4900d26fe429c270953d294e4ba47fd93bf18c64e8c8738ce11d5a4efc63190e71e224e8c290861b219a45249bf90a709c254f49748ffb15ee548c87391491d8e4032a91d40f1212384481495231f9e0f9c15a8eeb194e0064922909f21de3bf48bb8f572a2a42648588f76a13342647798f9d28fe3f4440792ab1fc2392a756d11f222a503c484902905523dac7568eab1d4a54647c3908c9d5b491484381991d76427c75682f71d4a546484694f929b93e1ea9b8f769d8f3eac9bf90cd214e1384a9e94a725d23fec9df8c631b523b1c7c38ea72a323b3c7ca90591d494e6e6b58f59102a48c2741c2a92745445688f8c631dde445480650f19dde503aa82cf552a09482690491da997f4efc63192e91ff6439c88a8cd1281e) (q (ReplayFast.packedGroup 6 0x50b49de8fcf0332554c8544d09a91e420c1ed91831c1a447c85a85ad26e6397c68493690e7e52ba9d6d4a3275a528c39a916521ca3db48238ea5223e3834a47908307b63f1c86b91831f6e3eac91794f11e5e42d47bb8d452726533c6bb8d5f1f3a434ca9e53ad8e6a459487292eb23d23db48238ea5223e503c9ac91192759523e7068fa720e62d346d750d3a1a6338c9ad4cf19e5e45249b4876319e23a927e3d1831f8e1d8ca478f2ea1e3530c6bd90f0a7273d649c94f6d9eda39bc7c58e151eca54d473e8e21117244ec00792052552491c7328f9b1b8d54d6a9a8dae9b8f371c6e892409cdf2d946d74f6d9f1638549b48f771eda39bc6c28fc31e5e4c946b1940d18c65414806956b1fde453ca668d4b1a9a36a46d393691cfa003ca22918b223e532c7d98abf216e02e49b8540d9f8650347974fc39eee36bc6f28fc2a81b4da47bb93971ac64c946d78b4d1eda39946c28f551c2a39f47de912d219a452439a916521ca4baca6191e92a7a3e74ab58773201a50348648c991bae427c83287cf1f46366c99791a1210645fc85687351e6e3d047a692492a164ba475294b121713db67b68eb11b5e3e2c70a8e7d1c423d945a693e30c76089400788a9254e374475a94cd247d3db6a518f771d6236bc9b48f551f16385473e8fb71eda2d349f1863b044a342c4548c9f08ca3f5c6f28e491c823a8c79790891d6e43348a48d63214e1cd48b290691e8237dc9cb8fbf0d5a176c14f91472532461c7e78f049bef447c55f91a11bee251405c90ef13b63a543fb9065224223646a3900d2a1e456a8bdcdaf22f6435436a8f9b1d61552e2d6954a9f87480c6858f8b1f8640fc9f050019a6a3d2c1079496a1ef3e3c4df90f720023982868d3732a964ef27f0d09f28fe51261389448a2b7456ca3f51839eee4efc73e92031e5e348c88f91831b5e44445b28f9327c2480c7978fe11ace1d8c86891211a8a34c49cd911111723e5ca5192031e5e3f846b3876321a244846a29111208e4daca53948922923a927cbcc6327e63e5ca3f93ed212e37fc8a35183a7d6480c7978fe121a2533a691d111060a0e7c7584e7da222522484b94a69f2f44447c98f651f2e399473e8dc71ba248fa868d4a324063cbc88890471abe43446918d4523061d348a48ea4a1a3528c888904721a233cca5190d12406357c888904719c6460c3a691491d4933ce67994a72912452475250d19fc2480c79787631ace43449cd8f1b1e9e44dc6d18ce326d64eaca9e8f9d09ba35dc9a493789b473f849018f2f0ec6359c8688cf32a7a3e7426e8da31aee40dc17b90bd21ca45948a4873499e74d6c872916522921cd2896d12d197733e48b290e499f333e465d8cf321793a6667a91490e6933d665c916521c932e665c8cf4a6d7338c88892031e5e121486991830ec60c1488f5111a19a4da4888936b222254f4a5392031e5e4da474c9485223e34ec6b18f769d33528c9b49111294e480c7979325208e407c8a48ea4a6d74524a518fe124063cbc992953d201a504ca53904726d6528c9df873522ca439497591e924063cbc9928fe1201a5034a9e9047299e3a643b18d451a8251fc7ce90652416437c7528ebf00f2366c6d0899d259e3de45a68e951fce47dc7d9935901723b346e5945ea6d73a94a42911ea827359c6a2941319e23be41328da326d63e72a2fc0cf28bd34ee9018f2f1a764c947f091212ad63ddc4358f9d26d64dec4f580f127ba3c1280fd01f1f1235949a75111a222447c9b48f252292528c9df92031e5e34ec83e93691fc2411c39a8ea522ca3d1c9ec930f21ca41a47d9935b298635ec71a8ebf297a07cc7f6940f13ce408c9e293da9fdb0fec7f64e359c6a3582792d2031e5e41f467b8f251a8a4e1a792d2031e5e4c947f0900d1ace448464c93971eed44466a58d4d24063cbc9b493251fc244449b48f251faa45948a487349fab4efc7ea8d7f19fe33dc9018f2f26d24c947f090e526b6530c6bd8f191dde503c75f8e171eee3d546fb8fcf017244f49c15111a01a50343b194cf222234c46a080b92a1e45948a48734a99f359c3b19120a27b533c89e4f25a14e3c9443a90ef1eee3d047a68f471fc2480c79793251a9e33dc9cb8d631b5e4fbc69d8cd527b94fbe6a6900d259e54147d9935b27de4fd4872886d00b214a489993d69e4b3d347a38f251fc2480c79793251a9e352c67e8cf71a9a4eec85b876310d646ec0c292d71eee4e5c667931caa1f4efc67b90e51d7e530ca87938299ab21ac89053dd9ac64e5c7928d3b22423be43b183bf199e33549ee4d4f9a96353c7ab8ab91e0e3ca46fb5203a40650c49b45497878e4122a18d43122ca452439a5431a86233f467b9497223e5204872935b2986436c9df943121ca35eca61935b1afe33fca4b911f1fc23bbca078f191d7e3e9ca188de5298626dcaa39027003240c286dd00d21b63724a5f8f769b9337249c34f199e323d2c7bb8f55199a0f1ca9b8df723424cdc43a8ccb1a564c549138d750d9d50c6a519497223e52047f09047294e50c48bb900d294250ac8a48ea4a8574da4a538f4f1e8e407ca1593571d564d3c9af90bd1ea633047788f1924224d2c6659226a94343948b291490e6939e6a5190470e6a3a946f4942b2a964d5c755935f277a41a47648cc11de2503c6d38da91ed639e28bbd17721ca) (ReplayFast.packedGroup 6 0x1be457a91e720d245fca568e051e7a296c9818fd10f9e39847dd909f1fba487c7ae8ca31e423bca902d3bf27323cbc72f8e7d1f1e3d247078f6d22921cd48b28ebf1b5e159c8ed83db20f640448bf92051f4e4c0c8cb85a720614e669df8e0f1eda452439a91651d7e43947c78e7d2732447ca7c94cf201a3b947d38e850632003c4548c9f1d463ddc6648daf18c63d7c43693f305562be46e793a11fe20d346e154cfa77e3db475f8d4129f243943b194cf244254f49ad8ccd21a54e669df8f6d27323afc8b291490e694e66a5193991fb6411c8a48ea51f1e36bca9d94a31eee36bc6918ccd22921cd48b290e51fb6411c7528f8f1cfa43349cc94f91ac64e547d383df26ea50d484f8e1b1f3e4ddc7f8553b9e5e397c7a48a072a763874a1e8eb09a47528c7d38fdb208e348c74c912d22921cd475291651f1e4394975943523d2386c8f382ab26b14e66a518fdb208e2dfc1f391491d4a3e3c9bad3bf22921cd48b290e525d647a47b68ebf1f4e50d470d93752732253c9ac4e1b9b96386c1fd94951dad50d64f28215286a4b627edd3bf1eda3f6c79792031e92530c8268e3d07ce452439a916521ca3afc9758e251f66541c7d38cf926a6466c6b88ecc99f333e49e392d89c4b480c7d38e2519f24b62826d4c3209a0f9c71e504da09a530c6c68cc125d640347ed8f2f1d223e9c67b944f2336529c7d990869b1b363471ed4c31fb63cbc7a48e5f240636bc7bb8e3d1ea2393c83d8cc29b1b234c6c6504da77e3db48268ebe99f34bac8f48cf91972492c6058af923cd3306872904da2ca452439a4e919d22413466054c3a98643948b291490e693d0e06f900ca9873f6c7978f492406530c7a189b71f4e3b7a7a1d11f1e864dcca538d7b2986318ca0790f119b640345a58ccd1f9235ac7bb4f43a986447c7ed8f2f1e92480c7a194411f66189417b81c926be4d9c8275441a77e3db4a2091490e693d0e9df8f6d1e863afc8b291490e69530e88f94c3294e54f49b98d37201a3b2469b900d2986529c9b9953d25d647a467c8fdb1e5e3d2466882f7181a3b34a16912b1f2a3ccc7948dd727d24c4470f882f1f3a51fc6d2943d1f9e42da764cec91e46361c7ce939b1eed361e80694a726e63f6c79792031b0e16dc9da8ddd26223f3c7cd8e131e6e3b4a69bd4c3294e4dcca9e8d371a723b2417b92169fb74efc7ed8f6d29f23afc8b291490e693f6e9df8f6d1fb63ef475f916522921cd27ded3bf201a3ef47b693eb1e8641246b090f9065e3f8c696947c9fb74efc7de8f6d27d63f6c8c18fd71d3244b48a4873522ca439475f92eb1a363d0c66991e923ce338c60593ab21ae4cfc0878d67216a4cf488f953d298635ec9c192d907ce40a49ed5183a306452439a5183a77e435c8c18fbd1eda4fac7ed8cf5197645948728ebf25d6346ca7c8f4323d23e9c66991e71816338c9d5933f021e359c85a933d223e54f4a618d7b27064b647ca83e71c224bcc8bd8e050031359e6b38ef922424b2c9854f6da946411c7b68d09219a452439a8ea522ca439470c8f2f1a8a40348c193971c1a530ca539253294638647978f6d208e4524752873522ca43946a2900d272e530ca9e933d1fae39bca099368a4a73ddc9298b4d27ce528c70c8f2f1eda411c8a48ea50e6a45948728d45201a4e5ca61953d267a4c94a0953e7a6d24f9c8a0913b1fc13516a518f6d208e45247528e191e5e351439a916521ca34247c28c630ece3d3c7379369203e3d1c0a494a7261e4f646bd94bd1f6641a47f6940f13ce408c9e2949c9e9f528c7c2939718c63db482391491d4a38647978f4f199e528c7c2876718c6386479791490e6a45948728f6d208e3a946848f93274e5424239913b21064edc86c88b716fe339c90392a120d24f64836933d1f6654f47f68d7b26ad333e9b48149199e3dda9e2d3c521fa47ea950d2a11b5d4e5ea518c631c323cbc7b6904722923a948668d0923063ddc2428daf272e3e9c52093691f2639bc97b913b2462339ca86909f28923fca7c2d4a31c323cbc8a4873522ca43947b690471d4a530ca538f851cde407a7c2d4a322921cd47b690471d4a3864797916521ca530ca9e933d27b241a47c294a71a12379445c84732276420c9f990d924ca407c19394b7276e339c1f38a2d240e4cac42e91b09fc3339c7f04de5a946452439a8f6d208e3a9470c8f2f22ca4394a61953d267a4f648348f85294e3ddc92986491f4e4bda70cce191bca480c684951307b6420c6d78b4d1f4e41ca80fd369264a407a9abd40f13ce4e0a684d14929463424806911f1eda411c39a8ea522ca34e49ab90e520d23e14aa593691baa529ca9e93732086528c88f8f6d208e3a946ea94a726e654f4aa593690e6a3424806935720d245948728e0d1dde41747978ee126be4344a078f6b1c51410e7648ee11e5e397c8214ee19a6e3b8417b8f2b261a514c9044dd5a946552c9b4873522ca43947b690471d4a3424806911f298643c46ea905d1efe4e0aaa5d4a30e6a4594872911f1a1240347b690471d4a34e42d6954b1d5639e476493831baa43c2684d4a3223e3db48238d091fae37947378cf09a13528c88f8f6d208e45247528d09275a1894a5191490e6a45948728f6d208e3a94866911f1c1a523c84183db1f8e44ec45b9183275a350c6f4930f26d23cdc7948f4522f6))) (q (ReplayFast.packedGroup 4 0x44b474c9111201a479c6698d3f1bae372c4178f551ff6447c8bf908123c2391c8a64f55a77e54f49928f2f225a452439a916521ca4bac8f48f6d1d7e3f6c9b48f4b1d3240348f38cd31a7e375c4178e131cbe346c86691111eee45347aa90c92042159c84f899d23c2510c83d8fa328fd403668d8fdb26d254147bb4d419a363f6c9b48c632a0a3dda992d3bf1a36452439a916521ca4bac8f48fdb26d23db475f8f4b225a3a649928d4119a6479ca828f769a37528c9df91490e6a459487292eb23d23f6c9b48f6d1d7e3d2c68d912d1d32411c8068d351eee3d548009537078e525c8f38f4307be302c6658ccd266e34ac6b4922726964d442ef9391277e528c7ed93691eda452439a91651d7e403489690e525d647a474c8f772002479c6658f4b1a363d541e38ccd266e34ac9138f1d1b5e358479785671c26397c69a94971f6a54dc834911120d63a147c1800f193e41ec7518def23b54e46752939128aa4c249168cf719fa46328bfc3db22fe404437c8e212ab608547b891cb1bb64c027d1cfa30f9e4cb27fdcfdb26d231d47fd4fdba9463f6c73e904722923a9273ed3bf29463db473e8f8f1d3244b486691490e6a45948728ebf25d647a470793991e5e397c7a4916f240a40346d78f772aba3ac42b38fcf1f36476ca8890f707b6) (q (ReplayFast.packedGroup 2 0x45948728d1b2a7a528c9ad95051eed528ea5193bf2a7a346c8a4873522ca439497591e91fb64da47b68ebf1e9644b474c90471a823a9469e8cd323ce54147bb553da77e3db48a4873522ca3afc7ed9369078e3dda6a0cd41277e452439a91651eda3afca9e93251e5e384c72f90e525d647a47ed93691e96) (ReplayFast.packedGroup 0 0x86690a709c23f6c9b491490e6a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40000002100040080041000000000000440000001040400000400000200 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40000002100040080041000000000000440000001040400000400000200 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have b36 : plus l z d 36 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 36 = true ↔ _s 35 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 35 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j11.mp) (eq.mp a))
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
  have b78 : plus l z d 78 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 78 = true ↔ _s 13 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 13 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j13.mp) (eq.mp a))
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
  have b100 : plus l z d 100 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 100 = true ↔ _s 35 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 35 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j10.mp) (eq.mp a))
  have b102 : plus l z d 102 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 102 = true ↔ _s 37 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j9.mpr trivial)
  have b117 : plus l z d 117 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 117 = true ↔ _s 52 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 52 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j12.mp) (eq.mp a))
  exact peel_all [9,34,58,66,72,102,106,156,162,175,186,200,205,234] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b29,b33,b36,b51,b53,b78,b81,b87,b93,b100,b102,b117]) rfl
