import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 64328208916533)) (leaf 46734143692805)) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 4489645)) (leaf 96218475782191))) (.fork (.fork (.fork (leaf 154) (leaf 136905775440055)) (leaf 98)) (.fork (.fork (leaf 990414902064898750246514917392) (leaf 4268551)) (leaf 69825498701855)))) (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 55810695)) (leaf 4424161)) (.fork (.fork (leaf 4276601) (leaf 53331750395921)) (leaf 767577834835439091427274276886))) (.fork (.fork (.fork (leaf 105015642808487) (leaf 16084238292916330507)) (leaf 130304007577645)) (.fork (.fork (leaf 120406926319643) (leaf 931005867666333557036501762104)) (leaf 4227341))))) (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 41743278143)) (leaf 35738356211759)) (.fork (.fork (leaf 69827243728991) (leaf 4325753)) (leaf 4456945))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 137997233135739)) (leaf 127008023060679)) (.fork (.fork (leaf 443643552467) (leaf 58384705)) (leaf 55777923)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 124808731320451)) (leaf 4301323)) (.fork (.fork (leaf 42686259806) (leaf 58384737)) (leaf 440690401997))) (.fork (.fork (.fork (leaf 54352341) (leaf 139105067032699)) (leaf 136905372803301)) (.fork (.fork (leaf 4538777) (leaf 4555257)) (leaf 4227433))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [83, 87, 91, 95] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 8 16 5 (by decide +kernel)),(endC h 31 true (by decide))⟩,(monoC true 17 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(incC true 6 13 5 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 792339658304644129070137147424)) (leaf 4325725)) (.fork (.fork (leaf 109411004637315) (leaf 4489713)) (leaf 140204444672231))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 4555249)) (leaf 105015105675311)) (.fork (.fork (leaf 53008689) (leaf 18144022454287)) (leaf 62129722466349)))) (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 140203907735759)) (leaf 122606352326811)) (.fork (.fork (leaf 53205321) (leaf 123708011454617)) (leaf 56351433))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 4506059)) (leaf 141304224555201)) (.fork (.fork (leaf 95117218521101) (leaf 30239724199943)) (leaf 4227345))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 901291679798411096616602468428)) (leaf 713101822022495500225963294736)) (.fork (.fork (leaf 1267728283084220674326203465856) (leaf 53328528744465)) (leaf 792339655980340863884071403552))) (.fork (.fork (.fork (leaf 40133852209159) (leaf 141303956250849)) (leaf 136904298930377)) (.fork (.fork (leaf 25840603750407) (leaf 4489631)) (leaf 4588013)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 26941189365801)) (leaf 68725718556749)) (.fork (.fork (leaf 136905641205941) (leaf 53332287234073)) (leaf 57731139264581))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 57072417)) (leaf 42336097181701)) (.fork (leaf 16079734143533146123) (leaf 4587979))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 2 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 32, 80] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 136904298930389)) (leaf 140204713140347)) (.fork (.fork (leaf 49796268086) (leaf 53286355050)) (leaf 871577492225609516479488393296))) (.fork (.fork (.fork (leaf 52828443) (leaf 53689057392)) (leaf 55253571)) (.fork (.fork (leaf 140204578660475) (leaf 69827109511223)) (leaf 8246941245443)))) (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 139104933028021)) (leaf 615)) (.fork (.fork (leaf 51407077454) (leaf 4571575)) (leaf 1064700371882249584611865968782))) (.fork (.fork (.fork (leaf 51809779796) (leaf 926053502751125314043747418166)) (leaf 629)) (.fork (.fork (leaf 130303739076653) (leaf 48933166964745)) (leaf 141303956119745))))) (.fork (.fork (.fork (.fork (.fork (leaf 713101823203087120943374598160) (leaf 87421577519247)) (leaf 4424149)) (.fork (.fork (leaf 53565813) (leaf 43435608825863)) (leaf 4227357))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 42280214599)) (leaf 439079592649)) (.fork (.fork (leaf 96214716899371) (leaf 118207768879239)) (leaf 68725987057741)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 4407687)) (leaf 645)) (.fork (.fork (leaf 96214716899367) (leaf 4440501)) (leaf 38655893521))) (.fork (.fork (.fork (leaf 4571543) (leaf 134702859460661)) (leaf 99513654485013)) (.fork (leaf 58399683) (leaf 1030033819615609698666218192928))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 1 1 (by decide)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 51, 43, 27, 123] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 44, 4] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 4243757)) (leaf 48934106505241)) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 4243741)) (leaf 69827243728959))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 4424137)) (leaf 1143928535060736335292688089166)) (.fork (.fork (leaf 4407767) (leaf 47380054034)) (leaf 475322802985)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 132506252353681)) (leaf 1010224360840251973481320841240)) (.fork (.fork (leaf 4227457) (leaf 4325653)) (leaf 96218744414255))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 133605898084451)) (leaf 931005867666333555936184696888)) (.fork (.fork (leaf 4407711) (leaf 4489665)) (leaf 62128917192721))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 125906229502117)) (leaf 80823433846787)) (.fork (.fork (leaf 1104319288916514748262704726078) (leaf 16084304263614980227)) (leaf 4309293))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 931005867666333557035696324664)) (leaf 133605897429091)) (.fork (.fork (leaf 132503030833297) (leaf 132507057823917)) (leaf 141303956185305)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 460154348287)) (leaf 46732801122309)) (.fork (.fork (leaf 1134023806189555049689116655690) (leaf 46173003905)) (leaf 172))) (.fork (.fork (.fork (leaf 59930162520133) (leaf 35738356146207)) (leaf 4596271)) (.fork (leaf 583) (leaf 4424081))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(incC true 29 59 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 57, 113, 121] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [128, 116, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 470624609051)) (leaf 4497955)) (.fork (.fork (leaf 4292987) (leaf 4522453)) (leaf 70926889394241))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 96210421899279)) (leaf 4440531)) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 643)) (leaf 18143888220177)))) (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 440556167885)) (leaf 940910596906454227163330347068)) (.fork (.fork (leaf 4292909) (leaf 96211495673871)) (leaf 4391281))) (.fork (.fork (.fork (leaf 4489723) (leaf 70925010280481)) (leaf 51944013910)) (.fork (.fork (leaf 114908697059465) (leaf 53332287348761)) (leaf 66528306044981))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309261) (leaf 53188935)) (leaf 141302345244833)) (.fork (.fork (leaf 55614063) (leaf 4440571)) (leaf 67626341195803))) (.fork (.fork (.fork (leaf 455724622579) (leaf 1158785629216065251710269030484)) (leaf 639)) (.fork (.fork (leaf 4235779) (leaf 1158785629363652716749034913876)) (leaf 53746059)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 452637237995)) (leaf 54494462076)) (.fork (.fork (leaf 44535388905489) (leaf 97318389293101)) (leaf 123705863905425))) (.fork (.fork (.fork (leaf 476933612333) (leaf 802244385921482852506127581188)) (leaf 53942691)) (.fork (leaf 931005867408065628105368862776) (leaf 44025258081))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 64, 16] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 104] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 0 3 (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(monoC true 6 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 2, 98] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 4260217)) (leaf 70926084153425)) (.fork (.fork (leaf 4456959) (leaf 1267728283084220674327277469824)) (leaf 4440493))) (.fork (.fork (.fork (leaf 4227425) (leaf 68725987057749)) (leaf 56171187)) (.fork (.fork (leaf 131403384741935) (leaf 464584073995)) (leaf 4342113)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 59930430972003)) (leaf 35737416605737)) (.fork (.fork (leaf 469013799703) (leaf 4563499)) (leaf 4506063))) (.fork (.fork (.fork (leaf 57285435) (leaf 47830836387863)) (leaf 461765157637)) (.fork (.fork (leaf 437334549187) (leaf 585)) (leaf 1188499817268455153417690808416))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 54319569)) (leaf 4538783)) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 141304224686305)) (leaf 4301323))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 4522393)) (leaf 4292939)) (.fork (.fork (leaf 439213826761) (leaf 99517815234611)) (leaf 47245819920)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 119311039013063)) (leaf 4587977)) (.fork (.fork (leaf 68725718556701) (leaf 68726792429613)) (leaf 4309291))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 70926621089889)) (leaf 250)) (.fork (leaf 53959077) (leaf 4456897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [52, 64, 40] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 25 50 7 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨⟨(incC true 4 8 2 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 5 11 5 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 817101480593356630685620125706)) (leaf 55530505150469)) (.fork (.fork (leaf 134702591025205) (leaf 5218508)) (leaf 727958917284696619459446849542))) (.fork (.fork (.fork (leaf 467537224469) (leaf 70925010329689)) (leaf 52822711)) (.fork (.fork (leaf 50601672770) (leaf 53332555702301)) (leaf 4456919)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 51132995575837)) (leaf 35736342732817)) (.fork (.fork (leaf 42334217707533) (leaf 30239724216359)) (leaf 4260225))) (.fork (.fork (.fork (leaf 42145980485) (leaf 762606125262424593148619816980)) (leaf 67627683438675)) (.fork (.fork (leaf 4424133) (leaf 657)) (leaf 18143888236557))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522399) (leaf 4587991)) (leaf 455456154355)) (.fork (.fork (leaf 88521357598865) (leaf 625)) (leaf 463241732871))) (.fork (.fork (.fork (leaf 4276597) (leaf 67627683438643)) (leaf 40134925950983)) (.fork (.fork (leaf 127007083520135) (leaf 437468783299)) (leaf 4440451)))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 467671458581)) (leaf 827006209981051255601953816590)) (.fork (.fork (leaf 647) (leaf 35736342732825)) (leaf 51132458688525))) (.fork (.fork (.fork (leaf 4407775) (leaf 109411541508227)) (leaf 4571547)) (.fork (leaf 140204578824383) (leaf 39192829977))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (dblC h 37 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 64] (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩,(incC true 16 32 5 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 55417431)) (leaf 136905372803273)) (.fork (.fork (leaf 846815668756404478286534066198) (leaf 14844950634499)) (leaf 5218380))) (.fork (.fork (.fork (leaf 846815668756404478836625522710) (leaf 4292929)) (leaf 58006419)) (.fork (.fork (leaf 56187573) (leaf 737863646672391243276268879882)) (leaf 4235779)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 226)) (leaf 54303183)) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 990414902064898750246649167888)) (leaf 55827081))) (.fork (.fork (.fork (leaf 4588009) (leaf 4473337)) (leaf 140204578889919)) (.fork (.fork (leaf 123709622509721) (leaf 4456849)) (leaf 37933755179011))))) (.fork (.fork (.fork (.fork (.fork (leaf 4588023) (leaf 66527500509225)) (leaf 56531679)) (.fork (.fork (leaf 4489697) (leaf 673482905652448238364382052364)) (leaf 4506085))) (.fork (.fork (.fork (leaf 54696447) (leaf 48934106603545)) (leaf 114908697059469)) (.fork (.fork (leaf 4432411) (leaf 1105924)) (leaf 70927023825007)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 96216999387271)) (leaf 137997233119347)) (.fork (.fork (leaf 99515801968661) (leaf 66528440164409)) (leaf 130307497681093))) (.fork (.fork (.fork (leaf 450892194535) (leaf 62127843434573)) (leaf 599)) (.fork (leaf 56908557) (leaf 4522489))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (dblC h 37 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨⟨(monoC true 19 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩,(monoC true 21 7 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 44, 28] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 98] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 1228113899115955198964373520496)) (leaf 55073325)) (.fork (.fork (leaf 95111044505613) (leaf 1257824460501553204927940493436)) (leaf 4210991))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 475188568873)) (leaf 140204578857083)) (.fork (.fork (leaf 137997233119323) (leaf 61027123585063)) (leaf 4473223)))) (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 43354087511)) (leaf 114912858284177)) (.fork (.fork (leaf 130303739125805) (leaf 53332287348821)) (leaf 435857973953))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 55974555)) (leaf 1158785629363639204299945443412)) (.fork (.fork (leaf 29138736029701) (leaf 127005338427527)) (leaf 4522461))))) (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 1178595087880760525202285363292)) (leaf 4440461)) (.fork (.fork (leaf 53017886822) (leaf 58384671)) (leaf 470758843163))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 95118829920301)) (leaf 4407783)) (.fork (.fork (leaf 136905775308983) (leaf 141304224768237)) (leaf 66524279119913)))) (.fork (.fork (.fork (.fork (leaf 4292991) (leaf 128108474425541)) (leaf 4325759)) (.fork (.fork (leaf 113811198697607) (leaf 4342101)) (leaf 827006209390692394298373619726))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 124807791796355)) (leaf 653)) (.fork (leaf 1188499817268455153417153937504) (leaf 55990941))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩,(monoC true 13 6 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 55] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(endC h 14 true (by decide))⟩,(incC true 26 52 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 4505999)) (leaf 4276533)) (.fork (.fork (leaf 4407791) (leaf 22541666164743)) (leaf 473980461859))) (.fork (.fork (.fork (leaf 119307817394325) (leaf 13745036271621)) (leaf 4588031)) (.fork (.fork (leaf 911196409186092210184164016208) (leaf 140203907735783)) (leaf 1010224360840251973481186525208)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 683387635040034771392100712452)) (leaf 66526426767385)) (.fork (.fork (leaf 4358513) (leaf 577)) (leaf 113811198828687))) (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 140203773255855)) (leaf 4342043)) (.fork (.fork (leaf 4276535) (leaf 473711993635)) (leaf 133))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 56335047)) (leaf 4342093)) (.fork (.fork (leaf 123709622493337) (leaf 822053844696854088489839919116)) (leaf 54680061))) (.fork (.fork (.fork (leaf 4424193) (leaf 4374811)) (leaf 4325661)) (.fork (.fork (leaf 31339638497305) (leaf 4276569)) (leaf 46732801155093)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 70926084087873)) (leaf 99509627953173)) (.fork (.fork (leaf 57662313) (leaf 62125695688749)) (leaf 990414902064898750246649135120))) (.fork (.fork (.fork (leaf 4571523) (leaf 66526963769429)) (leaf 55056939)) (.fork (leaf 136901614297269) (leaf 466194883345))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 2 (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 1129071441200555326253214793800)) (leaf 47830836371463)) (.fork (.fork (leaf 4506083) (leaf 55630449)) (leaf 69823350956087))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 43433863553039)) (leaf 53332690001951)) (.fork (.fork (leaf 4522451) (leaf 57629541)) (leaf 141304358969537)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 22541666230281)) (leaf 4571527)) (.fork (.fork (leaf 4473317) (leaf 649)) (leaf 141304224751809))) (.fork (.fork (.fork (leaf 55450203) (leaf 861672761804897222335639683100)) (leaf 436126442177)) (.fork (.fork (leaf 1158785629363652716749034520660) (leaf 106115288703129)) (leaf 136903762043081))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 141304224751857)) (leaf 52883652708)) (.fork (.fork (leaf 921101138278652443468940214356) (leaf 454113813233)) (leaf 44535523156043))) (.fork (.fork (.fork (leaf 88520954880137) (leaf 4440541)) (leaf 4530727)) (.fork (.fork (leaf 4211071) (leaf 633)) (leaf 99513654485043)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 53328528793617)) (leaf 53778831)) (.fork (.fork (leaf 4473239) (leaf 4505991)) (leaf 1168690358751333830316596461656))) (.fork (.fork (.fork (leaf 70925010280529) (leaf 4374837)) (leaf 52231030431771)) (.fork (leaf 96218744217647) (leaf 18143619719177))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 3, 43] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 14, 110] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩,(carry (missingC h 49 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 42, 122] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1030024147065341137164166103072) (leaf 51272843340)) (leaf 70926889525345)) (.fork (.fork (leaf 44535523156041) (leaf 1218209169838954549289179250796)) (leaf 25839664226311))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 29139004497941)) (leaf 136905775440087)) (.fork (.fork (leaf 68727060930605) (leaf 125909316690019)) (leaf 66528440164439)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 1247918824308831417896466317432)) (leaf 5014110)) (.fork (.fork (leaf 4227437) (leaf 64328745918563)) (leaf 15976151900248694787))) (.fork (.fork (.fork (leaf 4325659) (leaf 451026428647)) (leaf 4407799)) (.fork (.fork (leaf 4227417) (leaf 55531042086981)) (leaf 127005875364007))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 96210421866511)) (leaf 1129071441495703231432567619656)) (.fork (.fork (leaf 7194383321030331514884) (leaf 4424089)) (leaf 4268551))) (.fork (.fork (.fork (leaf 4227393) (leaf 478275953455)) (leaf 4260161)) (.fork (.fork (leaf 99509359501333) (leaf 4260113)) (leaf 103915459813421)))) (.fork (.fork (.fork (.fork (leaf 114908697043081) (leaf 679)) (leaf 54876693)) (.fork (.fork (leaf 4440475) (leaf 113810124972175)) (leaf 742796666782183246296282071052))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 4538765)) (leaf 4571537)) (.fork (leaf 83022322917507) (leaf 95110776053773))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 96, 16] (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 104] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309349) (leaf 97318524526737)) (leaf 130)) (.fork (.fork (leaf 4571585) (leaf 127007486189767)) (leaf 56138415))) (.fork (.fork (.fork (leaf 99516876496949) (leaf 118210990497927)) (leaf 124808194449539)) (.fork (.fork (leaf 44) (leaf 140202699514015)) (leaf 88521357615255)))) (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 66528440148023)) (leaf 4424165)) (.fork (.fork (leaf 4243837) (leaf 15971647750865510403)) (leaf 122606218076311))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 441898509007)) (leaf 454248047345)) (.fork (.fork (leaf 137997098901619) (leaf 70926889590881)) (leaf 1228113899115955196763739390064))))) (.fork (.fork (.fork (.fork (.fork (leaf 4587997) (leaf 4334095)) (leaf 1059748007188411278803332268172)) (.fork (.fork (leaf 31339772813353) (leaf 121510330671253)) (leaf 4358451))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 135805324288227)) (leaf 140202833862815)) (.fork (.fork (leaf 53332690018391) (leaf 4473285)) (leaf 138005152948451)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 69825498701903)) (leaf 457066963705)) (.fork (.fork (leaf 58203051) (leaf 134705544192197)) (leaf 40134926016521))) (.fork (.fork (.fork (leaf 96214717030447) (leaf 85222151577731)) (leaf 53332689952847)) (.fork (leaf 4473335) (leaf 442032743119))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩,(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 74] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 58384657)) (leaf 1223161534459014884902752075886)) (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 119311307448473)) (leaf 139105067180253))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 4407683)) (leaf 87420906365063)) (.fork (.fork (leaf 141304358969569) (leaf 4571583)) (leaf 96217938927759)))) (.fork (.fork (.fork (.fork (leaf 141303956250857) (leaf 133606166782051)) (leaf 950815326183454880137596502080)) (.fork (.fork (leaf 141304224751841) (leaf 4522395)) (leaf 1242968575382764907674482425974))) (.fork (.fork (.fork (leaf 851768032564776548909739212824) (leaf 881482221023039860632889884708)) (leaf 1188499817268446144018875940960)) (.fork (.fork (leaf 4227405) (leaf 109410601984131)) (leaf 54483429))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 62127843418185)) (leaf 4243763)) (.fork (.fork (leaf 56548065) (leaf 136903762043093)) (leaf 72018749874179))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 2698708711537573147103288501221146424141955106)) (leaf 45631544647683)) (.fork (.fork (leaf 57613155) (leaf 51129505521691)) (leaf 133606032564323)))) (.fork (.fork (.fork (.fork (leaf 132507192058063) (leaf 48933703852041)) (leaf 1015176725534081272640691126410)) (.fork (.fork (leaf 1168683104938148213610415063128) (leaf 106115557138605)) (leaf 1247920940039705221737177612408))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 56154801)) (leaf 95115071070253)) (.fork (leaf 473577759523) (leaf 55530236715013))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 32, 128] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(monoC true 10 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (leavePort h 48 (sub (by decide)) [50, 51, 53, 57, 33, 17, 114, 115, 117, 121, 97, 81] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 4] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 463107498759)) (leaf 57729259741193)) (.fork (.fork (leaf 4325685) (leaf 140202833862863)) (leaf 4391287))) (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 66524816023605)) (leaf 911196408632676376074215096368)) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 99509896421429)) (leaf 698225385127853240133640929290)))) (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 99513654517813)) (leaf 822053845287203943693542785036)) (.fork (.fork (leaf 767577834835412069279418597398) (leaf 69826975031351)) (leaf 812149115899509319876720771140))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 78624276406403)) (leaf 122608365592731)) (.fork (.fork (leaf 128108608643271) (leaf 980510172086854270676569718796)) (leaf 4571545))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 120406925860891)) (leaf 35737953558581)) (.fork (.fork (leaf 132503030849709) (leaf 1178586625400023222798062420060)) (leaf 125909315919971))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 1025081454921766890906921844766)) (leaf 53332555767885)) (.fork (.fork (leaf 53823291506) (leaf 4292941)) (leaf 4473289)))) (.fork (.fork (.fork (.fork (leaf 40133852209157) (leaf 48933972287513)) (leaf 57645927)) (.fork (.fork (leaf 53795217) (leaf 88521357615247)) (leaf 4489627))) (.fork (.fork (.fork (leaf 53926305) (leaf 35736342749209)) (leaf 30238650343447)) (.fork (leaf 85214097530891) (leaf 4587993))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(monoC true 6 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709890961621) (leaf 4555189)) (leaf 871577492225609516479488393248)) (.fork (.fork (leaf 96210421899303) (leaf 4538849)) (leaf 53582199))) (.fork (.fork (.fork (leaf 4538837) (leaf 54712833)) (leaf 4587989)) (.fork (.fork (leaf 45636067449) (leaf 137997098901595)) (leaf 4506087)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 95115071168557)) (leaf 53331750395977)) (.fork (.fork (leaf 106115691372719) (leaf 137996964618331)) (leaf 1183547452611514839356069757022))) (.fork (.fork (.fork (leaf 56367819) (leaf 26)) (leaf 70927023743073)) (.fork (.fork (leaf 18143888236565) (leaf 140204577906811)) (leaf 66526963769431))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 132506789404873)) (leaf 80814775779332)) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 2163392811492445440261135065858036871672676356)) (leaf 24740957888517))) (.fork (.fork (.fork (leaf 4227409) (leaf 85214097530899)) (leaf 4391289)) (.fork (.fork (leaf 4456905) (leaf 54499815)) (leaf 128108608643239)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 1143923699357457876775989264462)) (leaf 1247920940039705215139034103928)) (.fork (.fork (leaf 48051224604) (leaf 140204310323383)) (leaf 452771472107))) (.fork (.fork (.fork (leaf 58384741) (leaf 57990033)) (leaf 18144022437905)) (.fork (leaf 4424129) (leaf 437737251523))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 127, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)) (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(monoC true 29 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(incC true 4 8 5 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 4391245)) (leaf 123709085196433)) (.fork (.fork (leaf 139105067229307) (leaf 846815668756377456688769843222)) (leaf 53332287332425))) (.fork (.fork (.fork (leaf 4391291) (leaf 4571553)) (leaf 4227413)) (.fork (.fork (leaf 4292907) (leaf 4555261)) (leaf 5021748)))) (.fork (.fork (.fork (.fork (leaf 121510599237829) (leaf 4473271)) (leaf 54532587)) (.fork (.fork (leaf 58384665) (leaf 58219437)) (leaf 110510650499207))) (.fork (.fork (.fork (leaf 58384681) (leaf 132506789388489)) (leaf 4522491)) (.fork (.fork (leaf 464449839883) (leaf 4555255)) (leaf 42414448713))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 767577834835439091427274178582)) (leaf 123710025212113)) (.fork (.fork (leaf 4587973) (leaf 70926084087889)) (leaf 106113677910169))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 72019286777859)) (leaf 62129454227497)) (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 130304812884013)) (leaf 43085619283)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 50467438656)) (leaf 141304358985975)) (.fork (.fork (leaf 70927023349823) (leaf 72018481422339)) (leaf 122609573945543))) (.fork (.fork (.fork (leaf 4587983) (leaf 4358523)) (leaf 55958169)) (.fork (leaf 105015642808479) (leaf 136904835899593))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 10 6 (by decide))⟩,⟨⟨(endC h 11 true (by decide)),(monoC true 30 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 22 44 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 4 (by decide)) (by decide +kernel))⟩,(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [40, 48, 56, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel))⟩,(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 4456929)) (leaf 593)) (.fork (.fork (leaf 4374815) (leaf 123705863954585)) (leaf 4456865))) (.fork (.fork (.fork (leaf 119310502125765) (leaf 123708011454623)) (leaf 66526426865737)) (.fork (.fork (leaf 53330676293663) (leaf 4506057)) (leaf 1208304440598833875863278518376)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 4407707)) (leaf 39033266823171)) (.fork (.fork (leaf 53330676293661) (leaf 40134926082057)) (leaf 106115691372703))) (.fork (.fork (.fork (leaf 67627952005219) (leaf 51132727140421)) (leaf 4358529)) (.fork (.fork (leaf 631) (leaf 1030033818471898054197563752480)) (leaf 140200551833775))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 1010224359954776731096469012504)) (leaf 68727329169461)) (.fork (.fork (leaf 4325683) (leaf 67627817787491)) (leaf 4522465))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 136904298930391)) (leaf 955748349207967563039883952259)) (.fork (.fork (leaf 641) (leaf 4571567)) (leaf 56711925)))) (.fork (.fork (.fork (.fork (leaf 38118957065) (leaf 136905775325399)) (leaf 569)) (.fork (.fork (leaf 106113677861009) (leaf 141304358904033)) (leaf 48185458718))) (.fork (.fork (.fork (leaf 123708011454609) (leaf 131403384938543)) (leaf 990414901474535384244131266576)) (.fork (leaf 458543538941) (leaf 44535388872717))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)) (by decide +kernel))⟩,(monoC true 22 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 6] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 51129237069837)) (leaf 4243835)) (.fork (.fork (leaf 55531042021381) (leaf 127008828350631)) (leaf 671))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 455858856691)) (leaf 134702322458677)) (.fork (.fork (leaf 95115071037453) (leaf 138005287166179)) (leaf 66526963769417)))) (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 472235418401)) (leaf 767577834835439090877182820374)) (.fork (.fork (leaf 47834058006599) (leaf 70925010313249)) (leaf 851768033450220264447797690392))) (.fork (.fork (.fork (leaf 4588005) (leaf 57809787)) (leaf 4210999)) (.fork (.fork (leaf 4588027) (leaf 458677773053)) (leaf 757673105447744466510940487698))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 57252663)) (leaf 4538821)) (.fork (.fork (leaf 4227361) (leaf 4555237)) (leaf 1129071441495734758279361364040))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 4260151)) (leaf 4342049)) (.fork (.fork (leaf 135804653084887) (leaf 4292877)) (leaf 4555265)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 432904823479)) (leaf 1183547452611514839355532492894)) (.fork (.fork (leaf 4391295) (leaf 5021876)) (leaf 99513654550581))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 53332690001999)) (leaf 4596271)) (.fork (leaf 11545476112387) (leaf 57826173))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 6, 46] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 64, 16] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 123] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103, 127, 79, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211063) (leaf 4227453)) (leaf 4432411)) (.fork (.fork (leaf 44964896879) (leaf 4211019)) (leaf 455590388467))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 56695539)) (leaf 53331750412361)) (.fork (.fork (leaf 128107132035271) (leaf 4374849)) (leaf 105015240155183)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 4211027)) (leaf 139100905971885)) (.fork (.fork (leaf 4210971) (leaf 1109271653573455062323789299776)) (leaf 70927023808625))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 990405230067978467210733617168)) (leaf 62128917192777)) (.fork (.fork (leaf 4506031) (leaf 4276581)) (leaf 4522487))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 476665144109)) (leaf 51129237069845)) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 53332287299657)) (leaf 119311307415701))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 4456951)) (leaf 46843117578)) (.fork (.fork (leaf 53332555767837) (leaf 56515293)) (leaf 58384695)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 4292961)) (leaf 4391267)) (.fork (.fork (leaf 140203907735727) (leaf 69823216607263)) (leaf 4325717))) (.fork (.fork (.fork (leaf 48453926946) (leaf 123710025179345)) (leaf 4555235)) (.fork (leaf 101716972740661) (leaf 451160662759))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 116] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [88, 95, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 98, 74] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(endC h 26 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 13745036271623)) (leaf 58384761)) (.fork (.fork (leaf 47832447049751) (leaf 48932092846089)) (leaf 85218258313243))) (.fork (.fork (.fork (leaf 452503003883) (leaf 945862961526514563876414799934)) (leaf 70926889607285)) (.fork (.fork (leaf 58384725) (leaf 66524279119897)) (leaf 4227441)))) (.fork (.fork (.fork (.fork (leaf 4276549) (leaf 29140078338053)) (leaf 1119166712108040132263515553860)) (.fork (.fork (leaf 134704738771141) (leaf 70927023808609)) (leaf 822053845287149898848545570828))) (.fork (.fork (.fork (leaf 4374829) (leaf 43891023967)) (leaf 87421443301511)) (.fork (.fork (leaf 4358441) (leaf 1262776220732490710621275799678)) (leaf 4243789))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 53328528777233)) (leaf 473846227747)) (.fork (.fork (leaf 1084509830362486425114991837238) (leaf 4358445)) (leaf 1267728283084220674327277207680))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 4391293)) (leaf 35737953542169)) (.fork (.fork (leaf 97318524477487) (leaf 70927023824991)) (leaf 69827109511255)))) (.fork (.fork (.fork (.fork (leaf 4588007) (leaf 134702322327605)) (leaf 136905372803303)) (.fork (.fork (leaf 1242966761957119472988094644342) (leaf 125908377215173)) (leaf 472369652513))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 4588003)) (leaf 926053502972486242928262037558)) (.fork (leaf 62127843385361) (leaf 35738221977645))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)) (by decide +kernel))⟩,(endC h 59 true (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [4, 28, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 98, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩,(incC true 28 56 10 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 115, 107, 91, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 51, 43, 27, 123] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 136905775554793)) (leaf 51132727140365)) (.fork (.fork (leaf 747749031476021552104815771662) (leaf 4374835)) (leaf 846815668756404478836625424406))) (.fork (.fork (.fork (leaf 673) (leaf 123709622395033)) (leaf 45501833335)) (.fork (.fork (leaf 66526426865689) (leaf 29139004465157)) (leaf 681)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 47782756376)) (leaf 4538839)) (.fork (.fork (leaf 851768033450251791294590943256) (leaf 4407755)) (leaf 62128917192781))) (.fork (.fork (.fork (leaf 4407727) (leaf 1109252612881106658073752371264)) (leaf 140200686117039)) (.fork (.fork (leaf 68727597867061) (leaf 138003542139035)) (leaf 131405532487823))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 4456911)) (leaf 106114751783085)) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 62126769446957)) (leaf 58384669))) (.fork (.fork (.fork (leaf 4292893) (leaf 140200686117023)) (leaf 120407194820635)) (.fork (.fork (leaf 4588017) (leaf 119311441666201)) (leaf 4358465)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 62129722662957)) (leaf 132507192058031)) (.fork (.fork (leaf 575) (leaf 1010224360840251973481320742936)) (leaf 4276563))) (.fork (.fork (.fork (leaf 4538779) (leaf 114912455614661)) (leaf 841863303177095435342177665044)) (.fork (leaf 1030033819615609698666218127392) (leaf 4243813))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 6] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 139104127590573)) (leaf 4506001)) (.fork (.fork (leaf 40132468775) (leaf 66524279136309)) (leaf 1143928535577245169356555534414))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 42951385169)) (leaf 35736342749201)) (.fork (.fork (leaf 14844279480323) (leaf 4588033)) (leaf 950815326183454877938036244544)))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 38521659407)) (leaf 4309361)) (.fork (.fork (leaf 623) (leaf 131405666967751)) (leaf 4243739))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 4473305)) (leaf 822024830477183337389646970892)) (.fork (.fork (leaf 52212482138) (leaf 33538661785629)) (leaf 128107668906121))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 950815326183454880137596502112)) (leaf 635)) (.fork (.fork (leaf 22541129293831) (leaf 767577834835439091427274276902)) (leaf 14844816416771))) (.fork (.fork (.fork (leaf 4506097) (leaf 53332555735117)) (leaf 106114751766673)) (.fork (.fork (leaf 66527500738601) (leaf 66528305913909)) (leaf 18144022454295)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 131404458745903)) (leaf 138005018599603)) (.fork (.fork (leaf 1183538385630951721292142985310) (leaf 4260209)) (leaf 132507191861423))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 52642485)) (leaf 56892171)) (.fork (leaf 70927023611969) (leaf 134702322065461))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56, 48, 32, 128] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 119] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [108, 116, 68] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 79, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 24740957921293)) (leaf 458812007165)) (.fork (.fork (leaf 139105067245789) (leaf 46574649350)) (leaf 123710025162911))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 127008962797667)) (leaf 4440573)) (.fork (.fork (leaf 4325729) (leaf 132506252353737)) (leaf 57731139051561)))) (.fork (.fork (.fork (.fork (leaf 4276519) (leaf 4243797)) (leaf 4407759)) (.fork (.fork (leaf 461496689413) (leaf 55040553)) (leaf 43488321625))) (.fork (.fork (.fork (leaf 4456857) (leaf 58384753)) (leaf 96214716899343)) (.fork (.fork (leaf 76425118900227) (leaf 4506065)) (leaf 131403384971311))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 54628696190)) (leaf 4309265)) (.fork (.fork (leaf 54663675) (leaf 140200686117047)) (leaf 55433817))) (.fork (.fork (.fork (leaf 4260137) (leaf 70927023743041)) (leaf 4276521)) (.fork (.fork (leaf 4374813) (leaf 1188490447982663666200514658400)) (leaf 4440517)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 54155709)) (leaf 48934106603603)) (.fork (.fork (leaf 64328477483107) (leaf 53331750412305)) (leaf 117110136316053))) (.fork (.fork (.fork (leaf 4424185) (leaf 140204444672215)) (leaf 91819355463811)) (.fork (leaf 30238247673863) (leaf 58384765))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩,(incC true 18 37 8 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 110] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 4571551)) (leaf 935920755438411884356153589818)) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 61027123585067)) (leaf 1163737994057491022557568221270))) (.fork (.fork (.fork (leaf 130307766132963) (leaf 4465183)) (leaf 95111849811981)) (.fork (.fork (leaf 4243795) (leaf 43433863536647)) (leaf 53002939)))) (.fork (.fork (.fork (.fork (leaf 65426780774423) (leaf 1183547452611514839356069363806)) (leaf 72019286728707)) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 140204578889967)) (leaf 35736342700049))) (.fork (.fork (.fork (leaf 65426915254295) (leaf 101717107974297)) (leaf 4358525)) (.fork (.fork (leaf 4325697) (leaf 7129)) (leaf 53401953))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 84122371432583)) (leaf 4391247)) (.fork (.fork (leaf 135805190037703) (leaf 72019286745091)) (leaf 40133315338247))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 4555259)) (leaf 1084509830362490931464203714614)) (.fork (.fork (leaf 58022805) (leaf 34637770743847)) (leaf 140202699579551)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 116008879808643)) (leaf 62129453998121)) (.fork (.fork (leaf 4489679) (leaf 138005018534011)) (leaf 136905641074869))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 50064736314)) (leaf 111610833232003)) (.fork (leaf 57727649128457) (leaf 871577492225609515379708264480))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)) (by decide +kernel))⟩,(incC true 2 4 1 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 27, 43, 59] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [44, 59, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(limitC h true)⟩,(monoC true 4 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 20 [24, 4, 52] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 132506252353743)) (leaf 138003407855771)) (.fork (.fork (leaf 57056031) (leaf 67626072694811)) (leaf 74225826193411))) (.fork (.fork (.fork (leaf 460020114175) (leaf 132504104607917)) (leaf 70926620958785)) (.fork (.fork (leaf 57105189) (leaf 120406926254107)) (leaf 460288582399)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 141300197744801)) (leaf 141304358772929)) (.fork (.fork (leaf 822053845287203943693542834188) (leaf 99509359386645)) (leaf 54335955))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 466060649233)) (leaf 4473241)) (.fork (.fork (leaf 110511187435657) (leaf 44535120011273)) (leaf 70922862583841))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 5014111)) (leaf 1228113899115955198964373258352)) (.fork (.fork (leaf 107211712913411) (leaf 469148033815)) (leaf 132505178595473))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 128107668971721)) (leaf 136904835801289)) (.fork (.fork (leaf 122609976598687) (leaf 141303419248833)) (leaf 4276579)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 85218258280459)) (leaf 4497955)) (.fork (.fork (leaf 4473267) (leaf 4473303)) (leaf 55024167))) (.fork (.fork (.fork (leaf 4440523) (leaf 1163730740281207899548793618518)) (leaf 4456953)) (.fork (leaf 655) (leaf 47830433718279))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(incC true 19 38 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 96 [95, 80, 128] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 36, 40] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [104, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 62129856700463)) (leaf 4555201)) (.fork (.fork (leaf 4538769) (leaf 1084509830141125496230477217846)) (leaf 4505997))) (.fork (.fork (.fork (leaf 4506095) (leaf 1084492905179650891422031331382)) (leaf 965653078595662189055595044870)) (.fork (.fork (leaf 70926889607261) (leaf 22541666164741)) (leaf 26941189365777)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 4440499)) (leaf 434515632827)) (.fork (.fork (leaf 453979579121) (leaf 85221748859011)) (leaf 35737416605713))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 39058595863)) (leaf 53330676293649)) (.fork (.fork (leaf 70927023825015) (leaf 871577492225609516479219892256)) (leaf 80823165411331))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 26941055115281)) (leaf 100615985488007)) (.fork (.fork (leaf 4424177) (leaf 42334217674757)) (leaf 87421577486363))) (.fork (.fork (.fork (leaf 53598585) (leaf 53385567)) (leaf 123705863954577)) (.fork (.fork (leaf 693292364427837485998026178580) (leaf 4538845)) (leaf 136903761928345)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 911196409186092210184164016176)) (leaf 29140078370853)) (.fork (.fork (leaf 457201197817) (leaf 53025075)) (leaf 4538755))) (.fork (.fork (.fork (leaf 43756789853) (leaf 139103322218709)) (leaf 131407143362735)) (.fork (leaf 53332287348809) (leaf 134702322573365))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩,(incC true 2 4 3 (by decide +kernel))⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(monoC true 4 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 17 35 7 (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 4440549)) (leaf 85214231748619)) (.fork (.fork (leaf 4424097) (leaf 87421577420827)) (leaf 1084509830362490931463398277174))) (.fork (.fork (.fork (leaf 4506029) (leaf 4211043)) (leaf 4538785)) (.fork (.fork (leaf 57729796874249) (leaf 54843921)) (leaf 4522493)))) (.fork (.fork (.fork (.fork (leaf 123709890961569) (leaf 58384719)) (leaf 96217938911367)) (.fork (.fork (leaf 4473321) (leaf 46734412161093)) (leaf 136904835915977))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 1148880900271092483464258715728)) (leaf 58383297)) (.fork (.fork (leaf 141303956250817) (leaf 4407779)) (leaf 478410187567))))) (.fork (.fork (.fork (.fork (.fork (leaf 831958574674898568059919335440) (leaf 4260121)) (leaf 69826572574767)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 461630923525)) (leaf 1119161876109595754168954421316))) (.fork (.fork (.fork (leaf 4563499) (leaf 7147429601283)) (leaf 4588001)) (.fork (.fork (leaf 136904298930329) (leaf 140200551833759)) (leaf 1158778375661147563935220793428)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 34638307647519)) (leaf 132505178546321)) (.fork (.fork (leaf 464852542219) (leaf 443777786579)) (leaf 68727732084845))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 443375084243)) (leaf 452368769771)) (.fork (leaf 4210975) (leaf 139105066262651))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 52, 4] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 80] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 120, 40] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(incC true 31 62 11 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48, 56, 8, 104] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 22 44 9 (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 4276531)) (leaf 841863304062539150880236142612)) (.fork (.fork (leaf 4391269) (leaf 66528037642341)) (leaf 136901614280857))) (.fork (.fork (.fork (leaf 69825498701911) (leaf 66527500738633)) (leaf 98416693764227)) (.fork (.fork (leaf 4276565) (leaf 53762445)) (leaf 467805692693)))) (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 827006209981051255601953849358)) (leaf 55401045)) (.fork (.fork (leaf 1119166711812874212685653246020) (leaf 457335431929)) (leaf 57269049))) (.fork (.fork (.fork (leaf 4325757) (leaf 30239321546759)) (leaf 663578176264681548157429039108)) (.fork (.fork (leaf 58384693) (leaf 85218258296859)) (leaf 4456863))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 822053845287203942044074016780)) (leaf 139105067245805)) (.fork (.fork (leaf 140202833862871) (leaf 4292989)) (leaf 136903762026697))) (.fork (.fork (.fork (leaf 42817151055) (leaf 100615985504407)) (leaf 114912455172233)) (.fork (.fork (leaf 4489725) (leaf 135805726941411)) (leaf 40133315338245)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 4972590)) (leaf 4456887)) (.fork (.fork (leaf 141304358985951) (leaf 23641312026627)) (leaf 68725718491165))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 55237185)) (leaf 134705544077493)) (.fork (leaf 100617059360903) (leaf 926053502972490749277473914934))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(incC true 24 49 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,(monoC true 15 4 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 6 [5, 8, 2, 14, 38, 70] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 25 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 118] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (dblC h 22 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63, 51, 27, 123] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 95119232573485)) (leaf 105015105871919)) (.fork (.fork (leaf 70926889525313) (leaf 107212249784323)) (leaf 4473301))) (.fork (.fork (.fork (leaf 54139323) (leaf 4342045)) (leaf 443509318355)) (.fork (.fork (leaf 35737416622125) (leaf 4309347)) (leaf 62128917192783)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 54893079)) (leaf 68726792233005)) (.fork (.fork (leaf 62125695672361) (leaf 56875785)) (leaf 476799378221))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 55531042054213)) (leaf 985462536780692576485103419406)) (.fork (.fork (leaf 1228113899115946189564484649072) (leaf 56924943)) (leaf 57728185999369))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 1242968575345848894931856703606)) (leaf 123709622493385)) (.fork (.fork (leaf 4374801) (leaf 4292891)) (leaf 4407803))) (.fork (.fork (.fork (leaf 4243787) (leaf 1188499817268455151218130681952)) (leaf 4407743)) (.fork (.fork (leaf 22541129293829) (leaf 1129071441495734758279226654792)) (leaf 4374825)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 1208304440340565946931072008296)) (leaf 464718308107)) (.fork (.fork (leaf 4530727) (leaf 4366867)) (leaf 58384727))) (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 45099130993)) (leaf 4325755)) (.fork (leaf 99517816021045) (leaf 1193447346517305449837751713954))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 20 [28, 4, 52] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(endC h 42 true (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 4342033)) (leaf 101716973494325)) (.fork (.fork (leaf 138003407790235) (leaf 438945358537)) (leaf 53331750412365))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 53614971)) (leaf 57088803)) (.fork (.fork (leaf 53332689936415) (leaf 4465183)) (leaf 114912455614601)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 4505987)) (leaf 132507192074449)) (.fork (.fork (leaf 1178595087991454503741959667804) (leaf 139104664461493)) (leaf 123709622067353))) (.fork (.fork (.fork (leaf 435992208065) (leaf 708149458509379421723259224078)) (leaf 469282267927)) (.fork (.fork (leaf 118208171548823) (leaf 53975463)) (leaf 56498907))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 119311039013061)) (leaf 437603017411)) (.fork (.fork (leaf 67626206978075) (leaf 53221707)) (leaf 46440415236))) (.fork (.fork (.fork (leaf 470893077275) (leaf 4489647)) (leaf 4456961)) (.fork (.fork (leaf 1005271995260933923337441165334) (leaf 1228113899115955198962762645616)) (leaf 70927023743087)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 141304358969585)) (leaf 40134925950981)) (.fork (.fork (leaf 55528894341157) (leaf 12644987756547)) (leaf 1109271653573446052925511303232))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 911196409186092210183895384112)) (leaf 1109271653573455062324326301760)) (.fork (leaf 70926621089897) (leaf 91818415939715))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(monoC true 5 5 (by decide))⟩,(monoC true 24 8 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 68] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102, 126, 78, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(monoC true 21 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108] (by decide)) (by decide +kernel))⟩,(incC true 4 8 4 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [55, 56, 63, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 69825364353055)) (leaf 665)) (.fork (.fork (leaf 4440533) (leaf 4227369)) (leaf 4260129))) (.fork (.fork (.fork (leaf 69827243663423) (leaf 4309289)) (leaf 69827243532351)) (.fork (.fork (leaf 69823216672815) (leaf 836910939368709853920291733522)) (leaf 1005262323854377006304043515926)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 70926889607277)) (leaf 58186665)) (.fork (.fork (leaf 124802288099427) (leaf 1247920940039705221737177874552)) (leaf 85221614641283))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 841863304062557166928214507588)) (leaf 85214231765019)) (.fork (.fork (leaf 128107132035209) (leaf 841863304062557166928214392852)) (leaf 70926889590897))))) (.fork (.fork (.fork (.fork (.fork (leaf 95119232770093) (leaf 4456855)) (leaf 792339658304644129070137081888)) (.fork (.fork (leaf 123709085573265) (leaf 4538831)) (leaf 41877512257))) (.fork (.fork (.fork (leaf 136905775456473) (leaf 891386950410734484999266664520)) (leaf 58384685)) (.fork (.fork (leaf 4506093) (leaf 123709085573321)) (leaf 100615582834823)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 62127843434569)) (leaf 58384717)) (.fork (.fork (leaf 127008828317795) (leaf 58039191)) (leaf 14844413698051))) (.fork (.fork (.fork (leaf 122) (leaf 76424849481731)) (leaf 911196409186092209084383756336)) (.fork (leaf 4227429) (leaf 70925010083873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [104, 116, 68] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 36, 116] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x276c5bc8c0f181a01ac23e8a3b0ae62cc4469845f1b8b297c24b4dc397be09f26e0cdaf07d2035c44487cd0c7a1b8c5ac8cdd054236e26dfc8d7122136f6347864509ba317c01b844b05ca0d740af8d310b3e09126ddcaa50da20c026dccad71b722f0c5e28a3b0ae6025c28c4db99b02276c08888d3012e28ec5e485729b37360c5c382cd03921edc6c74db79b5e36dc2e480d71b362ffc17e4d9b8e921724587863d01ae26346cd4db79b5e172406b8c0305f936d63a48daf84a236ce4ab82a115ae36c46d98bc5179236ba6d9cdb3064221244ab83a905422cc404b8cb50ae536ce088851913b636045e18a3b195e32c42b98b310e0e0ea44244db1978e2f2c6d7cb791b0228ec6d6c8d313b536ae1a3844b09b936a62cf88d89b4f13541f4812f10d22df433280f71576042c4e34da589aa337c6d24d9d93c21a3c53388d91b3936965cf80310d82368e3718bff05f9368624b85729b3f06a428f870f0b3e367622a8d2b0489366e3718d9119ba2d642b982a1012d3666151806c9b2f2b4c6c94d958e06364e43384b49b2336445ff82fc9b231b8c66d82fd18022cc26c7cd5f1ac636362648c8510f5362e6438c8b1b1313246ae887a9b0f2bfc6c2ca831b072e1c1e84d818f4a197a6bfc3d90bd135f62dc85e89af7072c2f44d79950e17a26bbc2cf0bd135d626185e89ae718b42f44d71847617a26b7c44f0bd135b601d85e89ad72d142f44d69850e17a26b3c5e9158e07fa6b2c5e9062207fa6b1c5e90a0a07fa6b0c5e9138207fa6afc5e9040607fa6aec5e9082207fa6adc5e909b622e26acc5e901b222e26abc5e9162622e26aac5e90e9a22e26a9c81b0de1354603286f09a9f2dc43784d4d942622e26a5c2471171352602188b89a8f2d3c45c4d458efa22e26a1c39d117135064a688b89a7f2b3445c4d3d8df222e269dc8c5117134e608388b89a6f1fbc45c4d35917226c42804d3391720bfc2804d31917222b42804d2f91722cd42804d2d91721db42804d2b917224ec2804d298bd2087c0804d278bd2109c0804d258bd200640804d238bd22eac0804d21917223042064d1f917214342064d1d917204142064d1b917227142064d1995da1bc268bc3710de1345649386f09a27156c3784d1184ba1bc2687c80d0de1343623586f09a1711343784d098de200e41864d078de22d0c1864d058de21dd41864d038de20e441864d018de225141864cff8de216041864cfd8de206141864cfb8de20a141864cf98de220bc1864cf78de201fc1864cf58b3a0402679c1a7020133c6346810099df21440804ced89420402675c09d020133a656e810099cf1c340804ce589da0402671c101164e26f2670c101070226f266fc1010ad626f266ec101146e26f266dc1010cae26f266cc101118e103266bc1010a1e103266ac10102121032669c101139a1032668c40d0b8e0402667c40d03b60402666c40d152e0402665c40d0d7e0402664c9d90819331e2fd840c998b08842064cc380361032660cbad081932fe3ef840c997b0fd42064cbb933a103265cc40d145e000265bc40d04ce000265ac40d08e20002659c40d00c20002658c40d0f2e0002657c40d07760002656c53f03fd32ae09f81fe995318c40ff4ca7848207fa652cb4b03fd328e3bc81fe99430e5c0ff4c9f810a07fa64ec6f703fd326e18b81fe993322fc0ff4c978a1607fa64ac1ff177a17a2649c1ff0fee17a2648c40703fd323e0ff8abd0bd132360ff83050bd1322e0ff84f90bd132260ff8b3d0bd1321e0ff838d0bd132160ff89410bd1320e0ff89590a0132060ff85990a0131fe0ff81a30a0131f60ff8a630a0131ee257830c98f302ac1864c7795d20c3263ac721061931ce19a830c98e323ac1864c6f83e21402636cab50a0131ae370850098d30bec2804c6791521402632c5010ae222e2631c5010cba22e2630c2730a01317e28082bf117131760ff81631379316e0ff8a27137931660ff86491379315e0ff825f137931565cd830c98a706c41864c5194d60c32627c69706193136157830c9897215c1864c4989520c32623cae50619311638b830c98870cbc1864c4191c20c3261fc30d01021bc261ec30d15921bc261dc6f5061930e618683130de130de18688bd0de130d618685070de130ce18685ed0de130c618682050de130be18680070de130b618687f50de130ae18680f90de130a626b830c984f17544de4c2581d226f2611cb21137930863ad89bc983f204c4de4c1d88e626f260dcb6d137930663cc89bc982f0ef44de4c15937a21740804c13937a02a40804c118e3a26f2607c9bd11ce0402606c9bd02420402605c9bd0c160402604c9bd086e0402603c9bd004a0402602c9bd171e0402601c9bd07ba0402600c9bd12fa04025ffc9bd0b7e04025fec9bd0ada00025fdc9bd02e200025fcc9bd147200025fbc9bd0cb600025fac30d07421bc25f9c19706192fc652b830c97df19f41864bed85320c325f5c83b06192fa6000808f13792f9e0008acf13792f9600086ff13792f8e000831b13792f86251800097bf02840004bdd95be00025edc71100012f6600f800097af1ee40004bd587a600025e9c97700012f4600089ff08192f3e000862708192f36000894308192f2e0008a4708192f26000866d08192f1e000848708192f16000807d08192f0e0008ac30819) (q (ReplayFast.packedGroup 6 0x317c6ce86451421362e2db84bf0d5e25d46c54f618a72362625f86af12ea36227afce831031399e5658e669ebb10245734e31999638c27a6cead06ba357c50886451e9a13227adc89312213d661a087cc9eaf064404485a905ae14a43e24f1b9ace3c6c1ae4efd8b5214a2733ce351cce260c77e4f55920e208a7a9c7c51e553d461778b229e9f3a9c3228f4d8d5e137429c87d29e9720244294f4989ba1912770cee115753d1e72a8a049e17361c3658f0a9e8b10cc1984f43868205e403886a69b2b39dc6ca4f419d1a04e26cbcb2916e5365624988431b2a059c6cb4f3f9d1a08e279ecbaf1e770c9c6cdc1a91e1f3c3c1728d87806e361c6cd83469e731a840a485291e6f1f144404f219e421a9a797c7c51e5d3cd63e28f3388f23cc635085289e5f0b5c23780889e5b374c4d380409e570b5c0444f29889636140644f2795522482792c5d30f393c8e5a48e450eed3c8603889c702f223242f284f49e3f13d40bc80709e3b10cc0d54f1b9ac213246d5ca111b0636ac3224cd999b234846938d59040d3c6608c8aae9e2f375c13c4f1595763c4e43480f70cca2df2788c8d90bb53c3e0af8a109e1b10cc1fe4efd811a2dbc77e88369e1719145084f0982321152783ce9b0a393c163738db5966e09ec3d684b91b693c0e5bc8a3a9e0306440448a77099a3bfe4f689849dfb241c1be4efb9d8e1fa277cc40914413bde2aa815a9deb0af4779c9c7042223244da4eeb9dd62f0c51d85191b6e14bc4348b7d0cca03dc55d810b138d3bc664984889ddf277c61983249ddb38d469783fd0fd20de458f892d0c5238bc6658ccf1a153bae6c089db022236dc297886916fa199407b8abb0216271a774ceb916613b9e43489c716fa042c3328abb01ed3b9665785729dc718f444482fc9dc3042c4e34edf82ba339276ec41702ee28f26d0ce9b14d21b6c5af4db1979a36846d84d9187d21e1c22f863d161e22243e68d909daf39ec687815d1dad364e50c8d929db732cc65b8db89db32aa410b4ed7837e26aa76ac15b0aaa198a769c43309753b4631c8d929d9f2aa420b4ecd8ba617d2765c8cf1b253b261be8ec7920e08fa762c23f120e179a761c75d0812004a760c41b0aaa002a75fc4091761370665c8cb716622f346038db10ae6370424b8d9114be1f3475e87869b972ffc60086e316621f346e54ebd961e18f275dcdaf0b9214bc0f94eb996b20a826dac1f313ee07746da4eb79a5e34cc75ac455048a299c08c4eb389920d746c18eb1868e112a757cea710f536a66978d331b513ab61668347089613743228a109d5714e435784c89d530924066898513da21945b98b290bb61a3c6e8851f07f213bc23c86a10a521f14440814906313a9e5c387b69b07360c0e44d859b0a02fa752c98d1b6936be06b8dae9b67287c6d94ea38f4a29f26c9c2c11b253a8605a8af09d3f1cac19e4e9d91ea14aa74dc12b13dd3a6630982329d2f10fc0164e9597321f22749c3e713153a462e281d69d1f2a5435d4e8d85b22212745c4d101a93a2658487429d0f0d8c48d4e858a92053a741c45b00953a065aa87829cff0e8c4a84e7d8b22066273dca590cfd39e614d88409cef124404a4e758bf2086a739c423002939c65d487d89cdf0fc44cb4e6d954a1b42735c2eb113539a627180e29ccf173c6cb4e6583c2365a731ca9f1b2d39863638d969cbf0b846cb4e5d9122365a72dc7a50ced39663d2828e9caf1e942454e559b2e12cc3784d199a32365a729c60f1b2d39460148d969c9f2e546cb4e4d87ca365a725c9871b2d39260e98d969c8f0c746cb4e459b2e232c6ca4e439b2e144c6ca4e419b2e04346ca4e3f9b2e27446ca4e3d9b2e08646ca4e3b9b2e107c6ca4e399b2e1f5c6ca4e379b2e0fbc6ca4e359b2e21c43784e338df6365a718c7a5173938be3d28563081938b64008d949c57118c6ca4e2980a63652713cb5b1b2938963c48d949c470eac6ca4e219b2a00bc1864c5598aa365270fcd950f960c3270ecb0b1b29386e3a28d949c330d946ca4e17923a365270ac54b1b29384e0a88d949c23286c6ca4e0f849a3652706c45d1b29382e6cb87db1b2938266cb83f31b29381e4cc8d949c0b36542e88d969c0736545538d969c0336543698d969bff365444e8d969bfb365c2728d949bf736540728d969bf3365458e8d969bef36543aa8d969beb36541ba8d969be736545b48d969be3365416f830c9bdf3654445830c985330a46ca4ded9b2a0be46cb4deb89e236526f4c0f11b29379e5958d949bcb1d946ca4de3870a36526f0c9351b29377e3a085c30c1a219415d89ed0322261451684cd0111369e6d381569bbb244c18c4ddb8026375e20485a69b0f361c6c18b87006e18941a3835d059a07243db8d8a9b8b23946ca8c5518a236626e0c3e9197232dc6598dc111122cc431e8bcd1b621e1c6e285729bb328443b185db1ba234d46998d2f0c8a13746ec8d83170e361c69a8d33059a07246e787b70736362c277835d07f2189428f82e502be375a6ecc347006e112c172835d02be317c6d4c4551b5209126ebc59f048937464f08d331ba1375616c88851a3a34844f34dd393c2374653382449b9f360c5c38c8d19120b340e487b71b1137366d78c0d181630146e68c0b180a370417e4dcd9662336c17e86e30f9a035a6e5cb0f1b9318f45ac4dc79b02) (ReplayFast.packedGroup 6 0x41c65bc8db8a0df41bc838810114e21032838d071137a2604080507180022a34206506fa0de41c400086b5081941c64de83e1020141be08081b7081941b60188888a0d73a7c1844eb59a6634bc2a18eb49b633b6c1508cb9196e1e1c5ac8a5f1b622cc2834ccb3204a36dc29781f2a0cf389c19585b0a0cb39ec36f50639a3e3474830ce850c353dde7458d211a3605a473089489b3f147c6cf8f771421417e68b8e9b1cda1b6c05c8057209e1b9282ecd171cda004c51086e50652015a82dc6fd0809407e6478c8d1912407a82cce7714b5415e750885a9b5f36bc17e4ccf999a333c3484fe79a5e34cc7f384549b4739c415c4ea59c3e04b462182769ffb3ff40f9852f1d4a1b8c5ff82fc9d7707cc66f852f1d763a946d1505588ee1472829cc431c3e25ec23b88d704ee3f5e7eb849a9b6b042c6da505198aa37a444c8268a09f3c9c10b504d9d520e6a825c8631c762baa824cc730f7e283c2ff50479ce60142822cc5d18ae31d42f0859aa0872d643425041838a31d4153503f960220c461d503d80d611f45bc8ea2a07728fc2bd834909820acc49c827700da309460c8c10a073026c81bc6690af540d673b8680a067288c4a784b0a06324cc5b9502f90ca27b2816cc2904f93ca6794835c9dff03344328efea02b1d8c23c86a10a521f144408d65179e0c640a481f30cf63bac41c8633019a26144f6886516e62ca41cd8dcd202a271a815ce851a3a347c1a15029991232346c4502798063dd4097886916fa199407b8abb0216271a6e8c68f0a3e0fe4077826d037a0ce401386b9142a244c44083190f8a374429485db0d421d8c23c5025822214644ed8a3b17863602811ce9f12c214d47fd502198be407e7a6901d9b563aba80dcc471376060c6f8854304fa0b4428e4d8f9b16363a80cc84d08f5405e3198296a02b2324809c3412023179478fcf1f0d4d403e7408b6f1982194a7b2c4c910f625d47b24f7587d2222417e4fd39fa63dd46e8500d98e610d408a500b99ba1cb425b8769033e36e2758cd191cf626aa6e7cc8f1b9e3ac41ae500992662dcc43289ed138e261446480cd200f092433d500599663bac0f94dc99a3239ec0ae8ab29b972acc4614d9199c6338466f83e91b22372c52f82fd1b6222246e48b309b1b01d46ff89709b0735946b082cd1b063a9c6c64f1582163c52801cf05138d40062aa841a9fff21b47834ffd9b5e172429781f29b33315473d8c431c2e149c6cc4ffb89fa38f455f4ff79cf6387c7fb4ff99b862c5c13a4ff793ba38543304f0d9e1a12ea7facfe51d8636ea76cc4171db236ea7f9ce7117ba0d5a7f8ce8b1a42346c7918b7b1eab3d5411f4fef919e364a7f6ca5511853fae16687309fd3346436f817313553f9e1228f8911b13f9668d8d1d04d53f8e16b8a8f0f8a052429483190d42376423c4fe186f22edc69b4fdf99ea25ba7eecd19094e25ac0f74fdb83822bda79ac409137137761cd8f3d04da06f419c80270d7228546ee88811bb23cd26d5cd5d1ac613246d5835c9fb311ec7ebc84d070d3be677c89b89fab10cc1d84fd39a6a36a41ae4f979a1a06fc7d74f95954239ec68c8b671f2a3e5a7e8ce7b1a3216ac05282f30bbe2d7c7e7cef700153f362978ea50dc53f2e15c8dbd9bae2ec26cfcc5f1b3d3dde6de8f769f9319a41874f4f9422359c3228f4f09b93f1e44081489f8b10cc0684f4f9aca3d3a7e1ce33145a1c927a7cf4f190a321c7e0c87b06ba3a9c78dc44b059a0d1a7a7cf4f1e353efe7158bbe9f7b14e425f86af12ea363275bca111a6a34cc11387d309ba191475b4fbb944624ac5754f638b6e3d8c7564eb79d6e0d745d28245162a3ee640482a89f6f21940934fb58492295414b8eeb0c6632cc18c4d9d9b3a176a7d9c349001232427d8c9e10bb53b2e31c8eca9f5f346473d864313553eb668d8d1d10293eae745840e9f53317c6cf83f90ec613bc2ed839b1e9e36727d3ce8b177d3e965d280da9f47318464887670cd208227d0c5d304193e7e2c688c29f3b37442ed4f399e720c627cdce9d10dd3e6635088f105213d267a48a109f2f2d9c55085ac9f2b3b7436f4f93938e23242f24f91819213246c187309f1f01bc2248b7a9f1b20f47234f8b8d4214a40668b9310693c3e29c887b12ea12fa6c7c5b7059a0d1c3e9844b0a720d7425f86af12ea363a7bbc51f1b361a3c22a8d2d1eed3dc67a6868f0a3e0fe43b184ef0bb60e6c4f08f7110a53da67458f689e0b17dc7824db583f236d279dcf3b0039361e6c386ca9b3f3c3c6cf4f3d9e7a0bda6cdcd9b0e1d3e26787859e9f0f1d7420482789b1316dc6c44f6b9ed627f275bcc5f1d6d36a67878c5f1b513e1658a8ba506b93e0e18c8f818c6620e27bfcd551ab20e527bec4090c5d3cae3e285611e553dee066898513da21945b98933155e089c04f8d611ace3dc4264835d1422214c357805b13c20db42ed89a707da1d8c020890508f2032435085610a523d4a652ce950f8e32941184f79897610cc2404f7786ba28447bac44b1e913dce750864a9ee335846b384c906ba284435788090a722e9458a4f3988f23ce27b7c98509993ab669a8dd11d5a0d727b6c5a911e13dae43d897510e53da663e8c81000533667448cd89ecf10243ae4f4f991635846b284c910f63d3c5084f6590e62c544fe89929ec7362c29c87d309ba))) (q (ReplayFast.packedGroup 6 0x363674f8d8c9d6f3a2c4df8e050bd53bbe74d8eee9daf346476b50139c9e3e5a7b8cfa91ee141be837847ca053346472790649b5336a481485db20260a42753ce9b075d3ab67428b0714a208d43624ff9985238647fc4da99d3626ec6ae8da91d5a3a9c43d8eb71fa6374c63a886d064a11dc6c94dd39e0a400c0f98d331ba626ec7ff80cd1f6a3adc6ae8da91d5a3a9c43d8f0b1d36337c6ec84790d423b4441a88cf07c6311c23b8d0f0e5a23c46c58c711fcd364e4678d929fff337c6ec84790d4214a45c988351fa63adc74d8c7510da17fc62388cf1b253f4e75b8d5d1b523ab4753887b19be376423c86a10a521d7c6c988cf188e3f4c0668b93106a31d47ff4fd39e0a400c7508a111fa636146ae8c931b523ab4753887b0d66032472e8d0f12f634cc6e989c71e163a6c72a8e9519be376423c81f304923ed433d8dcb11921fa42f2890709ea14ec0bc80710d4e0d047ba8dc1187e31d4502883513ae36241f14dc1a00635746d48ead1d4e21ec6c9872d1a1e233c623875f1d6e34cc6e98f0b1d36337c6ec84790d423c1c6c5886d11e20f8c41a4d89832229dc4f64eb782863f9a814c817188e23fc4dd8c75098e3c1a809cddd19be376423c86a103e632cc09388f110ca26145b980cd165209244e3839b0cf623246e6d0131b993dd68018dad1222364c4678d5d19be32cc6e6839b1b6218f47ba8a1120523adc27f8d891b5a37041f484d502ae117c66f8cb31b9a0e6c6c988cf122240a475b84ff188e39b48058d0f1b6218f47ba8dd908f21a848028d1d1a3e11dc7b190031b5a40a44888cdf196637341cd8dd908f21a842948dbf1b5a24446c988cf1b820fa426a815708be337c6598dcd073640a475b84ff1b6218f47ba8e6d2016343c2ab8dd908f21a8468e8d1f17e6226484c8089099a26144f688f110ca2dcc59485db1fc63a1c4fc829102a623f425d84330fe239a43724fe3922231d424e8bb51fcd36fe41a83e3172627b4266886501122dcc0a18b291fce176a7b1cf63106a2fcc63a88990a3a36fc84c8e8713f23a844bd8089099a3f8c4c28a5511e2372c148841702a605dc53f88fc9b1321ec75382cd068e3f4c2ed8b2916e621944f6898507c6133441a808917e6226484c4f63a00636b448888cf19be32cc6e6839b1d6e07f46ec84790d4214a469783e3172627b4266886501122dcc59485db1fce37c471689af18e226b26e5c5571caa230c0df8dca9b1724442ab8e551a3a347c28e8dbf1d0e23fc750897b0522230c0a981bf11fa3c346e54eb7a0fa400c6d68c4719260e0c5578eb70a7234cc69785b71b163d8c6c48f4d0bb611dc5948b7310ca27b44c283e3099a20d40448c7510da09147838a6702863c22814d07d1bba400c6c988cf1222311c7368dc107d213540ab845f2016343c2ab8c931caa337c6598dcd07360e0c5578eb70a72401407d9029200636c41f484d50aa2155c6878e6d1b82055c22f900b213622ac6ae8cdf196637341cd840b1d6a36c431e8f75113219ac828840b061603ec7408de91d1639b46e083e909aa055c22f900b1a1e155c6498d5d1caa337c6598dcd0736401468e8d1b15b239a43728013083610242aa875d001609ac7d68e8f0ac23a5c06490971c3a389c43d906704023a9c6408f4d1d52295446181bf1d42372a75ac83507c627b44328b731652176c6d48ead1d4e21ec73480fb1d0239b468e8d1b0dca004c204875d04d63eb42b08e97212d40a62db8d8b1ec636248148f4d0bb611dc52a8b2916e621944f6812707c620d475a891118ea347468f851d1b7e27e4750897b0d660a4406481530ac223f484e800b0cc63f7c6e5509d8aaa1aa284dc0fb1d0239b468e8d1b074e24ac3728ec304d5426663a8ab710da127284bc0c91c3a389c195906719420f2284ace710dca004c20d84090aaa169c3318aeb19e225ba828cbf320a1424e6498e55047e18bc48384090fd20d3c8328cff1409424673d806d05861982808ce9711dd3dde7198f76a09b36c431e8f75068207ca814cc931ac216dc6c590291e9a41327a1cd351a663e6a6c8ce77122d369673b8546a0db345c736849f06521b9276fcd1717621b7465c8cb71a320edc76f9064a103420420288af127a120c0e081f315ee36c431e8cdf1806302417e906d0dc53e0678a8839138e0924319867b1f02369446482a102ae17946c884f51e8607ca75fcebf137136964e38da51192404447d4fe3a1063f8c124508f9dea3ac2846cbb121171024441508988760b5a843c9f118863fda842c58913da20744324ee59c5e10cc4964f039d0a04c2812c707064214648128bc9178a3c0a812cee520493f6e457893d09063f6a841c02720ef0ce46c1c1bd1b3f09b479ecf3d01de0fe46cf83471b06147c83b868ea103374437e89c69e0b3c144e3507f87f213ba78ac9c71e2a3aea83ec79f20f702c483cc60d1bbb170c801c7411b5b36b424790029ba3065483ad0751ba2407c6ee5077a03e0e6a83acf4f1ba136b6023883908b236b2775ceeb107218cc65c83189b6f07cc6588db69dd707cc6588eea9b5b401418c4d8f8fa6363c29c4f819db60c625e8cbd11f0236b25e8ccb706313ae60f98caf1b6f40942978db69b5b07cc6578eea9b0336b46c04fa9990e323c7d45027a0e6409c31e5073a0e63ae45e88bc520e141ce5e6906f1661) (q (ReplayFast.packedGroup 6 0x3bf26c1cd830e4e0a427dbc2911f6e377283bc319106a41dc21d8fc6a1070c640449083151e052280bc3191186405c7824f3786323cdc0a4524b80621b8a924c4c901921abc4824f6b9ed613227f5cfeb01913cf679e86590b11491e40e8588a11320d404490772111491641a80891b5a2e4c2665243906a2e4c0665003a0060f8c41a4f6f81123dbc6d64fb994223ee41224d87942224446c386449e973d2c50852419422016c04f523f94ce09127c4cf89048948f6020851f0fc941d602089e1134d3e7e83a8f9e98c321345978c60987721343388c3aa477213424d5239909a015291bc84d127d48d6334876718c1381e33484251c0d48ce3348280a46319a45b2522f8cd21baa916c669011548ae33483a4a45319a405d4d6982ee251c6b44d3782ee17cc69b4f8d82ee3e32913c1770ea548960bb8bc0a44705dc5c152218aaa1cf40a2521f8aaa085469b4d0b8aaa04dc6854bcf8aaa2b545e74e2f8aaa227c717521d8aaa045a90dc555177548662aa89a0a42f155401f52158aaa0eca909c5551049391e20480911c8d48462048705179d483e20480e71c5d483620483cca417102415b52098812266a903c4091699481620482d4a40703cc4ea8e06a40303cc0c58c3a982303cc4b28c109ba703cc1bd8dd2a3ff03cc59951fd81e61dba8fdc0f304dd324657789c3192147e65778a4b18753bc657785871de147de57785a2a3eb2bbc15251f395de1daa8f8caef071547be2f8880721ed33962f885d919c947b62f88495179d47ae2f881e51c5d47a62f88b2ca3cf17c448151e58be207428f1c5f1152147862f88b629f6b10cc0108fb4a3bf10cc3378d68a3bb10cc2a28144a3b710cc1d890f6a3b310cc4518ce4a3af10cc4688bcea3ab10cc2da51d3886608928e8c43303b1473e2198aaaa39b10cc2b74f758e720d547ba51cb8e7224dc63051c98e720fdc6e051c78e720acc60851c58e7200ca8e1c7391465470639c88b2a37f1ce42c951bd8e7218128ddc675082632428dcc675002e381a8dbc6750d3630428dac675051a3bc28d9c6751462374a8d8c675117546be33a8306a35b19d43c551ab8cea05ba8d4c8ab05ba0da28d3c8ab09aa15428d2c8ab161e36ca812cb310ed2117c0cf504396621da48219024a347241c5248d68a343241c0088d36a33f241c5688e46a33b241c3148d0aa337241c17a8ce4a333241c3ac8e2ea32f241c4aa5195920e14228c9c90703cd4646483877aa31f0b4c7ba518d818a3dd28c5c4c51ee946264a58ef0a30f293c7785185831e3bc28c1c8331de146063fd8ef0a2ff040c648517d841232428bdc5ef192145e62798c60a2ef08747035175871e381a8b9c289187545c62bf8c3aa2df29146e0516d82d6374a8b5c5651ba545a64978dd2a2cf19446e951658cd6374a8b1ca6f182145860da8c10a2bf1694608515d84523ed28adc5251f6945660c48d68a2af0e4c6b451558b0635a28a9c0cb028945464e58d36a29f2804685514d88d243da8a5cb6121ed452602c90f6a28f07ac67251458dba33928a1caad19c9450636b8e2ea27f264c58a513d844e2aba89dc985019944e62888404a26f273c2f2513589aa055a898c595226144ce52f9131892e3602897ceaf1e993f2e73689310eba0de427388a30026178c2ab8ce4a0bb3a6c82e4ff59d023fd27bdcf7b1f013fc674a8ff09f7739c47dd4f979ce2391471e8f970c863f2a833ce9f20cd403674d900ca0933a6c8244f8f9d2a3e3a7e1ce711f853efe7458fbe9d1b3a34501512d9d1a18aa895ce8b000544a674d8b5ea24f3a6c40251259d361e32891ce9b08cd44867508260a23f3a54037511d9d2a0f12742ce850685446e7428530a2333a1447e51179d1e0bb288ace730fa1444e73685e2a22339b455c510f9cda1b92886ce6d1365442e61f8a34a2133a5c391510797ea163a882cded1149440e7438076a20339cc23050ff9d1e1a4a87ece8f055543ee74781aca1f339dc0a650f79826257287ace73006943ce73b8a16a1e339dc12550ef9cee18da876ce9f0b6143ae63e8254a1d33a2c2c250e79d3e22d2872ce8b1291438e745818ca1c33a2c1ca50df9d2a1ea286ece9512dd436e73884b0a1b339c405750d79d2a16b286ace9516f5434e74689e6a1a33a3430350cf9d1a0472866ce8d0459432e7408474a1933a045b750c79d0209aa862ce8100c5430e7388724a1833a043294bcf979e145a85fce9f170142f673b829ca17739dc0cd50b99d421c6a85bcea1095942d674b897ea1673a7c37650b19d3e03f2857ce73174542b673983eaa1573a3c36a50a99d2a2e5a853ce7106ad429674a8230a1473a5430850a19d2a10f284fce8b04013f7e74f83c89d533a1426c50979d360452828ce9b0bfd3ad67508a28a1373a543e34f099d2a00aa7f1ce810d3936fe74d88d69ec7318c4d6500b9cda29e26e0cc13133d3dd664a890a9b973a1c4db4d859d0a223a7f3ce350119362e74088149da33a6c02b4f0b9cda07da7dacc951715424670f90909fff348c7488a5c9fab304c2c58e4f096e06fc3218f9712ba3f541fe50659a3241926c9cd251d26221a752ce7b1d4937266898dc89ba731541344faf9c9e3eba7d6ce811f593f967408fe49fd339ec7f44f7f9d163dfa6e2ce7b1b893c8e7458f229ff73a7c7fd4fd39ce2412a778ce211de1) (ReplayFast.packedGroup 6 0x4e2689e8d331f714e1e6e88f1f259d433e6908d1d219d4e1666e8cdb23314e0e6958f10a7034b845cf8c0d181630146d9924b19ba336c83892531dd14dfe7d48dab0d1d4df680f868ea6f72de4035906f23d54c8660e9320a6f31d443049180a6ef3d246c789bb187e3acc8108d511fde361c623886d028641529bacbfd17ee44aa9b9c5ab24fd4dc66958f88a6df050c992536d9a623e229b5cc0518163d646d753699c12393c72593651ba2310c9b3c44125094d967cf8f92a6c7337c8ef4db79be6356c20482e701bd3ae68348eb91b6e46629b0d0b11df23a9a9afd255234a2b646d7535d9a221b6c768535b8db644a29acc97b045e40729abcf6f205e1d8c6cb84791f023cc47a950fd9f4e44ac87e84fb076a470474450fd9f4e44ac27d90fc9e033d646d74f57a4aa36ba6cfcd9f04261fb47ab4dad9b5a003c2f08f009bbf377c6d65355a4ae36ca9a9cf851e954d4674790d8a62738ac989534f8a2a42829a6c92b04ca4d2e6c48f6ea6931c048505347a26e3c7c9a2d2571dc54d0e63a9170a683146c24c933aa67f3cc489d9243001e362299ecc01180e4cee9258ee2a66f495c99b53399f9a49545ff8daea66f36cc99791a4a66b44d45cf924b17fe4942999cbc717964cc65bc9268a65f2ffc7ac4fc7a0623f1c817932da2763e02995ca0f25594ca65a08c7b0ea2165c8c08dff25114c9e3678ef0a64b38b4956532391324c865f9849ca63f3ed424090dca63b10d48c04fbd8b6e3ef298dcc5f263348fc78c53179d56322c75753159f1248f2989d12b1f7e13ec74453119dc23c4a987d13b25f14c365a085b723fe3aac7f580231c464622985c90d21a54c2679b8db125c22e7c6029252a60f47d423253059e9644fe9688c8f191a322489f8f851abe358c7b55303a4ae30146d9530198ba315c96c9242a5ff315c62c90a50ffe428a97ecc5d18ae31d42cd52fb980a49546d752f984923e0c33d92f79e424b5a97acdb123414bce7ad8f1b2087410c75952f1980a36bc9708c0b24963b8c6d88f371eb24bbe33d8f20a5bf3c7c79b92dea5db334c66a8da2a5d7323464492e99fd63e44821cd5d1d5d4b9e7cf8f931e3e301496a52e5a5c230346058c0525ca4b9c6068c0519b6096432190431f3e4b7477152e785c6492c7718cb4a5cb4b846058c0525c64b845cf8c0d180a336c0ae9253208532d68218cb50ed21e1c0cf4cb5996232d46dc52e3a49636ca970d05b1fb54b7e33d8f92a5bb3c8492b52db8a5a162c8868ddb1b454b660d28c3914c94b5e602904ca5ab495c77152d3981e30348378ea384ea3a8a968cc8d191216dc7b052cfa59e30346058c0524ae3d6466e8cdb20e23b8c77452cf980a36ba966cee920e1425674a8a23212944c6035857314762cc43b482dd123e1ff48984ea396f201ac7514f959a2a3a547ca4e6798c6353c733513380d615cc51d8b3108be44ca965c06b0ae628ec3b4804f226140ce7388e4b20654b2670f8e7b088219827e8ce9b1a223f426d0cd511a2236827b1cdf1109a00347b152c7985621343748b38a58b2f8c4268049220d4b0e6f8866917663d8a960cdf30cd2203c3c94f47992605dc5818f46a21715541bf910aa57f37cc0798a2b0f254af66f98aef0c9a1e4a95dcdf30e7201743c952b99be219d43f58f62a56f37cc33a846d0f254ad664989070a763d1a959cd5b120e225c06f52b19be2083c7b152af9be20ffc7b152ad9be207f47b152ab9be6098c3c952a998560c0c59c510597ee2ac488252a797c61e0488352a5992603047a352a399261cdc7a352a18ec2442a825c2591ce2211c2c5904aa0cf387483350238996258c811504590da2fc48224fdd9cf6248c7ee529f99aa39bc1af529d99aa39bc0a3529b99aa39bc39f52999aae3a7435652979aae3a741654f9b9aae3e6a94acd571d3a071a6e1cc291b854a4e73e89c89ebf31747af529198fe3a743e7528f98ae3a444ca528d98fe3a742e5528b9c3e39ec41052899c3e39ec03652879c3e39ec23f52859c3e39ec13b52839c3e39ec33052819cea186293fce7b1a32177a93ece7b1a322aca93dce7904e149e673d8d1903dd49de74c842ca4eb3a4c69286bca4e73a4c69282daa4e33a4c69284d2a4df39ac66685aea4db3a44691829ea4d7348c74888449d07347c7418d2905e13a267448bfd167d38c65fa85550c2e38c2934c06b0ae628ec3c39132a4cf2fd448384451c6149965fa89f51c61396e73e8d1b1cb5395e73e8d1b1cad396673e8d1b1cb136065bc8a3b15ae3602931cc3f056a2182875ce0b0cd205648754fe798c605dc5298fe6a4c3318c2aa86791fcd497e6318409052a3f9a92ecc63120e20dc7f3525b98c612347f3525998c6064c7f34dd1938e08446e886fd0fe536d64e38db50421416e4e38dd120b53d660f98f590dc53f367e681f29fb73f6c0f9525783e60d041f4525583e614bc2e4525385fa22ac36085509b670bf445588891b65494617e86c102ad3e961ae8fa512213c6e78d835ca49f0d741f6836ca0ff115402088d9134d366e22a839b1b3641fa926c4550082366c3f24f119e22115278ccf1908a941ee1cd858920f62ca40334f3b8736010479d84ee9e0b0e6c28f907e9b2f365c1cd4fc7a0fa0e0c1cd4f6d83220a446cf8f6c9bbb06441488ddd14ee049a83cd0790576064277ec1911b3e)))) (q (q (ReplayFast.packedGroup 6 0x34d47a48f1b190a3abc82d8fdb1b1e2d047a78dd908f23a3c6d88cb91a4232dc68d8fc1281a363c5a086091c264a22a06d3a90d92155c97b91d927d23c7c22884811c2a3e4c79192890cf63a84124911f2276093c8178d8912f2491a7e0cf491b1e2d047a7901f1b62365c817913b049219ec7c98f1f24ae4d1497b8259234e38546f09289193645945f99002a8171b3ca0053d19e92416c7ed8d8f1e9e407c6d8860927a2416c7ed8dd908f23cc45a08db128163c7c7c9867b049244ec8178d972752155c92194011dc6492c8438feea81736c49a292f71bc2155c8b293a917e6365c8179002a7a344e478f8f930cf6092489d902f1b2e4b769d493ff8d92155c9f451399b62495c97b8259234d500e7479391271236c469a8d211a363e7498d87631f0a11e479894031f3a1d8c23c8f312272348c9ff91391d22348c8028db119ce0964676815d25ba3e743b184791e6234d49c8938926363e14747900527e2365c33d8f9f18b2373c97c9309227e2b845c480a315823d4c92392eb1e12375447280a727a23d6a96ed02f2276092433d8fed25ba44ec124867b200a4be469a939127124c6c7c28f9d1d1e36c470a811b15c22e24051939d26ae41ec6ea80a70e3212ac7a88ec7244a4f3474b940b1a6a4e449c48f8516823f04613860907b64ba2a05c5b71fd63e4c7e08f1f070e4d1462492371802300c7fc53ffa5e24bdc6cb8f1f205e44ec124867b1f25500e9ca84030d92078c2ab92f125ee3c7ca01905b26ca3f6c9f48f931c2a19ec124913b205e365c6928d611aca3ef45a094071d5e3aaca0292891d42008c88f8feb0cc6208c7a88ec71e46362446e9357279a10e49ff540989c238ac8c054079c2a4244a02cc431fdd4ffe69a939127124ffc7c254038aae4bdc78f876308f23cc49788d231b2e40bc89d82490cf63e4aa00cde117e645929ffd28921223abc78d8eab045e3d6a9fec53d21c94fee63d91809a17348468d800b0fd2342c7638e411c8643929fcca25162e09d2867cdfd22c93f069e68d211a36398421c90e51c76309c9c893891a6a3a8447283db20d63d6c4fd8fc0984f312494453d19ea24fde21c93cca2733e743b184791e623a3c6908d1b2272092489d902f27ee337c673825919da365c984811b17124e749e89246a7ef44e4124913b205e3e743b184791e6234d49c8938926363e149788d971ac235947de9139049244ec8178f9d0ec611e479892f11b2e416c7ed8d651ac234949f88d3527224e2498d8f851d1e36c46908d1b19664fdc771924b184e44e4124913b205e3e743b184791e624bc46cb905b1fb636c49fb8ee324962d0469a931b1aca358497b8f1f27224e247c28c8525360b8c9b293d927b63fba613ceaf1d56309c7cf82e327d2046c5c480a31b12491c8678fea984f2d046b28d6127b2309c9ed87511d954a6e8178f9d0ec611e479892f11b2e416c7ed8d611a4a34d49c8938926363e147478db11a42346c65993e902362e240518d89248e3e44867cf230a7a11448f28f45219e37541a2929aa7ef44e4124913b205e3e743b184791e624bc46cb905b1fb64fc469a939127124c6c7c28db127ba3e7c17193e91bc24f7c92153dd968235946b093d927b94fd66b28d6127e74fac78d51399f3a19ec9f8902f227644e46c793e125ee3e4c78f51398cf644e47ed8f9d1d1e36c465c8d21196e346c7c093f302ba0b8c9f4811b273a3c8c672853ca7e719ec8028fed1f3a36c49f98ce704b233b49e992dca7e73e047ce900525f2365c8178e9527224e247478d1d1972348465b8d1b228647647a8823708a244547918155273a180c9ab93cd218e3a5c27b8fef20063d6c62188e518ea414434491ff1c264a229f5d3eb1d654bde6d893ef1d794f8680293f1205e44ec97c8f8104b23e4c9dc93e0a7e34fc466f92f71b2d4fc66d88ebd1f263c7c9f7cf5917fe4d129f6cf911fd64fae6428eaea7d32e7c92991a727cf2ffc92553e598823fe29f1cc4d20a14f866cb902f1b62469c7718de120064f7e5f98b1922c94f769ee9287251630c46218dfd22ca2c6476553dda7b22d049ee93d915822d045f98b1922ca3c247028dfd195a4a247578c3326f23aaa9eececb188604b49448eaf1bfe37f475580e122ca30e48c053db988627c49434c27a7b22b045a08f090e02309c757928725163aac6198dff23014f6630483db27af3abc75553d598ea414296ed2dd234d4f4e80292f91f023a3c6908d1b02362e249ce907b27a33c8c6ea8f4508a14f3e6998d2f27594f3668e8d1b2196153c86053cb830640dc9e0893925114f2621c9360a78f361c7cc93c598ea205c78353c39d92431a9e0c5b70c120f6c7b053bf9f3a34cc697860907b640847c48f10a77b19ec6cb8eff9dfe09229ddcbed24854ee678f9256a76f2f6c89953b599723b6c65992cba04a2f1c5e58bcd25954ece92b8f931e3d4ec662f8f8920fd4ebe6868e5113f61c548358ebf26e54eb662f93ab9f123c429d4cd3326294e9e79893a317da490a9d2cf511cd23f929d1cf491b1e20b49cc8feea7433c7c9cfd13b200e3e4a9cecdd908f2401483c8d89261f4c3c6cb539b901644ca9cccc45272f052c805531ba72234cc697931aa72b4e44699923f20e94e4e62684c720a14e4680290311f8e40bc987538f9a42346c73290e8a71b3fcc9c5c0dd04e9) (q (ReplayFast.packedGroup 6 0x50baa19d1431ea239a447694319fca3d4aa17cf4f1bb211e47988db1268a3c7c7c9867b24860922a16cce919da44ec7988e871a3a347c68d82c902663d4ca14cf9927a744641638f671cd2431aa01d40327a650a4a15942918062ffc600941f173e44d492b924b1e3e3e4c33d8249227640bca168a2327f246a2a16d40327a2507ca148bff226a492c66f8c051b2e495c9e993a9277e509aa15cc051a6a4e449c493d11f0a36c49da8c4f17d64edc41687a1103e2dd46c793e123e63d2478f925725ee50ac8d38a23272a4f0494492871bfa46cc0708b191f6604b4765542ba3e630146f08e1523664a248488c9b1921509e69a939127123e1478f93e11682384c6249288a6133c8c7489401248550a66d893451e3e50a49e9940327a2507c69a939127123e146d893451e3e4f845cf9251276a44ec8178e6915823a3c68e8d1b26124f4ca0193d1283e34d49c893891f0a36c49a28f1f27c22d045cf9251276a313c7718f9d112a494c9dd93a9277e384c94453098ec64fc423c867b1e624e8ca108cdf19ce365c62c8c0d181e315c6e79423275e4c247a98a23272a3c24750852711ca4bac7ad8e530872432c27480eb1e4a4894a135429849219ec7c95427a1b2509672290b0a847303c6068925101609d2a10d41f173e49446d88ee3249650766048c07197232cc12d836f22654e8e80f8f4f1b2d4eee5118f4f1bb211e4798924b27764e8aa0fd05b1fb54b766cb902ea7a74f4c78f941f25b94ebe323874f04e94b76124867b1f25507e69a93912712500c9e88f8527a63c7c9f08ac11d1e36c489d902f283e44ec69a93912712500c9e88f8527a63c7c9f0882d26ca4b749da93af18964eda9d7d403276a4f447ce905b1fb62e7c7a78f49227636c469a8ee328364ea49d7941ca83f1d8c9f8941f08f23e7c62c8c0518ae407c9708f31173e4bc46758ce719da190c4919253272a2e240518f09248e4bac7508dd51ca221647d08d0d24fd507e89d902f28064f4c6d88d9719be420482d8fdb173e507c82d8fdb1a6a4e449c4940327a23e1478f93e1105a2ffc9259135276a4edc6228feea83f3b8c928924b276a301c12d836f04e9507682d8fdb1e9e376423c93a72495506e6d88cb91966248c550924b27d2301c604939b924a4e6a9d7c643275e494c72880a31e514ebe82d8fdb173e376423c902f1d1e36c469a8d211a3633ac6738ced0c86494c08d8b89014636249238f291baa398442c87191f423b1c79193af1ada343493f53af9a6a4ebc8d154198db6446a96ed40327a23e7482d8fdb173e3d3c6ec84791e9240bc7478d351a42346c89a925117fe492c6758ce719da190c49191a92752046c5c480a31b12491c7948dd51ca2398468693af10b21c647d08ec7234649fc6b68f22a82f16f421a89e925d1503640b9096a7c34e449c48d8f227e3d247c98f9d0cf6092489d902f1b2e35846b28fbca7a734d49c8938928064f447c28e8f200a36c496b9257268a4bdc89a8cdf19d6339c67693b517d64f4ca019257226a4ed46d89345105a4edc6228feea7a716dc6c78f491f3a365c817913b04923fb43218923234e4e546f08b8901464f4c83d8feb1d22375472891b310b22dd47d093b7187a314c93f83b71eb54f469c890051b6234cc6978c8f18be4c6c9e78f891e9e3d246cb8d8f205e20b489d82490cf63e4c78f9257268a4bdc89a93b5276e313c6228fed1d96190c8d38de112464f7c83f53b797d6300c6008cb91966402c1b793b6a8074e446998d2f2806407c7a78f491b1e4f4462f93cf1f12365c817913b049219ec7c98f1f25ee155c9f0907ea7a3500c7a4905b1fb63d3c6ec84791e62363c4dd901f1d1e36c469a8cb9196e3c6c9e88dab1d5e503478f8f930cf6092489d902f1b2e505ca01901f1e9e3d2469a93d11e3636ac757940d1e3e3e4c33d8249227640bc6cb905b1fb636c4a0792dd2806407c7a78f491a6a4f4478d8dab1d5e503478f8f930cf6092489d902f1b2e363c5a093bf28263fbaa0bd36527ee057417181e31b0e450c9f493a91ea22b847a993cd1fde490c74b8477188e505663a8f06a827310ca08c12d250d503e7a48d351e3636ac7578d8f168238548488c431fdd50367a48d8f16823d3c6ec84791b624d1497b91390aae0574a068e152122310c7f7540d9bc23cc48028f9f1fda092489d902f27e24ea49ef9242a7a334d4a018f491e36363c7a7901f190a3abc7e093d11bb211e47988d8f200a36c49fb8f1f268a4bdc89c940b02ba3fb49218248a7a3361c9e88c731e3e40146d88d331a5e4d1497b855702ba3e7c7f68249227640bc9f893a901c24c7471493aaa7a3416c7ed8dd908f23a3c6d88d35197232dc7c993650cf6057417181e30492451c9f4913b244a40bc6cb93a902362e240518d89248e3ca473089fb1ca21c5483553f7a0b63f6c6ec84791e623a3c6d88d35197232dc7c993650cf6057417181e30492450c9f4913b1ea240bc6cb93a915c2028c7a993f71e513f067e08c431fdd3f067a4905b1fb62e7c6c78b411b623f0474893d125124a1c6ff8dfd1c2a460461c8c7b22ca3b2c771925313e209649254fc19e92363c5a08f4f203e36c47e08403281a363c5a0913b205e365c9d486091c264a22a06c2490cf63e4c78f93452272378470a92890c12326c9d491651b2e2fcc81790029f83) (ReplayFast.packedGroup 6 0x4fa46f091651d2223b49ab93a51412400c791889920f1514e66f89231dff365c77f8feca89344ec12453d3a80e50dc60094031d0e3a3ca0f8b9f1a6a32e46908d1b1db63e747a78f491bb2363c23c8f3127a63e747a79407286e2ffca01941f28923c7c7c993650cf6248c124924b2876514aa24d407286e30048028cb91db6495c97b9135124640947f6944904914f4e9d48a7301a630bc78f8f9326ca19ec124913b1ea640bc9e98ce719da190c9d28a09014e375492387bd150a2e247948d892352398481290e517d637b48b253d39e9e3a1c65c8cb7274a450aa1eca81287930bea0180d31e92363ca1b8c03180232e476d9257226a40945f591651bce096c13a5453a26a4ed2a03d43718aa500c9c88d331a5e501c63e8c5f19064c6c9cf8f891e923c7c6c792f71682514c89c85571bc2385483f917503aa30bc9445453a80e4e7c78f9257226a50dc97b931b279e4e8c7a78c01180a500c65c8edb204a23b49ab8e871d1e514c9e981331f6d501ea039437180a5044a078f811b2e40bc8015407a81e092433d9437180a50447c08d972806501c7e0939525ce3a1c30f8fb7280a3e4c78f54059d1e347468f92f72272339c6768ce91712446483d82c71eba3752a07d437180a5044a0194071f824e540ea876308f23cc469a939127123e1489d902f1b2e35846b28fbd1682503c6fe94052511503e9ef92429f8350449738fc12746503c81793a12271501ea08876308f23cc49738d3527224e247c29437180a155c9ff92f71e3e4f847c98b410cf6092489d902f1b2e35846b294071d5e3aaca059242a8234b9ca1b94031a6a3e747a48fc11b1e3c6c6d5940f16823abc9ff93a903aa034ca088dfd1d4a3fbaa08d3df22ca3b2c6189410a7ff507c9ff8db0a5cf50dc60292e7280651347c09453286e30149739403289a3e046cb82490cf64ee4a28935718023b6c65c90251d0e3a3c0998fb727a64bdc7c98f1ea8ab40bc80154539b2e40bc80153d39a3a347c68d8ced19d24f4aa28c8ed28054ee689a8f932771513e7939128a89b1d8c23c8d3517fe30046028e8f283e32e476d913b205e365c66f8d2527ea492c89a902511da4d5ca25cf31248644ec7439391271207140998f5b1f32347468d86db20560b1c7b38e69218d511668e8d1b1cd2431a973d4371f3a3d246c7940325ce4ea40ea80d3219e4ed489a942724ad4c267a98248a19f2d046278beb219e4a22973cf9d286e4b9c7ce8f4f1bb211e47988f491b1e50dc5ff94031d0e3a3ca0f8b9f1a42346c89d902f26123d3c6ec84791e6250dc6018bff1802500c7438e8f283e347465c8cb71a363b6c511924b228644d47a89025275e3d4c73490c6a61351049258ce719da4c246748ced19ce44ec8178f9d1e9e376423c8f3128063a1c747941f173e347468f9445286e300c60093aea88b4ed48d48431248e3754053909d22323e6411a9242a6133d4c9d28a09014e37549239449276a46a44bc93091b114b9e124867b1f263c7c92b92f714465102a24cf9d1e9e376423c8f3128063a3ca169242a88737a46c454419e92363c5a08d351e3630046d88cb91db644d48d390251bc238546278beb22ca4a248488c9b203950dea018db1268a3c7ca1b939f2882510c7ce876308f23cc4a24944725cd5126a0194371b624d1478f939f2882510ca2494371b624d1478f939f2882078c7cf9444a8934e54a248a7328863e749ab876308f234d49c893891b624d1478f939f1f0a3a3ca0f8b9f1a42346c9f88d971f3e337c6918d651f024fd4171913b24a64a6c08d80a3190a36247c58eaf1e461aac7f5813d1eb639441db8e61244a10e48585449a05e44ec124867b1f25511e0ae92f0a88736c49a28f1f273e407c7a78f491f2637649fb93650cf611e46c381e304923cc489d902f1b2e4ea43559242a883507c5cf94371b624d1478f940327224e2469a8f8527c22d04a208f9d0ec611e4798944325e209642ab9253272a38540ea928918863fbaa21d44328823e746d893451e3e365c817913b049219ec7c954459b624d147c98f1ea88751046d893451e3e34d49c893891f0a4f845a0941f1dc6500c66f924b2886507c6d88ee319be492c69a93451e3e4e449c48f8527c22d045cf94370d92494c8438feea8874e540ea93db1fdd5106a0f8b9f286e36c49a28f1f28063a1c7478d1d197232dc68d901f1e9e3e4c7e08dd90cf6503c23c824924a63cc489d86c902aa096481791431b2e3d449d490c714e63d4a9cfd31b279e4e8c817939ea87f44ec817876308f23cc4743892308924bc46cb8d231a4a447c33193a524860b249ab543d9bb211e47989242a877376423c8f311d0e3a3c65c8cb71246450c9d28f530592490aa19cf49203e3a1c7478d351a3a348468d81c505922a046c393a927464d5c9d28a090ff23c8c83c832b12f23ca483d8e51076e10e48608ffb21620df44fd8e5d234550e621c90c0a86f507c5cf92511b624d14a1b8db11dc64ed4a0f943928663e743b184791e623a3ca0193b52852490aa1cd41d249550de124867b1f263c7aa1ac97b285f08bc9eb542999d233b489d8f9d0ec611e47988e871a3a347c68d82c9026650a47a954339b624d1478f93b528063a1c7478cb9196e3d3c7c98dd90cf611e41248f3128663d3c6d893451e3e3e4c33d82491bb211e4a018e8f285a))) (q (q (ReplayFast.packedGroup 6 0x44d462593b6985f04f49e9d2252161512e60293570ec611e469a913b205e365c69293f528954e9e87a943727224e246d88d3528364ed49d38cdf268a3c7c9cf8f8528924f8456093d31b624e9c9a28f1f1a6a4e449c4939f1f0a4f8487a944919be506c9da876308f23cc4a1b941f173e30bc54082c9272a288c9298e151f2619ec124913b1ea650a4817846f1b2e36246068c0f286130be6d893451e3e34d49c89389273e3e149f08ac1050620b4a248cdf17da506ca1b941f173e4eec9298a23272a4bfc6cb902f2276092433d8f92a7a74f4c9ca8a81285a365c817913b049219ec7c954038aba3e9a9ddcc4f1c2a4eec77fcbf917ee429a9d3d0f528364ed49d382c902662a04743876308f23cc4a0f8b9f1b62347465c8cb71a363bfca2493951dc64bc49259357180e3024734939b24a61a7c86384e912623b4ca01913b1f02339277fcf1f2099500e3b184791a3a347c8178f991b2e349488c87ab1d094e9e9d3913b049219ec7c98db11e3e4d129d3d0f528364ed45f6941f27224e246d88d35205e4e8c9d3931b1e3e3e149f0882d1dc6492c9cc8feea85b316462b90a4a74f4d146d853f1a00a3e7c7f6824922764fc48175449a74651247c9541ba83e2e7c92850f59b623e747a790f52836300460193a7285a4ed4a018eff0c8630bc6ec84791e62490a617c2490cf63e4c78f92572736469a77fcf9d1e9e376423c8f31200a3fb49218248a8074e9ca0d8bff1f3a3d3c6ec84791e6236c475e8f591e3e3e4c33d9243049150b67ce8f4f1bb211e479893b90cf6490c124543d9f3214cc7a953a7a74e3a1ca0d90f51f3a3d3c6ec84791e92363c9e7941f1b6234d465c8cb7287a4ed45408133038a4ea46c3942d12462a842249143228e4fa477b940128163a4444c8eb31b4235447a38e651bb950b69d390f5283650f49da8a8127520b247ce8f4f1bb211e47988f491b1e40146d88fed26ca092478f913b1ea6495c97b942d144611bc8d38d8911325002a1ecbff1f3a3d246c7941f173e44d49dc924b1f3e248c32193a923522f6e6f093dea74f506c6018c0121ea3e747a48d8f105a4e9c5f58bdb1f3a3d246c7882d283e2e7ca1e940327be378477f864323524edc6228fee9dff3e7c9dc93b7188a3fbaa01d43d1f3a3d246c7882d2752248c7cf93b9276e31147f74bdb9d963114805836f17b609d29d3d41b17fe43d47ce8f4f1bb211e47988f491b1e507c5cf93b5226a4ee4925867b1f3e09244918643275246a46f093df248550f65ff8f9d1e92363c416941f249644d49db8c451fdd506e87a941f173e36c4a0d934524a23c7c9da93650c862254929541ba8364ea47ce8f4f283e2e7c6d892f71dc6494478f93b51f2619ec124943d1f3a4bdc78f8f930cf60924a0f924b1e9e376423c93a6a11b423487753bba0162f949cdccb919664e6aa0dd0f527a643d4a0f8b9f1b624bdc77192511e3e4ed4a0d9364a8630a0c6f289251fe609d29e9cdb112464d149b28f1ea1eb3e747a48d8f168234d49e78f1b21ea4ea49df93d32826433c9da9135284e495a9e9d0f52752507c5cf9251276a3e747a48d8f16824efc6278e132511509e9df93cf284d504e0708b191b563b2ca098eaea1eb43d47ce8f4f1bb211e47988f491b1e2d0469a93cf1e36507c5cf8a2327a6510492b8f1f1f2619ec1249431235250ac9da8c4f280e3ca49218f9d1e9e376423c8f3127754f4e87a8a23283e2e7c6d8925124a622549da5431980630049fc53bba85a0b2479550f59cf63e747a78dd908f23cc49e7941f1b623af465c8cb721ea30045ff8c0324963d648a191d9226a510478f8f51046e50ac9da8f93215a3a1c33d869f04924ebc7a98e691fc943d673d8f9d1e9e32e465b90f523b208dc85650f59cf63e747a78dd908f23cc4a0f8b9f1b6232e465b93451dc649448a191d91e3e4ed47a882371f2643d433d869f04924eec7438e69174e50c29ddcf9d283e4eeaa03ce1721224a2475780231b5550de8029437180a501c9e994031dfe4bdc617939f1e3d30be61793d3280e514a617cd3527224e247c292f71e3e4f8461794030ec611e49e99407286e3014a0f8db1227640bc9f88d9727463e7c691939505c64a6c9f4940b1f1530be124867b1f253bfe66f815d1dfd500e9e99407286e3014a018f9d279e3d3c7a48dd908f23cc4a2993a9185e3c7c9fb8f931b0e19ec3559243049130bea019437280e4f4c7ce94532752034c7a78dd908f23cc47a48d8f200a4bdc89c815d28023fb49218248a8a7078c2ab93651e3e4bda9e9d407286e30149c890051a6634bc9e98c5f26364f3c9cf8f891e3e4bdca298c2f20fd4f4ea1b8c0528064f4ca1d8ce71e3e503c78f8bff1802507c65c8edb249644d4812943f049219ec7c94ce7a8764f4ca039437180a500c7438e8f200a36c492b92f7226a337c6738ced1b2e40bc89d82491fda190c8d39433272a29cc5c4935720f64e940538dd4a81f337ca08cd971f26512681794490cf550fe3b184791e6244ec81793a3272a2a0492154339bc230146cb902f18023b6c65c902517d63d246c791651d2250cc801543ba7a634d49c893891f0a501ca1b8bff18023014a018e871d1e507c8028db11972348468d8edb28a64bdc9258f1f226a4f848128beb287644eca1f902f1f3e4fc2a1dc2491f023fb46cb8aa1205e) (ReplayFast.packedGroup 6 0x3d3c6ec84791e623e4c33d924304915136a268f1a99cb3e747a78cb9196e3e84672945f837e49f2a2ecf9d1e92363c5a093cf1a6a3c6c9ac8e132511516e1bb8f28a8b338ec832545798e2050c78354519a1a4192a26c4a70b424faa9d0cf9d1e92363c5a08d35279e3c6c5b3896126ca3ca46279406a80b1acc3df901ca5cf3e747a48d8f137634cc697905102864eaa7e0cf9d1e92363c4168c531cd2402c4dd8d35279e3c6ca10941f1fde4e642dd924b212e3c1c9ac8e9707be4d9479490131c9e0ddc5d88dd71e6a50cea1290c299cf1a9488d543b97da3e747c9867b049244ec7a78dd908f23cc47a48d8f105a347465c8cb71a3e3fbc6228f8b2876402c09982c91cd23e647a9892b1fca13a44988ce51da61a940a99118a87734446228f9d1f2619ec124913b1e92363c5a08f4f1bb211e4a108d1d1a3e39ac5448909122a3e6436d911b038629fc7d08f27205244a49b28c3f1c3e4fde9418dfb22e13e2e6228e87104e402c48a8f98a537150c9d5544b93f6491a656cdb11e3e4d129ffcfa120c93bfe7c9867b049244ec8178d971ac235949eb4c33919a3e6289ccf930cf6092489d902f1b2e35846b28ce8a74f03846399180a8a716f421a901ca8435084a298c0318024fe2a29d453274e44e478f8c332842514c9d391391e3e3bfc9f88d3527224e249cf8f8527fe51249ca943727c22d049ef8dfd2512310c7f74c338ec611e47988f930cf6490c124532da61e3e649965437980a4f467c9867b049244ec8178d971ac24f42a29d4211f3a3d3c7a48dd91b1e11e47989453286e37849ef8c331f2619ec92182489867514c7ce8f491b1e5084a1b8de127be3b2c7a78dd908f23cc45a093a7200a3c7c97b815d18664e9ca108f1f25ee05747ce8f491b1e50dc6f0945327be3d3c6ec84791e6240149df8fed24860922619d4551fda490c1245437a8a63e747a78dd908f23cc47a48d8f15822d0469a93cf1e3650849d3943722723c7c7c9867b04923bfc9b293bf28264284921928b96824f7c7028dfd25124a2c6198cad28574de480e4effa83e36c40ae82e327d1514e7ce8f4f1bb211e47988f491b1e2d041418d35279e3c6ca108c0317fe30049d394371b623af49d4855727fe514c7ac8de11c2a3c7c7f78ff31f26310c13a867b21222fbc1248eaf22ca490ca1fc6cf1b5550866d89421274e50fc9f8815d283e3b8c9258b9f05c63bfc9294ce98b7a10d49eb5429814a06bc1db93ec9dff302460393f8a7773024603816101ba09d2a1fcdb1283e2e7c9d38ee3287e492c12c925319be50849a28f1f1f2619ec124913b205e365c6068c0f27f150fea1f8c431fdd50fe6d893451fde3c7c69a939127124e7c7c293e1168227c47099282a7a335949ec5423a7ea5042987c76308f240147db8f99261d43d60ba91f30e5242a484d87010ea23ecaa10d41f173e36c47ce8f4f1bb211e4798942121ea4d1477192531e3e3e4c33d824924863e7478f8f930cf6092489d8e871e9e376423c8f491b1e2d049d394230d56187c6c38f9927a205749b293bf1c2a4a246218feea7a332e465b9143213a5062a11cf9d1e92363c5a093a7283e4ea42ab94532496421c7f754199a3a347c05c9418a1eb3e747a78dd908f23cc46d890f5268a3c7c7c9867b24860922a2acc431c2a4a2287ad4211f3a3d246c78ac1168234d49e78f1b274e50dca0f8b9f1b6243d40ae8557268a494c9d48f1f26ca38549df90a921364a2c3a88cad203943d6a10941f173e36c477192532496301c60493f8a8433e747a48d8f16824e9ca0f8db11ce21b24171825922724ea47718f1f24964d949df93db1fdd4e9e9d39421180a43d4a2a8c050ec611e4798902f1b2e490c7c05455a2763e046cb9454a84343d4a1b8db128364ed4a10942319be248c9a28f1f28924e549e8943f049219ec7c953d19a6a4e449c4939f1f0a4f84560942d1b2e4f42a11cdb1268a43d43b184791e624bc49d39422a89f513c53f54239e3e508c3b184791e62365c9218f80a84740bc89d82490cf63e4a9e8d02f2276092433d8f92a84343d4a0d93b5283e2e7c6d8942127a2337c9a28f1f284643d4511943f049219ec7c95423a4a63e4c33d8249227640bca118d96a7a343d43b184791e6236c49a292f1274e3c7c87a876308f23cc49e88d97205e44ec124867b1f254f469218f80a84343d49f8941b276a50dca0f8b9f27224e246d88d3528424d149e88f1f1f0a51249f0882d05064eec6d893451e3e4f845608cdf286e288c9ca92ff1b2e40bc89d82490cf63e4a9ddd2531c2a4eec5f18eff27355086a0d942127694e9e87a8db1274e30146008c032852337c6cb902f2276092433d93b91f264ed478f925719d2190c9cd91a699d350a49d38c0521ea337c6cb902f2276092433d8f931e3e495c9dc93b519d233b46018c011b62347468f93f128563a1c540813305923edc9ab9119058e3d9ca258bf314464e547a48d8f288a50c46ef544ba736469aa18cde911324592a14d3a718062ffc60090f5283e36c475e924b1eb244d478f93b5289250a49d38bff1b623af47ac941f249644d49da8c03180243d4a15943105923c7c9cf944915024e5434f944b049219ec7c95431a7364fa2a14d3f128522a049ca8aa127364fa2a14cbff1b623af47ac8f1f1a6a4e449c4939f1f0a4f84416941f2496)) (q (ReplayFast.packedGroup 6 0x3c7c97b93b9276a520c6018c0128424014a4393cf1f3a3d3c6ec84791e62519c92182490cf63e4c78f92571fde32b49dc93b5188a2fac7a48d8f2006520c6018c0127522d0469a8f1b2842501ca208f291f1636247bb8a091ea251149d79244a90f3fb40df927d275e002c9d29244a543361c05e8f9902a61a9488c81c31da6120486e92a11fda34346724f2fa736469a950ccad27523e747a48d8f168234d49e78f1b280e516ca204f8b9b1e37a48b28e9105d2435c7598a3d1aa239747a35467a9063fbc6568bff27523e747a78dd908f23cc47a48d8f105a5084a0f943128ce3e2ca3394831fde32b49d48f9d284234449508f2f25423a3c7ce8f491b1e32b4a188c0318024ea47a78dd908f23cc414193cf283e2e7c69a8cb919664ee433d824922763624408826508de3ca48d48f531bc2387444a94869e5f4ed46228f2f252e33948154f2f9e92363ca188f4f1bb211e4798882d200a3e7c7f693b904924ed4a3f913b05923cbc6c44f8b9b0e3e2c89a93b9249619ec7cf81bf0492343493e913b1f82002c6c48f5308de4e927c5d3b5038a521294bcf491b1e50c44168f4f1bb211e49da947f02660b247cc8ddd08de3dba815c36b03863e747a78d350db636848158a1d22ad4a86a338fef254231149da93b9252e3e7a950cd1128ce3e747a48d8f195a50c45f99483275220b47a78dd908f25084a0f8db11a6a4a8467292970aee4ed4a3f90dd02663e5486b8e9128024fa42a6815322ae275c6ee52a1995a4ea47ce8f491b1e20b47a78dd908f250848028d1d1a3e4d947cf8fed1e3e4ee412492f7276a51fc89d81331f321b6c0a986a52542446a7caccad27523e747a48d8f1e9e508465c8cb71c9e40a47ca87e917623a448cd8dd722ca33c46f690daa5433de486e54839fde32b47ce8f4f1bb211e47988f491b1e20b47439485277219ec1249243195a3a1ca418f9d1e92363c4168fef290a4ee47cf8d0d2842507c5ff9135249606fc93e800b1c62339429e867b049244ec68c8c5527523d3c6ec84791e62348468d8d2f17e650c46c492a1195a3e747a48d8f105a3fbc7439485277219ec124913b1e9e376423c94311b122fcca418f9f180630049d48f3105064f3ca0f8b9f1a6a32e46598b3b1f163d4c94b8e8f04ca20448d48f291bc23874a4352a19b0e3f0463a8c471ea611bc7918e9113ae45949508e031a1630ac8b854879fe603748985297995a4ee433d824922763e747a78dd908f23d246c794311b123434a10941f17fe44d492581bf24fa2ec46eb8ce50a7a4ea45cf8d351a42346c7918e9113ae50048ab91a91c9e32b45f980790aee013429e93a91f3a3d246c793cf284234cc6ae8dab05e61534367915b21be45949358ded1eee4a5aa18cbf328614a5e81990db073e4a5aa42d3b5188a51faa41cfef195a3e747a78dd908f23cc47a48d8f105a310ca3f93b90cf6092492194679f3a3d2469a93cf1b1e2d0478d8fef188632b4a408dab1d5e384c848548197e63fbc6218c5516821b3c63d91651c0637f48b8813b250551fe9db93b4995b4ea49e78f9d1a6a3d246d88cad268a3c7ca3f944d26ca51c47f7547f9f3a36c49a28f1f1f2619ec1248f4f1bb211e4798947f248551765348ae327d551c67508f9d1e92363c5a08d35279e3c6c6219407250e3ca4096832d1d5d51fe7ce947f1b0e4f3c6d893451e3e3e4c33d824922763d3c6ec84791e6234d47a48f1b1b1e50847f78fc11a1e3d4c07d9471188e5172a38d36519ca13a4a36856108de3ca46c4947328e21acc80e546d9cd23f92a3fc8b11a2e36c49a28f1f28423fbca3f8fef1f3a4f3c6d893451e3e3e4c33d82491e92363c5a08d351e36507c5cf8c43280e3ca4a368f9d1e9234d49e78fef1886363c5a08f1b280e3ca44588db1268a3c7c7719421283e2e7ca408f9d1e9234d49e78fef1886363c5a08f1b280e3ca4a0f8e531cd251d4a33924aa903494c8438e152496424494192c91d5e39e4a3b8dd0a8ff4d94672836b28fa34248948ea711b649f400590011cd241b2a3ed47d0e5a06fca3d9110a8fb3e747a78cb9196e450c8a390011d9e4444290927ca8f73b0493e546da8da0ddc929547785e6153409a931ea8f351e48369476a8f3345c74d8dbb1a120ebaa3bcd09225151d64588d171cda1cb484a547398ea3e747a48d8f137634cc6978c471f123c445078e25255a41446df89a308ee460481054719c4e31d4270946f8f7e4602a36ce8f22763e747a78dd908f23cc47a48d8f06162d0469a93cf1e36310ca2a8e15280e42447948eaf102215846d58d891ea6326c6f2946b956e3efaa34cf3520d5519e7ce8f491b1e2d0462189f11c264a0aa32c3292221518e6bd90dc9f833e746c38fef188e31d47a48d8f137634cc697886d25ce3e24788814303ea41549568c9720414e867f78f9d1e9e376423c8f311e92363c4dd8d331a5e44ec7a98f99102e3e24a2b8f10a87722c468b892b074e3fd2a30cd17283202e40e18ecd222132b66569461283e2e7ca1d9251112a4ed2a1dcf9d279e4ea46568f930cf609247a78dd908f23cc47a48d8f1376507c5cf8db11a6a34746998d1b1a5e3b8c9289253276a50ec75093a11b0e31d462981c520a24b9c74b8e691ea63e2449590cb1e220df45078f29065a0ab48d1543b97da3e74a1d8d8718ea07147e054619f3a) (ReplayFast.packedGroup 6 0x31d484b905108ee3e247578f111b5631a43a89180a023520c7ce8f491b1e2d049df9286a91f492c89a54438ea231ec5c69442a8cf519c78d54439c464602a02cc750d9e51be711946ea8e734d49e78f9d1e923c6ca029472995b343c396854d22224374815cecd0aed50fe5f98c4716824d6494492871bfa04b48b2943f1d5d4ede9da8c53038a4eda797d3b5059252127cacc03180236c489a91a727364ed2a38cc43280d520e9d48f9d1e9e376423c8f311a6a4f3c7a48f1b200a3fbca418ea1289a51c47f68249248651746c3947328ce3ca2a41d3a91f3a3d3c6ec84791e62508480294831a1e3e5492182490cf63e4c78f92f70e5a3cbc7f681bf24fa002c800902b2906343ca108f9d1e9e376423c8f311f2a490c12490051e5e3fb4656867b1f263c7c97b81bf24fa002c8008ce506d606e4a2190031fde4ea47a48d8f1a6a34cc69788b128fa34245fa91291d4e0bcc836879b22ae523c6c48de922ca3a449528e5d202140ae6c3902b1cd2443aa33c32d055a4faaa2ed45d1e353cbea218e8f279e3e747a78dd908f23cc47ca9243049219ec7c98f1f24ae400c7f78cad180630049d48f491b1e2d041418d351e3636c462194071e5215844088377248a36248d38de91c2a4e32a21d483195a3e747a78dd908f23cc47ca9243049219ec7c98f1f25ee400c6878fef27523d246c79421200a34d4a219483195a3e747a78dd908f23cc47ca9243049219ec7c98f1f25ee1cb492b90031a1e3fbc9d48f491b1e50848028db11a42346c4588f2f2752520c4588f9d1e9e376423c8f311f2a490c1248d0f1fde32b47a48d8f284240146f494672752520c4588cad279e3e747a78dd908f23cc47ca9243049219ec7c98f1f25ee1cb46878fef1e92363c5a08d351e36508462194071e523e2c5fa91111d9a15dc86e854d1d5e384c84854679fda3394a3e857717ea519c86b4f2f9b123cbc8d38de129163fbc7ce8f491b1e2d0469a93cf1e3650848348f131886501c70a8f2921224a0c9648eaf1cf251dc779548b9fda3394a3e853d17ea519c79154439b0e311c81594431f3a3d246c78b411a6a4f3c78d93591c264a22a21cfed19ca51f42bb8bf521ba435c2a68e9122ae45944eb9442a0573fbc62390031f3a3d3c6ec84791e623d246c789bb1a6634bc743827f01f63e64922881728ae3e2478854679d2245927cad4831a1e3fbc65693a91f3a3d246c78f4f1bb211e469a93cf1e365084a188f951b0e519c815948b19ca524c7f78c4718ea3e747a48d8f195a50c49d48f4f1bb211e49e78db11a6a3a1c13f80fb2742092433d8f931e3e495c97b945b188e363c4dd8d891f32204440b9490a8b73dbc6d492e71d66502c3df945aa92751f468494931f3a3d249e78d351022523c7948eb30f7e51caa49cd892276092433d8f931e3e4bdc39681bf24fa002c8008e69221d40ae7ce93cf1e92363c69a8f1b195a3e546c3946718ea50c45f994831a1e39b47f793a91e9e376423c94211b6240ac7ce93cf1e92363c69a8f1b195a3e546c394671fde311c63a94831a1e4ea47a79421200a36c4743827f01f64e84124867b1fda3e4c6728f1f0a7a01342bb925725ee524c6238c751f3a3d246c78cad28624ea44dd8f4f1bb211e49e78db11a6a348468d8d891f323c8c40b8e9113ae425ca008eb30f7e52248d354939ede36a49738eb322ae1efca05854d1e52469c86f8f7724d540ae8158ce50a7a01342bb90dd21ae3a44a0091651c0a37b4a498e911f3a3d246c793cf1a6a348468d89d721ca3acc73091810f7e3ca2a49cd8924d644ec124867b1f263c7c92b92f7234e1cb40a98e4f212a36a41d38f6ea8b7516c8d354919e523c1c1ef9096a9133ddc79454679fde311c5a0948126b236ac943812d1d5d3e567ce8f491b1e32b4a1894831a1e3fbc9d4942111623e54a338f9d1e92363c65694311fde4ea45a08f4f1bb211e469a93cf1e3636c46219481280e36ac7948eaf10220ddc8488d891c2a44ec97791a6a8cf522c672947d06d6342489488db065249f400590011cd2443a7cad3a9290622c47ce8f491b1e32b4a188bf31a1e3fbc7a78dd908f250846d88d351f2a4ea4a4188b1195a2fcc7f78f9d1e92363c5a08d35279e3c6ca108c432902501c6d58eb31e523abc6a88e5d212237f48b28e9128cd3e568158ce528fa15dc1b58d0921ba435c8948f951d220bcca009157234e275ca44548f807a523673292a4a9173a3c6568c0318024ea47ce8f4f1bb211e47988f491b1e0a0c9e790051b6234d49b28fed1e3e092492b913b1b122044132846f1e52469c7a98e1d1bc24e32977c24925de495aa44d2571b123c7c89d9007a00e3e4a815cf9d1e92363c65694312906343c9d48f4f1bb211e4a1090051b62348468d93651fda3c7c124925725ee44ec3968d891e5e4a5e8d394011d223d5686b8f551e453cbe7ce8f4f1a6a348468d8e33290f4a8429e857721ca4374732854d22ad4a867668e69221d519e86b8f471479520e7f78cad27523e747a78dd908f23cc47a48d8f105a50848028d1d1a3e520ca3392432006092433d93b91f264ed4a428f1f188a495c97b92a11f3a3d3c6ec84791e62519c92182490cf63e4c78f9257195a4ee49da8c0318024ea46d89487275e49144958f2ea90f34446568f9d1e9e376423c8f3128ce490c124867b1f26))))) (q (q (q (ReplayFast.packedGroup 6 0x363c5608f4f197232dc72890650fd2466ca4a8e8f21363a44a1c8bfd200552560e184e9188e3e749e78d351e923c6ca298d8f137652546d58bfd18e641449738e97279a3dbaa2dd45b1e514bbe7988db124864bbca485439988e3e747a48d8f137634d49e78f1b1e9e3abc8ab84771cba425c61f92a4a74341347ce8f4f1bb211e4798948b24860922a48cd0f014652448d383c11d9e40a2831c9a520c5329e8268ca71f3a3d3c6ec84791e6219ec921824897fb311c7a48d8f13763d3c6ec84791b56403474c88171f322c343529062a92b00147ce8f491b1e26ec69a93cf1e363d3c757915708ee39747778e972161516e7c48f1118e2283c828538fa09a520c7ce8f4f1bb211e47988f491b1e2b0469a93cf1e3650846d88d11271e490c80182490cf63e4c78f9257291633949a292f709d2070c29e872d037e49f43f48bb107fa375ca2d93cf1f3a3d3c6ec84791e62490c124867b1f263c7c92b9003205e520c7a48d8f158234d478d949517fa400c7988d1d1a363a3c9d0924509ee50e25fecca5214a3abc74982f320c62ff47da545b9e525244a2d80e1291a35447595491a0063cc4051871313ca469c9228d891c9e0e9c7e153a19b622b8430193a1234d40765c68a8b2039522e8028fed1c26522a9c7d04d1f3a3d3c6ec84791e62329c33d924304915236748837301c23624a468eb2a92b3a44070944b1d652ff64fd8bfd1f31329e7ce8f491b1e20b46d893b91f26521478f9344a8b7329484d8eaf171a36aa826d4831f3a3d246c78d35279e3c6ca108f8b1b0e4134a3b945b1802300c9ef94311c0a37b46fe8de71bc209d46538e87097a187ca4a8f9d1e9e376423c8d1d1a364e3ca488e511f32377476f8f6f1ece10e4a4b54959e52510c6d58eb31d5e354454594951aa2345c7ce8f491b1e102c7a78dd908f2348468d8ce5038614f41b594191d4e377474b8e6521da3a3c87254959f3a3d246c78183292a3a5ca364ca7a8b6520c7ce8f491b1e4f7c6f08dfd1c0a2c64a3b8f8b1b0e413468b840b15823d3c6ec84791a6a4f3c78d9421194e516c6018c0129063e747a48d8f27be379c13a8de11bfa37b4a188b1928ee3e2c6c3904d1a2e3a547a794211a6a32e465b938f1ca2419476f800b0fd20ff47be9001232e466c3968fd129063a547ce8f491b1e2b0469a93cf1e36348468d8e6121d243949368e8f1aba3bea7e8cfff2896477c7e88f9d1e9e376423c8d891f16361c27b8f6f1f3a3d246c784ff279e34cc6978dab18f64c840fa8f891e213f468888d091fa1329e79494431b563acc7578d51151632947848e8f0e26233465390bf1d2e51646729494a8b3345c274836b279a3a9ca2c8f6ea92f193c86054959f3a3d3c6ec84791e6240146d88fed26ca092478f913b1ea6495c7cc84f7234e0e9c82f54598cce3e62a25cd5117d3397495a538f9f3a3d246c781831e9e376423c90051b623fb49b282491e3e44ec92b8d89234e39847bb8e5302d204f491290b11d2e51b66208dc2a8b751dc7ce94831f16361c8268d171e9e376423c8f311e92363c20593cf1a6a3c6ca108db11a6634bc9a28f1f1f264d9433d82492276516c74384bd0c3e3d4c7cc94911e52510c70d8dab1f123abc7888a8b06b638948768e8f28da3394274545b9f3a4f3c6d893451e3e3e4c33d8249227651dc9b294831f16361c8268d171e9e376423c8d351e923c6c6c7942128b64f3c7ce94771b624d1478f936529063e2c6c3904d1a2e3d24a108d351ca241947d0938f1d221d447598d511cba4a929c7cf9d1e9e32dc65c94831f16361c8268d17284251dc6d893451e3e4d9472890650fd2466c609800b20023b7c7be83fd037e1cb49c78f9d279e36c49a28f1f1f2619ec124913b205e520c7a78dd908f23cc47a48d8f15820c2c27f8d351e36407ca0f8b9f0cce13dc7cc8f5317d236247bb925315c232948528eaf1d26274c179944aa71f39a4887545b9e52510c6d58eb31d5e3544a2d8e910aba36247328f47254a04f47d09459271d524668b8e5120ca002c84e9418a8b7520c5458f9d1b624d1478f8f930cf6092489d902f1dc63d246c78ac11e9e3764a10941f173e329478480a30f7a3a4c3809253248e492c814839f037e1cb48ed83fca45f48bc2b4544ba8963ed29d0cf771b112ff64e9924697d3180c55b90a525b23adc4e98be917fa3a24917916297f338949564efb994a3abaa3bd4831a6a4f3c7ce8f491e36363c62193bf2022522c0968dff1d5e36ac3a893faa09b3e74a418f8b1b0e3d3c6ec84791e92363ca10941f173e41349ef8b19286237b46fe8de1291651dc9dc91a90cf63e7c727824922763624a498d151df551dea418f9d1e92363c4169477290941367ce93cf209a3c7c7c9867b049244ec81794831e9e376423c8f311e92363c56086ef105a34d478d9421283e2e7c6d88d1d1a3e34447719251276a2fb46228a8120164e647358be5151224549258f990db640449b28ce50386418c88d8e93161a0d9c0398eaf248e3d4c1eb93af21522fe45fe8ca11e813bee77d9064a927520c7ce8f4f1bb211e47988f491b1e2b0469a93cf1e36348468d8f771e52510c6d58eb31d5e39948728e8f145a329425e8f52a8ef2a049da548ba9063e747a48d8f1682310c9df92889f173e747a48d8f137634d49e78f1b1a6634bc3559453188e) (q (ReplayFast.packedGroup 6 0x443a98fce151bc2310c83e9391271244fc6738cdf1b2e40bc89d82490cf62fcc6018c010b6e387ca1090691e2651549419091259239e409d8f0f1de635742a682f31d561b3c63d8023236645ac61d8feb10ee37bc09a8275263e3a3c7f952f3913237a48d9507d95c629a47de5483a7224e2489f8bf3103e310c5ba91f30f42387c7099283212204ec7d986cf18f646cc70191f8a8234b5ca0850a1a142337c69a93912712339ca41940728924e549508f5b292236c46738cdf116e13fca0f8b9f20fa1cb44588d1719be339ca108e69221e1fc40098ed31ece5064987901125de3ab4124867b1f2541f69298f930cf6092489d902f1b2e303460793f8a907339c9f890a119be4ef441693a1276a3c7ca2493951886337c5a0882d19ce4e449c48d351a5e2fb49fb900b18f22a249438ea129063d6ca118c8f191a322469a907d1e324bcc7a5507d99be41f40f98cb3070640246e6839aa9233014a084bfd92d23f4a973cae314d24f5a756c76308f23cc4756913aa023347468d9010a543373ca11540799ce4fc46218cdf168250846d88d351e3e495c9a28bf328624e74a038cdf19ce3c7ca18939d24ae2d04a109391271236c469a94811a1e1cb4a1c8f5b11624a846018c0127f14a868d3948725422b8c5349156a80f4e547a48f1b280e3ca497386cf281645948d38ded02d23ddc7348e5317f94b9e7a48d3516823c6c6d5945b1d5d2ff6a4a90c2a90f337c69a8d211a3638cc1329486a87334d478d8eb31aba516c75754959e4a14f29ded41f173e49449dc8c0527794e866d89257268a44d4a4250a19a6a4e449c48f8521423fbaa3fd3b5189e51fa850cce727e24bdc78f876308f23cc49788db1283e2d04850924b1dc65204a2d8efea143339c9f88c43168227c470992829ec316dc117897b1ec14b763b184791e624014921900325f24b729bccc7b26f152362378ff0a8fb16dc6289289212208bc7b05465845e25ec7d950119256431a994cfef18a22d044dd9287039a425a945d3911a6634bc13f80fb261e4bbc40b945726314fde7f78e1f105a2d048058a8912124fda977c76308f23cc48028f5325f24d5a986cc7b26193ab68178d9718b230346078c5d26023ab42f08274a90734447f78c431c3e339c68e8d1f105a2d048058e6b1512242448a9283261e37ec41386db22e2446c61f944ea0873c6c1ed86092085516e6248e132121339e7ce8d35279e3d24673945b2926361ca418ea128ee3ca49778ecb188e3d3c6ec84791e62363c4dd8f1b1b6234cc6979243049219ec7c98f1f268a509c6d58eaf08ee3e247888c71141e36faa13ce23274d524e78d81af014a4faaa45c2bd1d614bbe7ce8f491a6a4f3c673945b29064e449c48f8525de363c0d7948b28514bbe6c38f8b1fdd51de78d87150d2a4faa9dbcdb1226a4edc771548ba8863acaa2dcf9d1e9e376423c8f3128b63b2ca4592430491516ea2d94771fdd516ea41945b097a256c74392ef1f3a3d3c6ec84791e623d246c790051b623fb49b282491e3e44ec7a99257268a4f7ca1894011bda36248d38a2d29260e9c5048f511fc9516ea2d94771fdd516e6738ea129063e747a48d8f15823d3c6ec8479200a36c47f6936504923c7c89d9257268a4bdc81793df163250c46f68de121363c246c491a71d1e3a4c1a69493248e11441cf8f451ba94bbe977945b04923e747a78dd908f23cc492152efa9064bbc54093b5226a509c9dc52ef99ce3a84a418f9d1e92363c5a08d35279e3c6ca0f8b9f25de3c7c9b2928b24a24ed4627940726523ca4759885520214bbe7ce8f491b1e20b46d89257268a44d4a3f8c4b276940468088d8699cf339c7f75427a4ae509c7cf538f919a3abaa09c31f1e1150ae6d89257268a44d49db501198ea3e749e794831a6a3d2478d94531b1e26ec5a08c5120224a2484b8dff195650aa826d25127694a2e5608b1925163c22673cf9d279e34d47a48f1b2906339c794901d209a504c687938f1d0e3d3c6ec84791e62363c20589bb284234746998d1f1a5e490c801824929164bbca3293cf1f3a3d3c6ec84791e62413492182490cf63e4c78f94212906504c7a48d3519ce3ca4687948b25de400c78d901d271e3a1c6c78ac11b623394a3e934503863424a469419214217347cc54659b0e311c3978f991f1202e47888c71141e38946df90ed1d32382488d8f0d20c9339e82694131a1e4e3c74394831f3a3d3c6ec84791e623d246c793cf284236c469a92432006092433d948b1f26394478f906524ae002c7d090011dee427467390031a1e3a1c79894191f3214cc922843928c9339e6c3872f0b663e6492280b92222443c6848bf5074e4d148d3948d1bc24592a32cea7224a3424a325413a71e4134a418f9d2842504c6868ce503863a1c7a78dd908f23cc468e8d1f2486400c124867b1f264ee478f93b525ee1ec457d8d871f321b6c6734ca7a4fa236c894543d9e6250f489d5007a00e3c7aa09cf9d1e9e376423c8f31209a516c9218248a8b7520c7ce8f491b1e2d0469a93cf1e3640146d8867b1fda3e4c9df8f1f28b6504c9a2545b9f3a3d246c790051b6219ec7f68f9327723c7c9da90cf26894e3ea418f9d1e92363c4dd8d35279e3c6c6998d2f271e361ca298c4728b650848268ca71a1e4e8467281c31f3a4e3c6c393cf290634d47a48f1b28a6) (ReplayFast.packedGroup 6 0x4ca29e8d3d11fdd501e2db913f27c24f0478f934525ee2c6466f94071d0e12f49778fef17e63c7c92b8d3527224e247c28ce71b62348468d931f0aea47fc8d98e051bda37a46f09437273a469c7558e65145a511476490e4a80f2c6469a939127123e149f08f1f24ae4f0489f85b7280e337c58c8bf319ce36c46908d1b0aea47cc8ff91b30e5238146f68de91bc23c2484d939d234e3a4c1a68e8f20f60e7ca1b8dd51d561c647328ec721c9501e7f7931f97e6310c94492871bfe37f40968dd322ce3ecca1bcc7b23114f465a091491a6a4e449c48f8519ce4fc4a1090691e2636c462193d1180a4f7ca188d991bda37f46f0928921224b24a1b860925d23c7c92b92f7234e337c7298d97273a40bc7bb8169227614f41248f250cf6436c4a78ef2a7a3339c5a091491a6a4e449c48f85283e2e7c6d8934524a23c7c9508f5b27a2337c98f8e871502187c9da930f15ea50640e18ecd280d4c7e6738db1268a3c7c69a939127123e148a48b4127a25044a0f8b9f24a24fc4621882d1f0e4ed498f941f173e49444168ce727e2310c69a939127123e148a48b4127a2337c6d893451e3e50447c393b5116e13fc802866709ee4c3c9778ead25f2503a98fcd1719be36c49a28f1f158222dc5a08ce728424c7c54481cd281e316462b8c5d1e123614750944f261d520e8278ea6a89f518436d94191a12513a98fcce727e2310c70992829f0f2fb48058be50c6a0dbc13a5411981a503a9e8cdb1268a3c7c7718ce727e21d8c23c8f31283e4bc492593d127b5452669a939127123e146738d1d1a3e452474394111b1e4f847a48f1f272a495c97b913519be3e1c7f78d3527224e247c294111b1e3d249ca93e11e3e4bdc6d8934519ce4fc498f8ce727e250446c78f49272a36c469a939127123e149f08f1f268a4bdca41907d19be495c89a91491d0e50849da8f2f02664bbc98781532142300c600939aa143469c49590dd0cc63d44a224f879eb627e40e2930f276a2bd40a9911903863b34a108d0f1cd2443aa15d1f322d150467f78ce7229250440e289f927e2314463a8b411d0e34d49c893891f0a50ac78f9449272a3e1c60290a125124a1ca1c812d1dfd3e1e78f8b4119ce507c5cf8db11a3a347c7719251276a3e1c66f930f15ea054c88c81c31d9a501aa15cce72292504443692ef13f24fc44168e871b6234d49a292f72856337c9878af5287e50c46738cdf273a347468f815308de44641638f67288950fe9ca8f49287e3c6aa03d4211a1e39a48874f8799ce4fc43b184791e62507c978924b21424f6aa08cfef229234d49c8938919ce504478f944925424e547ad8d3527224e247c28f8719ce301478f8b4127e25204a2d8efea823339c9f88b41105a45247438db11a6a4b5c92b934525ee44d4a188cdf28224e746cb9407276a3cbc09992ef261e3fc49ca8f4928823c6c6ef9471288a3ca4867837c9f0f3a1c6d88ee3283e2e7c9288f87276a47bc66f8f1f19ce4fc47098f930cf6092489d902f1b2e30346078ddd19be339c78f8b4118864a0c7c9867b049244ec8178d97259237449448ea10186060c7258e6928ea402449592eb25de21e48164ddda7f2494a8f7cce727e2310c5a0941f249627c470992829f0f339c7439421059204cc9778f8719be36849874f87a83e2e7c9288db11dc650749254da182a6337c69a8d1d1a3e1a9488c886b14fe3b4c8cb8f27090236848d18ae321ba4474237926aa19f3b1c7bb4ff199be339ca18939d284211bc0a98ff11d22433c75090dd1f0e51128a4cd3527224e247c28ce727e236c48a491ef1bba3fba8f7d3e11e3e4d147f78bf31a6a4e449c48f851ec244fc6288c7523de52440ba83870aea48ec84b905108ee472c7d98c690d9e46d2a48cbf31ec216dc628947d250e37f409691691e1e1b3c6ae8eaaa8731b3c5f98dff1bfa4c9c8b451ef9ec2314470f91f323ea51f494390971bf6281c8fc4ddda292339c9f88db11a6a377469a939127123e148f78cdf19ce50e4a488ce71a6a4e449c48f852872512467391ef19be4fc462889bb277a4a5c9da928b18ea507c5cf8db126523a84117811f12f64ba480492532142303460793f89bbb4e547a494491e363c7ca1f93449b9b150c98c50098e5a343c1bb8e531cd2425294bcce727e2314463a8bed27ed504666f9410a87334d49c893891f0a47bc4168ce727e236c478f93452856337c6738f1f28624e7492b89bb1682314463a8d3527224e247c294211b62348468d93292902343c3968ea1023e25eca1c92e91e9220449459487252d4e3670a938ca3df26ec5a08ce727e2314463a8e1f0ec611e4798941f1b624bc497b8f1f21424f6c9439289212e492c6fd8a071dc62fcc8b850a1845e25ec77f51499a6a4e449c48f8519ce4fc46d8914921423fba8a4cd8f27c23d247ad8f1f272a4d1497b8fef1a6a4e449c48f8527c23c7c92b9135290651fc98fc8b11a2e41f466f8bf327c23c7c92b85b719ce50846d8872d263e1cb44588d1720fa4e449c4913f19ce337c6cb902f2276092433d8bf3284241a48a48575290e4bcc9ce51498e5a22c468b8c430b6e3c4c7099289250642449648e791e1e3bcc6ae854d05e6253c755914923de008c77b857722b63fac892817f21b94c7e8d38de1263e15d48d98e910d9e2264755939d1cca354495a8bb91cd2))) (q (ReplayFast.packedGroup 6 0x339c78f8ac1116e34d49c893891f0a301c604831f214a1d4477f948f14a2137c13a54419d8e1d8c23c8d211a363a3c30194411a463e04791943ea88332e465b919aa87f362489d539b9c4245c2850cdd129173924a45544f988e4e446998d2f212e414440b923f265a3c64242814325dd4f4670d88791b86137c13a538b82c24e2a6b8cce725ee3c7ca2493951a6a4a844dd9149183a344c9c893891f0a508465c8cb71fde3e1c7ad8c7528ae4ca46b887e91f4215dc9e8919a9a3f347468f8e99102e4cb405c911aa653311c9c88d331a5e3a843c884a70b4241449f68a0f263135c68a49421272234cc69790651c12406c91f8f18a8af3fbc62393911a6634bc07d827f25de4cb440b945726313e1e7f792f7030630748a4942111622d9c9de87e91f4215dc65b8cb9284222c48a48b6727a2466a9decf1f1a2649f483282bd0a42236c7048dd1153231048168e691d2e413e887904f22494f9e7288f289f2b34d478d9149183a344ca108e4f20523fa4750944d1d5e4e546c38c75188e3e52a47c0cf107e05b47544c1d99ce506c60e948f276a2a0496e541ba26a506c9f39257180a503c78f548f99ce4b74673948f19be4ef49da8c1d1a6a4e449c48f851b622fb47c3882d0f422dd48fd85b7227e4f840598f1f24ae4d1458c92f323664e746f68de11ae2469a7c3cd3527224e247c28f8727c23c7c9d08fee9c0734548328fe91c0535c674a8d3527224e247c291491a42346c80987e91d8e465c7bb8feb20663a3c79190e51ae249b2819cca521362e347d94e03835e3ef27c3cf87291f523c67392dca64f16f421a8fb29cd73a84a14871321354cb63b184792659521e38990a8a91f4f9c9da8bed1a6a4e449c48f851fde4f9c9da941f1b624bdc78f93e1105a523c9cc933aa88b16f47cac477212d3fc63898a8b215130766738c1d1fe2337c9de93b51f2a339c7f88cdf277a4ed460e92dd22924e449c48d35038a521ca224f95a72a3e547a491491a6a0714a2294931b0d3e5667392dc9fe3339c9f393b5183a36c475e8ff1272a512478f941d1eb1521ea268b671eb530766738c1d19be4ef49da94871a6a4e449c48f85229236c47f792dd1a1a06fc5f68f871b1e4f847a48f1f268a4e8440f8b7525e64e749ca93e11e3e495c2db91492842348468d8f951cd63a444eb91b31d56381463d93269cd73c8c29e8fa124fa3d5625385a11f793e1e6738cdf277a4ed496e8fef188a20b49d08f1f28223e1a60ecd3527224e247c28c1d27c23c7c97b548799ce3a84a438cdf277a4ed4a22948719be339c9c893891eaa44fc6cb902f2276092433d93bd276a36c469a8f8527c23c7c9a28beb18aa495c6c78f49272a16dc7509149284241a47898d211a363fbc96e8e6b188a34340df87a116ea49f48df87e917623b1c6eb92f3273a3e547918e9113ae46cc7558e031bda37d46fe8de118f643948d3903f1c7a436c819823d027639bc9944ec9980a503aa22ce8719be452467394211a3a347c96e8d0d037e0714099927d261e002c352909d2236446436d81531b0e4e52994d0bb1de53e561328f949eab20b4735548d9cca4ad26d4cfcf1d4d2f96607940e9cd7339ca438cdf277a4ed475091492842347468f8fef25ba31149d08d0d037e2fb48058f1f24fa39ac5f2891528925044005930f272a4ebc84e815325de2dfc88c548799ce4f9c9da8db11d7a521c7f8939528923c7ca0e8f58a90f34d49c893891f0a30749f08f1f25ed3fc669a939127123e149f393b51fe23a1c4168ce725ba3fbc3b184792842507c6d88ebd290e2ffca18924b1eb244d479792ef1b52348c6928f81291a44ea6d4cf1f180a339c6cb902f2276092433d8f92a90f506c9da941b283e36c4771941d24953fc69f08ff0a7cf507c89a93e728354e367a8800aa91b52346c44ff19b623af478f941d1eb130764168ce725ba3fbca0f8db1291e506c9da8bed2732492c771540798ae317415354859bf637e48b8548fa83e2ffca479484a293339c8a492dca8ff15841968caca7a3348c692911ca5bb1d8c23c8f3124863e0496e514999ce4fc49c88db11a6634bc8a48c5f190e322c98d939f1f123d3c7a493a31e3e1f4c6c7902f24ae4d1497b8b41227650c4124939d0cf64f448a4931b1e92363c416939f1e3e4bdc6d8934519ce3d3c9de93f128fe339c8a4931b274640bc89d82490cf63d3c7a48d8f1b624e7c78f934528624e746018c0116820a0c6458c8725ee495c6418c7d27e241a47898d211a363fbc62194071d2230747f88c031802339c6d88e8f08de0994977938d234d3fc6791853d1e4a3fc47a48d8f1d42521c7508f491b1e1f4c67394211a42346c458827f01f6361c977811f1b523e4475588111d5e3c8c2a68ec71046437aa43c72d1a1e0a0c78f92571c3e50846d88d211a36521c8d38e1522ea37bc13a8ff31d1e3d527f8d4552512469c7068e3320663bcaa03cc4317e62d04a1090691e2636c469a8d211a3650048b291a71bda37f413292c925063bcc73c9033129e06ec53a8ec71e46275c9b1872d280d51fea3f93b51d0e0b2409992ef1fe24c3a9e8d07f27be37b46fe8de1234e3fbca1090691e26310c6cc92c925d23bcc7298f7702d2253c29e8f2521b5501e2a691daa293339c9f89391271236c469a8f852292501c8a48ce727e24f4463a88e50d56) (q (ReplayFast.packedGroup 6 0x34bc63a928b25de12147f7932d188e205c9878f1f28924f844dd8dcd1e0d4c3e60e8ce725164bbc7f79423090a4cb440b8c470a9e31d47438d7119be4524a108db125ae495c9a28bf3261e2c649c5939d1f5a469c6f091b31cd54c3e60e8ce725164bbc7f79423090a4cb440b8c4701f631d474d8e871ae2337c69a93951e92363c4dd9431261e3c1c84b939d00163a5c1ef8f51279a193c794530fa29230746898ce7284234d407d8485272a4c3c6c3881718ea311c84b8f071d420f7c9f390649f5b393c8098dbd1f854e2e58c8bf318ea37a49798e6ba2ce2b6c9939096a517339c9459449284634d49c893891f0a4f844dd81831cd631d47438d331a5e3fbc6238f0705a248fc78c81f5255a37fc81654579d0e515a945cdb11e3e495c94591a71b623c7c9a28c0118064e2a945cfef1b6235c478f934525162c645f98c031802508c63a8e8719be307469a939127123e148a48ce720263eb43f485b71b1e3b1c7a4944f1eee4e7484c8de91ba6200a945cfef2846311c8a48db11ae23c7c9a28bf3180630047438cdf183a34d49c893891f0a339c80987e91d8e3eb42db8d8f1e924e549458adb01364bcc81b939d1eee4f447f54fada846311c6d88f1f268a2fcc62a8c751d0e26ec61484c722e20d4478354239d0e35c466f9149183a344c68c8ce727224e246d88d352846339c96e8e871ae2337c60e8d3527224e247c28ce7200a3eb49f092a109fe22dc7ad86671fde4cb475692f9281d3eb67d68db11e3e495c9a291a71802300c9c55423a5de13dc2a780fb25ba3d6c6c3872d1b1e373ca1193951b2e3c7c92b934528622c649ce9401234e404c6db8ddf19ee340c6808d0a9f5b3fbc7438d7119be307469a939127123e1467390051f5a4f8495084ff116e3d6c333932d1d5a4be4a074fad983a3eb407a85791a0252247438d7127224e246d88f1f25ae4d146008c03163236dc2db8d8f1eb63104831871327a228fc8f88729206551c663c9324a0c72c648a48d7120261fa48cb8ec717ea3a5466f8d3527224e247c28ce728523fac7bb939d1ffe2adc3018de9289645b47558fc91f7d36de6d8934516324b5c8a490131762375c005909d1f421fa47278cdf1a32339ca108d3519722b04a1893df273a37b46d190c319e2253c1cf8e8f1b6e41ec852919f13a63994996906322ad3eb66b89149183a344ca10872d2026002c8008e6922193e569c88d331a5e1cec98c5489983a339c69a8f871fde373ca118d7119be339c6d88f1f268a30747c38d8f28624e7471989bb2292393c74394212912361c7ca9395176209946eb8e69218552266d88f1f268a452460e8d13284234d4a4990290fd23b1c62094889f0f4e449c48f491eb622c49ca5489980630046b88cdf19ce34d46c7818328624f44a44939c9ae335c467392dc9ae334d49c893891f0a339ca0f8db11ae24bdc78f944927c23e1c9ca895b1f5a339c6b892f71e3e51247c393950c3e4cb425e92ef1a6a4a849c893890d563d6c4ad8f8527c21d8c23c8f3125e236c4a0f8e8722923074a108cb9196e393c1d39471213a5062a38c96900163f0ca388c1d074e45247278d3527224e247c293e11582344c673876308f250848148ea12852510c7c98eff0cf64d241248e8f13ca44ec7f28d89194a13a2a38d24b22863b8c7c09431287d3eb69f494011dc6492c6038c0927f132967928fc29f0f34d49c8938925ee3c7c67392a11ae23a1c8a48c1d1a265084a0f8db11f0e3d6c43689f925de4cb49dd93e9194a492c7718c0118064fe2652cc09180e4fe29ddc3a712563f942748ecd0172443a7c3cd3527224e247c292f71e3e3e1c9f04ed99a2640a41d38ed89ae334d49c893891f0a35c49f08f1f25ed39ae9c88d331a5e40e60a19318a89f311ca0b8feb289e40e49e84d719a6a4e449c48f8519ce1d8c23c8f311ae24bc497b8f1f28924a847358f5b1fde4c7663a89bb272234cc6978c47288a3bfc3a8931d247e38a478c4e6b9cd6339c3b184791e624bc497b8db1283e35c40c18c1d1a6a4e449c48f85229250847f793bb1cd6339c97b876308f23cc49788db1283e35c45608c1d173e301c5ff8c09194a002c8008ef71ea24274a0c932d063e3eb46738c1d1cd635c43b184791e624bc497b8ca500164274a0c932d0fd23fbca2094709f5b4bbc7d693f9074e494a7d6cfef2292344ca108fe51b76443c7478d09065242a47509128a777492c7718c0118062c649ef94011bea37f46f393e904ea393c9dd800b1ea2156497783a71f5a3a5ca3653bb9e3e1dcc0c18d13277a3ac4a148e79057a510c6e88eff16222e8482c4ca597fe3fbc78f8ce71582060c8a48c1d1a2634d49c893891f0a5084a0f8b9f1b624ef4750942928863bfc38090a91fe23a3c05192ef24a6393c1d38eb11fca14842748ecd221d39ae69a8ce725ee3c7c95094490ec611e479892f11b62507c6b889bb158213fc60e939127123e146998d2f1fde39ac63a9139289d39ae7ad866709ee4cb49778e6b0fd25104a38924b1dc62c645f98ca51dfe31ec24e81f5247e3c62735cce7183a13dc9778d71158245246898d3527224e247c29421283e36c47358bff1582452460e8d131a6a4e449c48f8519ce5084a0f8b9f1b62199c27b932d25de0c7c9dd925320523a84a4394289cd7492c7718b1928024fa47359028a8e3) (ReplayFast.packedGroup 6 0x342e75e8cf7a62249526dbcee71f9950065bc91329d5b38cc13290c2a133073c787544f9c1a4b229f3c3cf1b214ffe8fe857c9dab3b548945149a0ea1a3c91f8d2b20fd4f366c7830b0fa63da47d38fbf1c4e3e446af8f28a6530d648eb531d98fa320c8ba5423839e3abaa03d2551b5d4016941941d8ffe4a12999d3331dd1525612c88472096376c88653af9f06409c65a8ebd1dc23c4c92a4cb5a66632d2826cee725f54ec63b184791e62400c921902f1f02365c97d8f131f063b82a0fcf831dc14b869708b9f180a494a6d0c04d1c8a38cc7ff92a49a4338cc6904ec99d92368496e8ce71ce6507c6d88d35197232dc7ce93cf1e9e3d2497b93e9228e3c7c76793b1279e3e747a48ce71ce6507c5cf8d3517fe49449da851b11aa41329d8d24b226a3b8c9da884b093241329c8d3911a6634bc9d8504da6ca4ea4a268d0d20513b26673941f1b623b24673941f173e2ffc2fe904c9d93492c89a8ee30e124ed26d0cda119ce1f54a0f8b9f276a44d49258bff24a13686a0f8db127d23fbc6d0941b276a2fb4764941f27224e2469a93af25de52546d093af25de506c9da8ec919ce507c6d8941d2892401492594071a224014a0f924b19ce39cca1193f11c9e2d9c832800b1ea239a48085407a72a212c771541da8364ed46d88ebd1e3e3d64a0d941ca92b52549cf92a11f0a51247ad93e118ea071427f89bb280e4c747f78ce71ce6235428d939527e239a49948d0d20224e34814531da4964c740e28d3527224e249cf8f8527c231d44dd94491fde339c739942327e23434994902900163d447349010a92b3c7c97b542399ce36c424c8ee2a00b506ca0e53af9b42506c9da941f275d3686a0f8db127d23fbc6d08c4517da3e747a78dd908f23cc47a48d8f279e34d478d8ec919ce39cc6d88ebd200a3684a0f82c92846492c6998d2f292a3e247885005a00a339ca0f8db1279a34447ce8f4f1e924f3c6738e731a6a32e465b945d2292393c832919b0fd14526673941f1b6245249b2851b2496126477151499b623af478f92571eb244d4a0e53cda7522354425924b1dc540166c3947318ea3e2c0e28f292752519c72990051eb23c7c7c9867b04923d4c98493651a1a41940058f511cd24042984c9bb16823fbc9ac909706a20734a4292849b43507c5cf93b5226a492c5ff92509cd71cec9d54ec99d92507c5cf8db11cd63e747a78dd908f23cc4673941f173e36c46d093091b4234447ce8f4f1e9234d49e78ce71ce632e465b93cd2292524c814919b0fd14f36a0f8b9f276a44d49258bff24a14c268d491a7276a495c9258f1f11aa3e4c9d493090cf539ae7358e871f8234d49e78f9d1e923fbc6c38f8b275251cc7949467188e31d47a78dd908f23cc46c789bb1e36339c7398db11d7a347468d83771ca64f348028f591e3e3e4c33d824922763d4c5bf8f99102e3c1c84b8e691d2e4d64865936527fe13a29e6d41f173e4ed489a924b17fe4942735d1a9234e4ed4a0e924a9d93506c9da8fef17da3a1ca0f9391271236c475e8d351d924bbc735941b283939ae9258f591e3e4e7c9508f8528924f8427f8e6b1e3e51246738db116764e544258ee29cd73d6c63a9407263a3c7c69a939127124e7c7c293e1137651247f78c451d0e2dfc996881727163c1a98ed31d27293b26a0f93afa846492c6d88ee31802300c9d753ff9a1a4ffa802ce5319ce39cc65c8cb7200a3434832919b0fd14016673851b26ca3c7c97b51499f3a3d3c6ec84791e62339c6d88ebd22923e747a78dd908f23cc4673900511aa146c9d493091fd945267ac8f1f1f264d9433d859704924ea459d8f52a6132cec9844c1d9a12448a6d0d41f173e36c46d08f9d279e3d246888f4f19ce39cc69a8cb9196e3074a49902923361fa260ed41f183a495c9258f1f22924d9260ed135276a3a1c6998d2f292a3e247884da1a352469c9da942324953cbe5f08fe29ae3243c9e8cc7925594526a0f8b9f17fe339c28d925127694ede63d84e10939508e6049422a92b2fb47ce8f491b1e13fc6738db118f207d424e8c1b1dc534866738e731a42346c13290c3292a3c8aa11cc07275d339e673942325b94a2e1b99164a847508c98d8f4f19ce3d246c78db1273e3c7c9a29431273a300c600925725164fe48d353a18aee4472945d42326364a2c6c38fef188e4e848a493b6a84310047d553a1a8464e7c78f92f6a76f508c98d928b1b0e3d246c7882d273e3c7c92b8ce7276e4b72945d28b27423fba945cce725b94e869d09423273e3c7c92b931b1e92363c7a78c8318fa339c6d8928b268a3154a18939d185231048a49420a517508c9cf8f1f25ed50868d38de11c3245d28a4cdb128464e7c78f93451806300498d8f491b1e060c3e98c8b190e4524673942120264a2c3f492ef1d8e4f447bb92e8a7434e846b88feea743339c96e4d7199ce506c9da942326363d246c7882d273e3c7c6998f8918be50849c88db11a5e35c49a293a11e5e3a1c540813325de41fc6d0932c9ae3508c9cf8f1f25ed508e67394231ae2507c5cf8db1183a50445f28ec927f2494a9c5d3911a6634bc6e64c1d9e3e36c49a2942324ae469c6018c0127f1508ea118d712292307468994210e5a404c00590011cd2443a987c3a71bbe3fd2945c3a71f59508e67392dd28463a1c60e8d3527224e247c28ce71a66)))) (q (q (ReplayFast.packedGroup 6 0x434e9998db8a9e7539c89d902f1fa240c489e876308f23cc479b867b299653cc17194c10d923fb46d78d97294a35846b38f651f7a3e4c78f92411eb2493ca7590d30ec611e47988f37205e3f441718fed1ce64f6c1c3923b02ea53046cb9031227a49046b38f851e96310c9d88e471f4a4d3c5c28fb8a1a7137c9ab54f38ec611e47988f370cf63e4c78f8b17266d44be6218c750d5644bc1a89096a5b71d44a1b534f89ee1d8c23c8f311e6e40bc7e882e31fda39cc9ed91f30e5253046cb8d291a4a211c47c93b1269e13dc3b184791e623cdc8178fd105c63fb473993db070e05d44f894c11b2e359c6b08d271a4a348c6218e1f0d92211c47c8d0f27623a3c96d8ecd1e4a3c2c68494f31d1e3a04739902f20624ec45f88def0ec611e48699247150a36247338f191fc231e49948c3b121252c2a79c25708a20594a799247150a362471990e11c7a39849a8912126b63e6296dce8f09ee1b24171884711f2343c81784790a7a216496d8e8f1d0240bc23c87f10026085c8699247150a36247198e6721c234dc71e8e431c7e38e443e8359240d4b6e7858d0925b62c6c1b5853d1d0238cc73390e122a23984275912122514b6e6c48a8525b54d3e87a861f12b63e649a78141248e44640e194f396a224348f654f1a48e24348eb54ef9b163d4aa76d07529c24d4a723cc750d5641442a191caa9d70f6c3048f6aa40f481c7b390c51b1653ac0928e46a9d70a2c69f8e56a9d331d43559096a6a305d430f91c921ea39bc9a854138c3e504a7ebcd8f20ea4b24a708f4b1f0a3d6c7878c751ec227e440b8ea51fae425aa73cf8326214726067831f239153963559050a9c723e478554e19a623cb27c6c8f9221d532ea658f8d2996300c3b184791e623cdc33d94e1227640bca4c836f19695386a3694ca9f1b51b489d949d205d536e0a091189a0b050483054d9833a24ac7e954cba99644ec817949d178a532c89d902f0ec611e47988f370cf652641b78cb4a0f30f6c3048fb2a5b7491c5a8930a9e9b145454290a4a9973e0c988512f9c3e2fc46f78c7511ca40fc2ba9286988b31144f8851b250553767c18d0aa9bf3e0c68554d3a03e3d3c6cb902f22762f447758fef29a63e0c8138ee11e264954a038ebd266641c46dc94df29ba32d48978c411bde4ec494b8c551e92211c12c858b1a1e26eca6180691aba12dc6f3901f1e9e365c817913b09be4d5c6ef904b293e25a453a90172002476c709910f161a4c7474384f71f6e36ac6c38c7b29965032897d01f1e9e365c817913b1d7a46945e88eeb26662c5c83854dfa03e3d3c6cb902f22762f447758ebd266636e48388f83204e3fbc9d894df06de32d4a6b901718863b8478994071bde2fcc94b8c55108e343c12c858b061612dc6f38fef203e3d3c6cb8e13263a530c8978c1b1e9a3a8426f935725b638ec7199079001e53646848d05252e13fc74384f7264631d46c34d05a21e004c7668dd720963eec6d094cea9b352543ab94d8a5b7379c94b84df1d4237bc62a8e13263a211c12c858b03064b6c7298e4b1b6a52f45eb8e9729b2342468284f729b54b6e42382590b16368c96d89691a0a40047c64f4da52e2d0475292851d5e04eca688f4ca25f4a5c5a0945b290244baa6fd01f1e9e365c817913b17a23bac75e933320e22c5c8d24ddf9bce3a3c6ef87571132003c9e654dda05e44ec5e88eeb1d7a4ccc1b79070a9b7520c88754d9a92a3a3c6ef93cd1e913e3627b910e9a0b34146808f8ca9af211c6878259096e527c8098fd500160ff480091d1221e27cc26f94d5a6ae2dac2429274a9a7407c7a78d97205e44eca368f832621534663d9170a98b392ca624fe99c9e3fa2a67ce8f0eae3e9c71393ec9f1b530c94b8f491b0e533478d8f4d1aaa357c6ad940527da394c6d18f8d0781533694b8b411d5e4d647525317990e4c5aa65c22f26b23aaaa64ce5327da073ca63c02327ad53163bf8da2a733146c9cc54c38fa63d2298cc35b26313e8e6228fbd13761ec467490511dde31cc63884771f4552f670794bca983096497854bf991a322497354bd953240b2a5dc2a306463c02a5cc51b09323c02a5bc8d5109646daa5ac6db1e0552ce2758ed0a96339bc5a891c90a2a491a7b2cd651ac23bee6438c8b1eca3beaa57cd0d1d763c4c7798ef5291632945d88e3721164f9a77dd13d18be3ee47a58efaa95b044c04c933aa957492c56c8ee2a95319ec7909336a94f2ec46eb908b21b638dc9f354a59aca35847de9271a06241d46b393a31e963e14964cc5f22915076220941d2591434e8e88f4516a224348699063219a33b46bd9270a94738dc86c54a199b24382a4fc58b202636f47e9549d8ec611e4798949b1b2e338467190712666526479b867aa6674ccc5e68ee8a9374b3c78f8f931e6e19eaa4ccebd28b230145ff8f931b2e3c7c66f8f58a8b33e4c78f92d4a6433c849a2536ba6d6337466d93331b713bee6958f189fa341346cb8ee71d75525e09d903ea6532e1499452979b1e3d22a48cc7d1906381a804cf51219551d66988fb922793776171910d2002393c0058eb0a3df3aac0118feaa19f156426f9132a90f3f4c66490c499ef3e0c67b91a4a8db2ffc7c18db6a7cf1dfc9f34ca59a1a393c15e877f1d6240ce6de8da2a56737cc959506382820b148eb5311a622501aa44cee7280d) (q (ReplayFast.packedGroup 6 0x42ec6ca8df71906521c7478b6b1f4e491c2ae84e1153a22347578f7aa90f060c62094bd1d2e365c6918d252056211ca438e9d1b2e35846938847116e13fc3b184791d0e12149db8f9926b63aac7578a9d291e491c73f8b51219a49c47e9535b9b2e359c3b1847926b552be779877f295e3094620884706162d0470f8e1306464a1498e94ed20ea533c47c8a75265248faa67cfd30eae533c9f684e1039e4f5aa57ce4b295e3fb2911cf6b18aa306c911830b1bd63da423c8f311e6e19ec7c98f1f25e223e474088472062384ca5d94ed20ea533c8b788f9108e1dfc7e98a75265248fa8b7cef3153211048b78fd314ea4ca491f52239fda393c9d8800f061637ac7b48c411b2e348c6878d252056359c6b08d271d02211c7e88f8322761d8c23c8f311e6e19ec3b98183295e39dc7078a99297a3a5c9118def17e231046cb8d671ac2343c3b184791cf204ec19f8eb122e23abc0058c7b20023aac9ad8f8ca44745bc9118e8f16d63e9c9238df720b2021c85d522391f2343c4238fd312d20f0453a90011d9e488c91292271e8a4ca47c6902926163f847cd84f7249139be6c48e33145a39bc7198847225d39be7f68e1329764b24a76907527ea3d2c7378d0f12d206ec8008ec71f1a3c8c74384f715963d6c83f8c75203539bea628fc31fa63bcc7298e6f16a22a6422093ed1b2a22349234e3f89be3d4a8b7c30b1ed239c43b98e6f16a242ec6ca92471bee223487e8a851f4d49c67928858a6b74d6c9385207a9e61d8c23c8f3125e2365c91c8f370cf652649a78f651a46343c692902b1ac2349c9d888471fa23e0c89d903117e252945a094d317aa481ca79876308f23cc49788d9724723d9479b867b29324d3c7e894a516824ec4a188f6b22de3fb4727876308f23cc479b8fd11f06211c9d88bd517ae31046918d0f1a4a40ac6b38d611a4e3a0489d867b06161dcc0c194af1cee383c54c94bd11ee3a5c71f8e8f16d6491c1058d95217631fc54e888d1bee3abc7d3855d09c23dea903cd891c6628b49038c411a46343c692902b1ace358469388470cf62d040c1916f1fda393ca578ca5297a23dc74b8e3ea40f3dac9ef9165259253b43678eab1d5e516c7f6912f9c9e3f0c4b481bb078240047638ecf244e3e349a8902909ee3ad28b7cc411c2627c49414e3f91f2343c423948711f2343c423847909ee12147cc80cf1c7e39bc5a8916f0126491a71fcfd3078229d47679223244a489c7a2932920524c2c7f08f9b2491521e88780131bae3d9ca4352499d6a397c8734f6b9b5e3c847ac4eb798ae316c7478a2d1d6e362291cc76308f23cc479b867b29e652645e2836f196953ae7798f129ecb1d8c23c8f311e6e19ec7c98f1f162e4cdaa06cc75188e503288cc48522314d463278e6121c153ce817913b1f0651b498854e7a36e18fa6dbc9f11b6d5296a52876308f23cc479b867b29ce53cc9a88f65205e44eca365351a6a23fbaa79d46d227640bca4c934ea94b5274817913b17a23baca6e924fa66641c2a65ce13184d4d469a894e70ec611e47988f372762532ca368c05227640bc6cb8d251a46343c92786c92056137c9ab524f980a44ec8178d971ace3f1c89e9241249e358433d8f931e3e2ffc7e68f131dc2379c5f894a5163253cca75913b205e365ca528d671ac234a469288470ec611e472794af1c9e23e46878fc7227a49049278fbd2276211c5f885b71e62310426f8f5326b63e343f88013042e3b4c6eb8ecf1f8640a47588d89267e3a8473c88db1e063e6430f930724723e947b583b7119a49244f28e3ea9d73fb4a5d94eb236615d498f54f39632301473982e32366459c7f6857520f24c7a9a8c76308f23cc479b867b1f263c7c58b9336a9cf539c89d902f1eca4d447f7539398ea21b49c94f65a062323c7b28d96a6a31d8c23c8f3125e24d44a7994e7227640bc3b184791e623cdc33d9499269e532c897902f1b2e34946918d0f2056137c9ab512fa9ce44ec8178d971b5e1d8c23c8f311e6e19ec7c98f1f1eb2359c818913d2482493c6b08fbd299652649a7935129e63f449d894a5225e532ca73913b205e365ca528daf0ec611e47988f370cf63e4c78f8f5929324d3c9a894f32762393c89d902f1b2e359c6b08d291a4a211c3b194af240e2a6447b88f91882344c727913b205e40c489e9241249e3ef44238bf10b6e11e49ad8f8d0fe2004c10b8ed31bae3b3c7e190291d62362499f8ea1085e236c2ae8f031f32187c18f941318424c1c7d283b724723dac924816d16223654915918ca827033c47b941302524724a58820b29e1481e26f9356a25f3fb4a5d94eb27b60e1c91d89f1205e365c818913d2482359c3b1912f1f4a481c27b84df26ad481e47c8d0f02ea211c81784791f1a1fc40098ed31bae52d47cc861f019e43d4a588e8f1fa540ae423892b205552d66948d25296938fe2db855d2472428c7b59249025205b45888f749c87396c92e523998f64edc715923923094c1e63a8817093a4c1c84b535b98823e147a5902f206244f49208e8709ee12147d28f9918ea205c99394bd0a863c646958fb8a64f28fc8fe93270d12425a9a8c76308f23cc479b867b1f263c7c58b9336a05703ec86a902b1f1953cea73913b205e1d8c23c8f311e6e19eca4c934f29e63fba8fccc7b23f14d3e3b184791e624bc46cb8ce119c6) (ReplayFast.packedGroup 6 0x2e7c7edd05b1fb540c6818902f22763f1c97cd2f920992f365e58bc716f22f34934502797a23bac9274e47a4ba179a9a9cc5f26a54b7e60192df25a947d67708f371fd94bf691e92390d1e150c6c350bb91ee42ea7d2c2490cf63e4a91cd24d247a4b466958f88a7433b349d053019c9636d2677ccef1fa54c0e7078db4a25344a48168ea101864a127d7c81729d14cee19182a32675502663d9408a76330a40c18c751b9a49068b8823d205944f663d8c97257142662db91ef1fd6357484c4fd1a4fe236c892538f8c3e2b04750938f285140e67f789bb1eb631d44369039188e41548288eaf247e3aac78c8c9703ea4ab29c7d44321524e3c755542f98a24244a1792889ed738545a08c43210e492c7718ad9281642449eb54ab93ba52aa815cef71d4d5166396910ea6cf38349b350fd9ed243f2820cbed20813f5e46f8fbca02b3b7488e54479fde511c62190151fae1d8c23c8f311aca365ca4d8c051e6e19eca2c8c0f205632d47b58f931e3e4dac7e88f83206244f49208d6327623ebc7348bd709be2c5c7a993030b16343c97a916726024b427d7c259162e4c0aa23d0151fae1d8c23c8f311aca365ca4d8c051e6e19eca2c8c0f205632d47e88fed1a263dac4b594471f263c7c9b5852d1f06358c73484df162e3d4c981858b1c9e48e47d7502b9fae359480a8d970ec611e4798836f29353dae7eb8d65202a365c3b184791e62301479b867b18163daa968cc8f227e4b448158fa517e2323c35588e525fa0eb423291f51c8d5076706941c9fd334347f450159fae4054817913b17a23bac81394751fdd409e83893331f062de481393471802369c89954759fae40bc89d8f83209a2f4477594df266636e49d88bc528ea534c1b78cb51cd22f5c6ed9017162e3b9c26f9357283e384c12c902f22762f4477593331b72162c621852d1f8e2fc46b18d5d1a1e01a497a916922ce41d4a7694f309fe40ac9648e8722923acc63d86cf093953ce88787f1265248faa76d02b29da310c6ae85b71b1e53cc7558f5b0d9e476c7438485260e3eda8edd10f0fe2476c5868fb713f24c1aa0fd407283e3c4a97ac0691a1e14b46b184f705e6443c3f88bb9042e4ca48ed8f2725ea35dc6a78983224d376e734852d1fae41346b18d1312d6057426f8b1726ae3b9c2c58e4f1fd248e66ee800b0fd22ec41fe8d092002375ca4f9239221d3ade2ab80fb221d45ae6218e1f17e237bc63d86cf285645ac09d8c3aa297375c8a54ee79dce4692a3ad02f227651b47c19310a11b522c724908ca93b13849895035984a40d2a79cd8f205653b47b08f5a9faf3f5ca79913b293a40baa79d4f319b633747eb907126663e0c6854f179fa63c5c86a54819c8a368a849d09321c53f5e7eb8feea93306bc7ad4fd798824ec4a79876308f23cc479b867b1fae44ec8179499178a0dbc65a8cdf1b2e3e4c78f8cdd19b64ccc6dc8c051fa22fc47348bd7162e4d54a4082590b16343c25b8c8f18ae44ec8179031227a4c0489f92d128ea49048b3902b1d6e3fb46ed8f8d0fe24ca47dc548189be3d4aa6ecfc916b9376e74384f7090a3e947cc88e5260d3ade687858b04b2459c0df8faf1faa527c00583fd16d640048e89275090a3e32980c25922763cc427f830b26023adc7438ddb209540ce0df8faf1c9e40ca7ebcfd71fdd50aea1592829faf31047eb94dd1a1e53cc7c194811dc23c4c92a8cdd19b6537c9998db9209a3f1c7e893b129a6137c9ab868329c23e0c82694d7162e4692a70d0171c262c5c8b491a50b1609648b382590b1637bc6f38c551c264c7434184df1682343c29694e1205647cc2c586830a5a337c6ef8f1b20963abc4b481bb078229d475291a3244a4ca475081cf243e3ca47318e5329a947ce8a48f8d0fe24ca4796516781f653646edcddb1f19452674384f71eb631d480d9148a9ab1f0c8584fd7a9ba53cc7c194811dc23c4c92a8cdd19b6537c9998db929a6343c2968f83209a3f1c7e893b11fae343c826815d162e469442390131faa527c00583fd200247447c689f309be53527ebd0171c262c5c8d2858b04b2211c8b484df26ae3f5c7c687f100264ca46eb94d9247e41d27ebc0fb09ee12147eb8fb6a2d3379c62a8bf11bde0a8c58c916922da459c8f9949120f24a22815cf4b20e952067c194071dc23c4a91cc9672471530673680fb12564252a6ec36f275d53b696494ec9dcf3b9c92a50f99aae356c87c54f3a9e65274817913b17a23bac83894dd26654bc663d8c9b093952961498ea8a4733f4c9948da310be487c722925ca69f31e48b84f659886513a71fcb47205953cea798feea98f4fb470b92892122531aa79d4f30ec611e47988fd11f0638fc7b294f30ec611e47988f370cf652649a79239108e3f447c1913b20624ec4a52877329a61a3c68792f11fa240c433d8def16821d8c23c8f311ce60b8c36494c11fda365c70f8c431ac2516c7098eaf250627c47b58de729024f7c98e8eab29d94bc69788d971a4634946938d611ace3aec8158f131f263c7c9038e6f240e53cc3b184791e624bc46cb8ebb1e2648e479b867b29324d3c7b28d231a1e34948158d611fa23e0c89d93b1294a534c00792231bd6003c6cb8ebb1e26348c6878d252056358447c88471fa240c433d8def18423094a578deb001e365c7408bf106161dcc3b18e0f1532))) (q (q (ReplayFast.packedGroup 6 0x4f6c79b907724963bf4a188db2a9673fbc77d8ce319c23c7c8ed8bcd1dd252cc838536fa7123d3ca23944f1fde359c7db93f51eb6507c77d8ce319c24dbc33d8f931e3e476c5e68ee9296641c29b7cc711df63cdc83b90831dfa2adc9b74e3ba7123d3ca23944f1ace3edc9fa8f5b18e23fbca0f8f851df635946b08ce319c233a4a76867b1f263c7c8ed8bcd1dd241c4a59cc71188e26ec0c185431b7e0b441a8902d17a65212a76d3891ac235946b38f4f288e3edc7c28ce91fde311c77d89bb1e6e41dc77e86ab281251149eb544f9e9e3674a2350d581f634946918ce319c2435433190011c5e1a0c7c654359aca3584a1a53699a4a348c0f194d31dba437aa79d3891ace3d3ca238fb71f0a35946b093ed1b3a41d69c48d671e9e511c7db93f51eb63fbc6238f851df626ec6b28d611be231c471292c9141e41d4a798fef188e3bec4dd8ce319c238843df91811b7e268c1a8907722e219ec60f8bd92642493aa79ceab1d5e30be3598f7388ee36fa83aca0f18e2311c77d89bb1aca358482a904927ad32ee75586b31d5d44468888cbb1b7535de8358d412161507ea0f8c631aee349c6918ce319c241d4a238f4f0d1e3dcc9c48d77283e318c61781bb1ace3d3ca238fb71f0a3e046b28d6119c63384a799369141238bc5bc944f19c2338c9b48a091c5e137c5bc544fa112106488c93ed1ca2513ca544f73a47a35dca0f8c63185e157c41181bb1772343c5bc8f7316f252a43648e53108e3ab27b9d4a91aca35846928d230d92403c42390df1d5a22c47278f72a0eb38bc7728a09073241d2a27c2e31c66211c86153699aee507c6318d271a46338c6708f231cb2090c8f58b7909be4e247a78ce319c2507c6318d771a46349c7918e59048647ac5bc8e7d1ace511c7db8f851f0235946b0908922324fb473090e11c6652a288ccefb1c4a0d6c9e84c2f9a4e348c8c88ec720eb39647914f8f83ea4f42a79d389283e35dc6b38f4f288e3edc7c28efb1aca3584a79908320ee07d47c793891e9e359ca238fb71f0a53cc6bb90831f6248fc9fa8d651ac2349c6918ce319c2337c73090751d424f6467493651eb63c7c26591db179a3ba483880dd266e38cc7298c2f21c141d69c48e611e9e35dc6b394471f6e3e14a79908320ee12f47f78efb1682349c6918ce319c241d49b28c4327864464719936921c2282429e8e2f1e4a211c86190d91ce61dfca278dd0a0eb4e247a78d771ace511c7db8f8529e6420c6718ce11e3e476c5e68ee909be41c27c7d3ed1c4a35c2a79cfef1df62d0478a8d651ac2337c33d8fed1f264f646218f1f2976384c944541f9e9e3674a23532ba712359c7a794471f6e3e14a148efb1aca358484190770e264e3a9aed35d0172095c76994b4a5c7344c1718847221d4f762e08e53216144667ed8efb1682337c99b8f1f26ca44649ee93db25c544667ed8cdf054644629e1c1a128a9446619192e2a953337c26f8b17210652a2a63cefb168235946b094c6a01f211c3648f8ca98f310ca6351699df62d046b28d611c2650ba6bbd4471df62d047a7868f1aca35846938d251a463a046bb916901f6403c7a794471f6248fc9c480fb1e9e3cdca238fb10d1e359c6b28d611a5234946918d2b1e22317c9a993f51f7a2d044dd91690d060d6488c93891e9e511c7d8923f18be359c9fa8e250d064f0c73e90771a1e23e463c93d126563a5c7ad90c509d613a40758ecd1e4e507a88cd3ed1fde41dc35b88f9218a24c47a88ed30cc6446488f8d831d422584a068f5aa01f1a0c80793890d0603ec6b38f4f1f6e3e147d88efb16823c546928d23247e0d649e18e7d29e6431468784e91ea23b343318f8d1f1e447c7398fed1d42532a807cf111596399c7918a09027a3b1c7a892271046403c7c79075223d35de9c48d671e9e511c7db8f8527ea3bec4dd868f1f0235946b0923d1aee3a1c24284f71fde3d6c6748c4729da31c48289445212e31a475788171d56360c8c08751248553b67a78d9c9aef511c7a7868f1f623bec6b38d651ac2349c6918ce319c235dc9c48683288e3d3c3478fb11ace35946b094ed1cfa2b2c7888d0f11f2317c9a9923f27ea0d645c294f3218a13a41be80eb23c23b348f38ec71e4e48947c68f0b19f23424a598d271a46337c73093511c7638cc85890e7222a229c8a454b3a7da4b24a598f5a9aef4664717914106fa19042f38a091e4639f45658f111a6e343c9a994f3260e4fb473093511c76439c6a58e6921893ede62f8d9ca60f4e246b38c5f27ea3bec71292c91eb613ac7688c3f06b64ab28edcebd19be4fba77dd0312712359c6b28d611f7a3bec7c251499a8e1a42964cc711c4a4caaa79d3891ace317c9fa8d651ac23a5c35b887d27da3d6c7128c71255953b6a238fb11e9e4f0c1ac923ea0eb1f0c7b9540d93f250328b4cfdb01f634946918ce319c2337c8cc8db910464ccc86a8f8f223e3af473986c91d424fa47f794551f3e4d949908f1f265d507e7858d091da14f0e6938d2327863c8a6edcc4106b652f2a69ce510f2241929b9cd0d26e532d68398cb49b4f3af48fa8f1324a94ee69dc93b4a68f3c147a4868ea8eb48f46988f88a4d351b47c19310a09b2f447758db926663e0c6854f4b98be4e4491c94469e3340c47d894471a5e3c629c4d0312712511c7a58fb09f8f337c7ed9334a0b7) (ReplayFast.packedGroup 6 0x53cc6b394471f6e3e147d88efb1aca358466f9321097a3cc47478efb158235946b0936f28863aac75788cd225a416c7ed84bd1d1e3bec56088b719be05b446690a31fe22c64a5694a4a25b44b48515321a7da4e84990816927d252b47b59365265639447e84bf99fb6187c7478efb158235946b08cdf26de510c7558eaf119a42a485194ad0aba4fa45168efca25b157477e54b5817252d292dd38920b63f6c7a78f930cf641dc7f78ce119c6329c6dc93331e6e3cc4a798e8f1ace511c7db8f851df62b0445b868f1aca358466f8e87116213dc333923d2106360c92d93891fb63d3c7c9867b1e6e199c6c184f72106511c34788b1247a3a1c83b8fef19c2338c6538db9266646642f38ee51e6253cc7478d671f6e3e147d88efb15821bbc6b28d6119be4e84990816914da39849f48f3d295a3dac4e9829321524d948528ea11ca22c648598ee31d3a492c4d4912ca4b74fb49b794431d563abc0b688cd21463fc42ae8b19295a3bf4a52cee324a6492c0d980cf294a3cf2990d4471f624e841cc8f4f0d1e3bf472d93211e22353c72f925a994f4e247a78f930cf63cdca798d67288e3edc7c2868f16f2329c74388b109ee199c91e90831b0641dc5fc8d9c994f329c7f74bf997e23bec06e85e11fde3cc4747830b09fe35946b08c792222127477e8b190ea23aac757816d119a2fe47ed8efb116e337c0b48a6d1b663cf492580cf29492fe69f6890f17f1329e7c9867b20ee4e245bc94471e9e1a3c6b38fb71f0a3bec6b28d61194e4e245bc8bf1288e3d3c347941f247a37bc7c9867b1ace3edc7c28e9f26ba3a84a1493651c2653429aed4471f623d3c9d088f91a2e4d74684923f09d644941b58ecd21aa1a0c785535da88e3ec47a78f3727422de4a79935d1b06187ca548d9c994f4fb46538f4f288e3ec4695923e994f3c44712841906b64f42888c4191bd615747168fa6a9532fc477d84ff18f2106424e855d1dfa193c0b494a8a7433d3c9d0541fa7122de47a78f930cf653cc6b394471f6e3e147f79077283e15841bb94a8a83f2de45f88def1a2e349469194c7283e4d945b39111223a342433185771dee3e84653541f9aca35849f68e1729a2073c75791eea9a3310c70f8efb168235946b08ea5250a3abc09d94d11d554e86265923ea223349469193a12221531e73981e3298e4d92a79d4f3283e3d3ca238fb1247e13ac68b8f8119c6338483b867b1f263c7c8ed8bcd1dd236e488c908910fa13dca2783591da23424761511999c63c7c8ed8bcd19c23ba426f9070a83f53cca0f8f4f288e1a3c6718ce122323a1c45884f7247a4b346958f1126ea4c8477e8f370cf63e4c78f91db179a3ba426f9070a59b511c7a7923f1f614c860fa8c791df61cec992537598f23bec18584ff1f02338c6708f5321063bf433d8e2d0aba2ed49ba849d26462fc499092cc9c8746447215119a71253cca0f8d671e9e511c7db8f851f623bec7c08d651ac2367491f8c7922323a5c43e84cb26d24fb288cd4471e9e3ec491f94f309d644647a794471f6248fc6ce94f31a2e507c98393891fb6511c7a7868f223248f46ce8c631f6248fca798d17283e359c7db8f851df62d046b28d6119c6338466f944f224a3b447508d091fde47b41ac8a0d233236e4772837d26660e648ed8e571e3e43247c983a70cf64fa479b94ad27863bf46c1936502364e3a8f6d4f31a2e507c6718ce11d864664772837d0732395c8605307a60e2de48f68b7929e6345c6b28cdf1a9635346648cc5198247845bc94f31a2e35946b08cdf19f6342478587f10026085c7e28f1d239a375c79392270d224494a548fd305c6448493d8e5329454786768836b23c63c948f08ecd23d23c2c88794a919f20b8c348927b1c96528a8f6d1ed19f634245c290d506d601e48a99125295223e468b8d6519be211c78587f11e3a47348eb86910efe2d4493d83b7253147b65bc94f31a2e359466f8ed106d6478476691e911f22e14a54884725c63c2c8f68cf90efe49ec3485307a7123f6ca238f4f0d1e48f46b38fb71f0a3bec5608ce319c2337c8cc8db90c824ccc89291db1d423c7c7c9867b1e6e420c77e8ab7097a180c2ae9307213650a499d9364a6d338949568f8f176a4da286ac8f916f23b3478588472951528ea5190f29d871a0c47c90c51d863c2aa27cce319c2513a88cd38929e6345c88c90d503c639cc7a794471f6248fc6b28d611ace3edc7c2911527da367463c941f1df63aec7898fef298e47d477e8bb506b64c92a27c36b144247ac7b3944ea2334e247a794471b3a35946b08d671f6e3e14a798d171f6248fc88a93ed283e3e046718ce122324e2463c8d671e9e511c7db8f851df635946b08d251a463cdc8418efd156e4c9474b890f29664fb288cc67b1f263c7c8ed8bcd1dd241c46cf9118a22b349469184cb2967258488f866304f23bdc79a91251a8e3fea9b4cefd1ea5500e6f5800f28054dbe77d8d651ac22a2ca2193d69c7703747a954039c4e2794a01544f8d063c561ac90c4a9e74e24a798d671e9e511c7db93f51eb6507c7c28efb0d1e3aec7898f151a1e513c6388e3b247a4dbc750943526d23fb48fa90771dfa2ed42a19324a6df4e247ed94471e9e1a3c71d923d289e343c7f78d671f6e4fd47ad941f1df62d0466f936f21aa39cc0f186c929663e4c9b2867b28aa)) (q (ReplayFast.packedGroup 6 0x4f546ce5325857a49fa9a0ce2506b6106495653d59c4a0d6c9ea53519e463bf2774cee91e9e511c9a88d9c9dd353cc7ed8cdf1dd22c5c9f45351a9e6349c6918e5326a24e247ed93411d4253cc6b38f4f288e3edc9fa8efb16821a3c66f90751eb60edc4b0923d078e0dbc3d78cb523b63c7c9929364a6a3137c77491db1e3e3e4c33d8f3721064f547168efd1c664d4429e8f251c662f1c77d81831f8e338c6708e6906de40946dc90d90efe3fbc6e88f15988252f29eacefb27a241da9a0d4f326820dbc65a4e479c8e42c29a0d1db1e3e3e4c33d93411fb6476c78f8cdf162e4fa49c48f930cf6394c7a793d51ace511c7db93f51e2a3d6c83a8ec51f0a3bec4dd81830d1e34946918fef20ee52f463a94ed1a5237446df923d29aa1dfca1a819d1e2d4d0626f90829e2f3c5c55093649d8b4e247a78f371ace511c7db8f851df626ec3478d651ac23a1c76294471f623d3c695923e9d8b3c4463890511e0e33a491e8b7f1b06205c7f74f15a7123d3c7c9867b1e6e394c6148d67288e3edc7c28fb10d1e35946b093a11fde41dc6888bf11e2a3a1c59d923d1d8a397c6a793dd0ff2001477b8fa12246236c93f93651c264f64a684ec597e2394c7d88efb09fe3d3c3478d271a463c4420c8c79247e12742ae8efd1cc238cc6bb8ec526a13c5668894471f624e847a7923f1e2a13ac89251699cbe353c9b04f1599c633841b58a2123d63d9c0ce8f14a7ab31047f74fd1a7123f6c8ed8f1f1896359c7a78fb727ea3bec5a0868f19be3a847e893891fb63a848ed8f1f1896359c7a78fb71f0a1a3c66f907527aa48f43c89365268245a27e8cf5b076e25849b2923d264b4cec94453d5a712359c7c28efb137630546b28d6127a94cae9c48ce119c641c499991db1e3e53cc7f88c4b16f2359c7a794471f6e3e149fa8efb13761a3c60a8d651ac2383c7098dd126ca4cac9c48ce319c23d3c8cc85e72282359ca238fb727ea3a5c83a93251eb54cae9958ce119c62de48cc85e72282511c7d88d6727424c92995cf5b29aa3a843c8923d27ab3e8c3d893d51d9553566718ce12332179c8a08d67294a34dc72f94d4a94b240435b8ffaa64b0edc8588ffb1cbe240469b4f79a7123f6c6b28d611ace3d3ca238fb71f0a3de49f694f319be3ba48ed8f1f1f2619ec9928ff109be5292992d4f31dd2476c78f8f93264a19ea774cce319c22f347748cb506de41c2a52cb1721061d5c9f44ff19f8e338c6708b79225b4b2c83853259fb6338c6708cdf112a1b341b7908320e21d5c9f493329ef34e247ed8e8f29e6359c7a794471f6e3e1477d840b0d1e3f1c6718ce119be3de474793249ef32de483893332596476c78f8f931c3619ec79b88950d9a4fa4841892b145a48f477e8e271ef244b48764f799aca35845458b8d27ad44b61ad8d9c994f212c9455325a712359c7a794471f6e3e149928d9ca9e74e246b38f4f288e3edc7c28d651ac2338c67094f31d1e329c78f91db179a3ba4838912d27da3674992ce1b1df6102c6b28d611c4a0d6c8768fdf19423abc7558c9917ae4ab2896cf4f288e367465394f3225a1ceca238ce3194e3c7c8ed8bcd19c23ba483894f31f02337c9928ca71e3e3de4a795325a64a338c8ed8bcd19c23ba48388e8f1df60c2c7a7868f19be2c5c99b837702d248f48888efca64b2c5c7a98757266d44b678f8ce323b62f346708ee920e23bec7c08cdf225a31e420c84df162e4cdc0b487571ea64c9477e512d99c6476c5e68ce11dd241c426f8f7999c6476c5e68ce11dd241c47c08cdf162e4cdc3ab9088a98f2f5c96454eda71231d46b38f4f1f6e3e1477d8d651ac211dc6ce8eaf08323aac71492aca0eb150c6ce4bf983c64192694cd611aca33a47f78c471bde3bec4dd8bf10d5653a4a2283511d5e45c47108eaa994f4e24a798d671e9e511c7db8f8527ea1a3c6b28d611f2619ec6538f5b20ee31d46948bf9210641d49f685610c9e53b2694d3891ace3d3ca238fb727ea329c7ad8f930cf641dc63a8fef188e3cdca798f851df626ec3478d651ac234a46928d23298e3a846749435247a4d940f18f792712511c7a7868f1ace3edc9fa8ca71eb635846b28f8519d248f4a1a936503c63a846878f930cf641dc79b8d251a46338c6708e8710da27e488e90831b06198c05c90011c5e1a0c8874f799e0e3a6440b8d8304fe02e488e8f791e0553b6a76923ca0eb3d3ca2390751b392fe60a18d9ca98f4e246b38f4f288e3edc9fa8f5b20ee31d47f78c471f0a3bec4dd868f1aca3584828886d0d563674841923d20ea15849f653218ace397c92f54b59c5a31c44d78143255932ee3df8cbaa4b71fb49644ca7a7123f6c6708ce3194e36e49998f4f233221ac7c9867b1e6e3cc4a798e8f1ace511c7db8f851df62b043478d651ac2337c83b925b296a360c99093891fb6496c7a78f930cf641dc7f78ce119c6329c6dc93332332190441191411a2e3cdca798d67288e3edc7c28efb168235946b08d251a46337ca6394471f62359c4b093a11d4e44946a784eb1a6d531e9f694c7223a3a845b393651c2e3dac75293e91d5e099475594091df94c8691e93210c3e2fe49f6864f0eae1e5477e93e91e7a1574a5689d321494c869c48fdb1e9e3e4c33d90831e6e338c6708ca7233221ac92d94b51b0641dc7f78db9266619043f48ee51a2e) (ReplayFast.packedGroup 6 0x3214757946305e64492a31ca211dee3cd433194631ff54fce72e8d5126c13c166998d2f06b64eaaa4bcc4d0d5631d4a2990509cd734cc6978e6a9dab3594a2b8274995b0bcc656854d1a123b5486e503ba06e24e40bd8e1f2076525c9424f4f9e9e317c782936d27e64d1a9cdcf4f1e0a4d1c9bf939b1b1d3f6e7a79346a6773f6c99d5319a63240c299acfdb266937366e690309e5b3cb48184fa99e9e3c147d4868f26da30fc7a48d8f26e2366c0fa93771c521cec956539d9e9e4e7279dcf4f0ec63cec9be923ca7133d3c6cd507fa0fe40c27adcf5b271144fe89f9388a0b7416c8d45131a0b644c276fcf4f1dbd450e7a79142a3b33d3c8ec524b9fb6492a8a2cf4f228935a67a78d68a2ab3d3c8aa51599e9e45628abcf4f22ad477e7a791dea3473d3c8d151479e9e451a928d05b24a141ee7a7907aa3373d3c8cd51399e9e3c12929d05b24a53e167c293889b2f3d3c6cb4fcb9e9e3f2a6eccf4f1bb1515e6d88c0125a935966d88c0325a93bee7ca84c71b0d42067a78dd908f23cc49214f8785464b52a55c2a325a952669c48d8f29323ef2a56d3891f0a50a47ad94771e514c5ea4981af014a4c5a690cdb12766469a874cf4f1bb211e47988fef1f16490a9facc751b7d359e6438c8b25d151ce7a78dd908f23cc47f7947324854fa66738db101324b5266fcce71b624cf656c92d49ef32fdc5fd91749e9f3d3c7bc8f9d25ba40c47bc8f4f1a6634bc99e8dcd1fb63d3c7bc8f9d19ce36c466f93e9271240c47ed8d671e9e3de498d93f51eb64cf466f8f9d19ce36c46998fef21d234849f8933b1e594fa69f494ad29563e1c9ca54ab9fb63de46738db119be52aa99ecfdb267a3de48408f4f1f3a339c6d88efb0306337c6b290311fb6515c7438f4f1ef23e7466f8ec919ce36c469991391fde305474d8d211e5a4cec30f93f1265a3c8c78694189acb4fa4a5693951ff231346248f879f0e4fc299ecfdb1ef236c466f933c9a43337c7bc8ec91a1e3d3c7ce8f871a424fc260ad0312712337c7bc8ec91a1e515c7438f4f1f3a359c98d8f8527ea339c7398d331a5e3bec60a8d651ac23d6c81c86ab13f24d5c9ca93bb265944e66208feea8af40c47ed93891e9e3de47ce8d6726364fd46738cdf1b6234cca2b8f2d295a4cec9f493f122723d6c8748f8118823fba7c0d0311fb64e246b38f4f1ef24c6c7ce8db119ce337c69994571e5a4cec9f894ad27d21d8c23c8f851df63e0489d8d651ac23c8c3f48d271d8e4dbc9f690e11b1251c491f8f189a4f40c47ed93891ace3d3c7bc931b27ea44e47ad8cdf1b62339c69994571e5a52b49f492f71f3a1d8c23c8f1f1f0a3b2477d8ac11f0244ec60a87e91d8e349c6c4855d28123bfc7ae84f70cce4d5c99694411a453d7681893891ace3d3c7bc931b27ea44e47ad8d3328ae3cb42ae8fdb17623d74005909d19be3de46d88ce7295a4fa497b8f1f1e9e3e743b18ec91df62b040c18f81227640bc6928fef283252f49968dd1119a428c7478a85248e01146ea50e9a71240c466f8f791d92344c6b38f4f26363e146738e731f3a34746998d1b1a5e305474b8f9526ae13dc1d38d8b09d24c647d09429205151c65da94709e47337c7bc8ec91a264bdc78f8ce71ce63bec0c18fef291652f46e84d23919a428a693d3891ace3d3c7bc931b1f0a346c77d840b1aca35846938d231eee38cc79190e927da3a3c7058e1b21d944e69c490311ef234cc6978f4f28ae3cb466f92f71e3e359c98d8f851f3a3bec4dd8c15189a31d46e6913920a1515e9c4903119be3de46b38f4f26363e146738e731f3a3b246998d2f1df626ec6b28d611a4a348ca2b938919be3de46b38f4f26364fd47648cbb271240c47bc8c491ace3d3c98d8f851a6634bc77d89bb18ea3734a1a905099773d6c7f78d171a41515e9f88d131f0e313463a8dcd28ae41447508cbb223a3b749f64f87a7123a546b38f4f1ef24c6c9fa8ce71ce6337c97b8ec91df6060c6928d231eb63e1c5b3911d0aee3fbc7d093bc9a4330a47098c491a4253449c48fdb1ace3d3c7bc931b1f0a337c6d88efb1aca35847f78f6b29924fa2a68d3891fb6359c7a78f7926363e1466f8ce71b623bec5a09285184a492c7718bf329a23fba690ce6927123f6c66f8f791b623bec6b38f4f26363e146b28d611ed64fa47ce876308f24bdc78f8b411f0244ec60a8d231a423624a3c8ea11d4a502477f5479a7123a5466f8f791d92359c7a7931b27ea3e1c7ad8ce71ce63494691911d0cc6400477b94791b7543866938d231c6639840b490e0997735946b08cba9dbb3b74a69546f98e651ba7bcd3891ef2359c7a794471f6e3e146b28d6119c633849ea8f7929e62f5c77454f39fb63de4a798ce319c2337c8388ff1266636746708ce320e24ccc8ed8f1f1f2619eca798ff126a24e247298ce119c641c499991db1e3e3d3c5bc94f31fe2312c6b394471f6e4fd477d818326563f44a6a8dd120ea3384671907126662de4729944729e63fc49958fd129aa46642f381bb10fe45047d88d6719be4e848588ffb1c8a397c69b8535253a39a486c50759eb641d4a5e8feea6a31b348414d9d912a4fa29ead3ed27aa2de48388e2f266628248ed8f1f1f2619ec79b8d9d1c4a0d6c83b8efb1a4e348c9e88e7d176a4d429ead4f306de2f5c65a91db1e3e3d3c7c9867b288e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x40fa9c5d31b19ce39cc6d88d351a3a34cc68d8d2f1d2e4e2c7ad92a11e3e4c6492b93e9295a3ca4804ce51234e41943ab90090015366e27b8dc6a73f3c8c9cf8d9b28924e5427b8dc6a72b3c8c9cf8d9b289231247438ce71b624e54791939f1b36512407d8dc6a72b4e549c88d8725aa306469a8f491e364a5c96e8c75261151267ce93a926b222c46c3539f9e46376423c8f311a6a3c7c9cf8e1318923e149f08183168251247ce93591f26361c33d88b109ee09247f793a91ea64efc7358dcca89334d49cf8f8527c226ec62494492542371c07d84f7090a4e547ad932d1fde4b744728fae9b9b4a14061902c9e4736c47348f231b9a305466f8c151e463734734943b1b8e31247098db11a3a346c74092d71a2e339c73992dd0e5a443c3f880131da63d9ca0c90111fca4cb47478a2d16d64bfc9ce52d79e3e4b5c6cd93451b2e32dc9be92dd00263d9c8088fe51b164e5474b92971e92060c6ef8dc31da932de6738db1268a306c60b8e811a2e39cc68e8d1b196e36ec7fa930f272a004c7478757252e3d247b38183279a362c74b8dc317ae3b52a1dcc151a2e3c8c6e68c491c2639a46738e731b6234d4699943b1a123fbc97b933b1e3e4e7ca248dc71f0a3cb49f0901103062d0427480eb1ece3b34793905d1d2e41b4894543b982a3c8c6e68e691b8e339c7398d171b76004c7b38d1d1a66346c697943b1fea362c7478a2d16d63a5c9ce92dd28c24cb497f8f1f1b364e5494b94711f1241fa66fccdf1e3e41ec9708d35273e3e149f081831892371c68b8ce71ce6347468d89dd249650445f28ff91d2e362c2748ecd28b14b869708d97205e44ec124867b1a4141ee6738db1234e2b647714cdf9b62495c66f91a6a5ff339c69a8d33273e51247c28f2d27c21ffc2ae861f15824bfc85189d320f530566e68f231cd2339c7398db11a6a30547ad8d8726364a8478f92571b36337c8d393951b8e404449584e91d9a4df46878ff4a6fb33f49be4cb799ce39cc65c8cb7202224ac7e58cef09d14ec69258ee2982b37346e38d0f1e4637346248e131c3e39a46d88d1d1a66346c6978c1517ea4ec478f925719be4df48d3801324163d9c7f28d8b0eae44229d8d2dd1fde34d46998d2f273e51247c293e1276240c26e6cf231f3a37346c393599f3a4f3c69a8f491e364d64628929713762d040c18e13250a4a6c81694cd1b5631cc6df8b051fdd4a6e6998d2f25355336628929716824d6494289bb1d5e533465593f51d9537367ce8f49279e3c8c69a8dcd27d642047944dcd9e46384c7ce929716823d249e78e691a6a373487493e5279e3e747a48d3521d232147598d511cba31247098c291a2e4a5c0c18e1f1bb211e46998d2f1fde3f047938f471d4e275c74b84391b8640b411e8f891e2253bc6148f9d252e2f8c6b291711e3e31e49b854efa9de31b471691711b122f4c89d90071da953be6978d331f3a4a5c0c18f891e22370c6148dd908f23cc47bc827529de137c63c9244a7cb4ea48218ea51fdd373669a93cf1f3a3d2479190811e5143a66248e13185234d49e78f9d1e923c6c94b8e1f1d5e36ac8748e971b9a326464b93e49b9b31247ce92971682384c9428183205a030c7f753e5a9de2f9e5f38be322e153be7ce929718523de40c18dc31a6634bc13a8bd7255a3e2478850e99a2e3f041798f27224942067ce92970306384c6248f05205a2d046998d2f1fde030c7c492851e22008c0e790209e473c8c68b8e691bb211e47988ce71ce641a47898db11a6a32e465990811cd243a2840d3f11f3e4f3c7ce92971e923e4c0c18d0b1e3e3fb492b8d6528ae092489a92f7210253bc78f90a11fdd53be7948fef18824df40098dd71ece53bc9f294bd234e3bcc4a78fd30eae433c7a953eb9e36237c42a93eaa9df376423c8f311a3a346c74b8e6b29dd42866208f9d252e060c6998d2f1c363c146e18f891daa3c449a0cc79268143a668b8fc11d9e345c6738e731a6a43a48878fef0a42428493e4fc199ce39cc65c8cb7042e443c3969146a14306bc0528d68a1d3345c6738e73197232dc3f8900121d249f40df9142a1d334d465c8cb7035e02949b191d89e4734d47918d0f21d239a48508f1f1a6a4e7c7c293e11376060c6978d331f8251246e68c4d19ce39cc7f792dd297a31d48d48dd125de522c436800b1e0e427468f50e99cd2343c6ec84791e6236c469a8cb919664fc47cf93cf1f3a3e4c7a48f1f1a16495c6b294571fda44d49fc90cf0492469c7a990e928e64ea479492f71ca6519c39694c09e473d6c6c3931b1f3a4fc49508f1f1a2639a48504dc7a8364bbc26f85591b8e3b546cb8f1f205e44ec124867b1f253f067348dd908f23cc46738e731a6a4f3c7ce8f491f2619ec1249473248643a47948fc1275251dc7a9856119ca13a47f250a19b62495c6b2945727f2469c727937d042e3b3c76b92f6a6fb339c739937d221d33be7928ceea35339a46738e73197232dc8d4910f0e5a4bdc8ec8f1f07fa42828d4ce691a3a32e46998cb71a3634bc3f88013042e47647b3920b1d9e06fc6c58fe52352372260ace6919ce39cc68e8d331a3634bc6dd8ff500263d9c9058d8b0ace44228d4c77122114df639692f69df734cc6978efb25364bba9bbce5d23bd366e6738f871b614dc67c9867b210209229a3cd351e36339c73993f31d66) (q (ReplayFast.packedGroup 6 0x1aac9f14d97a79e4fe494b89bb1e9241a47918d351b2e3a84a2e8f8b1b0e4ee463a8c4d2729365e6cb93f9252e41a46ec84791a6634bc6728f930cf6092489d935908de3624a388f891e214d669e78ce51f264fe494b81831e9234d47f78c41297a37449ac8e491c9a3e7c8408f28a6b333946cb935926ca3fbc62093f9252e060ca5e8dd1057a33947c9867b049244ec6cb93f9252e26ec8348dd908f2339c7398c4126b24d9493c800b274a3a1c5bf8b3b278d4e560e29050a6b34d649ca93cf1e9234d49ac90811b0e3ca46888439268d33967918f1f24ae44d467293b49b2f36ac7918dd908f23cc47a982490cf64ee47c98f1f19c94fe66d58f231bb211e479893f91b2e4fe4791902f2276092433d93b91f263c7c1b78ed49b2f3d4c124867b27723e4c78f836f1da940be80f8f231a6a40bc6cb93cf1dde514c7c98f8b275250cc7cf8f05253652b2777d01f205e365c9fc8f231dde3d0c80f902f1b2e4f3c74b8f491e4634d468e8d1b2182407c8178d97279e3a5c7a48ce71ce634d468e8d1b1c9e3c1494d8f291b0e1d5c68a906500163d4473490caa1833e7c782929b1e52361c729875728664ea459d90c1268e03ac4988cff1e4e48948938ffb216235e49bb4f43a7723e4c78f836f1da93bbe9e78e971e923c8c6738d3519723b6c6598f0525363ca46c38eef1d92339c7398d351a3a346c59d856121824e9449886630f661fe486e8ffb0c7615348ef8f431cba39348584eefa75244c47dd4f8ba79e3d2469a944d28ba3e7c9ac8d86a8a74f3c7a48f231a6a3c7c6d8929b275251746c3513181322984898543399ce32e476d8cb30b2e0a8c89853f997962f2474b8f491b563c8c6ec84791e62339c7398d351a3a32e468d8edb196639a412d93f925964ee482d941b0cf64f3c782929b04923ca46c38f5327d6394c3ab90cb09d203ac7929225286544c692892ca9b573c8c2ac8dab24a21b349da4dab89be36aa834cf2320d2376423c8f3119723b6c65991311e4641a46ec84791e62339478f8f930cf609243668f52a2634b2c9dc92510cf6300460182491ea6137c2ac91309b573004601827499cb096c1b78ed4a5bb375c96e4db199ce36c492b9345226a339296ec94f25b93eee6738db124a6416c672c84b2769407669a8f49279e3c6c94b840b1a6634bc70d901d21da3e247128f10a5bb39a47e950699d9636c47648d0b1bb211e47988ce71ce641a47898d351a3a346c96e9243279e3e7412492971e9219ec0c193b91f263c7c92b934510961c2424c93a9234e3fb4a26892b1c9e404c6868ce5176213a46eb8fbb1d2e4a6c86093959676361a7ddcc41297a3bcc4a78e691f753c8e6ec84791a6a3c8c7439395279e3e7494b8f4913763c6c7f78dab01f613dc24293a91b0e514c7c590031f32205c94d8eee9b5736ac6ec84791e6232e465992452486092433d8f931e3e495c6b29457219d36ae6998d2f272a36ac63c8f891e2136ae7f78c41272a34cc6978dab1bb211e47988cb919664e8c9ca8f231f3a3bec6c388b127523fbc69a93cf1e9236c4685929709fe4e7c7438dd908f23cc49f493951cd607d46f893951f3a4a5c65c8cb327a237fc7008e2917ce408498d9395279e3e747a48d35252e07d49e88e251e5251c479188b1275236c427f80ff273e3a1c6ec847919ce2a4c4c4849d1fc630645f88be11daa3c7c9b28f931546394476f867b1efa092489d8d891eee494a98dd31b272a3c8c45893a90cce3fbc7ce92971d0e376423c8f99119a05b456088b7030640b411e887522e23aa46c28b910db2428a98dd13b049219ec7c98f1f24ae515c98d53e99ea63dbc124867b1fda3e4c78f925727d242848d38f291c9e3b7c7be8f771b122ed49919344a747491492182490cf63e4c78f92571aca515c8674dab9f123c42867d135219d3bee7f78d35272a4f3c7ce8f491e364a5c4dd8f231d0e376423c8d331a5e3a6c6238efb1b564e546998d2f18e23e247884dab9e0e414482a881728a63abc7c493a91b563c4413f8c971f323dbc7c79002a63744d486753959b624e5470c8f23273e382470d8e0f26364e8c817913b049219ec7c98f1f24ae469c8348f131de64a5c4dd8d9b1b0e3d24a6193f11a26339c7398fef25ba522c5d88dd71b8e03ec69a848525ee4cb4794940d282e3d2a98dcd9b27e2344c699931b1f2a4bbc07d854f27163cb298dd31b1b364fc46898ce71ce641a47898db11a6a4a849f893e1189a3a1c4dd8dc7090a4cb47f793c525b94f8669a931b1f0a41a47898db10b6e44fc9f08feb1b2e3c7c81792572276469c124867b1de6344c6738e7329162ec46eb92f71b8d4a867ad94ad1b9e4a8479490651b2e3c7c5d8902f24ae375c89d91a7049219ec7798dc725ef339c739854f0eae3f4c4a792f6a72b3c8c9cf8d9b27e2344c6148e871a6a34cc9ca8e811b8d4e5697780fb090a153c9968fef25ba31049ca8c4119ce39cc6d88d1d1a66346c697929729864e8c6c389bb205e205ca068c7522763a84783901b04923a5c33d8f891f2641fc78f941724ae4fa48045395a6363cb47c2938b272a4c6c6208c291a6a34cc6c792a103063c7c8168dc3047a3b5491f8bd717a63c6463c93d11c0245c29cacf5b102e31d478389bb0e162b6c04d93e1206e3c7c8168dc3047a3b548e58bd717a6512695c93199c02) (ReplayFast.packedGroup 6 0x60c6c7947f227e3f6c23c8f311e6e19ec7c98f1f1c2631249fb90691f0e3c8c75e81831b1e51fc8fe91791e9244fc7ed84791e623cdc33d8f931e3e495c6598b791c2631248349237148240dc49c85b7268a2ffc7ac93850bce457464a90911f7a2b648d38be521323fac9428e2506b632a485f515d9e46060c6c78cb316f23af4a3f913f1fb611e47988f370cf63e4c78f934517fe3d649c28cdd19b638bc8fe917924ae41a491b8a3f1e1e3ecc2a68c771c52457460d8ad9230a469c86d9098a2bb060c6c78f491c263124a3f9069206e24e4a3e928925063d6c75090991cf22c94310915c9f0f48f47c393ca97cb0ab472e8e5306ee35da95bcd8f1a563d226d8cf231b1e44fc7ed84791e624b7c839524f99ba336c9275433a5aa2f328b6d4471d96060c6c78c7927ee3c446958f489967060c6c7947f1fde511c7918cb30306363c89f85b728ca41a478784df1fb64fdc23c8f3122da48f4a198f5b1b6241f495b91ef06ee3d24592862109963fec6bc87f91ea63bdca6f8ff717ca33fc89252b78306363c8348cb328ca16dc755913f178e2f147098c49185240dc49c923702f6387c942936713e24adc8b08de72372327481d547fa88e317c9c1d3f727063d227fbcf311ea63bac4588d809af32cec6bc5433830632cca3285b71b1e41a475591fd1ec250cc8bc516d978e2f147098c49030644fc91b93cb06460a8c8b04db19e46060c6c7913f196641a47878fdb08f23cc479b867b1f263c7c92b94650b6e3aac26f8bc7178a312491b903720fa36c47a49433193647bc265916d1e46060c6c7913f1fb611e47988f370cf63e4c78f90371272304c8439336a2db45846f38bef22da126456c8ee7234e4cdc7fb8f83196a34247a980fb0aae51faa19cc77178e2f147098c29030644fc81d4db1a3fa45e27fbcf230306363c89f8fdb08f23cc473987a71fee3b9c7c18f530ac22ceca318d111d4d41a68348f84a8cb35746af8f0f1f0932cea238e13189240dc49c8183227e363c2db8a3f190a322ca0d9091025a3a9426f8cb31fee41e4a3284791eb641a47c28eab1fd64fdc7a4923d099636c4a2381830b6e40dc49c941b1916363c64290691f0a3fac51f913f1c263a94a328f5b1d563d24265907927ee48f472e8cb308f23a8426f8e5306ee42c477c9432a0d334c47a44db19e463cc479b867b1f263c7c92b8ea11ce63b9c8d38f831ea62ceca198db3266e34441b5864109324e147348ecd1f1a32d27fbcbc7178a40dc49c8183227e48dc7fb8ad922c150ce7918d111aa23cc47538b3b11623d4c77594df1b014ea664494431b1e3f6a6cbcc5718ba166aa07cf4f2823322464693d6989741cc5e68c4b06b6386c6e1836f2801538e34194e2a2d335440d78d151d4d4d4e62c8c5721453b267648d311b0e4d4c62f8f2925d63f6a899c8991bd23e9a6c3d4471a6234ac78893891b9e4fda9d8cc0518164ec2741cd0d1a6213ac8d18d51035e448a6c0ccb526660dbc12d8d80a07b3c8c7c98f1f27de2f348398cb506de096c81e5313970a0d64910503b988639ec81d52f58d064bd287acc0b21e9414e73d8e9b20a552766438c892939423668682bd2119459e364884722cd40ce686864320653da67b48c89262541566238e9b20a935c671281f51ae14b065f58ca6a83b310ca0e5401a0de50029b5cc0f26d54afe64192be97f72fec96052b799064ada95ecc8325794aae64192aaa5772fec95d52b399ae4aca668ccd11d053a2662d8c811d1148fe7648d87247d3d267648f49247d46866c3868ea7ef3d2434750959cda42528b5cde722d5518e1969462a7e721549f94c4f989e4fda82fc66720bd4f7672f93dca93f190ca4f53e79c964f9aa4ac52d292937766898ddc9f5b190c7d64ed985c63b62a22cc472889399e7408e66994f37a46534bf99a262fe2945cde9251550e663d9438a84f27a4a1353a7886a4e9a9b3cc4326cd4c5e98b87d2a9173434a4552f397e64bcaa25c85528954b9673d92e49f3b3e745e65331a0e64cc26bccf230eae237c6b18d7919fe353c17991250c8228848d08f35226535e67918e530eae237c6b18be51af23f846889168a26718847fd4d7991be095c0fd91271af23fea5f2c8df164a18848938ef91ff5336639d8f8e997b518c89250db9e460cb41bb8e531446153466d8cdd1aba25a418a8a090f0a198c3fc90dd21be49ac7198ead1cc2436c65e90b1073e0efc66c90e51a7639648f58242a7df4fbc75e4ed599aa335c6c852d1a2724b449c453aba88e34b469893aaa6db44e4347936d1d663d22659c5b7227e3dc265cd25b2592084c9a651d9999a3f4c66a91d89d933ec4a23cf23288d4ed65d88f352161506e70b81cf1d49499e933919ca2b727ec3a3915a9f3b3004929546b89c251aa80fce1725094d3e6f8934e9e473c8c80f8f9d28364ed47648cb91966096c1b78ed51e3e2f94a089132a03f3c8c764901f281e365c6208fee9b2f3c8c6cb93a928663b246d88f1f26ca41a49fc93cf1a6a3d2478d94971b0e34546738e7329263b6c7dd90291762376423c8f311b563e4c33d82491ea64a5c7f7540fa836503c9da8f1f06de096c76a4edb99ce32e476d8cb322614a5e9e7929703063d246738e731a6a52f46e892dd1d1e1d5c80e8f28a92f4a5c4dd9496a9274a5c4dd8f491a6a3a84a498d8718ea))) (q (ReplayFast.packedGroup 6 0x46e485f8b112575456e8ad8ffb1f6a42cc676854d1c8a39846d191169faf363ca3f8fd720d136164878f38987722c42ab8f8ca6374c6c61d4ea99e464f8c23c8f311e263b847358f531f0550aea2393e308f2363c9fb837702d248f46c482a306e650aaa62c3c3298a38dc9f34c3ba7d22de49f184791e62137c922531b9e463b2c62191fd1c3e4fa45bc8def27c611e47988d8f28fe4fdc98d8bd517a6490c7c194df1dc23c4c7098f15205a3d5c76f80c3047a4a0c79c8175070e15d495d8c3b18da46e27bbc2ad17d13df62c594d89dbf511c24c82a326be32d491e858b1a1e459a7f1d3f31f794c6e79193e308f23cc498d924329bd4c6e7918d8f28ae3d6c68893e9096e2de45e38cb127c611e479892431f0639a47c58d811dce13dc2c582591f1a1fc49948f48a0433c8c9f184791e62490c9344e6b8e763ce29f4d3e308f23cc4921902ea73f3c4c77dd17326712fae0518a8b1c4a43b2776ce351dd94f6e1ad8f3899af363ca3f90690e2a1a547de4fcf9a1a0bcc9b98fcf22453bb63f48eed19a6335c8cf500b9e464e143f490129a3b3c8c68e8c4327c611e47988f370cf63e4c78f91fb23fe402c9ed8beb22d94e8e5078f38a19f480495854578a863ce26b2cf2327c611e47988f370cf63e4c78f9257226a36c41b7825b28014dde79193e308f23cc479b867b1f263c7c92b9337234e45ca7c5cf2327c611e47988f370cf63e4c78f9257226a36c45128f8aa1832f5ca004d1b9e264ce268ecf2327c611e47988f370cf63e4c78f851b093245b27a1cf49253718847de4f059e464f8c23c8f311e6e19ec7c98f1f24ae44d465a9493279e514e66e92cba59636e2777c32327b540be7918bd11dd6537c869534782863ce29e3cf2319ba336c8f54fd790aa3f5aa4cce9b1b1e51fc83480a529314e962c59032a1e30d6c9d54ee59e46337466d8ee51f8a356c6ab83c3079e115c87850819bce0a8c9ef53599a6248fa672d4031b114b4669792d0a7074e0ca234d2fa88e373c9c14f39a88e363c95b93f71e21323e7918c8f18be3e4c9688f389a6749446d98ee3144a2c5c8399400a77328947c5cb1728014f8e6c7913f1fb5407692a8ebd234a249465a54bd924625ac93e51319e463cc407d892b0d9251ec8fa90171e2644ec99c8f99252e054c86e547b8d9224ac1d380fb1a263b648148cf319961fa45d8919b1bae33547e9532fa4ae469c8d28db3249e4cba67acc01180e45b279ccf390cf5431e5dc801323223d9c72b90c699e7344c94b90dd19e633d4a3d910ea52f198c4118daba0023dca7c2c7d328fe3e126eccf2323e93dce79193850d0614b48898cfd1f193eee7918ea11d2e357c6ae86b70ace1f0c7a493ad1e363abc65185bd12f63eec98a8f731ca22fe490f800a9ee73c8c7a4938908f23cc46c789bb1abe31d48fa8f13189a405c783913b1d0e27e47cc90d72672054c86e921f0cc5435e2ab9338a62b4c54a234fbb8d6e1f0c7a4938908f23cc46c789bb1d2e339c35b87c31e9235746af93ad1e363abc6c789bb18ea3a5c7dd87c30d6e3d242b38e971abe3a1c0e286ab21ae324c6ae8d8f1376373c74b91391ee23abc7c492d110fa1adc63c8d351d921acc7f78c471ee5435e23c90d69f7741547f753899b9e525c9c453ada75a511a86bcf311db619ec7a48d8f1f12511c7918f931e3e32d4788923d28e2342c7c1913b1b12275c86b892327dd3b6e7918f36a9274fbc65a50d79cba435c2bb88231f424ad467f94d299cf3c8c63a8c4d1e0e07146d38cb49b9f1f4c6448c8d1b9e357c6b193d6a92f1f4c7c491391b9e357c6b1940e9a6b3d6c8d08dcf22714f3e66d8f219e424fba9fcc7e10386334488d503b9e463e0c68590269957322c64a915d9b1e3ef48345185a88e31d463c91a11e2145b696a8daf1eb245ce66e8cdb21a53c0696a924f1e014aa695491729967353c659547d9b1e132c7a454eba9d64952654cd1122454f2e6ff8c9725093e1e9279338996717049ee8ef9224547f679194470306363c9fb913f1fb611e4798947f20d240dc49c91fd147e31247098cb31e6e19ec7c98f1f1e9245e47c390272662493c9e5923d1952516ca3e92891e1e3ecc7ad909918ee38a4265916d144a4cda8b6c1831b1e44fc7ed84791e6247f46bc8f530e764ac40fa924299533c8ca2381831b1e4fdc9e5923d19663e1c9278f4928fe44fc7ed84791e623cdc33d8f931e3e41a481b89390b6e52e465a8ca918322b6499b916d288e3c8c6598f870306363ca3f913f1fb611e47988f370cf63e4c78f924f19522b6499b8c1b297232d473993f7279648f48fe91791e9241a42db92371aba3aac63b8e29230a3a8484c8f6106ee3d6c68b88b1099645728b6cf0f1f7a45b40c18d8f28fe47f48bc8e13189241a481b809b12723d846388543250a32ac6df516d9eb645b4a0d8feb1ca60ddc68b88b109964fca8b6cc491852060c6d8903702f6387c954916d207d32a6a238f231f0e060c6d88d8f1966493ca3f913f1fb611e47988f370cf63e4c78f94b9196a39cc9fb93cb247a2f347a492571c2631248349037127228fc8e38c2513ba4a146d98ea121323d8472983771eb6345c45884cb27e63ef48aecb2519794f2e7918cb31f0e493c0c18d8f28fe44fc7ed84791e623cdc33d8f931e3e384c624906929764f2a7c3cf23288e) (q (ReplayFast.packedGroup 6 0x4fdc9e0923d1d3e3a8460086990aea310c9f184791e623cdc33d8f931e3e4fa47098faf1b1e51fc83490991ec23d6ca3e93f7278248f47508ad909321e9c60a8c1709322b647398e1327c611e47988f370cf650ac6e6935f1e263bcc5bb914a982b3ef472e8d51182a0ddc72990b10ff2344477b912309d63d2260ad47d27c611e47988f370cf63e4c78f925720123b9c9af91a71f063c4c65a8f531de6345c45885611c9a4fca7d7d09125063c3c82b8faf180235927d7cfaf28fa35e47098c1527d222c4782916b16f130567098c4323fa4fa468880c305e645ac816912516f23aa41b593c726713ebe7c5916b265d4a6e1bb8d8f28fe41a45f2929b1ff53736a3e93e308f23cc46bc93bf1e0a4ebc5bc84df1ea54efe1bb947d1b1e345c45893bea85751f49f48bf31b1e4f8c23c8f311e6e19ec7c98f1f292651b499b8d17116244eca1593bfa8c644945928f48a87330042ba8e1f1b1e51fc83493e90b6e4d9ca1c8c1b182e384c75294651d5630a49848e291e714e469c890c2a61350dc95f9202a2970cb42a6849915b239cc9f184791e623cdc33d8f931e3e495c09a914b1e263b847c1930927c611e47988377129e43dc7828b7909be3d4c98d8f7d27223fea984d009234e3d4c65a856101f64a5c86e514b9ce649549af8ebd06ee253c65a914b22e543de8a593c7270a15dc0dd90f721ba0e247e950f78f1e43da8a5c52d2296412a9c8cf25000950e66218d8f28fe41a49f485b725124a1ca1c812d28ca3aaa98fcd8f28fe4fa489f8b1905464c7a83fc7f100263f146eb94c4a94339449b95195a32a3b1ca504d859e724fa40fa8e251b0a31e495c88291956386c78c8c4120fd30be6238c2ea63331e498c53e1a7c611e479891f51b4e4f8278cd0ed19423f7a863cdc3280141fe6c7947f28ca4fa49f184791e6241fc8638f1323ea506c2ba93191e71431e92a8ebd09be3e1a804d3e308f23cc479b867b1f263c7c26f932ea0ff363ca3f906927163d6c9fb8713247a41f429184a51aa2345483f901b27c611e483287e92542362489d84df20754a8673289d72569406e9f184791e623cdc33d8f931e3e406a83fd3e308f23cc479b867b1f263c7c72784df265d4bbe9f184791e623cdc33d8e4f1c9253aa80dcaa112464cda98cce2519af07d495c51319c4a106495c51c79b6244fc0898099238d4c6e6c7931aa8eb190c7fe5053825a414aa23d475288d4b7e79192dea4d33c8c934504d9e46413291cd239288d4bf697e94469b4f3c8c6d351f59e4647d2a6fcf2329bd526e791949aa8db3c8ca3653af9e464eba67bcf2319ed4e167919384a6f73c8c9bd524da49a511a8f5cf2323d5483e791920ea0ef3c8c83b523da47a511a79bcf231e6d454679191509fc33c8c7f0521f9e46487a69bcf231a6d450679191409e233c44a234e2f9e4638ba841cf232105466679191989f073c8c7c150179e46405aa24d3e927c611e43ab81691b594e2ea238f230b6e363ca3f906928ca4e2c7f5847727d231d49f184791e624fdca249131288e3c8c2db8d8f28fe41a4a32938b1fd630a423b93e918ea4f8c23c8f3127ee44fc7508cd7055a36fc91e8adb01361a24355932723fe40b46e18ea5047a369c79c933108324b0c5f89318a26344c47918c2908ee4fa463a8d8f28fe4f8c23c8f311e6e19ec7c98f1f24ae44d46d8913f0d5651149938adb013640b46e1823d1e72406c9775131a47a44c47918c2927d2363c56d809b206e40b46e1823d1e723d2480d8be526f60012898cf071b7e3a1c0e289f910da3d848988caf196241fc6868aa129a6002c3f48bb12002466c6eb900f275e3df47a951319b1e51fc8348f6106ee4fa49f184791e6240bc7a98fbb22624a846735449a88e16dc6c7947f20d251949c58feb08ee4fa463a93f728923c1c355923d055a511c7918d8f27ee4fa463a947f28ca11dca248f070d5648f48348dbf1ec221b40e285b727163fac9f184791e624024a238d8f27ee4fa463a947f28ca11dca248f070d5648f46df90691ec221b40e28e870b6e4e2c7f58f2316f22f1c6c793e308f23cc479b867b1f263c7c92b8f8b1cd23b9c8d392b71e923e0c7f68cb51ea634340f190c708de078c6799336a18f15841ac90c71f1940268178f530ac23eec95091f51b4e4f8283fcf2327d24f8c23c8f31202e339c8988f52a0372fc45eb903f1c024b0a9f0cf1322e64ce2950ce5d1ca242c478280051f422fe2a24cc2927d22b6c04d9037205a08f479c8f2d16f22fc45eb94489e5b3c8c9f184791e623cdc33d8f931e3e33d47c59376a7173c8c23b93e918ea4f8c23c8f311e6e19ec7c98f1f24ae44d46d886b31b7e2b6c04d90371b863ce471292b917ae4bbe5bc8cf528013e568d38d80a65b06fc491927ca5ef3f544f9949ea7e33b84a61cf131ead4fa69f184791e62490c79192691e464f8c23c8f3127d2490c7c153e9a7d22de4a618b171dcd530ea6193e927e223e45bc8d8f27c611e479888470b16404c1fe84df248a4ca47a44dc7833a4ca29f8cf2327c611e479893f12486537a9f8d3e9196236027aacd8f28fe3d5483452b3a566467a98dc6b71e9140866c7887d1e91530e79194c326364082a61d01727c611e479892429b372b2c92e54eba9d64692850d4471b1e4fdca3f90691d424f047b0923d1eb62cec179912499db) (ReplayFast.packedGroup 6 0x47f2a47cd8f28fe41a49f485b71d221b3ca258eaa9a3b3c949e38a230b1639a47e95439a2c6363c9fb923d28d65274a3e8e6b28664f8c23c8f311e6e19ec7c98f1f16f240ec893913b287251f473593e917e64f8c23c8d8f28fe41a42db8ad91bc24bcc8d98d890d9e398475590b11aa23472a1cd32f2536359400293c72871347695085e6a93b4f8c23c8f311e6e19ec7c98f1f27d20ddc408949d1022158468e93e927c611e456c80dd25e64d2a68ec56106ee4f8c23c8f311dce3e0c26f8f52a93b40ec997913b15b24bcc6c4546b9b1e4fdc91e9163286636c489f91b728d65274a198d64a93b52746098d8f28fe41a484c8f611eb650e460993e308f23cc479b867b1f263c7c58b9336a8d750cc6c793f7247a47f4a35836f28d6363c8fc8f5b1b6250cc8b1913f236e304ca1c8b171a3952766098d8f28fe41a484c8f611eb650e4a1993e308f23cc479b867b1f263c7c92b91351b625004512932ea35f46bc8d893e308f2363ca3f906927d216dc7308e5d1b123aac0078deb293934769f184791e623cdc33d8f931e3e4cdaa31d47d1fae363ca3f90691a2e22c49f98f491f7a2c94a319124a87351f47eb93e308f23cc479b867b1f263c7c72994930d923f8aa35cd8f23f23d6ca3e8db12866458c89f91b7182651fc9f184791e623cdc33d8f931e3e495c89a93e916f240eca00913b224e51ac6c78db1286651fc9f184791e623cdc33d8f931e3e495c89a940123f23d6ca3e906928722cec2b0912728fa34449f954399f7a35e4512932ea8d73d4ca35946528720d846c791f91eb6304c9f184791e623cdc33d8f931e3e3a1c41388b11f32524c5288d1d088e523aa1cd4392926345c9f9837702c24cbaa35d1271b1e40ec89d8c1323f23d6c8b191b128fe4f8c23c8f311e6e19ec7c98f1f20d24fa42db8fbd1d5631ec608946b1c7e3a1c45894931c262fb46228fd9273150e64f88c4317da0b2428d93991fb24a1aa35d03b22764f8c23c8f311e6e19ec7c98f1f27d23a3c1bb8811265e36246f2946a9c7f51f47eb8d8f21621fe477b9125164a3d22893cdb128664f8c23c8f311e6e19ec7c98f1f24ae44d4a008e53144a4cbaa19d3e308f23cc479b867b1f263c7c6009432a3fb4fa48fe8c791e7147f67d785b71b1e51fc8348feb22c644fc8fe8939246633b40ba51fda376388c8fe916327d23ce420c835b257147f670b8c4323fa4f8c23c8f311e6e19ec7c98f1f24ae44d46d894011b860d6c79c5125a24a33fc8934ced9c2e458c62191fd1c3e363ca3f93e308f23cc479b867b1f263c7c92b91351b6230a479c835b1c4a370c6768f2b97aa50027d7c5b71b1e51fc8348feb1c2e458c62193e91b6244fc7d7941b251227c48dd91b718f6388c60d91b4a3f3310c8fe93e308f23cc479b867b1f263c7c92b91351b6247e4795868923fe4fa463a91631886387c6f78bf1207e310c8fe8e1328ae38fc94251f996f233d48fc94009e57310c9f184791e623cdc33d8f931e3e495c89a8db11e564fa463a8c43287211dca2b8dbea8732f5c8b1913f1b1e51fc8dd945728713cae5bc8cf5280247f48fcce1328ae370a608d3e308f2363ca3f906927d216dc7058e611cba362475584e1236950e69f48c7522c63ce471492b8a2c715d46c7947f20d2458c7ad8f61188650e44f88e13250950e66c791631eb64f8c23c8f3128fe50e479b867b1f263c7c9f490691ec215d47808bf11bde36c4a19913f22be304462191f91c264a12735cd8f28fe41a419682ad1f794a6e6c7929b1e91458e8b18fd728fa4f8c23c8f311e6e19ec7c98f1f287250cc9f48db1227e30a473589f11e0230448af8bf123f139ae7098e6b287215d46218d8f28fe4f8c23c8f311e6e19ec7c98f1f27ee41a49418faf250a39cc9e0923d1e56304c8438c4529d6428467b8fe329253cae73993e308f23cc479b867b1f263c7c7808f5709be3c4c7708ef31f0639348508f52a2c7363ca3f93e308f23cc479b867b1f263c7ca1c94330aea310c70f90691b6244fc2db8feb21323ebc70b941b26ce27c4a328f0122c63aac6f78bfb1c462f547034cf7a7c611e47988cf6a9d74f8c23c8f311e6e19ec7298e4d29d533de8048f5319ed42866c793f728fe41a49e0923d0ac22cec68893f31f7a518c85051f99886387c6c7947f27d244fc096813b23f245fa9dfc6c929253f8e1bb8d8f28fe41a468b88b1277e3f8a7d7cd8f28fe41a42db8feb2132407a735d4390c7e15d46c7947f20d24d9ca0e8f65213239ac6a88fbd1b1e39cc9fb923d27c611e47988f370cf63e4c78f94331aca3e2c8238c131f5e4f8c23c8f311e6e19ec7c98f1f24ae36ca735cd8f27ee15d4a0e923d28fe41a49b390991eca11049f184791e623cdc33d8f931e3e50e4a19863f12a647f478a8a991cd635947c590471842365474e8ca11e923c3c5928ca914423cd494d8ffb1e5633da7d7d3bf292550e62ba8d8f28723ebc7b28f4915b238342208d8f28fe41a484c8f611eb651f49fb93c1247a3a8462191fd27c611e47988f370cf63e4c78f92571e2a39a460a8e7315b2126460b947d27c611e47988f370cf63e4c78f9257285637345928cdb26be469c7548d810ac213dc68b8cbc982b3ef46a88d1109d632a41b58a211d9a3cd494d9377266e469c6588c3b1b013ebe6c7947f20d250e484c8f611eb6)))) (q (q (ReplayFast.packedGroup 6 0x11e479891f51e26405c79b8fed27ee4c7c91e80052476458c9f084df16f148ee7a98561247650cc7c5523b9a3a3b9a66bccd71b1e4fdc98f923d1cd6158498d8ffb0c423d2266bc4df1ea5347668e9338a35f346c6c7916327c22de480b913b235e4fdc98f923d1cd64f8c23c8f31227a3d4c2b0931b2161346e6238e0928ae4e2a787d4571ba63c3c6558c47271616dc6c7947f20d21acc7f593f7263e48f48b18d1aa27b458c9f084df16f1346e7048ea127c611e47988d8f1c1e38647dd8f531f06405c77391bd17ca3d227ddce5d1d424f8c23c8f311e6e4fa47dd85612162001479291bd27c23fb46da8ee70efe06747e993e308f23cc480d8a2323ea346a8dec0051f42406c68690649e1f3a846c793f7263e48f48b193e308f23cc4a3f906927d244fc2db8f0f23761efc7f591bd1e72515c89e8419176a2de481d93e122763d4c7288d89263639849f184791e622de481d93e11ea652842b093b4a6971584408934aa37b363ca3f913f23764fa49a38f3903ea44f298fcd8f28fe44fc98f85bd086a46ea98fd3e9188e31d46c7947f20d216dc98f87511d5646f49a3938b1bfe335c79c51bd988e4fa4355931f227e363ca3f8751237636c4a198b19236e11dc63a94450e1646f4380923b15e6462c19d91c50b6e41a475591ad235647ec08990a901462e24505938b1e72308c63585dd23923d7c3454c2398fe3a744c851fb988e4fa43558db1286644fc98f8b19236e31d46c7947f0ea246eca22868923f611dc385809b237a308ca198db1227e52dc9cb4c238e0248ec579918b067648c460985b720d23aac2ae916327c611e47988f370cf63e4c78f9257184644ec7a98d89185a36cca2b938b1bf637e481f8dc10b6e363ca3f906927d24c7c3a88eab188e44fc8dd8db128662c648db87010d5631d4a22923b08ee2bcc8c58e9d0aba4f8c23c8d8922c64f84a2b938b18264ce478993271ce643fc5168e4f1cca4f8c23c8f311e6e19ec98d90e7000a3c547d08d0d211d43fe70d8fea9b8324249f486ab188e3704854818721fe4e8c57c938a9b8303cc1118dc098474fa489f8db128662c648db8c1324d1374ea1993e308f23cc479b867b1f263c7c92b91351b62137c784c559280130b69f184791e623cdc33d8f931e3e524c9f184791e623cdc6168683196232bc9f184791e623cdc33d8f931e3e495c6d9919b1c9e0b8c0dd8fc2985b3fb498851bda37a2bcca1993e308f23cc479b867b1f263c7c92b913527d236c46168bf128020d845ef822aa63f4fa43558c4718ea50cc6c7947f27c611e47988f370cf63e4c78f9257226a36c489f931f2376511423b870b237a3c246e98c2d17e62fc48db940115e6308c0ef822a9ba750cc89f8db11e1252dc9f486ab18ea363ca3f931f2376511438591c71ce63ce42db90691d56311c8b193e308f23cc479b867b1f263c7c6e9938b1bfe382495c8e7d03ea10645da8b7920764cbc9f0913b1ea636247328a2d1c663c1468983a7218606ec1e08ec71d9e438c6b690289ba74fa43558c751e7246b4635849c9e133ce49f486ab18ea44fc6c7947f263e46eca22923b06761a242db90691d5646b48d58c47286636c47848701119a46dc7af8bf30b36374c6358dfd27154c7e9f48c75236a38a479c53c19f063b828fecd1320c935d68588d7521cd458e6c7947f20d24fa489f8c4322c647f49e0931f070e47fc96d90f51f5e3f5ca3e8d8f28fe41a48fe93c122c650cc9f184791e623cdc33d8f931e3e4fa46d8913f0b6e47fc05991b323fe43d46c7947f20d247f49e0916327d244fca1b91fd064627c405990f51f5e3f5ca3e8d8f28fe41a49e08cab26921c046a88e8f1e123a1c8c78db122c646ac8fe93e90c3e3d7c7438faf1956397487a8fd728fa46b474c91251e72288463c8f352162449c5f88419109d463e8c78e9d1ff61fe477b8d111d4d50de8dd94371c523ce28d9d1b717e60a8c8d992f31c0a37846f39437265e40ec8938eab237644ec6a88e5d1b1205a485887f91dee344475391231d0e1b6c6198f08a5b748ec7ad8c750d56511482891bb1e7231a496d531f9b1e51fc83491fd2782458ca198db1227e3bbc98f91b6a1eb3ebc7eb947d1b1e51fc83491fd2782458ca1993e308f23cc479b867b1f263c7c9f48db1227e16dc748875112b62c6475591bb236e354472e944b025a1c046098eef064643d432085e702ea0e1c74790b11ff640648938e9d17e23dd49cc8e992246345ca494faf9b1e47f4a3f9069278250cc7d79163227e24e491981750b6e3fac9f4930d0ea233b48dd530d9b1e51fc83491fd278250cc7d7916327d244fc9868d8f23fa51fc83493c128663ebc49c923302ea16dc6768feaa61b519498691baa3fb50cc6c7947f20d247f46c7947f20d23d848fc51fd9eb647f4a1c8b1728d650e46f3947d1b1e4fdc91e8e6b27d22fcc8b18fe32872458c6c793f7247a51aca4e947d1cd64f8c23c8f311e6e19ec7c98f1f24ae523c7298e4d26ee4cdc8d3900906de32d47a98e691a2e22c42ab852d18764a5c3f8801321ba32b48ea8f3519e218ec7fd93291f35523e89d91af1bce51f473593e917e64f8c23c8f311e6e19ec7c98f1f24ae42c400285e7291e46cc739849928c6524c65a8d1d234d3f8e7c194df24d23b9c5118e5325363f8c2f38cb5291e12648d951fda132) (q (ReplayFast.packedGroup 6 0x40ec89d8f532042406c6c48f4909d649946c7947f28ca4abc8a78e5516f2393c7964e5595164fdc6c293e308f23cc481d8f532276406c6c48e551e22389498f8f5b1aa22de47a48e1b2042526468a84eb22460dac3208fa11d723c4c6c7931f1eb6526468a93e308f23cc479b867b24fe3bd45888f1527fe42fa932d123247a4a84320501ba036363c9fb93e91c4e4adc7888bb52571453e80d93e922623ce292fcef7254539567318e351b1e4c7c7ad94991a2a354472a90211596497492f8fe70c823a9c89184f70f7649948a752afa036458c9f493e116f244c479c4beb9a2e459a80dcd8f28fe51948b193e308f23cc479b93f702f620a480d923d17d64abc9778fed1dce392c78a8db4a55f363ca3f946510524fdc80d923d151605ec6c2931f1eb650cc9f184791e623cdc33d8f931e3e495c89a8db11852310470d8f151b8640b479c8f49280239d47348bd517ae389495792b11e3242fc95d8e8f0f7a279474e920318aa501c7898ee11de63e0c89d8f53210a36248108d330a82011471990d909d6477453a52ef9e2a4bba5f5ce1d17d63ce280dd01b2602363ca3f94df20d24c7c7ad907d28ca36148b1943327c611e47c591871fee359476053019f06458c80b94331c9e3e2c773501b82f6458ca1993e308f23cc479b901b1f163c549778fed26023b9a80dcd8f28fe51946c293e308f23cc47a991879b1e4c7c7ad902128fe41a483e882902f63544a32916328664f8c23c8f311e6e19ec7c98f1f24ae44d46d88c291882386c7c58f151b863ce47a494011cd22f545eb8e25255e4ac478c92bb1d1e480c62a91870016406c7f69310a037363ca3f90692036380a8c3cb3b1dee3d446548d4921894c7e6c7947f20d24fa42db8c75263e2b6c8c394652746363ca3f918728ca11dc98f8adb02f6311c9f48c7522c650cc9f184791e624fdc68d945720aa36fc355886d247a38ac7a98f8b1e2a3eea715cd8f27ee4fa4a3f918728ca31d498f8adb28ae4154355923d08ee311c6df8ea1038a3a1c68d916328663e2c76053a39fd64e8c6175187a63e2b6c62393e918ea363ca3f93f720d236c42db8eab230e138471591830f7e4e8c89e51839fd6460c6c7947f20d23ef498f817b22c650cc8e09347263e2b6c62393e918ea4f8c23c8f3122763d4c7b48e8716fe3e6440b94571e0d3da69f1847922764c7c56d8c4727d231d47b493e308f23cc49a38f532636158473591871d16363ca3f90691f7a46246c7947f20d23ef450e85611cd6179c9129197147a49ac88f51899ff618847a44f699f3227e440b94571e0d47067c190171ca247045d894571f163c5480d8ee71b6a0ddc96e9268a3833f749345183a47a1aac8068435102e44f48c18ef11e72470c2328c6b1ebe4b629a3c5b71b1e51fc8348eab230e38ac9f484e1263e05ec6238c7528664f8c23c8f311e6e19ec7c98f1f24ae44d46d89347156e3ce49578f6323821bcc7b48dfd1bd6370ca0051878b6e363ca3f90691d563ef498f8adb188e4fa463a93f71b62461c7508435192e326c3df923d1fd6515c8c4886d1e0e205c79c81f525862d742b48f5f25b146269f48c47263e2b6c63a91891e0e27e40e28e8727c611e49a5817b22c650cc7988f8b1e2a53ac760913b1ea636247cc931b1cc2287485887f9244a486484e8a3d21ba406c66893e119ce269405c8d04a30f16dc6c7947f20d23aaca2b913c9d833e0c817901729be3b9c65a8d1317f23b048075189a7c611e49a5931f02f6458c6c78e99102e3d2431091890ff2001490c909d1f42461c798913b1ea63e6450e8b7f141a33447425187a02e3944775901729be2fe46c05189a2c650cc9f184791e623fec98d8f6f1ea63e2c78a8d89202e4bbc7308d76a27b388498f8adb188e4fa463a90511b7e3ce46f88e29227a46248c392c30fc60d44900513d9be231d46239051227a10ac4d190cea63f515c6c793f7263e48f466b8f55188e4fa463a943328fe4f8c23c8f311e6e19ec7c98f1f20d216dc8d78feb1ca23c3c755938b1bfe37f46e98f8b236a46f46088d8f27ee48f42db947f20d23fac7288f55236250cc9f184791e623cdc33d8f931e3e4fa46d8913f001e4ae487e8d651e223a4444c8d5317d246dc3f48c1317f2524a608d03b265e3d4c98d929aa36b4f8c23c934b1cba39447aa94331b1e3e2c8de8d771e913c3e7878e291e713c3e6c7947f20d2324c7de85b7235e3fac9fb931f247a335c7aa8f0f27d231d49f18479236a3a442708f39257210640fa903b269644eca508c111ca23d54a198bb11d9e3cd451e906b1af6437c7c5901aa35f3c3c62393e918ea363ca3f913f235e363c623947f20d216dc81f8f0f246540fe7558e1b271546be8288c2f1e7246ec71492b9134640de71191b4a467388c642809b246640dc38591c51c363c5485f90ed0e6a4a3266bcf0f263e311c9f48c7522c650cc6c7947f20d216dc9f08b791bde2fc466b8feb274646bc70d938b1d563884711903f236a138489e809b246248cc7c590bf21da1cd487d513d988e31d41a88dbea35f16dc6c7947f20d2335c7f593a327d24c6479c4cd7a2c6405c9f08b7927c611e47988d8f28fe41a466b9457235e00146c793f7263e48f48b193e308f23cc48fa8f13202e3cdc7f68c47271644f47a985611c3234747734cd79f7a335c6c7916327c6) (ReplayFast.packedGroup 6 0x4cce62f8f390616320463e800f113244aa6a0c621065a3fea8b4cf831a1645a480b90271bde317c79c8e1f1c264c728b4d16920763e0c68590271bde35045e88eeb266636e47708f1318be3ce494a8fcd1eae315498e93af1dc23c4ca3a88471a2641945d8908b1bae531498153af86de4ebaa53c77f057a529ca45503b98ca3e146458c870e2a1a549eb51699f063b847899255234a342c8138def18be3ce47ab8c551c324c7294acf831dc23c4c5ff94069a83317c79c8e091ca24c7470f90169897170426593ac9c6f317c91f91a11a563c42843cd8f1682421a6c8cd151c9e39c489b90651762375c8458fef1b1e060c78a8db5079e1dfc15e8d911c6e39a46d1520d9a2a393c8328bb1241a1fa47f78cb1195e363c0c1919b1faa162c6258e971e2a36d41e7908d25ba35ec1a98d412529312e6588caf1a2a393c83287e9233612dc0df800b242a3bdc7a484eb170a448c67d8690a52b05fc94a51379fde2de489b8f1f24ae44d47738d0b1b1e102c0c18ea1014a06bc6258fef1882363c0c187d3262e50a46ab8e1b1dc24eac789835b1bb64ce48168db50b1639d48464c4ba8fe41a4a148e1b2706503c9a08c4b06b6389423c8cb521da3cc44238e8f2486527c93453e19a2a393c8328bb11bae422c0058ef70fd232c46578fef1b1e060c8cd94c51b6a3c5474b8fcf1d063d2264dcd8f1682310c70a8ad922ca326c94451639bc6038404c8bef22c93fae726813521654f769ee875702d2396a9f4ccdd19b638ba7dec5ab1a1a49f27b1ccaf1962450a655cef524fd34c669892d11faf525c7a453e3a7c64b4462f8d711d924e247c4906925d644e2957cbc324aa3af47c3512d96f2337466d912ca54b354c12192a5255e4962a3ed1391ee24dfc7574d858d6e1f0c9c48f48a63f363c0c18f131e2a3bca7cdcd471f353d966c78b411ec9363e6c7947f20d24c7c7ad8d8528fa3f5c6558ef71ec63ef46a893e91fd6363c98f8f5b22c64f8c23c8f3127c232c46d38d171b014fa689184eb1e913d8e6c7931f1eb63d8c9f48b251e914fa68b18feb27c22de480b8cab1b1e4c7c7ad8d8528fa4f8c23c8f311e924c4c26f8f529fd73fac6c7931f1eb636147eb947d28fe4f8c23c93f720d24fa42db8e5122d23a1c81d8d851ca2363c98f8f5b1a2a3f5ca3f90691e8600147d0927f1c0640bca508fbc9e8736147288d8f263e3d6c9f184791e6251fc8348f4328ca3ef47b18f49164a50cc6558feb1b1e4c7c7ad8d8528fa1d5c9899376a8673d4ca1993e308f23cc479b867b1f263c7c92b91351b62137c784503b9f0640ec7708ee717e23c4ca3a8e0317623cd47a1946525363a3ca24875702d23ef4755923d1ec631ec3a890b31cbe3c4426f8f6f1b121274a6e9110a8cb519465551699b1e4c7c7ad8cab1dee36147eb947d28fe41a4892916905e63ef2655cd8f263e3d6c6c28fd728fe41a400587f919563454728927f1c0633ac7fe8f131dc23e0c81794a11f7932ae7f58d8522c64f8c23c8f311e6e4f847f6901716f23b9c7298f430eae137c7a954659b1e4c7c7ad8d151b0a35447eb947d1dee448c2758f489fd7458c7f593e1162e2de27f5cfeb1b1e4c7c7ad8d851fae51fc8348d151ca251946c28e511b1e4c7c7ad8d151fae51f40058bb11dee3cd46558d511cba448c8598d471e9132ae6c28e5117623cd47a18e8f00163bdc1fe8d8f263e3d6c7f5913b1fae51f474f916328664f8c23c93f728fe41a49f485b71f7a32ac7558c7b1ec642cc7058e611cbe36247a48f1109c237945928bb5224a3e9c7438503158a3f248fb8ef111e616ac85c8fb5238e3a4c8525465a4fe380c81794a11f7940be6c28e511b1e4c7c7ad8fd728fa357472e8f49205e363c7a48d85263e3d6c6a8947f28ca35747398ceb1a2a44ec7eb947d27c611e47988f370cf64fdc6a385351202352c89190850c82095c77b9193232e512c76991d11afa3a4405b8d931d1e148491e93391ffe3344830810f1e26193ca1e90a51de63aa439491f11e2940be85987f90bce3bdc7414f639b1e36143108f489e87363c98f8f5b1b0a3f5ca3e947f1e8641a27f5cb1720753d0e8588ffb1cba3d0a6becd851ca2363c98f8f5b1a2a3f5ca3e947f20d2002c3fc927f21623fec72e8d7d1f7936166c2817b0b6e363ca3f90691fd63d8c79c4d858b6e363ca3f90691fd64fa46c28eab18f640bc5bc93db22623ce2733cf3122763d4c6c48b3b1ccd40be2db8d8f28fe41a47f5902f22764f8c23c8d8f27ee3cc479b867b28fe3e4c95b8f1127d216dc8348d851d56388c9ed8c7b1ec605ec95c8bb51b1236c4a198f1f24ae44d4898940103be39f451f91bf246e4c7c7ad8c4126323d4c8108fbd1e92386c614916327c25264710913f1cd228945ee8d6526ee393c5168f05236e44148dc92ab11ee365444690850a82432c2748fa126e53c169f48c7b1b1e4fdc3678f05206e51ec5c6923c9ec74f6c70d8c41185216dc6c7947f20d236147558e2327d231ec710943327c611e47988f370cf63e4c78f9257226a36c478a8dc328022f545eb8f63255645da98cd3db1c3650cc9f184791e623cdc33d8f931e3e495c89a93e91b624c6426f817b218d36169ed93e91b0a31e479c514f9162403a957c9d71cb536166c7947f28ca361498f8f5b1aa24f8c23c8f3127ee4abc68a9499229e))) (q (q (ReplayFast.packedGroup 6 0x3bcc7258c80984f38dc08f80c7217d40ee62f8f3903063a5c6e14c3d9d4e44946a78c3c9adb3eac5e68e8d191e3c7c512932e987b13ac9d64fab9c3e31947c28bc31ace385c62f8f391bde2f5498e4e039c063eac7018c8f1e3e3af492a93af25aa31947c28bc31ace385c61e8c5f1e722d0460b9289023e344471b4fab979a31947c28bc31ace385c61e8c5f1e72060c7d58c651f0a2f0c6b38e171c3e317c79c8def17aa4c727d5ce8d1b86031c6888e369c07317c96884791e6247d46d38f131f0e37bc6328f851786359c62f8f391c363d5c5efcc551bce4c72612cc25251142f6729816921612f0e5e18bd521792f0e85e8dfd17ee3a345e18c5f25a211e47988f370cf64abc7898bdf1de5312e6478f1f270a4fba5efcc5f1e721dcc6418c7f17ba2f7a746cc8f1e3e495c89a8c5f25a211e47989024978742f45fb8c8f1e3e495c89a8c5f25a211e47988bc318963a325e1cbc31c063eac72690bd1bfa2fdc6458c8718ca3e146478f1f24ae44d462f92d108f23cc479c8b411ada3a8481d8c271cc235d47f78eaf1d560ab442a92391c6e4c446018de71b8a50048fa8f13255d4c466478f1f18be3ce45a0916d1dde4c42613cbc3191e3c7c85e93c122da317c6fe8f3916823a8481d9311189230946134d6d9c063eac72690b11ff6397c6b64e8d97aa4096a0092df2661309661292849b7340946dc4bc3a17a2f545bc4c4ba17a37f462f8f3903063a5c6258e37189a370a701cfef000a42f47018bd526f5380e0028f251c063eac72690bd18be4b4423c8f311e6e2f0c9578b791e263b84826913b1d1a00147d08e4d20764c92746cfed1903310c5e18dfd1bda317c79c86ef16824b4463f8c8117c239a45ee825b218643649818e73008a1b24944908524723cfc48c8e8c9adb24049d64e039c0642f45fb8c8f1e3e495c89a932f1bc23c046048a252801380e5ea90bc9f5742f462f92d108f23eac9e08e0318be0ddc91c805f1f563a3c85e8bf7191e3c7c92b913525a211e479c86ef18fe32046b690851b1237ac7a08f009adb42f489d8f831a162f548134e039c06378c6f28b791b1244ec8264e03991e3c7c62f92d108f24cbc7738deb1c054f065fb8c8f1e3e495c89a8c5f25a211e46018de71bd250046c492af22764f047894e03a87e3e0a7d5d0bd1f562f545bc4fab82d242f45fb8c8f1e3e34e46f18de122da3eac8264eeda1023fb2675d27f19d6419285ed0bd16f22f1c7768c8f1e3e495c6998c8f1c063c4c77690bd16f237bc6b69221207632c478f925718be4b4423c8f311e6e19ec79c8c55263a386470791a71de61a8c66490bd16f2317c96884791e6245a47a184df1ea533266648dc91b01332666491692276319462f92d108f23ce41858c8118fa002c3f48bb107fa4a54a108f351d1e42cc7f5890123be4eb46a992b524c23a44041909e9c073bb485e8b791bde317c79c92551eae469462a8e192639488662f8f39275e49547ab91a518aa386498e4cc9a17a2de46f78c5f1e723824728931d275e31547ab4d7f924a32d2a10d0bd22d244ec62f92d108f231947c28c8b190e38e47308e5d1cbe362475593ad1d5e240403d94211d1e3fec00291e31b4a43cc6bf8cc9244150865bc8c5f25a211e479894211ea607a4989509fa13e36226cdce610c9e42c26b6d0bd16f23bb46478f1f162e4cda85eceed1a722c5c85e5333a4aa3af477d4d39991e3c7c92b91a722e64cda992cd0d26494a567268bb11f423cd494a531198be4b4423c8f311e6e3fb4988542198be3ce41858c8118fa508285ecc8f1e3e33d492b9135217a45b460494011dda289499750bd991e3c7c776932f191e3c7c67a9257226a300c512940097bf2f7c85e5303991e3c7c92b9135225a524a93cc3fb21793eae747913b191e3c7c92b913518be4b4423c8f311e721bbc63f8c81181250040b081ed1ea61e545f08e8d21093bb68b4913b191e3c7c92b913518be4b4423c8f311e721bbc1858c7f190231f47768e8f00be0ddc3ab8169210a48e47a98d89213e3eac1b9840116f23c0467a8f4198121454a0084151e813bb67298c5f25a211e47988f370cf6323c78f8f391dda3af49f7934524aa315478993af185240ec321931d1c1e3bcc4a786a324f22ec46eb8e691fa53bb6776924f18be4c0c9d7940722d244ec96884791a72493c8b48c5f25a211e47989333248534e66c48d3904b20dbc65a53af98be4b4423c8f311e264ebc8fa4d399dda45a47298d39249e317c96884791e6238cc6b684df1ea535166a28d4323ad35b673083c1244a06ec6328f432162439c6ba91a31ad635b46cd91950a6a4eb27a1c7c30d6e4eb269cd1730b1634e2981d1730b16190c8098bb11bae34e67348fd29ddb394c62f92d108f23cc499c8f13275e376481d8eed195e32c48cd87e923fa3602776d3391e263bb482c8cb4a3fb0b8c8fe53af9852317c79c8e1f1c264c7282ccd8104b60dbc837503598be3ce43b98c8318fe308481a4eeda076394c62f92d108f23cc479b867b18ca0b8c689906517623e848458f351dda30a46478f1f18be3ce4707931d18aa45b482c8fee9ddb3bcc94a8eed1cba4ebc53d91569ddb2ec479a903b1a3235dc9d68d391dd941667078c5f1e721dcc6418c7f153223dc82c53af9c72397c41593ad1a8a369294acc6521623fec72e813522ad) (ReplayFast.packedGroup 6 0x358c75953c59b1e26ec9e254119ea63e0a834d41120d1503ea0790689f633ce47d8936d09fe365a7d8c7631f6216dc9828f70a7d73ce49f551efa3de41a2a56cf39295950bea179068a97f52fc8344fa3a0d23ce47d150799e7241e2821cf3920854fb69f69068a8cf3ce4a335417a82e41a2a3bcf3928ed3e1679c944ca7b34f648344ce999d241a2a14d42920d1517679c945c9d673ce47594f919f2241a2755ceab20d145e679c9178a46b3ce491a4c619e7231828e5cf392395324679c8c90a2fb3ce48be4f1b9e723c6a5fdcf3917f54aee79c92baa2f73ce48bd517f9e7245fa7d9cf391f6546ee79c91baa5d34ba48344f299e723ca2a1fd43f202d2f6e04c8bdaa53f258c94f51039c924c929fdc6cf1c464fea80ad4bd0a9a248c80a525fa4be448a764d3651e3e4b52975d06925d63b247c491389aff2de492a8ebd1afe46928e1cfef1b1e13fc5f88def178a45c424e884f047a19548168f5f0852470c0be9102a63b3ce49b650699e721f4c8344c65a88e468a8aed15d1e733ce45bc8c65263a3e145e18d67191e3c7c9658f3916f22f1c6328f851786359c6478f1f24ae34e46328f851e722de45e18d671c362f7ca038f131dc23e0c6588caf28fe309c9d78e37262e345462f92d108f23cc479b867b24f240a4423800b0fd22ec477b919b2116375c7f793ad298a4c7c43c8f529a73386c5ef8d32a59732d49a28e1b17bd3ce66328f851786359c6478f1f24ae317c79c828319ea4b2c69c8e8d18fe323c78f8cf51a723a3496593af1c6e22c45fb8c83184e4ebc71b8d1528fe319498b836b187a3e145e18d671c3640ec6208fee98ff48e463f836b190639cc93c94bb1c3a028c7f98de11a6531fe9578f131dc23e0c62f92d108f23cc49d68c7f1ea54eb6a3f8c65184e4ebc71b93171a2a13dc61e887d13064eb2641cc65191e3c7c67a8d391d1a51fc61393af1c6e4c5c68a8fa1278e41948148c83266d34e66328f85191e3c7c67a8bc31ace495c69c90d32596317c96884791e6231f4a3f8c65184e4ebc71b931721a64b2c62f92d108f23cc4a3d84df1ea531f691c8c7d28fe319461393af1c6e4c5c93c8d1520522ec46eb8e4f22763e145e18d6718be4b4423c8f311e720c2c1d38fc319ca490a63ecc7f1ea534e669c8e1d17be34ca63fcc651f0a2f0c6b38e1b18be3ce42058c7f18fa21e43898fdea75f309c6328f851786359c62f92d108f23cc46478f1f1e72060c9d78f4b2956322c6438e69275e3d2c6458c272956344c5fb8caf19622de4701902900161fa45d890012336375c807858b1fa627cc7ea4c8799ea386c62680c71b863a348698e0309be51ec7a94e03962e31947c28bc31ace323c78f92571c0636ca645cc2718ca3e146458c87094e4f5aa55d31d18ca3e145e18d67191e3c7c65a92cb16f2386c5ef934497ef4c746138c8f1e3e078c4919492a7af16849eb52cba5964c746478f1f19ba524a965cc5f25a211e47988f370cf64c7465a93cf191e3c7c92b913525954ebe6328f851786505c6328f851786359c62f8f39081631fc63e8e1b018e42fa701ce1b17bd52ee98e8c27191e3c7c92b9279234e32d46d7c15d266d49e698e8c27191e3c7c32182e329254c766478f1f263a33d41b7825b1d19434e5e88eeb29be434a5efcdef18be2f7c79c4c83a55e3c4c6328f851786359c70e8c2718be4b4423c8f311e6e19ec79c8773190631fc7248ef3131e49e298ec36f16f1309e62f92d108f23cc461391f51b4e3c4c7c38bd518ca3e145e18d671c36317c96884791e62309c8fa8f1324aa369c7c38def1e724c7462a8dae984f31947c28bc31ace323c78f8c5f1e722d0470b8c272976380c6218fee9c07309c75e925518ca3e145e18d671c2e380c81d93af17ee2f547464e039c06309ca558f4b1a163e0c6328f851786359c70b8e1f191e3c7c92b8c5f25a211e47988f3916820a0c9e08c271d7a495462f92d108f23cc46328f8525be2f0c6b38e17191e3c7c92b91351e72060c7958c271a163e0c6328f851786359c62f92d108f23cc499e8e03184e52ac7a58d0b1f0631947c28bc31ace385c62f92d108f23ce45a08e8112562cec7d58c4b191e3c7c60b92d498974a247508c3d0c8228846258f6716f206748628deb06b2399c9d6533d90f23d4a795d3af1b862fdc79553c1a34e4f0498e8def16f233d46258e8d0c824cf47f984a525123d4c7508b3b187952ee71b811f18a24a2496a8c171f554cf66478f1f26794f066478f1f1bc24b527d5cc271d7a4ebc92a54ab98ca3e145e18d671c2e323c78f8c5f1e722d0429394ab18863fbaa55d4ab2511309e6138c431fdd309e6328f851786359c70b8c5f1e72102c63f8c7d184e3eac9278c8b190e31947c28c8f1e3e4f04a5d8f4b25ce31947c28bc31ace385c5e68fab1d1a3e1c81d8d6d204e493c6478f1f29724c0c4588e731e26380c6328f851786359c62f92d108f23cc479b867b191e3c7c79c8183187a0dac79293af1b8637b460b88791e023d4c81a892b074e3bcc72590c2a78331947c28bc31ace385c62f8f3916824a246328f851786359c2938f4b1d4235b47d5902722763e1c7898bcd1d1a385c7018c5f25a211e47988f370cf6323c78f8f391682060c94193c113e23fba9e0cf01275e370c9e08e9710f209947a98b3b187a0dac7928fef1eca)) (q (ReplayFast.packedGroup 6 0x355c3bf90f2a847358c6af897b284543968728d3108f23cc49218f831a16137c81353f99ac6357c35987bf1f3543466ab8d59073e18ec8684edb98ee4ab28adce2527554e7e6b18d5f23394396872939f22b634c423c8f83227636246af8d631db64fe49f68e531d0245744dd8d571aaa38cc0b48d2d1d8e41ac75080ad28594e7e6858ee1273d3b1e6af85e71d8e465c9368f7ea1cb137c5bc4d2d9ca6355c6aa8d591a5a05a487387f90bce485c7638e5921c94fe66af8d6322ba35c49d5515ba756357c6b1915d0e7651c276dcd5f1ac6457476d837727da35c49d54edb9abe358c8ae8edb27da35c49d550259e6e19ec7c98f1f24ae44d45bc8cf52049369e69884791e6247d46d38f131f0d47de89694929db7137c5bc8d3108f23cc47298edb09be2de469884791e6247dc6898d1722b64d642f3886d27f23ae48159100a3ef1b2472984df16f2456c3fc80051e4a39a46444edb9db61fe400293e926f63cdc33d8f931e3e191ca494edb9a6211e47988d5f1ac645744dd8d571aaa439c8358e97015a3a843c8935918ea21b4815905118a63b6c65a8fed1a1544068fa8f129913322466990c2a2b7394c6ab8d5522b641aaa16d39326b132268008e2f199b332c666910ca2b7357c6b1915d13763a844b0935918ea21b49fc9051188e3fbaa34cd571aaa51a29dfca23277d51a6a69879128d22ec29fcc1432755417e0028f250ff2288c9f48e0f8b163f4a815cd5f1ac645744dd8c7518a250548288ca3284708bc7cd51ef9abe358c9f6942323dd520e2c58fd314ea38c67729267a4ce38c49338d0f1cda2de469884791e623cdc33d8f931e3e495c5e38fef1b1e2d040c18f13263e50447708ef323ea39a45eb8e97188210743d78f831c3e3d94a0e9367248639cca238ea101f63e340098dd71efa34cc60d91c3187e31d4a4193589c63501c92a8d0f16f234c423c8f311e6e3fbc6c78e311d7a2de45f78d0f1a6211e479884b71fde363c27f8183162e3c548d28e97083a39a45eb858b04b240ac12c858b16f23fbc6c7818317ae39a478a841d1d2e383c6208c551a1e39b469884791e622d047b2941d26ce306ca239167248a3dbc8e18c3f193231d4731905ea057405c89d92431ea6459ca238b19205630fc684849d24d6443474386ab1f323b349fc9358a05734c423c8fef1b1e13fc8158c79275540ae24e926b0d56417a718cdb51f063fb49219081162e137ca2391a51ea6162c8b353f982821b6c9fc505fa6b2417c7cc526796f234c423c8f311e6e19ec7c98f1f24ae3fbc6c78b4119b6499c789931f28223b8477991f5162e3a5c6c08f831eca50749b38e31234e490c73994471d4230fc63a8f7d26b225a46888b3b205538c669884791e623cdc33d8f931e3e3fbc6c78b410306336c789931f1dc23bcc8fa8bd70f5e31046c0836f083a3e0c70f8f65283a4d9c9a292431836470a933ccdb24aa3af46c051d79f263c7c92b8cdb162e3e5293acd5f1aa6487a8ceca8b171a3e6a855d1d1200212dc8559329233a49d46b1921f24c2217c0918f7323ae499a8cecfef0282418c8eb89e3233a4fe42428e30a8233cdc33d8f13263e3b8420e9410a067402c7f78d8f158212dc809800b20023f545d88dd720964b8c4f98e871d1e39b45bc8bc7178a3a4c6098e711cf63cec854900b20262ec46eb904b25d61d5c7ea84b70016400497189f31e76211c7f78d8f15823434321910d1a123a1c747858b206639b479a920924363e841fe8c131c9e39c473d8ea11b42456c6028c89191a50b48349101161a154c6e591f71d3642da8adcea1037e44e425b915aa15342a49a98dad29ce44028add2d11f12503c0f486211a8a456a6d6d0a91836428a97acf3b1d422e346d0931ca23b44ec7988d89267e490c71391329b47002c99691429f373abc75551d79fde0f5435891d69cc7343c8b988470b1639cc5f88d8f09fe3a845eb92a324d630fc63c8e631b1e13fc9518ea11a1e211c5a08f9b1aba357c6d183771fce4e0a6d1cd0f108e363c27f904b12d240048078c3b1d0e127463a91a11e2234ac91f4f9b9d564e0c7598d551aae358c9ac8eaf1876506c0098f911e6a394c1bb906a9cc748f4a23924d1cc634ec69f93f723423acc6ae8fe71ca6520c27b8f9b1ca634fc69d9191256a390c9ee8a4d1b453e6e0dd84cf0c8225cc2f3904b298a448c859805f1f35368e0028f251b45520ea418f8ca4d749ac24e52a398ea27e424e4fe79b1e2d0478d8f2928363aba731cea11b1e2d0491e9447249a4fdc78d8eb31aba354c7318eaf283625ec79491a11ca617047f392611c8e2d5c95181691ffd4f2e8b98c1b054639cc6f78bf11b1e387c62184ff1682324c6428c7b22e204ec9e591811d42008c11790f71e7648f4a238479223a106492693f71e3646847578d0f22e6162c17992f527ee3ca46d681691965447663d92f124d7195442750f79a1e211c2c590f7187622c45dc80132002465c6eb866320960ddc13293ed24d6153488e50f79eb64d6478d8f291d5e0ddc034854d21ed45fe92a8ebd1f0e2fc46c7917f1eae379c3679164a2ff501c7b292551d7a3e1c6f78d8f1c3e310c5e692fb168242046f394311c264a24848917f1f6645ec8be92bf056245d48758e2518c143ae82b90eb13f231a49e24f779e764bac7bb931ca60b3cdc33d536d9aba) (ReplayFast.packedGroup 6 0x2fbc6af8d6322ba2d0484082a327b23b2c8b2928701c204b47cd534d9abe358c9fe93ed1c1e495475e8efb21ca34c423c8f31269a1d5c0b483771ede3d4ca238d8926724a2c9d29016a69b357c6b193fd27da394c70792551d7a3bec87380051e4a43642c59338a1cf357c6b193fd27da394c87c93591aae355487380ad20d53dfe6af8d6327fa4fb47298e0f24aa3af477d90f926b2439469884791e62355c6aa8f831ea61d5c0ce843921ce00147928f7f1a6211e47988f371c1e357c6b193fd27da43947c18f530eae495475e8efb033a355c6aa8e5321f24d6421c90e7000a3c948f78fed227638cc99c8d8920be4a2ca234f7fa1b2162c99c53fda7fa3dfa8f7d2551d7a3beca3a8bea9eff386c74f90e51a6211e47988d5f1ac645745a081831efe3d4c8f78e0f21ca34c423c8f31269a3a3c70d8f7f1ea63e0c92a8ebd1df63e1c6af8d6322ba060c7279475294e36d478a8ecb26824eaa8f7d01723de3124816901f01863fba6acd34127553dfe7bf8e0f24aa3af477d819d269a3a3c7c38d5f1ac64574a3a8beb1c364eac71293411ab2400a7bfce9f1c1e495475e8f871a6211e47988d5f1ac645745a081831fde31049d5902d2682030c9218f7f202d3566707947521f24d6468a934d1d1e495475e8efb1abe358c8ae840b1a62355c6ac83c114ea3b3c7a290291d4242fc39a908516a22434866534d9abe358c8ae840b269a511c9cf915b1c3643b25f5cfd30b164ce29a6ce0f24aa3af477d93ab269a43e49ac8e0f24aa3af47c393390b162fac1b78cb4a69b38949a68e9f1c1e439469884791e62357c6b1915d08163dbc7a98f8321a6363470790e51a6211e47988f5321a64d3499c90d110b23c946ad4d8da10a363470792551d7a3e1c7128d5f1ac645743a58eaf1d5631dc5eb92ac9b1b36347ef91ef1c12384480b8db528ea529a9a6ce0f24aa3af47c390e51a6211e46af8d6322ba24ac9a683b91ede389c84293f90e964eac75782131db63aaa9fccd5f1ac645742058e1b1fbd43e670792551d7a3e1c6af8d6322ba34c423c90f927da4fe465c8d5f1ac643e49f68eb91c1e495475e8f8722ba520c7658fa31abe358c8ae89bb185e31c49d54fa39d5e3aaca1394069973511c65c93aaa7f3383c9fc9338a907357c6b1915d2756106496453f99abe358c87c93ed27f23ae470792551d7a45744dd90692906511c7d194831c1e495475e91731abe358c87c8e9b20960f0453a8ecf244e3ad48fe8e309f4732d47d193951d9547f672791fca907383c92a8ebd22e6288ca418e0f24aa3af41b78f86a90732d4423949f29054e566298c75272943e670792551d7a43e46658cd31a6211e47988d5f1ac633a4763942d2485334ea239059233f288c70792551d7a45cc72988472906344ca344ccb9c1e4ce287cd0e51a6211e4798875706ee3d4ca238ec79abe358c6748e0f21a63e0c75c915d0306355ca168ecb1e2a3b1c6da9017079e1dfca3a908c9d73383c92a8ebd1f0e43946af8d6322ba0c2c69884792756283c9f68eb91d1e1d5c0b483771ede511c6c4911121f13ae66af8d632756283c9f68e531d2e383c6ab8d5521ce00142f38f251d724ce46adce0f24aa3af47c3904b06de32d287cd0e51a6211e47988757248943c67298e0f1aae355487380050bce3c9475c904b2671383e7078feea85b313463a8d5f1ac645744dd86ab285a41429fec35b2755383e8728d3108f23cc47898ee11f063d4c79b867b1ac6357c6ab8d551cd2383c69884791e623cdc33d8e7727fa43c477a83cf0c02402c87c8d191c96356c6aa82e31bba522c6658d010fd23b3c8cf8cd3228d43e669884791e623cdc33d8f931e3e4fbc82c50f1a7fa439469884791e623b847c18f5323ea355c6af8d63188239d48ae81831c2640b487893ed0eae35547258e9721ce001479291e30ff240040fd8d3108f23cc479b867b1f263c7c5a0834b079e18040c08ee521f24fbc66a91eb1b02332c6448f0b1ce613dca174e0fa63e3bcc74b90f127da394c3ab90e70ff2001479a90011e4a383c8a280051e4a1fe480081fb1abe358c8ae8b4126ce50747b29423288e39cc9ac905f01f6476468b910ea28b47d468982e319123334658904b2289383e0028d3108f23cc479b867b1de63e4c78f8d5f1ac645745a090591c1e47d4a0e944720be40f2707cf2527de190c70793c6a85b150c9d55059a0b232d2a17d42f26b14ff66208ee11f06357c6b1915d03064ff47258c4121ca34c423c8f311dc23e0c7a98d571aaa1d5ca168e4b1ab6355c3fc80050bce40048f18f251b4a34b487993e919aa4664a5c94e51a260b8c66654e59a6211e47988f370cf63e4c78f93ef1b0152e69f48d3108f23cc479b867b1f263c7c9f78e791882357c6b1915d168247d470992830e6639cca5c8c89196950b683590e71d423a5c76391f529ca50b29fed3ed1c364eac1ad8dc327fa50b27bfd1ef203d4ff6712835b21ca34c423c8f311ea644ec6af8d6322ba35546ac947126824f446c4937b1cfa38cc51693fca9cb355c6aa90e720d602b49ac8c7529c950b669884791e623b849218f829d8f31046af8d6322ba2d040c18e13250a030c81654e59abe358c8ae89bb1aae355474f906b21ce3a843c894291d2e511ca729358a517357c6b1915d24aa3d5c75e82a31f0e2fbc9454d2d9ab6))))) (q (q (q (ReplayFast.packedGroup 6 0x369c8268f831bde3e6c70f92f91fde310ca0e8e13200a04b409d93f11bce2fbc84082a31b8a45c48b29289193e41e48be926317f631b48ba5005a8d240127cdcee5209a434c7c190171fde3e6c9348e69243650a4698942d22ba057464d800b2002343c47c910d17ea34245d88dd721163e843f493d911623a1c7388e4f1faa531482593a5226e3a4c6da8e8f1dc2363c6d0920d1e2a3c4c7598bd71d2e3d5c9788fcf1b5a31926c7c84711f23fbc7278b79196232bc6c781831a2a419400587e91762400477b92172116375c971910d09ee34248cd858b1f2e4e94a628e331b6a396c78a8e9709be4f847e7925d1d0649149c48f32a4372c5c7734f9ba852457482690171fde346477290d311f23e0c5e38bc51a1e39b47cd8e8724d2304c0ae8c9b00161fa45d883fd1f42400490d92091e6a48448268f8324d23b940ae90d319362ec4845800b243a485476781bf1f3623e468783cf08ae3924877914d1af6390467c80f50d223bec5e74e41a09a434c9348f831dca057464d800b200223e46878e69221948466da8b171e2a39a47738e97221a527c97b8e4f1faa162c7cb93a51a123a3c74992111d4238cc720858b1b4242ac8598d571af64d8a855d0ab0e8e31948ce93eca423484436188e91b9548469088b8521524c526eec8471bb9474e8e9932920c649da873cd190eae1f742c590131f5a527c7ea8f9700161fa41fe8b6b12ce42aa77dcd49153649da7cdcee5209a434c7c1926927b3343c0ae8c9b001640047348f8c9937404c58b8ee69dcb4134a6f836f196941365bc904c97a348f4713cd311e524fda7dfcdaf1f7e3e9c71392e89a8f301496a5027941e4b427cecf4f25a14f366f593cca97b3434a5e511798623c6a952cd3d1a7e34ec5f492a50106445a797cd3128ee49fa618d36d1d5d3246648915ea9133154a4454479b4e3564a2381431f1e382c0fa9073179a1aac63c8c3117e24144a008ea11aee3a3c7974d97a85a365a6cfd38327ee367c9c193f71d1e20441bb8f9d1f06342c7738b17204d367e69887f91a82367c15691549b3f34c46cf8b790ff235047fd89011a8e2f4469887f91e6e45547988be51dca11e25e8c67b17a21fe47fd89010e76326a5e8d15519362f942a18f5b1dd634446a88fdb224611e43208f311ea62f426d2c9011b4937b672e82ad21613b96775913899372de4999931f1fdd367e64d8d9ea4cf2fc420c884e99371fe46a084df21063d4c33d8f3108f244e4a078f93180a2f9478f8b1726a9367e7c18d310ff2350458b915517ca3b9a7cecf9d1b3e106464d84df1ea5367e6cf84792272526c77e8bb51dd9367e6d3913b1e6236247a9873b28e13e767ce8d9f1936490a7ceceeb1fb611e479892429dd74e0451292d29ddb3cc477e8eed08f237949c0913897a32f44775919899373bf46f58eed9b5e3cc477e84791c5a44e462b8fa6a987102c6d34d599376369a8aecac11b4d358e3778da69b5f0c2c6d3542d89fe369aa23c0ff1b4d51a65a08da6a6b31dcc6d354298306369a6aac2831b4d357e5fd8e06a04b469c82c4da79b1e3fba7c3ce510d2a4192707d40f25a14dce38a93729a6334c423c8f311e6e19ec7c98f1f24ae383c7c38da7196a40948d34da79b4e357c74f8d5528524d647509469288e383c69884791e624094a168ee724863e0a6aad0251b4e344c6af8e511c1e34c423c8f311e6e19ec7c98f1f1aae35549978ee71b5e3e0c8328bb11e6a42cc835856709be3d4aa34cda71abe39447c38e0f1a6211e47988f370cf63e4c78f9257204a4cbc8d38ee71b5e32d47c18d1328d2158426f8f529abf357c6b193ed204a383c7738f831a6211e47988f370cf63e4c78f932f2486357c6b18d5922b936be7c38e0f1a6211e47988f370cf63e4c78f9257234e32d46d78da6a04b2c5c51290249b4f39a47c38e0f1a6211e47988f370cf63e4c78f92571fde369ca6192431dda511c64d91a5265e469c65a84df1a1e3d4c07d8f9d17fe3d642ab91731f1a3b949334f9d9c1e34c423c8f311e6e19ec7c98f1f24ae3e746994c9b99362c5c5bc54c39bda530a64dcd3108f23cc479b867b1f263c7c843916d17e6326a776cda71fde383c69884791e623cdc33d8f931e3e3bb49ec93549b4f34c423c8f311b4e383c79b8fed162e3b9a64dcde11abe358c8ae8b4119353b9677287f099372b6470a8c43193642447cd4ded9c1e357c6b1915d16823e0c80b946d1a163b9c56c8e151886493c6f0909117de326c7cd4eed9c1e34c423c8f311e6e19ec7c98f1f1abe358c8ae8bdb265e3bb477353d99abe358c8ae8b4127b24f0aa61cf831dc2530a9a6c7091ead3e1e7078d3108f23cc479b867b1f263c7c1b7932f1016409669884791e624092707ce691c1e495475e8f871a6211e46af8d6322ba4d346f68e332672501c77d8cb521ce383c92a8ebd1df632d47c3934d280e2fbc7198d5f1ac64ff49f690e51a6211e48ae875706ee3dbca238ca71b11439e873800520be3c94a2391ef258231047f752c1a582529ca1f4efb9c1e4d3499c8e331abe358c9fe93ed21ca34c423c8f311df6357c6b193fd27da43e49ac8757087243c277dcf6f1ea6362477d928b288e0ddc8cf4efb9c1e4ce412c92551d7a3bec87c93591efe357c6b193fd27da394c6ab8d55202e50a476b8bb11b223cd474b90b2a94f) (q (ReplayFast.packedGroup 6 0x3cd42b0906a9cef50a46ac854318c6313461f8ecb24d63c545bc93331e263b8473b8c931ad635bc83b867b1f264c7c78f92cf1fb644e49c491170f6a30bc23b92eb1b7e393448085bd12f63cec7f693251dea002c5d893e92116481479a90ef20d62f9494f4e77a85235646d3926b1d96150c6268c291d3630fc7078e7717c63564a148da7187e39dc2a18ecb1e2a49ac6268ea30b661ec45218dbf05a20d448168dff1c363864a4292ad1ac646049d38929220d358e6b18e0f192a4db498e8f4918b2316c602949b1dd64b4c967938715fa1ed49538f3117ba2f848e28f1e9d473564a148da71ac6383c64a8c3f1cee150c7658f1524d63134783905105a20d4421a89e9205a4db498e8e19290a3d2462c8c5b180a526c77592d3259e4e1c57e87b51e622f745f0825b1e3e47149534be39e762f8c6d3942918c6383c78a8c2919fe30fc7048df91c3638645f392eb065a3a8c2ac8e6904b6442c698832d18c64d946e88f9326e619ec0058bb12106487c79a85612949442e78f92cf265e3f6c1bb93bf2712442c9494ea396f24cc4837806b1d4638bc6008da31d912f8e8168dc3047a0b44969906f273636fc98e8be3186a325c7bc8ea2a52725a43fc90c31c8a35da883d107245a4a4a883cbe316a6441a8e2d365238a4b948469291008a3cfc79e4ee797ae2fc46cb4e77a852356462685431c26370c8168ecb24d60b449698dbf045e4c72a6fcda70eae05a4841922fa96a3bf28f5c7f9000a48548f18ccf1daa47aa744c54325a14fee6988da71d3e3f9c9b6802327f5456669882f322b13d7e6988d5126c549ae6d38c711d96311c6f7854317ae4ab45e98c6d9bfe38046364ca39ab241446518f06a25736bca168deb17e22f147168bb518f21574888884f225649ac5428f5f245e3a2273ccdaf1bfe37f47d350d3925648f2826cd4b21893e6e69886b70f8634da772d13b193d3d966ac8d311d42425c7ad91a11f0a48f264fcfef193e3e0c7b29469285250b49ac8ee51f3641348698f831c26327c73c8c43250a3a849418e73200a236c47c94df1a1e39dc54c8f15162e3a5c7348bd317ae137c77392f9209e3a1c458866709ee48f479d8f6f08f23e64798924525e2445c65094111b2a308478e8fcca5f351a4a14904d1f06137c5eb92f91f36327464f8e791dca434c7098c432506401494294df1c3e39b48d091391dc211e47898f3124d2501c76f8c1b197e4914695923523853d966da83c324d148d663c8f10993f51a4a148da71a623b947cd904d21a63e0c70988f91bde387c68792f9193e33e467d8c2b246a3fbc621941d1eca4d9c3dd8e731d423c5464e8b171cd22f4c74b8ee7221a45c4009821719323cd479391231eb64684759936d247a3f9c72983771bd94d0e6d38e1f18a24d0a91acfef209a3e0c6da8ee51f36434c7098c9f19f24be491a935f28da39cc47c8d0f1b6e4fc456c8ee7108e41fc8865235a8d2310c7099289246a4a0a9afc2a327e1327e7cd8c9f1fde3d947398ee51f06434c7f78f9b193e4d7c42390d31fde39d42c592689ceb50a46988e751dca3e6c8268fa51e3e434c7c18dc5193e321491e90f711f2343c97c8df31a563c4464e8ddb1eb63ca41bb8fd312d248545e78d490d2137ce6e28c85247a3b9482690d31f363e9478f8f83193e43dc65f535f9eca4d7c7708f12997f3e6c97c8c9d247d331e82f90b0993b51a49b3822f12f6327273ad42928d250b47728f9b209a3e9478f90d31f06371464f8c85247a4be489c84791e6239dca6f8e1f1a1e39b473a8b85198e32fc6248b17205a2f4c5eb84df1dce3a5c9df91671ede3fbc7b293671be648f47f78d0f22ce39dc3f88bb90026375c7e98265290234c4a1491911cda3f849228e5b24ba30fc8e18c1b2822501a6f9d00f1d0e09fc922926925e23e6478ed4111cc6306c7ab54819c7a520287bd42911f239b445890f71cea32fc6248b17205a3b9c74b93bf1fde51a4687936713c63a8482750f7a8d234c4a1488b111f2343c7f793671d4243dc3f882171e3a3c9c34884eb1fc2353c7538e971e2943de8078b171dcd32167f790d3190a2e147c44c85a8d250a464f8f9b26ce3a847b28e731dca434c64291a111f23c5474b8e69183a13ac7c44c1d9a1e1a4478e87f104ae307488651179a62445a642d4691a623fbc9b3822f12f6445e88b93f6993b50a478a854318c245ea64fcfef209a3e0c6e28f9b25f251b46d39429188637bc5e38e1f025a030c09d93f11bce2fbc8b8902d18ce327c64e9175257e45e264fcc6718c245eaa36cf831dc23c4c7ab9469285a41347c18ee11e263e6c62192831ce64a147508db51dca434c47c94df1c3e343c97c946d1bce2fbc56c8c1b26be211c83f910f1d0e327c6d3942d1b5e211c68788f920fe443c7438e4b1d4237bc70f8c93190a08bc0118c9721ee45d45eb84df1e7637cc97890fd08f24f9c8018f311b123f149228a751f85327e64f897b212a3b7c27b91a0a12b425423c8f3109be3dbc9228bd71cc612747cc8c7904fe48e284acd3122723f6c79d8eb31aba46847f388b11ca60ddc84a5241a3961f0485a4c6d9b4e50a46368c692481327ea148da71bde45ec8be8bfb22ea327c8168c61047a31b48b84c9f98d2318291acda70276310c6f78e1f27e22fbc8b88de7025a32648be8bfb22ea31b491a4dc5a8d2) (ReplayFast.packedGroup 6 0x3cd45ee922ea737344c7368d351d024e6c69a93a7192a354c9c3924f26623254a4d93351a2639b47288f8f1e764b944368c7517623cd49688fd703ea511c6cb52e5a0ca0584972539b9d964a9c7ed913927363944a3b928f1e76078ca698bb11e6a4b44a4b922f17bb39844088d76a51f428c2d992c518e24b42962cc47212635bc60fc435222d4e6e7658c4721464bac9688c7124b616cca0b8d6ea4b73f6c78d91391d96311c8518df124b631c4a5a8c2f222e3abc3df946f1b7e0d449cd8c1f258a10849474d6b8b6635aa953d0770cf63e4c78f84df259d42969c38e5118ae31646898e6d20ca2fe473992e51e762b842d990a4a70f1c5434a90689aa74bac6b892d09ad71c4ca0b8d6a9f1f39448518bf917623e8479a8f8f0fd2354c9508c5b25a13e3e8ab92d11fae3e3c85d86211c163bf4408906a98b742ec77e4c9590da31d48519139192a428c6b192d0992b445c82a8feea74f34d4851886d17e2178482292f12271358e7148f8ea5e331d47f78c4720aa35bc88b942d25e13a8e6588caf25d651dc8fe87e92066466aa26d33316f24bec7ed9255289a4bac75191a51c9e358c98b8d3524b64b426b1d44d25d6343492a8ebd26662de499c9407096e06fc93f800b1f42400475191a51faa3a4c734874f274a527c65a8e8f25c6377474392f71a124aba751d33301ba2de2a26ce9f24aa3af49998b790e9e037465a91a520664ce2851c14325a1510e841867aa5eb132c7eb53dd90aa237c707525998163f6c8218eee9a9f00141218e5f0b82353c9ee92589f0f39840b48d771fad4ed634a93b51f0d390e1b78b78a3474c5c0d780a520d23f6a68cc41927a141be0d780a5253d522670f8fed291138be5bc806b20de38ba71ad2eb1fce008c9b64d3ba4ae469ca2a8ad925a92f666388ecb188e37bc9648a0f17b236fc1a891709ef32a840f18d7ea18337c4620835b1c3635545f392ad1ef2430269fce25141e1efc8764e3b9c76327a69ecd311a7a34fc69d8e351a32394468690650fd22ec47d092091e6a42cc85888e32346394469d8d3f1a1a41945d88f35216234f43f481691c85468e95291a31fd64acc3398e42a72b35649ca52af993e369c71992af24aa3af499892fb15820c2c88e84791e764bd479d8ac128862c6498e90a31d42368297ad2431dfa0dcc97a90a2a8bf327c6d7911ca54750b49514fe79a623f9aa0acd592829458e8b18da6984b51a4612501fa8d2407a8e1d42923852f6e5ed8da6985f35646175367a8d24d9a79ccd311e725134a2f4d359a6234d266cccd91b4d2f8e6d791329ef33de46d3546fa8de369a6ddd46928353bbea348eee99ff42046d3534fa69e369a5f3cbe71b4d4fae69893eaa81350246d351119b5e4442a01cdaf28054f469e88da6a6834d046d350bba8e2369a92dd25b1b4d531ea638da69ae335c46d352c9a592369aa74cd5929d152d6a5a8da69bb750a46ed53c3a8d24f0a9acd359217552b669894ac9f1f3e3c6d353179a624c5a78ad4291e29532ea3494caa81b3564a0653939ab24e4aa0ed46928393d368ae8f4ca08734c48215485a90a369a9dbd42d276d313e6278da6a1273564a2254679a62519aa3bcd3128ed3e166988f84a84f509c6d35405a80a369a87ecdaf21f94106a34945aa6f34de46d34ee5a886369a9efd3df1b4d50c6a188da6a6c734c49b1545d9a625172a2ad46928a9502ea058da69d6734c475952ada55a369a8b2d1651b4d3db67b68ee49ee336247724ea5a8d23a92848d46921214e269218c9ea113422464f4d699a6235a28aacd3122a9455e6989156a53f34c48d151519a62454290fcd31243d34de6988d369f333e6477254c39ea6327a78dcd311e35419ea619066a64750b49915175a2ea369a8c0d1811b4d45c68b88da69ae734c4794533fa67e327a6ccd4691b3140366ac900ca093356482450559ab24152816d42920594116a1690449aab50a46e15289a8d24a22943d469250d43b6a6190eca50b51a49425283a8d24a0a96cd42d25b142fea6190be9f4f36bc7d350a79aaa429a852d15d214935ae8ae90a2a12f356484b4d6f9ab24142902d42d093936fe6ac8dbe9e0f35647834f239a623ce4791896ca4d749ac9684e779cee4b42a3ed47d1a623564a1692051e763fbc6a892d11a6a311c6b78d6b1ae6324c6ae8c3f253e1aac9c494451cfa31ac5da8eaf20a23dc4a0b88e518ae3174a4d92cf1dd6410477e8f1f1ce2394c719816926ca4b94849529f9a6235449688e771a694dae6a3936aa7133564a168fef0d5651147578f7118ae317496c52059aa651f66988da71fde35449688d35188e37c461f8e891cee2f5c9568bf118d9499ea168c5d18ae499a917cc9f1b4e490c91790889faf3f5c96850539ab2311c23b897b1b7d354e69894291fde354469a8c47192630fc7448d531c26370c82992d328f9354e69894291b4e3fbc6a892d11a6a3a2478a8e77188e35bc6b58d531b9e4b4c9678f491b863c7c6ff8e1b1f1e48149754d539a623564a148fef1aa2354c9688d351d123c5473b8b79188e35bc6b58c93187e3f6c89c8fa92712445c6178ca325d63a1c0e292051e3e495c67a929f16f24fa48008d0919fe4fbca499331144a4cbc73493bf1b754a7e89a87f917ca4cbc5129401180630248b65205a6ca37447c98e49264a240433d8bb12106))) (q (q (ReplayFast.packedGroup 6 0x4ccc5bc8e7325f644e47ed8e6917ae4f2c7138e5128ee41940059001292f39cca5a8d1326663e347438b7917e2481460d9406a29f3a1c7489204a7974b249684c1f8b7a307aa5ad255296a46949998b1716f13d5e04c8f56a96b4beca5a8f3108f244e47ed933316f24f2c8a78f3b1f124b44a4b8847221e4e449998b7908322fc497d8f3108f244e474b917f1c4e132c8d086ab25e14e467f793411c4e394c9c88c790d56150c9625391a3424fac8958efd1c6639840b493912179525e99992551d7a390c65a50d791f2343c886514fa4aa3af48a78cb526660dbc5bc514fa7964beca5a8f3108f244e48a791a125a2435c999884716f22fc497d91391fb6525c20c92c91c4e394c1bb9467252640048078e8725e23a5c99c8d690782412a807d3331a1e403a8a7d33327964beca5a8f3108f244e47ed8b791a2e5174458914f042e3c9ca4a949727a23efaa4ad4b51e624b4423c53d188323a5c26593d11c4a389a7dfc4eb22494f2e9e590892666137c5bc4bfd9ffe512a9e5d2551d7a4ccc9e58e4319692f3e2c58a23096e2f3c5fe4d69a44a35045f28d68a7974ccc5bc94b51e6211e496892551fae4f2c58b91a4a1273a1c27b90932341398e63c8e290ea24602888cf3108f23a3c2b0864f2221500e35b84f727d613ac89253cba6664bec798847922724ce4a038c5527964ccc99c858b0a5a09643418d0f2652459c53a9402a797162c29682590d062de4687932922ce1fc453a8f3b1f1a412c27b87572342389c4f48bd8a21f096499c4cfd9bce4f7a9e6ce2706564f32889d11319fa443aa01d33324aa3af47988479280e390c65a86831e764ce497d913916f22f6c8d2858b1fa628b43ab8efd2806389a9cdcc7520ed45fe7128d18a12731d47f79093240a1d4488b54178d56505c63a8d6ea96b4ccc5bc94b509be530aa5ad4b524aa46949998b1716f152d6a5a917f01f64e6a8bfd339296a288c9998f7d12d240040dd8f732737495475e933319623602a6dc15329b552d6999819d27122de499c94071bce2fbc79b948924aa3af497d94b51cda495475e9058a96b32d46878259296a09646879333033a162c25b8fef280e2de467f8f3b247a11e49cd940726662de467f92551d7a121427b8f99234245fc9e5940d1836398a9cdcf8d0fe24ca47c454b59fda52d458c939b227211e47df92fb26662de4a038bef1fde3104a5a939b227211e4687848509ee3e64a4a92fb26662de4a038bef1fde3104a5a939b227211e42428f9909ee3a1c58c82591a1e06742c584b7182633e46848db51fde4f14a168d5918e22f1c5e28bf108321aac24e8d97288a1d4458c8c90a78b4f1482a940d25463c4472987571d2e3a8473e8e5f1c8d36d67ad8db509ee3d6c6298d7306b63a626dacf151b6a392c1e183cf1ac61d5c806904b25ba25a41e08a7512be2f3c9128691066635d48e95495a92a1d5c9e28d629f7f3e340098dd720963a3c3ab8a2d17ae3dc47df94690026375c7be82171d9e2de47f790131a1636bc6d38f371f063fb4921911d21022f42685cd0b1dc23c4c80b8daf1a6244ec921911d1b1244cc7948e2d2705405e80b941b28b6389c76f4d639eb635cc9a08e999a563c42629c4f7033a162c25b8757209629d4994923ea01b398472e8f71267e4edc759539b9fde310412c8d0f033a2de46f7939b1f1a3a1c27b91a118ea424c8b8911706a24032a5acfef18820964687819d1e7648f423c939b1f1a121427b8f9923424bf482a539b833a162c25b87f126523e226dccc7918f63acc9c153c593f24f14a0683df282e2f429f1cf111a5734ac91f505593f24f12888cf3b22223bf266ec4df25a2337491791a30e761564717800b1fde3c546e88e492649337678f84df19ba2a8c9974cdd9e3e137c5bc8cf524ae44d491791a316f215643668e2f19ba002c8fe522f9a6a48bc82a8e5127c64b4266dc7bf222d415626f905499bb524c66e8cdb1b714156968905524ae44d49178fdb1e3644e49cd8d35214631c4a4b94b527c651dc8fb8c5307963c1c6b78ca31d32445c7578d63086a52842d586211d963cec5d883fd1f6a205c79a8a1d17ba3db282acb79245e3f6c9cd8d351e3e3e4c33d8f3720aa4b44a4b94b51dfa4f8ca3b8e611e5e002c5d88ecf27d23cd429b8d769e5f3cdc69a94b51dfa48bc7ed94971a1a44e49cd94771e5e52840df8f4f28fa496c4eb8f3b251e3fba92dce61256a188c2f38d76a7c731c4631913921464bac9f18ecb188e4a3c617925b2092445a6bbcbdd1aee537c8575055a5a234d491791391e3e3e4c33d8f371fb6525ca5a8efd20aa3b2c623928f1e763e14a288bb1225a3cd498e8bdd25d6496c824c3cb2091415669a8c71245e44e4851886d1ac6445c82a8fee98b3355496950698b42129c834512d8fd251f49508efd296a4b42917d22f225a351c78f8f9320ee19ea896d39b196a1d3c32392d2a45f34d49cd904525a648bc8228c0524a24ec4323912ca45f191c65a539b9a6a4e6c9178c5918ae35ac9cd922f1a8e42949cd922f1a8e3c7c7c9867b1e6e34d49d38d53270e3e3a852cf1f1f2641dc33d4d6b9e7635ac85292a700164e9c5bc93e9276135ae6b592eaa45f4b4489c8d35214631c4917886d1ac6445c82a8feea45f3f6ca4b91391a2639b47408ecb251e3cec92d8f8503c64bac72894d31762) (ReplayFast.packedGroup 6 0x248c7ed8f8522724e149508b791dfa22640078f7d279a416a8a8ccdd21054ed67278b1720b54cb63f4932c9fbb248c7ed8f851ca233748418d850ac23f747ce8e5d1a1a4ed27eece511fba2ec47d08f352162350472f915098733af499a8c0518724f7c79884791fb63fbc9fd92eb1bce4fa46fe8c931b8e3e7486d905a9bfb4cd46f393e90ff24f7c7988479187230147ed8fef27f64bac62191391d7a4c7488b8dfd20b62f947c44de7a7be3cc423c8c05187244e45f98b791bce45945bc8ebd27be3cc423c8c051fb630e47f793fb25d6519c89a92571e3e3e4c33d93351ce62b6482d8e5306ee137c8418d851efa06741e0905f1ad242c472f8d36a2cb45943679041222d371e56c940a9bfb385456c9090a7bf44d4943cf370cf63e4c78f9256987344d492b8f1f1f2641dc33d4ebd980a3af461c84791fb644e479d82a320864a1c6028fdb20860a8c9ef8dfd18924a22943cecb18864a1a61cd13524ae3c7c7c9867b1e623cda943d289250e37fc6fe812d222e03848b28c3923013af689a8ebd266a44d492b8f1f1f2619ec79b90771e6211e479d8cdd1fae2f6c841905b2026402c1fe84b70b16371a75ed3651e3e495a982d3051e3d3c4e7899254a60b4c147c95255a4aa3af46bf8cb51c864cca6bfcd7f1d2a52d480e94751c9e39c473d933316f22f1c5e28e6d1a26211c7588f8d1d0e4ce4a038c130a5a4e947ea94051bba3b5ca4f8e331d2634247d08e8f22ba4abc75090331b4211e479892e31b724e228aed15d21513ac680e94b51a2651d472782171d9e3ac499c9405837e52d26bfd01d1afe52d4a029497247a468497b8217239e3b3c8fe52f7a80a525c79d84791afe48f48d09333203a211ca5a8d1328ea393c5bc8f8d25ee3a1c99c9407274a3f5476b949f21ae38cc7498fa11d1e342497192af18f252b47138d4f24994bdea0294b5203a51d46899333108e3e3499c92f727123cec7995497a666407442394b51a2651d4727949717f2002c99c900125ee3e32a02d2551d7a32d4999836f16f140769998b79203a4ce492a91a51afe52d49998b791a260574a0294ad29b646847138e5120ca002c8008ef71d36342461d9333296a344c99c815d1afe536c8d09405295a389c72890650fd22de4a038bef24aa46946f192fb01322f6c8b1916527123a44798944b263a11e261dcc3b0d0603d471d8ea71e624bd423c54dba80e49548d292fb227211e479894db17b64e22a6dd2fb227211e47989255234a35fc9998b79247a536c6bf94b5280a52b499c815d266635cc75185610d0603ec67954db9eb630ec3418e3aa80b35fca0291a129b635fca0291a124aa46949999339296a0574689940717b64f2c734940d267252d40df8d7f234205746898bb9042e3b3c837927ca81b3e3427b9088a9b739a461dd333267252d40ae8d1324aa469461d82171d9e473c0df8dc898772de47c68c3b09ee3cec7998e3aa39f2ee483794b4a80b49548d2940725f644e423c8f31280a48f45ed9388a80b4bec89c8479292e3cc499c94b502ba501c9998b791d461a0c07d8cf308de3a3ca2f4ea3a4aa46949998e3b16f1525e6bf94b516ce3e147ad4e9ba66639a486b4d7fa4aa3af46bf8cb526660dbc5bc4f919c4e3e442d0923c9aff52d46bf815d267135fe6bf84791e623a6ca5a933316f237bc92a88f9292e469499c940718aa2fbc75186831fde4e246238c7517b645c41a894051afe11e479893891fde4ccc7518683296a4ce40df88f91a2603ec7c687f1042e473c7698ecf19a23724a6d8ea128195016a028e511dae002c5d890011e6a444c7438f65282a3a5c6cd92e2a80b31d491e8e27280a445c6178a0f24714b8e79893891ee24cfc9914ea3a6662de492a9497234a35fc23c8f311c754f2e99980dd16f15036a068f98a92f4ccc4238d7f08f23cc4a5a8b792672501c80993a52712002c7198c7520023dc499f9497286135fea5a925526664bec7ed8d7f234a4f2c751884711f24ce4a0390131faa06fca4f93a500163e847498ddd1d1e400468492e31d0e4bdc95753cba4aa4ccc75e8e43196935fe9998b7925f644e47ed94b51afe51dc9e58e269aff495475e93331afe390c65a8f3b16f2378c88794b525f64ce4a0381bf1b922fbc5ed916506e6458c3f493891cee3a4477e948d26394f2e5eb93ca9aff39c49998d7f296a4bec7ed8f85221e513489c8f7926fe52d4686933316f2378c99c940717de4594a058e91211203ec80a4f799ef21fa4a5a933325f63f6c7c28e9516f2378c8878f1b24aa3af47ce8eaf192651f49509339280e2fbc8b28e911eee4ad481386b31c7a419c77e8c9f124634340df80dd124a3ac47a98cb500161fa407d8daa9ef352d49998f7925f63f6c6868f392671443e97d8fdb1e3652d4a26913924aa3af49998e73221e3b2c686908920524d347ab8cb51e7623e43418f8501f63ef48895029a21e52d4a2690891a1a39cc97d8fdb24aa3af499991a52052390c73b8cb529a64ccc47c819d296a34340058bb11f4240046eb910d25c62fac99c8d0121cd534e80993389f7b085c7678fbd29a64b447578e27259231bc6358c2ea0534ccc0ce94b51f0a24ac8148dbd23dd443e92a8ebd221e32d47219332a21f495488791a525f63f6ca5a933316f23a8c813917f25a1443ea5a92551d7a4d3465a8d1318ea)) (q (ReplayFast.packedGroup 6 0x3614646947d1cba448c3208a2128963d9c79a90b11ff652947288d4b23ca2cec27b8f3b1c723c7c92b91e71cfa453c5f68bf31dc632d28f3ce692195479673490c4a427383c3108ffb0ff200140fd8ef7242648547a893131e4a3e848f291e7224644949e394a119f601cc59d84f7215a49bc79d909713d647743da8e391e3e4fbc82c5097a12e35342a0871f0d221e8c71c929d1e3e3f4c8d293ef162e289499850979cd2432a731c2a3286138e671c9364991b4b446468f3b27ba34d47508c750d56398c6b78c471fdd323664682ad065a383a9c3cc8d28ee4e1c7ed4e63a7ba34d47318c471fdd398e7508c6b1cc63a849ee8d350d5631d484b92d92272445c23b8feea5b34f7469a86ab18ae317496c4c399dc23c4aa21cc011e6211e499a9443178d30065e38f370cf52f1e6038f931e3d301e6038bc718023c025e5cbcb178e4dea928cc3924a14b7e601867b20e63cc423c93352105300e6018f931e3d41ce96f907297932f245e2937a98072f146014c8d9fde323489c8fdb27ba34d497590271f0a3ceca378c7125a1409e9758c8d1fb64f7469a90271fce4d949ee8d351d7a3c7c92b913522724f7469a9027185e4b4488b8e251c424302a37d3dd1a6a311c8138ea1266a35bc61792d10f62445ca3794271252034c9648d3e9d7b31c49684fe79fce3af4639936c991b3c4c9ee8d3525d63a847708c8d1e7641a47f7939b1e3e4b3c8bf90771fda387c5ec92d0a737409c7c993650cf64e6c75e517fa7ba34d4813917f25a132367f792eb1d424f7469a9027188e32347c9867b1bf241da646cc8d181a4bac7508f1f21da4b3a6fccc750d5635ba964cc71259237e46238d6f1b7e1aac1a88bd9220e52129eed3dd25d6468c9f593651c2e3fbc62194bf1e76401406192d1217f0d6c81653eb9fde4fac78f92cf191a3034a5f8f3b1d4243b66f78e1b25a238945eb835b1bb643b485f92ad0f7a2f5461b928d22ea4afc30e53eb9e2652fc79d91a31d423b847ed93eb27523b2c8518d9920ee3fb26ccd2eb1fb6387c70b8fe71dde50746cc936d25aa3c047118bcd20e637bc8af92bd17aa45d2851d3a91e3e3e4c83b867aa7533f6c9f592eb297e3cec9d4936d2346428c78f93651fce3fba851cfdb27d64bac9308feea8bb2f6c7805261a4ae44d470d8c4125a24d041ad8b791806355493054bfa97e51747ed5335a66a428c69a8c0f097a3cec67a94bf1b2d33d68518d3519ea4bd46b84cf599ea3e4c33d8f37266a303c11a8d831d0e428c69a9193214634d477b8c971aa23b4c8aa4c979dee190464b9335181e12f479d92a11da645528c9d12501da3f5a769ccf51f2619ec79b9335181e08d46c184bd1e7628748518d351142095c769864123260b247438fef19a23c0c74280b90d4a148465a8fb52762352c7c49138992f4cd46078cf51f2619ec79b8efd25a20cdc85d4c0f981e325c89c911719b233d466e93651fde384c7524c9799b24cd464b8cf51f2619ec79b8cd9266a502477e8c0f19263e748518d351ae24bd46cb8fa910223f5c5928d411df232a264bcf3b1cc64b4266ccc0f266a3f6c67a8cdd26ca410c66c8c9318f6325c7ce8fdb19ea33749b290431e76428c69a8d7125ea365c99a8fa922723e4c33d8e8125a23e245928ca914423cd46d28d4099b33cec8518d35181e35c497a8d97266a3ea489c8cf51f2619ec79b931d25a23e242758ca90c824a8477e8e2d19b135c699a92eb1ae24b426cbcfdb214634d499a93eb25d635c49684c0fa66a303c5f885e11b2e31e49684c0f980a49446078c0d0ab25002851ccf519ba4d9499a90a318ea21b46268ca31ade08bc88b9139208a384c62c4cf589be3c7c92b913516f233d460185592801469692b8db3234e46945ff91731eb1300e6018c091e014cd678993351e3e3b2c9438d3525a2428c638922f1dc2137c9678fdb1e362f9c6ae8eaf20a641dc7f64be7a66a3c7c96884df259e3b2c9438b7919ea495c89a8d35188e31c46f8931d1c422f9c2ac9400a66b3e4c83b867a9d7b311c70b811f250a07346df4e39a83a3742943d2871f2641dc33d4da590223cdc8418efd135e1cec9564feb8f6a3fac72687a31c723692943d2d1250e4bac9ee92f51fae13ac6888df11d963c7c26f925716f244d467a8ebd1c3e310c99a855926f54cd61b59123187e2f9c2ac94009d7b3c4c66e8ee120ee3fb2943d0771e263374968890f1d3e3b2c770867b1fda386c7c98c431e3e137c81692cf01863f6c71a901ea54b3e9c6f2932e9a7b25ec7524fff845e31cc6df5209a00a04b488b526199ea50026f5cdeb042638b47d3527f8d2a394468681bf24fe2ec479a87e917d2465c72e90b1216649844718083241215847ff52098d2a394468681bf24fe2ec49048fa10fd234f432192a4a04b4ee48125147995e32c48a353b99872300c60093b8987344d461c84791e624a1a982d30524ad30e661c8ebd266a44d460292571e3e4d949968f9d0a9a52f400593e916f23f5458b905aa97b30149968f9d1fb64cd475e8c39226a495c78f93651f0a52f2996d13524ae30e478f9365180a4cd475e8f930cf63f6c6868f85265a4e145bc93b522a244d492b8c391e3e4d9460293351d7a3e4c33d8fdb1a1a248c7c29065176241dc6eb87e928fa301499a8ebd187244d492b8f1f26ca3e4c33d8fdd1e6e) (ReplayFast.packedGroup 6 0x311c82692f51a6a3a247f78c471aaa40b49bd823d25a249ac5e98d191c024d3a826d02d09d200141688e6925a231c47eb8f071b7e3a1c5218ea11e7615848268ffaa98f4bd469a8e891fde311c70d92d1205a355463894c705a24b4c6178dbf19b644e297ad2f518c64b42712cad922d94bd697a92eb25a238946f88fef1882386c85f8ddb1792030c9ee8e1f200a4a0c80f8e351fb6301460592d3162e0dbc5ea904722ea4aec12953dd9fde4bd497592d11792376c9ee8c5b1e3e3e4c6e893650cf6392483b9325268238bc0054c5b9e264bd49758fef18b6503c7eb84eb27ba3b8499a8c0724c2422483b90b31fd9316ea078fd709d64b4497a92eb27ba3fbc62d8f3b1dca41dc33d8c03178e3e4c78f9257226a2f24a008f130cf638946888fef1dc2310470d90bf1bb60d6c5eb80c31de64ab48028e4b187e3fb49e191229dcb503c62d8f3b1fae13ac96892f525d634447f7934125d63b949ee8bcb263a51f4891836b17924dea5e5d2d31793310470d81df217d503e7eb92f525d63fbc99a887d2106422433d8f931e3e498262dcf1318b63f5c27592d125ea4bac9ee8fef281e2cec892836b1e4a2f245e58ead25a24bac6208e1b217e4d040ef937a9d5b41dc33d8f931e3e495c6208e1b217e376c89a81df1de639a4a008e4b06de4efc756540fa5ea4bac7f793352106422433d8f931e3e498262dd2d125ea4bac99a8c5b1256530c8448efd06b642ea62dd3351fae4b4462d84eb27ba503c99a91911ab9503ea07947d232232a262dce9710fa530c62d9088a323190451091911ece395c5f68f930cf6420c59d8e6921912fb697a92eb1fde4cd478f92611cd2422459d90c89abb3f5c27592d11a224f7499a9123224a30fc7438b3b1162530c84190891dfa19ec5da8f931e3e495c89a8d5d17da2fc48fb4d5d9aba4edc7d852f59a224f7499a92f51b0e394c8f28fd725a213ac7c383771ad23be49098453027a18846a08d790cf61fe42f381fb2986422472c8f931dee31e478f9123224a340c6838e8711624c8c1bb8e531cc238cc95990e30f46110c7da53239dfa2ed4991934520b13e1e7eb84eb1b0e394c97a8d1127ba3e1c3fc80050bce3bdc8f191972246340c6838d511c1e49b431094a11cc238cc0b492b3232a1ed43d1804521dd52867c380051f424f747eb84eb25ea34443fc8ef72246354470794a10c42449479d92d11b0e44ac3ab84f72626484c9f4867b207944ae7898fef1dc24cd4a61908321123bf433d8fed22563e4c92c8e631e013e1e7898f3b1fae13ac9688d871ca6494497a8d1127ba3fbc77093351f0e3cf47898d8727ba394c7c38f3b1fae4bd47f78ee1266a0dac32091e31f422ff4707862129423fac7fd8757210619ec7f6941d1de53cf68919125187e35447438e0f0c423fec3ab805f2986420c8448f311dfa19ec79e912b0aba2ed47c98b79240a4c8c78f916d17da304c92c8f4d23ee3fb473986671fd216ac1fe8fb523a249ca8f2cc6325a13c0678f8f009b0f4cd46c390830cf63e4c78f925729863cc4844944323ca3cec97a8e9f27ba3f5c9688deb06d619045108ef723c63cd46cf90231b9e3cf4a2592551fde35047f5936d1d1e204498f8e291dfa34cc6358be2a897503ca3e944b25423a4477e8e2d176a4a944bc8db31bd243f26f5cf13266a361c84492d118f23f5c27590830cf63e4c78f92572986479479d92f51a224f74770912522463a1c4588d511c1e18846f594a10b562ec41fe8fb51e6a27cc7fd4deb9fda37ac4088efd176a4c8c9a28db3196a2fb43438c4e9bd73f5c9ee84eb25ea34448918d511c1e18848f28f3b224a22c499a8d87210619ec6a081fb1bd6153481e4deb9f6a01a481e52a59c5a37ac9524d87a3ca3cec97a93dd1676361c97a91e51e7615849ee8a211e6a3fec7b38b3b1fae352c73490c49b0f44942758fd6a3cb47947eb4bfda32e2ff28f2cf1323ca494497a8d1127ba3fbc77093351b0e13ac7cf8c03178e3e4c78f94a51e263e7c7c98f1f09d6361c8f28d111dc24cd4a2e8fed23ea420c8889212a94b42249c490771fda507492c8ef31c9a24043da94a51e623a3c3ca864f1e7a3bf492f9401265e3c043f38ad91bc2385485354a59df252943d187f9262647aaa2ecc791fde4964a2e8cff24ce4d547ed545da8ba4cba888c64f1d1e444477e932f1c5a315c5da8de51f4d3e7e2758d8723ca34447f793350cf63e7c79b908320ee484c6218e8f0c9e444477e8e2d18ae2ed49bc8e7924123bb28f2cd1127ba3fbc99a8e511fae4b4427591e50cf63cdc841907724263cc474787950c9e444479e8efd1dd638b462b8bb51fb62f8c73c8fa71bea37946d99253265e493c9988f1f2496077c12d8415196a4d64a0193c31ba147969ee92f51fae13ac99a8bc71f263c7c8f28f931e3e2f1c97a93dd1fde3f5c9688c4109d6495c7348d3318aa4ee48128cfd17e64d3c99b91a50e5a39cc61581bf170a30728f2d0b321114f0e1b58fa1264942ce92b8d111cd234cc9dc9025266e1cb427b815d209d3afe7288901264a3afc8595355a0864f0c9aa525f9bd6315e97a93dd1d22315c494931d28fa397492f5213a66a420c90990769df334449ee8fd71c1e13aca3e8e5d22463be48584cfd97b633f499752139b0a32347eb8fef1a2213ac9098fd709d634447f792d118f2)))) (q (q (ReplayFast.packedGroup 6 0x4c7c955905906de2f543bf91751e424efca6c8e0b20be0f047cd90b09ff7389c6b98ffb1a6a137c9a78f49298606741ac8c491c263cdc33d813b170a401482c923d12562f3c7904ffb9e62409281ecf370cf6162c81e522589be530c3ab8e5312d206ec1e092251bde3a5c7fd4d479c262de469e822f22f6150c6f74cb59e6240928bdcc611a5e45ea8c0cd3b271246047f7938516f234ec9c48f370cf64d9c7798e4d196a384c7528c49250a3e4c78f8c2929122fc4061813b06de40b48b88e69083a41645ea94931d2e31eca618d47268a45f488b875719fe2fec703923d1c16331a8c0cfef1e6e3124709928516f22fc4614938529123a949748c7b027645c2602cc05183645ec71491809a774e148fa4cb59e6e19ec7c98f1f06de34ec65a4c5198a23854712909122ae4a22712c9dd1c494bb666692ed22814f3e9e7936b188638548439455212245b4a058bdb20ae46ec34c53cfa10e3892a29d2511e6e19ec65a8f21279e514a8abc22f25d14e169c29157295a43bc7c88c4d282e4e228abcf370cf64e147c98f1f1ae6455c9fb8f491a1a3a5c39d854329863d6c2758f370cf642cc805903d23fa13dc0058ef71f7d34367f793851ae63d2468691571e6e19ec6208f15263e3bd48818e490f6a002c3f48bb1242a422c76a9199199e13ac2eb8f5b1f3241549c453f7a70a34d2a3bc73b2985394658b8e50a70b4e1475094ad21de1e44a3b8c4d27ee37e49c45385a2ae4e12728ca2528014e16928938529864ece26f855928014e169c28f370cf634349d98e51234a4ee69dc8d329ca339448fe82e3074e1d5c0058bb11bae3222982ca25162e50029c2cf370cf6394468693851e424162859cc0121653cc679893049e273cc478994691ce60b8ca2d8dd8a63f4c7c92a5073a0e64aa28facf3123ea3c4a963d073258d3dc697a8f70a7133cc49c44f379e623cda7ccd2f51f31530e79894c2a80341cc60094009de73bcc78952ab98024aaa8b0d0731802458277acef51e253e467138f91247a324c25393eca7ef4fdc91e51a59e623cdc33d91a51f263c7a8abd15721de404c76790131fde3cc46e48f95001640043f4815d16f2475c7988b7917e2372400590010fd2057447c8d0d1e6a137c5eb8c790a86530c7348f73221a3a1c07d84f7229e342490292fd1eb62fa43a88eb29e6b3cc492a8d0d11f205746e48e5117623cd4845800b20021fa40df8e971ff6504497a8b7917e21a0c3278f730ac2443499f84f710be4bf4684932121263c428ebcd731a6a137c2a194c31eb613dc7b94ecf9e62451c76791fd16f23cdc33d8b171f263c7c99b50efa1de52b27cacf312711404e7988f370cf6404c7909058a1df150c87750139e622de479b867b20263cc479b867b16f24c1465884df298639a47ca949f23ad404e6b984df2986404c798930507fa36047a45013a026475aa08d4c32822131c7d04ffba1623fec72e8e5f253e188490f4f958eae2c5c7ca50ef9a6a51dc9c14fa1879e115c7d090ee9b0312dc5bc8cb11cd22c5c6c093290b16469a8abcb7922ae3464a568e4f26c63fba727cf312711455e7988f370cf6455c7278ea1295a3e4c6269393272a3c7c6fc94c32926495c85d8f84a6c73a846268df91bde3e1268ccf311e6e19ec68c8f931e3d31d66268c7522e134667f78b791a324d8c8a38ecf23fa2c5c99b53639e622de46f78dc900162ec41fe908b1a6a39449b18c6c9a333cc49c44e4f9e623cdc33d8e4f1f263c7a727cfef24aa3cc492b8b7922ae32c46578f370cf6393c6f7931f1a6a440c00587e917620ff48cd908b26c631b285dd2f516f232c485d8b171cd23dc47d68f9498db137ca614def98822fc46f78c6d1a314d8e7989255037e3cdc33d931f079e115c8778901026a3c8c9b187c324ea49fa8abcf312711393e72790249f433e841fe800b120204d4791923f22ae3d7c2e0927e9a6b35cc9c14f85a7063e1491c4c019e623002839d0731e633cc497ad2f508f12f3670d81df205940968128d329b9306fc6e44d339a663b8c5e64ceb81863b2a9c2d3850fd233aa97acf131fde4bd469a8c471dc24cd46148e89209a4b7ca219083211219ec63a8f931e3e495c89a8e1f24aa3c4ca6392eb266a4134a61908925ea34d474492d121763bf47308fef188e41546c18fd70bae420c33d931f0f6a24047268c75191a3c546868ef522063afc00587e91762350c90a9219213a422c79a8ccf19a23b54877906b241e330c6d38b79223651f495a841917a6453a6d3cda71ab250a42a18c4d28e23bf440881691e761aac8288435263a3b9c96993811c32370a70fcfed1c3e384c8168d55047a50045e99170a09b4bd469a904d18e24b42826cf1324aa41347098dff298e4bac6c292f51a6a3a247f78c471dc235bc9688f131d42413470c8e131c1237fca6392eb1b0a3fbc97a8d351d123c5462392ad1fae39f45eb8f071fae413470494c725d6361497a8d351d0e290c79d85611cd2432407592251a8237b47074f079e0e39a440b937b0ac21d5c79d9381183d4dee9bd87f9000a3d447d090cb141a360c79b91f50cf634346554d6f9ade36fc743881706a24b44a4292ad1cd21f8c7eb8e7d271241dc6c1867b1fda283498f93871b164e348814c1f983e44e29bdcfd71ff642c43108e5d1c1d4136a6392eb1b0a4bd469a8e891fde) (q (ReplayFast.packedGroup 5 0xa8c91c94672705472e9c291f49ff73fbc9c492511e6e19ec7c98f1f270a3fec61c8fed1892384c8e58e271ae634ac9e791a5247a3d246f78e970a8631a47ad8f1328ee345c79b867b074e13dc7df836b1dee3c9c7928ecd278e4bb46668e4b22863bcc66a941d21a63f4a6f7cd551bde500291ed1cb1a693c4e71386c91e2648f49bc92e8a79f31449e751cba712494479b93851ff630e47f6948923964a4c69551cba712494479b93851ff630e47f68c491c2652248e5938924a23cdc9c28ffb18723fb4a448d3b216a31246148bf1162e46947298e131d021d5c6879241268634f409d917b045e4a12687cd0f189230a45f88e131e2a40b4630917917aa08f406192ab18ea45c48029203187e48e470580fb2792461285ad3b32985472ea008d550ab23cdc33d8f931e3e31247098c2923961f0485a8d3d22f608bc9428c25027645b45f98c74a5274a4c72891a51e6e19ec7c98f1f189246042a1928313e204ec8b68bf3269d4a0e6878e97074e1d5c7298c491c2640149418e7325fa430c4b48dd71dee13dc9f9915922494a4e9d994c2a187394c86152fd9d2e394c97e923f252635a41e08c88a187322486187f9284946066248e131aaa37bca004d2ba4a2514c69d825b2801461669591849a770dbca294ffb9fde3fec69d8c491e6e4e14a448b7927122fc4709918109be4d3ca618683209e3fec5bc918109be530c341938917e234ec6248f37270a52249a78e1317ae394c3ab8e6d1d2e04ec94192251ce6412c86191471c8a4f4a736cdef16f12f5e5bc918109be49449c48e5117e234ec6248f37270a52249a78c7917ae3fec7368f311c2636cc67f813b250a4a0c60d91c2a09f35cc7a48def1d2e150c7ad8d1709ee23e409d84eb250639cc827518196f2137c8c08ffb1a763cdc5bc93890cf6530c65a8d0f270631846979241263e1dfc8b3923920863bbc67f9160a3032de426f8d352302494469d9389189230a479b938529122de45f88ffb298632d4341867b1f263c7c7098d0f11f24e0c63091792482410c78a9305205a4c7c91c92ab266e2f5411e8e4d08ae158407d8eb7240645c43f882171c1630fc9948f9b26c248fa8c0cd3b2712312479b938529122de465a8e13250a3a9463dcc2917e249048bd902d18f62d1c8b84cb596f22fc46248e1318524d0c69e917b045e04ec9424ffb9fde3cdc69d8c49270a52245bc938917e23fec5bc8f31271232d4729918109be530c3ab819d244a40f486c8fd31c6639cc7b894311dc641628c0cb7909be32d479b867b1f263c7c8c08d3b18524e14a448b7927124e0c821923906ee31846a38e531c26530c920819d1e2a) (ReplayFast.packedGroup 4 0x19ec7c98f1f260a4c7c7248ed7188234d470d902d05a23cdc33d8b79263e23e426f94c30d064d046588caf00161fa41fe900123363adc22b9239265253a491f4ed79dae522c1719336a0b339a482c9452a04b514c82cd25104b60dbca004e69a3ea3cdc33d8f931e3e2de479884df29862de469a8e6906de416481294931dc63eb4a4f8e8f25ea517a791c87d13063c8a8d0d1a127c530c601181cf186134be69a8d2f18c24e0c9fd9160a227002c8009112986330c478d5317a62e4e0a69acd351e6e4e14a448ffb1d42472c33d94cb1f263c7c5e98e1318924a146128c2922da4dac60c8c1718363b2c7098c49250a30a49b38ea519d64d3c5a3902d18d245d45fd8c0126112fee5fd917c99d730a4675813b22e240b2765cecb18f24d3c83992c7245230146af861518d23554940902c97a72f4c7f74d5f980a305c30a8d5e97a73cdc9c2948923963fec7508e1318924a1469a8b7917a62fc409d934e97a731247098c291d9633ac09d902d17a645c663391709a6b3fbc69a8f370cf6472c7fd8ea11c2631247c98f1f184a532c7138b791ae6472c6248f37270a52249c48b7917e2384c7fd8ea11d4a4a147408c7b24823a847098c49250a30a49a19383140e519ca74923898f73124709902d22f631ec5828ffe9ae7137ca614e27a2da))) (q (q (ReplayFast.packedGroup 3 0x46843df86b322f540967349024a0b3494479b90591db241648fa8f929db330e47f68ed928024c5c9288ed928024ecc5e48feea62f1564a614bc99a6a2f2451293171e46344c8d24ed99db23cc49d94ed989be530a9dccb1723493cc69c48d3526824c5c7918f311a264ee48d24d1389ee344c76c91fd1a1236a29d9cfef271234d474f92511882345c9d98bcd260a530ca0091a526824684a0b92391f0a51ea68bcd35018e0d6c8d051f596f234d49c4934109be530c8fa8f23262e23e427b86831a2e3d8c0ae91131b913d8e7b190011dee538c6848ea69f273fbc5bc8d3520b24e249a091f52342031c68992511e6e) (ReplayFast.packedGroup 2 0x2f247f754c38ab2530a74fce9f1e6e40948fa8c391fda31049c48d35268241647508f231a264ee274fc4df298531069288d351c36310481291f51e6e30e47f6938920b23a8469a8e9f2682345c8d08c4d09be505c58b94c3247251ec8d24c41a802345c6aa8c411fdd47d681291f516f2416469a93892682)) (q (ReplayFast.packedGroup 1 0x3094011917a9a5f34bc74f53419fde3a7c6248d351c364e249a093831a5e30c46124e9fa4a23a7ca0094c324a23a7ca00902523ea3cdc61c8fed1882) (ReplayFast.packedGroup 0 0x1fde34d474f8c491c3649449a094011aaa0d6c6dd93891a5e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40000001000040081041000000000000440000000040400020400000200 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40000001000040081041000000000000440000000040400020400000200 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have b20 : plus l z d 20 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 20 = true ↔ _s 19 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 19 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j13.mpr trivial)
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
  have b78 : plus l z d 78 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 78 = true ↔ _s 13 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 13 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j11.mp) (eq.mp a))
  have b81 : plus l z d 81 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 81 = true ↔ _s 16 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 16 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j8.mp) (eq.mp a))
  have b84 : plus l z d 84 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 84 = true ↔ _s 19 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 19 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j12.mp) (eq.mp a))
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
  exact peel_all [9,34,41,58,66,102,106,156,162,168,175,186,204,234] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b20,b29,b33,b51,b53,b78,b81,b84,b87,b93,b102,b117]) rfl
