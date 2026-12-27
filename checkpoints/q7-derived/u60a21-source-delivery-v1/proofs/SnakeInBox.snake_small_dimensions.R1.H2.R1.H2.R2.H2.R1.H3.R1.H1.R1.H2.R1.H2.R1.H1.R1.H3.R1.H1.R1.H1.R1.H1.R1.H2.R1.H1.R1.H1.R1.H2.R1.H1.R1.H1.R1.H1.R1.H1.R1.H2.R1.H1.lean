import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 4522489)) (leaf 4243835)) (.fork (.fork (leaf 4292987) (leaf 55630449)) (leaf 95115071070253))) (.fork (.fork (.fork (leaf 4407763) (leaf 455858856691)) (leaf 4440531)) (.fork (.fork (leaf 4522451) (leaf 58039191)) (leaf 4571563)))) (.fork (.fork (.fork (.fork (leaf 95119232770093) (leaf 29140078338053)) (leaf 4210967)) (.fork (.fork (leaf 4473237) (leaf 4342041)) (leaf 4407803))) (.fork (.fork (.fork (leaf 4276583) (leaf 57809787)) (leaf 1158785629363639204299945443412)) (.fork (.fork (leaf 137997098901619) (leaf 53332287348761)) (leaf 4506023))))) (.fork (.fork (.fork (.fork (.fork (leaf 1030024147065341137164166103072) (leaf 84122371432583)) (leaf 4391263)) (.fork (.fork (leaf 55614063) (leaf 43435608825863)) (leaf 118211393167559))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 53385567)) (leaf 4587989)) (.fork (.fork (leaf 53332690018391) (leaf 1158785629363652716749034913876)) (leaf 62128917192783)))) (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 452637237995)) (leaf 62129453998121)) (.fork (.fork (leaf 668530540958528860065840054278) (leaf 1049843277800703140339202981928)) (leaf 4506063))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 4374837)) (leaf 66526426882133)) (.fork (leaf 70927023611969) (leaf 114912858316945))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 2 (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 96, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1223161534459014884902751813742) (leaf 4342033)) (leaf 101716973658265)) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 4211019)) (leaf 53332287332425))) (.fork (.fork (.fork (leaf 4276485) (leaf 4292929)) (leaf 4309253)) (.fork (.fork (leaf 66526426865689) (leaf 4465183)) (leaf 4227441)))) (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 54893079)) (leaf 812149115899509316028228730888)) (.fork (.fork (leaf 812149115309177476872504115208) (leaf 99509359386645)) (leaf 122606218076311))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 26)) (leaf 123709622509769)) (.fork (.fork (leaf 123709622509721) (leaf 112705378295877)) (leaf 4276487))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 113810124955783)) (leaf 4391241)) (.fork (.fork (leaf 4374801) (leaf 4292891)) (leaf 4227357))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 931005867666333557035696324664)) (leaf 4325661)) (.fork (.fork (leaf 57613155) (leaf 119311441666201)) (leaf 69827109511255)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 460154348287)) (leaf 52229017165851)) (.fork (.fork (leaf 4440475) (leaf 4260209)) (leaf 123705863905425))) (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 1143928535577249675704961974350)) (leaf 4596271)) (.fork (leaf 4210975) (leaf 1030033819615609698666218192928))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 87, 55] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 103] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 4391257)) (leaf 138003407855771)) (.fork (.fork (leaf 134702591025205) (leaf 97318390276241)) (leaf 452368769771))) (.fork (.fork (.fork (leaf 69825498701911) (leaf 123709622395033)) (leaf 134702322458677)) (.fork (.fork (leaf 53332689936415) (leaf 66524279119897)) (leaf 117110136316053)))) (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 99513654517813)) (leaf 35736342732817)) (.fork (.fork (leaf 53330676293661) (leaf 4374841)) (leaf 24740957888517))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 1109252612881106658073752371264)) (leaf 110512261111943)) (.fork (.fork (leaf 631) (leaf 657)) (leaf 100615582834823))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 26941055115281)) (leaf 4342093)) (.fork (.fork (leaf 67626206978075) (leaf 53221707)) (leaf 53582199))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 4227401)) (leaf 439079592649)) (.fork (.fork (leaf 53332690018337) (leaf 437468783299)) (leaf 4211015)))) (.fork (.fork (.fork (.fork (leaf 772530199529286403885239697432) (leaf 467671458581)) (leaf 4506061)) (.fork (.fork (leaf 106113677861009) (leaf 65427854876743)) (leaf 4555191))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 4243717)) (leaf 4456927)) (.fork (leaf 56628540153895) (leaf 136904835899593))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 27 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(monoC true 5 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 16] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20, 12, 60, 92] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 4243757)) (leaf 1059748007188411278803332268172)) (.fork (.fork (leaf 44535523156041) (leaf 123709085556937)) (leaf 53331750412365))) (.fork (.fork (.fork (leaf 141302345490649) (leaf 1158785629216065251710269030484)) (leaf 69823350956063)) (.fork (.fork (leaf 69823216672815) (leaf 125909316690019)) (leaf 698225385127853240133640929290)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 140204578791547)) (leaf 135805189939383)) (.fork (.fork (leaf 44535388905489) (leaf 1109271653573455062323789299776)) (leaf 812149115899509319876720771140))) (.fork (.fork (.fork (leaf 54352341) (leaf 65427989127267)) (leaf 4358463)) (.fork (.fork (leaf 35738356228129) (leaf 4407779)) (leaf 138004481728683))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 1124119076801887445271303995462)) (leaf 732911281978543928618877485064)) (.fork (.fork (leaf 58384665) (leaf 4260159)) (leaf 4522465))) (.fork (.fork (.fork (leaf 4358521) (leaf 16084238292916330507)) (leaf 4588001)) (.fork (.fork (leaf 464449839883) (leaf 1105924)) (leaf 4473289)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 4571565)) (leaf 4210987)) (.fork (.fork (leaf 4243795) (leaf 1010224360840251973481320742936)) (leaf 1109271653573446052925511303232))) (.fork (.fork (.fork (leaf 4424185) (leaf 1257824460501553204927940493436)) (leaf 55056939)) (.fork (leaf 64327403610181) (leaf 47830433718279))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 128] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [115, 107, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 16] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 11 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 22 44 6 (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 34, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 64328208916533)) (leaf 4506001)) (.fork (.fork (leaf 49796268086) (leaf 970595771292620742025836265480)) (leaf 61029942616163))) (.fork (.fork (.fork (leaf 130307766132963) (leaf 66524816023605)) (leaf 44535388905541)) (.fork (.fork (leaf 50601672770) (leaf 693292363247137775041065943048)) (leaf 18144022437911)))) (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 139104933028021)) (leaf 69825364418591)) (.fork (.fork (leaf 866625127531762202371785605150) (leaf 457335431929)) (leaf 4211047))) (.fork (.fork (.fork (leaf 55450203) (leaf 708149458509379421723259224078)) (leaf 87421443301511)) (.fork (.fork (leaf 52212482138) (leaf 85218258296859)) (leaf 70927023825007))))) (.fork (.fork (.fork (.fork (.fork (leaf 62129454243881) (leaf 87421577519247)) (leaf 970605443289509498214958530568)) (.fork (.fork (leaf 53565813) (leaf 42334217674757)) (leaf 1084509830362490931463398277174))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 1025081454921766890906921844766)) (leaf 639)) (.fork (.fork (leaf 127007083520135) (leaf 118207768879239)) (leaf 34637770711055)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 432904823479)) (leaf 645)) (.fork (.fork (leaf 55528894341157) (leaf 97318389293101)) (leaf 4325657))) (.fork (.fork (.fork (leaf 43756789853) (leaf 35736342749209)) (leaf 55958169)) (.fork (leaf 136901614297269) (leaf 66526963769431))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 63, 15] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39, 63, 15, 111] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 7] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 4505999)) (leaf 123710025212113)) (.fork (.fork (leaf 119307280507017) (leaf 46574649350)) (leaf 56138415))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 137997233135739)) (leaf 1208304440598833875861399470184)) (.fork (.fork (leaf 68727060930605) (leaf 464584073995)) (leaf 66526963769417)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 58384719)) (leaf 5014110)) (.fork (.fork (leaf 673482905652448238364382035976) (leaf 70926084202601)) (leaf 141304224751809))) (.fork (.fork (.fork (leaf 4456857) (leaf 119311441764563)) (leaf 4473241)) (.fork (.fork (leaf 4260169) (leaf 4489665)) (leaf 80823165411331))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 125906229502117)) (leaf 80814775779332)) (.fork (.fork (leaf 54663675) (leaf 461630923525)) (leaf 463241732871))) (.fork (.fork (.fork (leaf 4227393) (leaf 48934106603545)) (leaf 45631544647683)) (.fork (.fork (leaf 4432411) (leaf 4309321)) (leaf 99513654485043)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 1143923699357457876775989264462)) (leaf 46732801122309)) (.fork (.fork (leaf 127008828317795) (leaf 62125695688749)) (leaf 1168690358751333830316596461656))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 57990033)) (leaf 30238650343447)) (.fork (leaf 46734143692805) (leaf 134702322065461))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 108] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩,(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(incC true 20 41 7 (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 62129856700463)) (leaf 48934106505241)) (.fork (.fork (leaf 109411004637315) (leaf 119311307448473)) (leaf 91819355463811))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 4309323)) (leaf 52822711)) (.fork (.fork (leaf 911196409186092210184164016208) (leaf 69827109511223)) (leaf 5021748)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 1134023806189564056888371396682)) (leaf 66526426767385)) (.fork (.fork (leaf 141304224751841) (leaf 139104664461493)) (leaf 435857973953))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 95110776053797)) (leaf 822024830477183337389646970892)) (.fork (.fork (leaf 121509793800269) (leaf 103916265447477)) (leaf 130305886822477))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 1010224359954776731096469012504)) (leaf 123709622493385)) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 105014032031887)) (leaf 106114751766697))) (.fork (.fork (.fork (leaf 470893077275) (leaf 140200686117023)) (leaf 106114751766673)) (.fork (.fork (leaf 128106594902153) (leaf 4489631)) (leaf 66524279119913)))) (.fork (.fork (.fork (.fork (leaf 66528440279127) (leaf 136905775325399)) (leaf 4407731)) (.fork (.fork (leaf 575) (leaf 5021876)) (leaf 440690401997))) (.fork (.fork (.fork (leaf 52228882915343) (leaf 136904835670185)) (leaf 134705544077493)) (.fork (leaf 583) (leaf 44025258081))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 24740957921293)) (leaf 66527500755017)) (.fork (.fork (leaf 4440533) (leaf 4440571)) (leaf 4440493))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 100615985504407)) (leaf 58006419)) (.fork (.fork (leaf 44535523123217) (leaf 836910939368709853920291733522)) (leaf 460288582399)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 65428391780451)) (leaf 141304358985975)) (.fork (.fork (leaf 4391295) (leaf 4358443)) (leaf 673482905652448238364382052360))) (.fork (.fork (.fork (leaf 476933612333) (leaf 55237185)) (leaf 931005867666333555936184696888)) (.fork (.fork (leaf 58399683) (leaf 841863304062557166928214392852)) (leaf 133))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 4473271)) (leaf 72019286728707)) (.fork (.fork (leaf 4276503) (leaf 58219437)) (leaf 1044890913106887354728030945318))) (.fork (.fork (.fork (leaf 4374829) (leaf 70925010280481)) (leaf 4407719)) (.fork (.fork (leaf 114908697059465) (leaf 732911281978543932467369508872)) (leaf 47245819920)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 693292364427837482149534138376)) (leaf 58384717)) (.fork (.fork (leaf 44) (leaf 69823216607263)) (leaf 4309291))) (.fork (.fork (.fork (leaf 4571561) (leaf 66528037642341)) (leaf 250)) (.fork (leaf 130) (leaf 1193447346517305449837751713954))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(incC true 19 38 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(monoC true 14 5 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 31 11 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 87, 91, 115, 19] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 64, 16] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 104] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 58384765)) (leaf 55530505150469)) (.fork (.fork (leaf 4571585) (leaf 66524279136309)) (leaf 4325755))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 1084492905179650891422031331382)) (leaf 124808194449539)) (.fork (.fork (leaf 117111747322053) (leaf 4211031)) (leaf 4538835)))) (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 66528440148023)) (leaf 55401045)) (.fork (.fork (leaf 42334217707533) (leaf 48933166964805)) (leaf 4268551))) (.fork (.fork (.fork (leaf 56630687899719) (leaf 762606125262424593148619816980)) (leaf 51944013910)) (.fork (.fork (leaf 4588027) (leaf 747768376060022817247728025614)) (leaf 141304224768245))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 53328528777233)) (leaf 35737953558581)) (.fork (.fork (leaf 31339772813353) (leaf 4538773)) (leaf 455590388467))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 67627683438643)) (leaf 693292364427837485998026178568)) (.fork (.fork (leaf 4211071) (leaf 62129454243913)) (leaf 66528440164439)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 69825498701903)) (leaf 457066963705)) (.fork (.fork (leaf 4571529) (leaf 72018481422339)) (leaf 476799378221))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 109411541508227)) (leaf 70927023743073)) (.fork (leaf 70926621089897) (leaf 62128917192721))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩,(monoC true 15 4 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 4 (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 792339658304644129070137147424)) (leaf 665)) (.fork (.fork (leaf 747749031476021552104815771662) (leaf 14844950634499)) (leaf 70926889394241))) (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 54712833)) (leaf 4358447)) (.fork (.fork (leaf 35737416622125) (leaf 4506057)) (leaf 88521357615255)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 4211027)) (leaf 139100905971885)) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 4563499)) (leaf 39033669476355))) (.fork (.fork (.fork (leaf 4325659) (leaf 841863304062557166928214507588)) (leaf 66527500640329)) (.fork (.fork (leaf 18143888236565) (leaf 56924943)) (leaf 757673105447744466510940487698))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 4456911)) (leaf 4309265)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 53332287299657)) (leaf 139104127393965))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 127004935774343)) (leaf 4292939)) (.fork (.fork (leaf 99509359501333) (leaf 1129071441495734758279226654792)) (leaf 68725987057741)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 34638307647519)) (leaf 1015176725534081272640691126410)) (.fork (.fork (leaf 99515801968661) (leaf 88521357615247)) (leaf 38655893521))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 140204444672215)) (leaf 4571547)) (.fork (leaf 4424129) (leaf 134702322573365))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 136904298930389)) (leaf 70926084153425)) (.fork (.fork (leaf 4325685) (leaf 1267728283084220674327277469824)) (leaf 599))) (.fork (.fork (.fork (leaf 109412615250051) (leaf 4342045)) (leaf 139103322218701)) (.fork (.fork (leaf 53330676293663) (leaf 53762445)) (leaf 14844413698051)))) (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 4505987)) (leaf 4309361)) (.fork (.fork (leaf 21441483431939) (leaf 30239724216359)) (leaf 41877512257))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 990405230067978467210733617168)) (leaf 53330676293649)) (.fork (.fork (leaf 437334549187) (leaf 53975463)) (leaf 110512261177481))))) (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 812149115899473287231209766920)) (leaf 1267728283084202655529647472768)) (.fork (.fork (leaf 123709622493337) (leaf 130306155323469)) (leaf 106113677910169))) (.fork (.fork (.fork (leaf 53598585) (leaf 4522393)) (leaf 4530727)) (.fork (.fork (leaf 31339638497305) (leaf 66528305913909)) (leaf 55777923)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 48933972287513)) (leaf 827006209981051255601953816590)) (.fork (.fork (leaf 4473267) (leaf 23641312026627)) (leaf 4325689))) (.fork (.fork (.fork (leaf 99513654485029) (leaf 1163730740281207899548793618518)) (leaf 53942691)) (.fork (leaf 473577759523) (leaf 106115288703145))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [52, 64, 40] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 4 8 2 (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(monoC true 17 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 27 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 58, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 4440549)) (leaf 4424149)) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 72019286745091)) (leaf 473980461859))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 56629748359175)) (leaf 443509318355)) (.fork (.fork (leaf 443643552467) (leaf 737863646672391243276268879882)) (leaf 1208304440598833875863278518376)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 70926889607277)) (leaf 58186665)) (.fork (.fork (leaf 141304358985951) (leaf 990414902064898750246649167888)) (leaf 123709622067353))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 4588003)) (leaf 445254361817)) (.fork (.fork (leaf 931005867408065628105368862776) (leaf 95115071037483)) (leaf 56498907))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 54628696190)) (leaf 1044890913106887354177939357734)) (.fork (.fork (leaf 4292909) (leaf 445120127705)) (leaf 732911280207620468745741565960))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 4260111)) (leaf 4276521)) (.fork (.fork (leaf 4325697) (leaf 4407695)) (leaf 56711925)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 4465183)) (leaf 48934106603603)) (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 4366867)) (leaf 990414902064898750246649135120))) (.fork (.fork (.fork (leaf 58384741) (leaf 4522453)) (leaf 4456953)) (.fork (leaf 4424105) (leaf 4243813))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 51, 3] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨⟨(incC true 8 16 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩,(monoC true 21 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel))⟩,(monoC true 22 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 4571551)) (leaf 593)) (.fork (.fork (leaf 4506083) (leaf 4243829)) (leaf 4555235))) (.fork (.fork (.fork (leaf 452503003883) (leaf 123708011454623)) (leaf 98416693764227)) (.fork (.fork (leaf 14844279480323) (leaf 43433863536647)) (leaf 61029808365607)))) (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 51132995575837)) (leaf 4571527)) (.fork (.fork (leaf 92918464454791) (leaf 4571575)) (leaf 4506085))) (.fork (.fork (.fork (leaf 42145980485) (leaf 466060649233)) (leaf 629)) (.fork (.fork (leaf 128108608643271) (leaf 106115288703129)) (leaf 66528037642343))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 12645390409731)) (leaf 121509793341517)) (.fork (.fork (leaf 88521357598865) (leaf 767577834835439091427274276902)) (leaf 123710025162911))) (.fork (.fork (.fork (leaf 42817151055) (leaf 136904298930391)) (leaf 140202833862815)) (.fork (.fork (leaf 1005271995260933923337441165334) (leaf 633)) (leaf 693292364427729395758477246472)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 911196409186092210184164016176)) (leaf 53778831)) (.fork (.fork (leaf 827006209980988204657079271438) (leaf 48934106112023)) (leaf 136904835915977))) (.fork (.fork (.fork (leaf 53926305) (leaf 112705378295821)) (leaf 101717107974313)) (.fork (leaf 112711552868493) (leaf 70926889590897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 5 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 70, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 4260217)) (leaf 141302345244833)) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 447939044063)) (leaf 871577492225609516479488393296))) (.fork (.fork (.fork (leaf 26940249612303) (leaf 95118829920301)) (leaf 4260193)) (.fork (.fork (leaf 4325729) (leaf 47380054034)) (leaf 26941189365777)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 4506027)) (leaf 4407759)) (.fork (.fork (leaf 444985893593) (leaf 4522395)) (leaf 119311441764553))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 688339999733990172990103502854)) (leaf 673482905652376172523805573128)) (.fork (.fork (leaf 4538777) (leaf 49259331630)) (leaf 62129856897103))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 4325719)) (leaf 4424161)) (.fork (.fork (leaf 123709085573265) (leaf 140200686117047)) (leaf 46440415236))) (.fork (.fork (.fork (leaf 54696447) (leaf 85214097530899)) (leaf 46843117578)) (.fork (.fork (leaf 4456905) (leaf 4260113)) (leaf 4440451)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 4571553)) (leaf 129208120270947)) (.fork (.fork (leaf 4292907) (leaf 812149115899509319876720754696)) (leaf 52228882915351))) (.fork (.fork (.fork (leaf 4374827) (leaf 4489645)) (leaf 42336097181701)) (.fork (leaf 55073325) (leaf 91818415939715))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(incC true 11 22 4 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 24] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 9 19 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (missingC h 22 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 139104127590573)) (leaf 70926889525345)) (.fork (.fork (leaf 4407791) (leaf 4243741)) (leaf 911196409186092209084383756336))) (.fork (.fork (.fork (leaf 4506095) (leaf 29139004497941)) (leaf 911196408632676376074215096368)) (.fork (.fork (leaf 57105189) (leaf 53332555702301)) (leaf 53002939)))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 4407707)) (leaf 35737416605737)) (.fork (.fork (leaf 123709622509781) (leaf 4571571)) (leaf 121510062301261))) (.fork (.fork (.fork (leaf 39034206347267) (leaf 1049828770395719859609753681960)) (leaf 39035280089091)) (.fork (.fork (leaf 4407711) (leaf 138003542139035)) (leaf 4243789))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325721) (leaf 5014111)) (leaf 1129071441495703231432567619656)) (.fork (.fork (leaf 130307497500845) (leaf 62126769446957)) (leaf 1267728283084220674327277207680))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 985452865374135659451705769998)) (leaf 136904298930377)) (.fork (.fork (leaf 123709890896077) (leaf 4276569)) (leaf 53746059)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 85218258280459)) (leaf 99509627953173)) (.fork (.fork (leaf 4530727) (leaf 53025075)) (leaf 827006209390692394298373619726))) (.fork (.fork (.fork (leaf 4538779) (leaf 35738356146207)) (leaf 103915996995637)) (.fork (leaf 4522457) (leaf 442032743119))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(incC true 2 4 1 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(monoC true 6 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 3 (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 69825364353055)) (leaf 100615985488007)) (.fork (.fork (leaf 66527500754985) (leaf 4342039)) (leaf 4473301))) (.fork (.fork (.fork (leaf 4538837) (leaf 42280214599)) (leaf 4440573)) (.fork (.fork (leaf 58022805) (leaf 141304224768237)) (leaf 681)))) (.fork (.fork (.fork (.fork (leaf 4276483) (leaf 128108474425541)) (leaf 4325759)) (.fork (.fork (leaf 4473239) (leaf 4325715)) (leaf 4211007))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 53332690001999)) (leaf 58383297)) (.fork (.fork (leaf 140204578824383) (leaf 4473257)) (leaf 1188499817268455153417690808416))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 43354087511)) (leaf 138004481663099)) (.fork (.fork (leaf 47834058006599) (leaf 140204578889967)) (leaf 72018749874179))) (.fork (.fork (.fork (leaf 4325757) (leaf 441898509007)) (leaf 130304007577645)) (.fork (.fork (leaf 4358441) (leaf 931005867666333557036501762104)) (leaf 4374825)))) (.fork (.fork (.fork (.fork (leaf 53332555800661) (leaf 66527500738633)) (leaf 4489643)) (.fork (.fork (leaf 140204578660475) (leaf 443777786579)) (leaf 58384727))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 807196750615330164414538596358)) (leaf 841863303177095435342177665044)) (.fork (leaf 140204713140347) (leaf 451160662759))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(endC h 42 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 43, 3, 99] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 4456873)) (leaf 4555201)) (.fork (.fork (leaf 47832447049751) (leaf 1084509830141125496230477217846)) (leaf 1153833264669796396540917596242))) (.fork (.fork (.fork (leaf 4391291) (leaf 43433863553039)) (leaf 70926889607285)) (.fork (.fork (leaf 70926889607261) (leaf 4268551)) (leaf 742796666782183246296282071052)))) (.fork (.fork (.fork (.fork (leaf 4391253) (leaf 4538829)) (leaf 56631493189671)) (.fork (.fork (leaf 453979579121) (leaf 15971647750865510403)) (leaf 4309293))) (.fork (.fork (.fork (leaf 51809779796) (leaf 39058595863)) (leaf 4358525)) (.fork (.fork (leaf 58384693) (leaf 1262776220732490710621275799678)) (leaf 58384695))))) (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 53188935)) (leaf 635)) (.fork (.fork (leaf 17043571204103) (leaf 4555237)) (leaf 57731273269289))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 713101823203226734181090525200)) (leaf 69827243532351)) (.fork (.fork (leaf 4489725) (leaf 70927023824991)) (leaf 475322802985)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 134702322327605)) (leaf 54494462076)) (.fork (.fork (leaf 647) (leaf 58384737)) (leaf 62128917192781))) (.fork (.fork (.fork (leaf 4571543) (leaf 139103322218709)) (leaf 140204578889919)) (.fork (leaf 85214097530891) (leaf 931005867666333557036501631032))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 25 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(endC h 26 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(monoC true 3 1 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8, 32, 48, 80] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(incC true 29 59 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 1104319288916514748262167855166)) (leaf 871577492225609516479488393248)) (.fork (.fork (leaf 66526426882073) (leaf 87421577420827)) (leaf 4210991))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 127008962797667)) (leaf 66526426865737)) (.fork (.fork (leaf 141304358969569) (leaf 18144022454287)) (leaf 112705109794829)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 4243755)) (leaf 1010224360840251973481320841240)) (.fork (.fork (leaf 4473321) (leaf 141303956119769)) (leaf 57269049))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 4407723)) (leaf 4342043)) (.fork (.fork (leaf 76425118900227) (leaf 1223157303181730225354450518126)) (leaf 141303956119745))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 54319569)) (leaf 56531679)) (.fork (.fork (leaf 7194383321030331514884) (leaf 16084304263614980227)) (leaf 1129071441495734758279361364040))) (.fork (.fork (.fork (leaf 4243787) (leaf 53331750363153)) (leaf 136904835801289)) (.fork (.fork (leaf 4522497) (leaf 51129505521691)) (leaf 61028197523471)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 679)) (leaf 4587977)) (.fork (.fork (leaf 464852542219) (leaf 112707257475149)) (leaf 68725718491165))) (.fork (.fork (.fork (leaf 48453926946) (leaf 62127843434573)) (leaf 52231030431771)) (.fork (leaf 56908557) (leaf 57826173))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87, 79, 127, 31] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 6, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 103, 87, 55] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩,(monoC true 21 7 (by decide))⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [35, 55, 7] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 22 44 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(monoC true 28 9 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 4276531)) (leaf 91818818592899)) (.fork (.fork (leaf 40132468775) (leaf 67626072694811)) (leaf 103915996749877))) (.fork (.fork (.fork (leaf 601) (leaf 4407683)) (leaf 53332690001951)) (.fork (.fork (leaf 53008689) (leaf 140202699514015)) (leaf 452771472107)))) (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 1168690358751333830316596068440)) (leaf 114912724033613)) (.fork (.fork (leaf 4358513) (leaf 85221748859011)) (leaf 866625127531766708720460480542))) (.fork (.fork (.fork (leaf 435992208065) (leaf 881482221023039860632889884708)) (leaf 436126442177)) (.fork (.fork (leaf 110511187435657) (leaf 33538661785629)) (leaf 42414448713))))) (.fork (.fork (.fork (.fork (.fork (leaf 713101823203087120943374598160) (leaf 120406925860891)) (leaf 57449295)) (.fork (.fork (leaf 4325683) (leaf 53328528744465)) (leaf 4260129))) (.fork (.fork (.fork (leaf 88520954880137) (leaf 138004750229731)) (leaf 4342049)) (.fork (.fork (leaf 641) (leaf 112713163448397)) (leaf 1005262323854377006304043515926)))) (.fork (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 4342021)) (leaf 66528440279095)) (.fork (.fork (leaf 57662313) (leaf 4243781)) (leaf 43488321625))) (.fork (.fork (.fork (leaf 123708011454609) (leaf 66526963769429)) (leaf 111610833232003)) (.fork (leaf 4211023) (leaf 55990941))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 2 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 124, 76, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39, 63, 15, 111] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩,(monoC true 26 8 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 27 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 886434585716887172541300916262)) (leaf 61026049810471)) (.fork (.fork (leaf 4424097) (leaf 4325753)) (leaf 140204444672231))) (.fork (.fork (.fork (leaf 54139323) (leaf 4391293)) (leaf 87420906365063)) (.fork (.fork (leaf 113809185431687) (leaf 54843921)) (leaf 62129722466349)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 4473299)) (leaf 99517413531813)) (.fork (.fork (leaf 58203051) (leaf 46734412161093)) (leaf 4506089))) (.fork (.fork (.fork (leaf 4587983) (leaf 50064736314)) (leaf 1188499817268446144018875940960)) (.fork (.fork (leaf 1188499817268455153417153937504) (leaf 4456849)) (leaf 4571545))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 66527500509225)) (leaf 114912858284177)) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 985462537371051437238592258062)) (leaf 54680061))) (.fork (.fork (.fork (leaf 58384681) (leaf 55974555)) (leaf 448073278175)) (.fork (.fork (leaf 29138736029701) (leaf 1188490447982663666200514658400)) (leaf 4391243)))) (.fork (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 846815668756404478836625522758)) (leaf 137997233119347)) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 106115557138605)) (leaf 48185458718))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 61027123585067)) (leaf 95111044505643)) (.fork (leaf 4497955) (leaf 4456897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 55] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(monoC true 18 6 (by decide))⟩,(incC true 11 22 5 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 4391245)) (leaf 101716973494325)) (.fork (.fork (leaf 55531042021381) (leaf 438945358537)) (leaf 802244386511814691661852196868))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 1138976170883411369896697168012)) (leaf 134705812644067)) (.fork (.fork (leaf 51132995575877) (leaf 66528037642313)) (leaf 125907840344261)))) (.fork (.fork (.fork (.fork (leaf 65427854876711) (leaf 4440499)) (leaf 615)) (.fork (.fork (leaf 623) (leaf 44535522664463)) (leaf 56630151028807))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 51132727140421)) (leaf 454248047345)) (.fork (.fork (leaf 56630687948871) (leaf 136904835899561)) (leaf 48932092846103))))) (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 57252663)) (leaf 437603017411)) (.fork (.fork (leaf 921101138278652443468940214356) (leaf 625)) (leaf 31339772813337))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 648721082183211673325238550535)) (leaf 35737953542169)) (.fork (.fork (leaf 53823291506) (leaf 135802505322663)) (leaf 4235779)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 53328528793617)) (leaf 4505993)) (.fork (.fork (leaf 4587981) (leaf 68727732084829)) (leaf 15976151900248694787))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 911196409186092210183895384112)) (leaf 4210959)) (.fork (leaf 655) (leaf 140204578693311))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [11, 28, 44] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩,(incC true 4 8 4 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 42, 122] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [95, 83, 123] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 747768376060085868192602603558) (leaf 732911281978507899821858521096)) (leaf 56628003266567)) (.fork (.fork (leaf 136901614280873) (leaf 4538849)) (leaf 136901614280857))) (.fork (.fork (.fork (leaf 460020114175) (leaf 72019286777859)) (leaf 56171187)) (.fork (.fork (leaf 56187573) (leaf 29139004465157)) (leaf 141304358969537)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 226)) (leaf 54303183)) (.fork (.fork (leaf 70927023349823) (leaf 112706183602251)) (leaf 35737416605713))) (.fork (.fork (.fork (leaf 56367819) (leaf 4358523)) (leaf 461765157637)) (.fork (.fork (leaf 138004481728715) (leaf 4276581)) (leaf 18143888236557))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342089) (leaf 476665144109)) (leaf 792339658304644129070137081888)) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 673482905652448238364382052364)) (leaf 125909315919971))) (.fork (.fork (.fork (leaf 4563499) (leaf 70927023743041)) (leaf 4407743)) (.fork (.fork (leaf 4374813) (leaf 56515293)) (leaf 136903761928345)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 136905775440055)) (leaf 106115691323553)) (.fork (.fork (leaf 990414902064898750246514917392) (leaf 4473303)) (leaf 4538755))) (.fork (.fork (.fork (leaf 450892194535) (leaf 76424849481731)) (leaf 1109271653573455062324326301760)) (.fork (leaf 123709085196433) (leaf 4587993))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 3, 51] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 96 [95, 88, 80] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 817101480593356630685620125706)) (leaf 4432411)) (.fork (.fork (leaf 112706183635021) (leaf 107212249784323)) (leaf 18144022437905))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 56695539)) (leaf 35736342749201)) (.fork (.fork (leaf 112707257344069) (leaf 57629541)) (leaf 139103053717709)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 112705109844037)) (leaf 141304358772929)) (.fork (.fork (leaf 62125695672361) (leaf 123708011454617)) (leaf 35736342700049))) (.fork (.fork (.fork (leaf 57285435) (leaf 4473337)) (leaf 122608365592731)) (.fork (.fork (leaf 68727597867061) (leaf 585)) (leaf 66528306044981))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 56335047)) (leaf 80823433846787)) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 851768033450251791294591041560)) (leaf 67626341195803))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 1188499817268455151218130681952)) (leaf 53332555767885)) (.fork (.fork (leaf 439213826761) (leaf 57432909)) (leaf 140202699579551)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 70926084087873)) (leaf 68725718556749)) (.fork (.fork (leaf 99509896388629) (leaf 4505991)) (leaf 69826975162423))) (.fork (.fork (.fork (leaf 4440523) (leaf 56154801)) (leaf 1030033819615609697566438064160)) (.fork (leaf 101716972740661) (leaf 35738221977645))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 54, 102] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(monoC true 20 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 60, 12, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 5 11 5 (by decide +kernel)),(monoC true 26 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 4555189)) (leaf 52883652708)) (.fork (.fork (leaf 69827243728991) (leaf 4358445)) (leaf 34637770743823))) (.fork (.fork (.fork (leaf 4506029) (leaf 4211039)) (leaf 4555181)) (.fork (.fork (leaf 136905775308983) (leaf 58384705)) (leaf 4342113)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 50467438656)) (leaf 61026049777679)) (.fork (.fork (leaf 4276505) (leaf 137996964618331)) (leaf 106115691372703))) (.fork (.fork (.fork (leaf 48934106603593) (leaf 134702859460661)) (leaf 62128917192777)) (.fork (.fork (leaf 53332287348809) (leaf 4555257)) (leaf 70922862583841))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 53332555800609)) (leaf 103915460059181)) (.fork (.fork (leaf 51407077454) (leaf 53332287348821)) (leaf 58384669))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 43891023967)) (leaf 58384685)) (.fork (.fork (leaf 448207512287) (leaf 123709085573321)) (leaf 4358465)))) (.fork (.fork (.fork (.fork (leaf 4440491) (leaf 118210990497927)) (leaf 98)) (.fork (.fork (leaf 4276565) (leaf 113810124972175)) (leaf 1247920940039705221737177612408))) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 53286355050)) (leaf 1054795642494563965795006758954)) (.fork (leaf 4555177) (leaf 4424081))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩,(carry (missingC h 49 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 55] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 16] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨⟨(incC true 11 22 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 70925010083873)) (leaf 4473315)) (.fork (.fork (leaf 4391269) (leaf 140202833862863)) (leaf 4596271))) (.fork (.fork (.fork (leaf 57731273482311) (leaf 42951385169)) (leaf 57731273482279)) (.fork (.fork (leaf 61029808365639) (leaf 4555261)) (leaf 68727732084845)))) (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 827006209981051255601953849358)) (leaf 24740152582149)) (.fork (.fork (leaf 4571573) (leaf 136904835915945)) (leaf 4325655))) (.fork (.fork (.fork (leaf 4588005) (leaf 78624276406403)) (leaf 47833655336967)) (.fork (.fork (leaf 1158785629363652716749034520660) (leaf 70926889590881)) (leaf 1158778375661147563935220793428))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 4334095)) (leaf 123710025162959)) (.fork (.fork (leaf 140202833862871) (leaf 454113813233)) (leaf 25839664226311))) (.fork (.fork (.fork (leaf 455724622579) (leaf 53332555735117)) (leaf 62129454227497)) (.fork (.fork (leaf 693292364427837485998026178580) (leaf 56630151012359)) (leaf 4522493)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 4407687)) (leaf 668530540958600925356459376646)) (.fork (.fork (leaf 53795217) (leaf 4342101)) (leaf 70927023808625))) (.fork (.fork (.fork (leaf 70925010280529) (leaf 52642485)) (leaf 85214231765019)) (.fork (leaf 16079734143533146123) (leaf 478410187567))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [39, 51, 3] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 6 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 4456929)) (leaf 35738356211759)) (.fork (.fork (leaf 70926889525313) (leaf 127008827564131)) (leaf 85218258313243))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 4309289)) (leaf 123710025179351)) (.fork (.fork (leaf 4407767) (leaf 120406926254107)) (leaf 467805692693)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 1247918824308831417896466317432)) (leaf 124801482793059)) (.fork (.fork (leaf 461496689413) (leaf 34636696870927)) (leaf 851768033450220264447797690392))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 139105067032699)) (leaf 138004616012003)) (.fork (.fork (leaf 69826572574823) (leaf 47832447000599)) (leaf 136903762043081))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 62127843418185)) (leaf 1104319288879598739917588643902)) (.fork (.fork (leaf 4489697) (leaf 4424089)) (leaf 87421577486363))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 478275953455)) (leaf 120407194820635)) (.fork (.fork (leaf 136904298930329) (leaf 62129856897071)) (leaf 4555265)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 54155709)) (leaf 464718308107)) (.fork (.fork (leaf 48051224604) (leaf 53332287234073)) (leaf 99513654550581))) (.fork (.fork (.fork (leaf 129207851573347) (leaf 4489633)) (leaf 56892171)) (.fork (leaf 48856629288) (leaf 39192829977))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(monoC true 8 5 (by decide))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 1129071441200555326253214793800)) (leaf 37934560485379)) (.fork (.fork (leaf 138003407790235) (leaf 4374835)) (leaf 123709890928845))) (.fork (.fork (.fork (leaf 52828443) (leaf 4424137)) (leaf 965653078595662189055595044870)) (.fork (.fork (leaf 112713566101581) (leaf 4440525)) (leaf 69825498701855)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 17044242358287)) (leaf 122606352326811)) (.fork (.fork (leaf 851768033450251791294590943256) (leaf 827006209981051255601953849414)) (leaf 110510650499207))) (.fork (.fork (.fork (leaf 114912723574861) (leaf 451026428647)) (leaf 67627683438675)) (.fork (.fork (leaf 713101823203226734181224742928) (leaf 473711993635)) (leaf 53401953))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 4456937)) (leaf 4243763)) (.fork (.fork (leaf 107211712913411) (leaf 67627817787491)) (leaf 470758843163))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 673482904471784551806394269704)) (leaf 123705863954577)) (.fork (.fork (leaf 122609976598687) (leaf 4292941)) (leaf 43085619283)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 26941189365801)) (leaf 57645927)) (.fork (.fork (leaf 68725718556701) (leaf 4440501)) (leaf 85221614641283))) (.fork (.fork (.fork (leaf 4571523) (leaf 70926621089889)) (leaf 56628003282983)) (.fork (leaf 99517816021045) (leaf 871577492225609515379708264480))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 1 1 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8, 32, 48, 80] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(monoC true 4 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 55417431)) (leaf 69827243729007)) (.fork (.fork (leaf 846815668756404478286534066198) (leaf 103915728511021)) (leaf 74225826193411))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 135805324288227)) (leaf 1143928535060736335292688089166)) (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 137997098901595)) (leaf 1010224360840251973481186525208)))) (.fork (.fork (.fork (.fork (leaf 787387293610796814962434359326) (leaf 124808731320451)) (leaf 4301323)) (.fork (.fork (leaf 135804653068499) (leaf 55040553)) (leaf 56351433))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 85222151577731)) (leaf 114912858317001)) (.fork (.fork (leaf 62127843385361) (leaf 140204577906811)) (leaf 4227345))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 55810695)) (leaf 58384647)) (.fork (.fork (leaf 4243837) (leaf 53331750395921)) (leaf 4301323))) (.fork (.fork (.fork (leaf 4489723) (leaf 101717107974297)) (leaf 114912724066449)) (.fork (.fork (leaf 129207986053219) (leaf 54499815)) (leaf 46732801155093)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 945862961526514563876414799934)) (leaf 1247920940039705215139034103928)) (.fork (.fork (leaf 58384725) (leaf 46173003905)) (leaf 55024167))) (.fork (.fork (.fork (leaf 122) (leaf 127007486189767)) (leaf 1049843277800734667185996464168)) (.fork (leaf 58384761) (leaf 55530236715013))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 123] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(monoC true 20 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(monoC true 17 7 (by decide))⟩,(endC h 2 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 41 true (by decide)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309349) (leaf 470624609051)) (leaf 4276533)) (.fork (.fork (leaf 4538769) (leaf 123705863954585)) (leaf 4571537))) (.fork (.fork (.fork (leaf 99516876496949) (leaf 68725987057749)) (leaf 55253571)) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 643)) (leaf 130307497681093)))) (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 38521659407)) (leaf 434515632827)) (.fork (.fork (leaf 53205321) (leaf 649)) (leaf 55433817))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 47830836387863)) (leaf 4210999)) (.fork (.fork (leaf 118208171548823) (leaf 871577492225609516479219892256)) (leaf 128108608643239))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 851768033450251791294456725528)) (leaf 68727329169461)) (.fork (.fork (leaf 57465681) (leaf 92919001325703)) (leaf 970605442699177659059233914888))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 4374811)) (leaf 114912455172233)) (.fork (.fork (leaf 25840603750407) (leaf 110512261243017)) (leaf 57731139051561)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 112706183602245)) (leaf 29140078370853)) (.fork (.fork (leaf 136905641205941) (leaf 125908377215173)) (leaf 55827081))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 57072417)) (leaf 653)) (.fork (leaf 53959077) (leaf 4407751))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 98] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩,(incC true 2 4 3 (by decide +kernel))⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 26 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 58384657)) (leaf 473846227747)) (.fork (.fork (leaf 44964896879) (leaf 4227369)) (leaf 671))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 4555259)) (leaf 45501833335)) (.fork (.fork (leaf 45636067449) (leaf 4374849)) (leaf 4456919)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 4243797)) (leaf 53331750395977)) (.fork (.fork (leaf 4489679) (leaf 56875785)) (leaf 4243739))) (.fork (.fork (.fork (leaf 2832537685053138941085243776625896084418019386) (leaf 124807791796355)) (leaf 124802288115811)) (.fork (.fork (leaf 53331750035473) (leaf 55531042086981)) (leaf 4276553))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 4260121)) (leaf 54532587)) (.fork (.fork (leaf 4276601) (leaf 2163392811492445440261135065858036871672676356)) (leaf 792339655980340863884071403552))) (.fork (.fork (.fork (leaf 4260137) (leaf 119311441666247)) (leaf 4260161)) (.fork (.fork (leaf 120406926319643) (leaf 140200551833759)) (leaf 18144022454295)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 475188568873)) (leaf 54876693)) (.fork (.fork (leaf 137997233119323) (leaf 1208304440598833875863278780520)) (leaf 4489627))) (.fork (.fork (.fork (leaf 4342099) (leaf 846815668756377456688769843222)) (leaf 990414901474535384244131266576)) (.fork (leaf 935920755438411884356153589818) (leaf 466194883345))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩,(incC true 28 56 10 (by decide +kernel))⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (leavePort h 60 (sub (by decide)) [62, 63, 57, 53, 45, 29, 126, 127, 121, 117, 109, 93] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩,(monoC true 10 6 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 463107498759)) (leaf 85214231748619)) (.fork (.fork (leaf 57056031) (leaf 61029808201775)) (leaf 112707257376845))) (.fork (.fork (.fork (leaf 467537224469) (leaf 4456895)) (leaf 57088803)) (.fork (.fork (leaf 4374789) (leaf 99509896421429)) (leaf 18143888220177)))) (.fork (.fork (.fork (.fork (leaf 112706183602189) (leaf 47782756376)) (leaf 68726792233005)) (.fork (.fork (leaf 4210971) (leaf 577)) (leaf 4391281))) (.fork (.fork (.fork (leaf 851768032564776548909739212824) (leaf 58384753)) (leaf 141304224555201)) (.fork (.fork (leaf 4227417) (leaf 109410601984131)) (leaf 4456863))))) (.fork (.fork (.fork (.fork (.fork (leaf 1267728283010415679234809266304) (leaf 787387293610801321311109300254)) (leaf 69826572574767)) (.fork (.fork (leaf 56548065) (leaf 136903762043093)) (leaf 136903762026697))) (.fork (.fork (.fork (leaf 4292893) (leaf 123709085573325)) (leaf 955748349207967563039883952259)) (.fork (.fork (leaf 69827109511271) (leaf 99517815234611)) (leaf 4424141)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 62129722662957)) (leaf 4497955)) (.fork (.fork (leaf 34636696870935) (leaf 35736342732825)) (leaf 136905641074869))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 443375084243)) (leaf 99513654485013)) (.fork (leaf 83022322917507) (leaf 56627600613383))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27, 15, 63, 95] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 3, 51] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56628540203047) (leaf 41743278143)) (leaf 455456154355)) (.fork (.fork (leaf 118208171532423) (leaf 114912724066501)) (leaf 69827243728959))) (.fork (.fork (.fork (leaf 69827243663423) (leaf 92919001391241)) (leaf 61026049810447)) (.fork (.fork (leaf 4235779) (leaf 34637770743847)) (leaf 123709890961617)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 116008879808643)) (leaf 4227353)) (.fork (.fork (leaf 457201197817) (leaf 1247920940039705221737177874552)) (leaf 54335955))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 40266702889)) (leaf 4399639)) (.fork (leaf 747768376060085868192602570766) (leaf 54483429))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 440556167885)) (leaf 940910596906454227163330347068)) (.fork (.fork (leaf 4473317) (leaf 70927023808609)) (leaf 97318390243373))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 62129856716879)) (leaf 4522491)) (.fork (.fork (leaf 123709085556881) (leaf 7129)) (leaf 141303956185305)))) (.fork (.fork (.fork (.fork (leaf 95115071037477) (leaf 48934106505287)) (leaf 95111849811981)) (.fork (.fork (leaf 95115071037453) (leaf 66528440164409)) (leaf 172))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 118209782145159)) (leaf 139105067163771)) (.fork (leaf 95111849844781) (leaf 139105066262651))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩,(incC true 16 32 5 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 107] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 55] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 17 35 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [128, 116, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 44, 28] (by decide)) (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x36de6c38b7f1936325c15981b90f8e363a6dfcdab180e30145ff8dbf180a2ffc6db82e69b7f2cb467882e70de61f7406a4dbd962a36ee3288b509b7336144e38b711812301c0388469145215b459688c9089629442474db79b560f3c06a887f0fba19443798b5119e60a3c6ce4db5953e1b941754d9d95ba36745df8bc1145215b404c85189b3b36144e38117119202645148bc50ad936ce6d58db30baa03546ce8bf905cd36763ae85d5162a194406a897d1b3936ce6d585d501aa2ff41734db18eba36ae1248daf92820a3c56e8dad1b5e2f045e28daa9b5f36bc189884312820e541478b2d013233142b64daf822e14644e38d85177e28a465f8cc10ada2cb438e8395108536b65e18bc71b572dc46c28a291b5323244e34da7867a10bc26b4da5899a0f3c099886316ee19cc0768ab7021a26ca6d1c4cd19ea2e5401e86d91b431bcc5fc82e69b3f123c2b64d9d8de636546798b510ada0a3c04c4d9b852201ca6cbcad91b2d366638c8d9790ba12a26cacd9517f20b9a6cac6f319e20b9c5fd8b2c9b27130c64988749b23325464c8d8f8986358c43a4d8d869632544fd8d650985362e5808d8994f2361e5bf83b89b0b1ee43364d838f9617e26c0c3bd0bf135fe2e185f89afb06f42fc4d7b94fa17e26bcc2b50bf135de25c85f89aeb011c2fc4d73967a17e26b8c7850bf135be13985f89adb17e423e81f69ad717e417e81f69ad317e445881f69acf17e44d381f69acb17e42ff81f69ac717e41fe81f69ac3199437f4d5f84ba1bfa6aec81d0dfd356e45587b10bf1356645583ab0bf1355e45589530bf1355645585a70bf1354e3c788aa9aa30e344554d4f926e22aa6a6c70f1155352e45e88aa9a93142c4554d47821222aa6a2c7f91155350e45581e709f5350645582e909f534fe45584ed09f534f64558b3109f534ee455837709f534e6455892309f534de2fc821701f134d62fc841101f134ce2fc801d01f134c62fc8b9d01f134be45588b707f134b6455850507f134ae455810507f134a645589af07f1349e57986fe9a4b156437f4d2394221bfa690c6590dfd347e21886fe9a3b1bfc02282f89a371bfc49682f89a331bfc2be82f89a2f1bfc0ba82f89a2b1bfc51b82f89a271bfc33f82f89a231bfc23d82f89a1f1bfc04082f89a1b166c07c4d0b833203e2684ca5901f1341e35080f89a0b212407c4d03892e03e2680c0a101f133fe57280f899fb1c9407c4cfb89ca03e267cc0f9164e268267bc0f906de268267ac0f90ace2682679c0f914462682678c0f90cce2682677c0f9117e0fe2676c0f90a1a0fe2675c0f902160fe2674c0f9136e0fe2673c3cd0dfd33961fc85d301f1338e1fc81cb01f133861fc8a9301f1337e1fc86d701f1337608a83f899b727141fc4cd98c320fe266bc21907f1335620983f899a7007c1fc4cd1973e0fe2667c7ed07f133361ef83f89997261c1fc4cc987f2286c0004cc787f2095c0004cc587f2116c0004cc387f201940004cc187f21ea40004cbf87f20e8c0004cbd8a8607da65dc13f03ed32e631f81f6996f08ec0fb4cb5886e07da659cb4303ed32c63c481f6995f021c0fb4cad959607da655c70703ed32a618181f6994f22d40fb4ca58a0607da651c1f7176e17e2650c1f70ffe17e264fc3ef03ed32760fb8abb0bf1326e0fb82ef0bf132660fb84f30bf1325e0fb8b370bf132560fb83810bf1324e0fb89290bf132460fb894509f5323e0fb859709f532360fb8a5709f5322e24f82f8991302ac17c4c878e660be2642c32905f1320e46f82f89903120c27d4c7f811613ea63ecad109f531ee38684fa98f30c1c27d4c77917213ea63ac50709f531ce08384fa98e326c427d4c6f8c1213ea636c4fb144e22aa635c4fb0cd622aa634c4fb0b5e22aa633c4fb094e22aa632c1f702b62682631c1f714262682630c1f70cb6268262fc1f704a2268262ecb9305f1316e0d082f898b3297417c4c578d560be262ac29b05f1314e42882f898a3127417c4c4f95d20be2626c72d05f1312e19282f89893235c17c4c4785f2021437f4c4585f22b2437f4c438e060be2620c2f905fe1bfa61fc2f909fe1bfa61ec2f901fe1bfa61dc2f90c021bfa61cc2f903fa1bfa61bc2f907fe1bfa61ac2f900121bfa619c2f9176a1bfa618c2f913321bfa617c2f90be61bfa616c2f901de1bfa615c4cf05f130a62f189a0984f07644d04c25954e2682611c6ed1341308616f89a0983f225c4d04c1d89c2268260dc0e31341306659189a0982f1dbc4d04c1596c62682609c7ab134130461d289a0981f268442980f8981b268405480f898171cc44d04c099342237407c4c07934204a407c4c059342189c07c4c039342107c07c4c01934200bc07c4bff93422e2407c4bfd93420f0c07c4bfb934225b407c4bf99342171c07c4bf7934215a40004bf5934205940004bf3934228940004bf183160be25f7ca4905f12fb634882f897d70a1417c4be990720be25f3c48705f12f96000809313412f8e0008ad513412f86000871513412f7e000830d13412f762ce800097b706740004bd98d4a00025ebc29500012f56426800097a7105c0004bd1804a00025e7c00113d60fe25e6c0010c6e0fe25e5c23500012f26000892b07f12f1e0008a3507f12f16000867d07f12f0e000847907f12f06000807f07f12efe0008ac507f1) (q (ReplayFast.packedGroup 6 0x3d8c4fd4d918b7a12d436289671b213dd629c8d8f896a1b144b38d8e9ee70b743a34f0b9c6e3c2a7b8ce8b10353dbe1f98aea9d633ac41a54f6d866a1f72799cf3306953dae2d5852a9ed323d44134f678fa63d027b2c2dd16493d8e75686570d8a135c29c87e29ec3203c4254f5f89ae195a776ceed156d3d7673289f09b3f38d46cf4f5b88da3d6620d83269eaf0cd40b68f5580ee1afa7a9c16d1ea301dc53a4f4f96522daa7a6ce95046d3d2e5d28d8b863a36360cd8d8d1b160b4a79fc0c712e63cfc4ed4f498d6e051c2958f478fa621da79bcf370d7d3d163e984631e871adc2954dc39b8626340254f41857e02326c4c42f1b12031279fc6b714d214ac0c187d31e760afc182808c9e7b17843d94f3b968236643c34f399142249279bc077136605b446085f109dd3cd6277816d00ed3cce6b38d6d0986369e4fd8d871b4e195a798ccef1a5e34d40ff4f2f9d2e213a796c11f155d3cae6e082669e532adc793c86301da19cc5bb4f2591a2179a6c6c24f02b2363426b4f2388360f92785c08f16ca3c2c41a4f219a7a0c240f18645106e3bda78fc6f71e3b2ccc1348f1b8f7e12ac6d84f1996e228a278bc183011a29a42628f1593b625ca789c5e103f13c466f18e7d1c1a3c3e5bc8c750ce93c3673e85d71c1a19d2785c8f506d93c2671a81f29e0f33a46768cef1c9e24c4782c83b02d604f2781c9b3041223044cb4ef79dee2efc51485191b6614d44318b770ce603b455b810d13653c06650847e9dff272c61d83189dfb38dc69e83e50fe60da459089130c7238a466f8ce31a3d333e2fb8ccf05e93bee5f38e73076e3be60d68c1905513bde6c289c7022e36cc29a886316ee19cc0768ab7021a26ca77aceb916593bce43189b316ee04343398ab701d93bc665f856c9ddf194443f82e69ddb04344d94ec39d862ef2775ce93060a2864718817a9dd30fec76f81e89dcf2a944414ee5880605ac5154d9f9cbe26726d6cbc91b3e36b2771ce19062a236c2354d95879e1e5c2258651162a21fc3ee8d949dc3330c6638d9c9dbf2a941074ecd99ce155c1bf8edd1d9a0baa76ecce71ac214541bf890a9db73b344854ed99bb630d45f88c5d0cf601f40968259119e374a76bc3f317793b5647a8b169da71fec768c41b09593b3e55284029d9b2c5c47a8bb29d9717843074ec986da3b1e47a82389d8b1dc4761c3f300293b06204855500193afe5de83f3175136f65fc8bfb0de62cb43ee8dbc9d7b2c543284ebb9b56175429a81e29d732d441474db183c6277c0e68db09b871a8c6e14d8d93f635946b48d8d1d5a21d46498c991d6d36363f1853905661b1419e842f1b193ade261834b1b0e3ad619e842e9d673ab443a4eb185660cf421784d708a6195c58d89fb172e3594757c5390d8a130a756cb7f0f8d361e6c381b89b13362405d4eab92fa36c26d5c0d51b5536be5058dae9d531ee45374ea7816a2bda752c73d065d3a8e471852e9d4318bc1174e9f884a00e274ecb910fb13a6e1e5897a9d33173c0e44e97951e1b4a74ac2c310f93a4e26480ce9d232c3c3ab4e8f86a6241a746c54902993a2e221804e9d132d343c94e87872224f2742c58d03193a0e52586949d030a2c41f4e7f8916025a73ec113137d39ee30a82129cf3103400c4e7797361f9a73ac3d9130539ce54f86e49ce30b644474d978bb2365a737c1d11b2d39b654c8d969cd71b7c6cb4e69859e365a733c8891b2d39966cb84a50dfd349e6938d969cc718ac6cb4e618456365a72fc4211b2d397601a8d969cb72e346cb4e598faa365a72bc3c91b2d39564bb8d969ca717346cb4e51838a365a727c30f1b2d36666cb88c31b3139366cb85111b31392e6cb810f1b3139266cb89bb1b31391e6cb86131b3139166cb82111b31390e6cb840b1b3139066cb80171b3138fe6cb8b991b3138f66cb87e51b3138ee6cb83d71b3138e66cb85dd1b3138de6cb88690dfd38d66cb84b30dfd38ce3dc80909c631c446cb4e2f8f722822716c7b90c9d38ae3dc84489c531ee42af83f89c4f20246cc4e25889e3662711c0571b3138865aa8d989c3f1e6c6cc4e1d8736366270dcd9900760be262ecc5d1b3138666cc87db05f1385e5888d989c2b1d646cc4e1386aa3662708c9091b31383e2a58d989c1b053c6cc4e0b940a3662704c64b1b31381e1228d989c0b11146cc4e039b2e1fa46cc4e019b2e0f6c6cc4dff930a36626fecd990bbe365a6fdcd9903aa365a6fccd991542365a6fbcd990dce365a6facd9905b6365a6f9cd991122365a6f8cd9709ba36626f7cd9901be365a6f6cd99163e365a6f5cd990ed2365a6f4cd9906ca365a6f3cd9916be365a6f2cd9905920be26f1cd9911020be2615cc2b1b3137866cc82e51b2d377e2748d989bbb03a46cc4ddb965636626ecc7771b31375e1b98d989bab24746cc4dd38f7208826e8cb0f0eae03ca6e7c7550b9218a442d82a713b6060c4b98a19098a02326d2cda502a9373648083089b9700546e0c3f30b51362e6c58d8716fe010c31a833d06960acc0dc87c71b21366e46d8d9918ba31646cd4dc99a8627ec3ba85e71b8e195c26b8dc91b0e2dfc6c58d3d056606e46db87c707123644273834b07c618d41698159033637026e4c33d085e31a41a54dc18e4e37026e3cd3d0d46370a6e2c2c310fa34ac69789d49b8723446e0cc670875) (ReplayFast.packedGroup 6 0xc227d4c7e31f5214e26d4cee106112f3e5e78f9f1b512f3e66383089d73078c65f8db3a08a14d46d94da983c632fc77b4d859b523612823d08d208e1942846d08d1d722f3c5e0908aa11b2f248448b2ca1172dc46ce5089a112422c07c8a6307f1422e84589a112e203e2845c00115060fe2844d0892116000436583f8a11726841e380f8a11303e40d383f8a10f39fc1988a4ca10b312473e8c2b152a381c33a5083807a21fa840cea505e536b6770828f1992331c3cb8b5114a236b4596507f998641146d9853503c541f671083210b7141ee74f8aeea0f33a0c37850779d2634bc694815d1cd624c27c7cc691f1d409673e8e351ce640944ca50758e260fb2821cc9d1936325c821507397862f043db833f053e302a838ce7f149936ae6d582e6a0df39dc152505d98d6378c6f9905c9b4338640978c4b04c93aae75285b918e21f0a813d02703c614d475586f317f20b9a75dc1e319ea14d475d8eab1b4141b622f851ca0d7312c70c896b08be23341328fef9fde125278ec10d1e3941a67528dfd1be22df2798ce9113523cc2833cd311a6e242a80fcb45203d419642c8e4315e1418e73c8052a0c3319462f8c870bda166282fcb510d3140ce5189033106a23d4385836d207141764c98df1040e374c2df831ea0b72c0c4188c42a0b328bc2ba833f096e0a7c490826500e6306c6098c0aa0af027482ac6770ae9414e2ba86771241414650789390945413e48d8b6aa09b216c4ed503d985609aa6c4cd8906953c56063885b1e2936fe3ba84630d6e14ac3e988771ad62f34184814703c61a3c77b88370c8a031c4b989db10b62dac59483891b7e40f44d9504b9d1a34ac6968336a09315146f8874ca04739f4811504797fa40dc099886316ee19cc0768ab7021a26ca773cd1f12163b9c29d4dc78d46147c1f180e704be06ac19580330d9e2804480887706121f4c6e3852b0bce1adc3ba8462a08b045c28c89c714522efc6c250439d6236467fa8eb29f5336447d450418c8a0a0a81fcb7710c5363e6358e7d1bc62de40b78b0313a21fd46e98dfd132536de29c8c5f18c6325c64d8db71b1e1d0c17b80c51c4207ea81ec8c1066a40ee2f88f359e6a1afa81cce8916ca33443315037879e21fc1734f0f9cfa30ac78750359cfa30ac11e8e1504d540ce71b870b011d40c6642841d023540be6938e83132140b66968d291ac21c6c4854eb5993a36dc75a834a9b2709043474dbb99863bdc0f14dbd9a4e3a0c0ab8ab09b2b33e467b8cf5079e36546de8a5105ce36b443f8dbb16593ab603c8df312c1361e6b58d670566361c7568d929e530434794502b9e3e26ca814c5550811409e6d585d50a6a078a812cec31339408e49f8d9ea04313dc7228abea0373a0c70c901aa03f219c28e501d91f21c240a0501b9392383c33750199c6a267480bcec31b693c8e79184aca02b400c7628db49dbf100c76f8db4a02739dc0a050119d2634bc6948f3b16e63da67b48238a01f39ec23a500d9ce6313432381aca017291c45d500985661d0a803c1c112ca2b02802cd270de2059c4c850039a5234ac12d50019cca14546b089f09fff07047fec369176235127fdcd27093625640f04ff983622bf27fbce831a4e264421685ea9e8b0fcc4cd4dcd87123d2c12f81ab065600cc3678a011b9a21dc6e48f449feb358c6b48da78986369c1a54ff397823dc27f8c4651fdf211c1ba4fed860a3f745b28feb9eca25527f4c4ef0ae53f9e29a8eab0de53c167828e4e9fcb37045d44fe380621c2c5b24f8f98ce3e3a7dfce831a4e167c28a8fbe9f5f3ebc6498eb09fc319dc17d4fb383823eca799cd6d13f6195c79984d69ea713bc7a983e69fbf106c0654f339ad63cca7eece3114321cda799cf331926325443a834b1d5a3d8e21782b306793cce7b18f329fb7286479f4fd99c4a2ee27ebc539096a1b144b38d929fab283c4888af09fa7216c0954fd1867e002c64f4fcf939e179a7e6cd271d0619544c84fcb9a5234ac40b4faf9f52135c2298657163627ec7d7834a9f6f1c2c7db4fc99d262ee27e3c5e104093f162c588ba9f87371c2f34fb58f1a3ed27a4cf4906113f0635b88e104f53d7e7af89fa9f7f16cc77286f09f7b26cc46085f09f7703142618d870e853ee603a842d16e53ede73487d11e153ed63638efe9f670d240334fb18c7a0fcc06b4faf972e35a47d6c53910ea3eae4b384b49f5316f4159833d085e0d2a7c7c51f1b1a1a8c21d8d3b1f1d3e1e75886a30a3e0f8c3ba84e70bce0e244e78f8710953dfe7498f7e9e3f184478f4f1d83d63c7278dca2d1e35362e6c580229b630ab46d84f4b9e960b8a6c6cd8d0e4d3e9e3b883f304cd363e2de8d8e9f033e044f44fa596362e5c1a54f8b9f162d927d1c0030aaa20027d0c3091f3f191441b4f9d9cca358473789f11dd60d0c7cdc3f30c793e6672f8a9b1a421cdc4ce8f9792aa3e562aa80029e831f4c2ae8f4099673a743eb8cb304593e4e6168bf91ce22f045df84c7166a25d434288a29f2312b420d846c9f1f0d2c4fd842f1ebd3e367bc8f3e9f17138c7898ac09f133a9c32e4f879ace35b4261834b13f61b144078539172e2c6a7a4c4631e913e164b984c49f0716ac4704f8190ea259c4354f7f991a323c0024f7d81ca3dee0b583fa9ef33a447984f7787e61dc27b1cc991ace35ac6b684c310ea))) (q (ReplayFast.packedGroup 6 0xa485b522588361a046b7522388360e748a252218836227467d521f8836231c5e6521d8836087290dc41b0201486620d87cea42f106c2b55215883615e2909c41b16e9431e3a58345218d48463a586892215433e3a583e1219d483e3a5829f181548363a5893aa4171d2c58252098e960f4a903c74b144148163a58750a4071d2c35e52018e9612028ffc74b0b9547f63a588a4a3f71d2c2c751f98e96188a8fbc6850802327a8fac685003637fa8f9c6850d5e302a8f8c68504ee3c028f7c685143a42c28f6c68513a2374a8f5c685115d47a634282f0a3cf1a143ce51e58d0a058a8f1c68515a5478644f82c706b5477e44f84cd0aa1477644f8b151b5d411659687790896064a82fcb2d0ef2417c82251db91ea28e46b751d991ea004c6a251d791ea2b5c72751d591ea18e468f51d391ea0b8467d51d191ea1db471451cf91ea14028e6c8f503b5472e15c90c6a39312f486351c792663c028e2c17d1e01470e4028f00a383040c64f51bf8402327a8dec605193d46ee36a9152a37308546ff51b7870637fa8dac275188546ce2bd8c42a363057c85851af8ac242c28d6c915216146ae33090b0a35319ec85851a794c2302a8d2c1a51815468e2d18c0aa34311dc868519f91a6374a8cec07d1ba5466e0bb8d6ea3330e146b751978afe35ba8cac9b51a89464e4f68d1ea3232d648a2518f83ba33ea8c6c6ef19f5462e5568cfaa3131bac714518793022c6a8c2cb5b1095460e10f8aaea30325cc063517f8a1e0fb28bec9b90be145ee09983cea2f313340aa517791420dea6d8cb771b6136162c98d84a0bb29446c2c48f1b093c1673989170ee20da426f889d002a17bc2ab8cfa9d273a4c782817aa02b3a2480a4d8fa0ba363a7dfce9d1f7d3b367398ecca07739f481d50119d3a40427f1ce891fc53f5673b8fd49e0f3a4c7834d959c4236527dbce8918d6357c7db501d9cee407283ecea520f93be67398ef89f733a747dc4fdd9cee3f727ecce931fb145d674a89eea2e73a5447951719d2600128b7ce97112545b674e8074a2d73a741d94e8d9d1a0cda8b4ce8d0a6d459e74688e8a2cb3a344f051639cee2c228b0ce790fc1457e74f8528a2bb39cc2f7515b9ce62ad28acce730de9455e7398994a2ab3a7c39a51539c0203428a8ce79072d453e73c8942a29b3a5c353514b9d2e296a8a4ce97052d451e74b819e9cff39fc0a55145981a25228a1ce7312ad450673c85daa27f39e4020513d9cfe280a89dce7f0c9144e673b88f8a26f3a942dc5135991a092a899ce930b0144c675288a6a25f3a4c498512d9d2605ea895ce93070d44a674e87bca24f3a744ad51259cee128a891ce77015d448674e85b2a23f3a745b9511d9d2a275288dce9502494466744845ca22f3a245b251159d12096a889ce8900cd444673b8736a21f3a243314bcd979a145a886cea516f9442e6368832a21339fc0c751079d4a1bea882cea501e9440e74b86e8a2033a745c750ff9cee050287ece77068d43ee74e822ca1f33a7431650f79d3a108a87ace9303f543ce75283b4a1e33a943e150ef9d1202b2876ce89094143ae7448aeca1d33a2415050e79d1a1352872cea708a9438e753805ea1c33a9c50a50df9d3a1f5a86ece9d006d436e73982a8a1b33a2435850d79d12215286acc6b1325434e7398a6aa1a32f344a550cf981a2622866ce730b59432e73986b8a19339cc0d650c7994623da862ce8d0db9430e7468a96a1833a3416650bf9d1a221a85ece37011d42ee7448816a17339cc0f450b799462e0a6d1ce191b4542d66708e7112b941e669390789b433a0c6d04dbd9a4a36f2859cc531e1d42c662e82589b6f3a4c6db503d9cfa40f27e6ce5b1f993f2e7448fcaa0073a2480150059d0640127dac3a71f693c466298f109b3f39f46cf4d9b9d06366a79dce931e7540867529020a15f39dc8324e3399d238ca6e9cde31ba53c0670d8f009d5b3a9475650499cee4122856ce93134a37f42fe4efb98b63bea855cc490bae40d2811cd2320453e1e6348f86a113422423450a99d26317c63183e91bbe17f2853cd271cb641e2852cee71c9a4002851ce8d161a290411886dca07730ac7098b789dcf39946a18cc71a5a34a46b08edd06fe339c28a82cb1dce181c61687010bf53dce0c18a6913b540066508d2d1a523b748008f7309a13d5e2aa86c09b2b3a4c55985231771368e7418073055619ba83bce3120ed40de6d68651206e0cd40f150839cfe241284cd09907da2284492846f0362078c57e8dad0ca233d45fe8c0305ce420c3794da99e5220dc4d982410c8a1a3c6d48da311820a3c0aa85f11b2a13bc7ab81e29b4726cc6d188c12076239a850c3f310f1427e4ee8c4b203542762c289db103e216a84dc11902460502778c7fb1766106c47a89a30c72347c6718c2d0bf53c667468134978b338c2fd50458e3a0c4c28c9045178a2f0478c50459de241127fcc8a1124a11bc7fc509180660cac6c3c1ab1f1f097c7a5cf4b01ce0f8c7c7833d1b0e147c84886a2a133371c38989b29e3f3c7c4d9509787c6139a794c9b31e523aea84ac7b5212702c46e6c629205717243aa8f9f9f3e12148154dc78312423e8478dc720863732848d0430711423e7998dc69f3f013441b843f1f3d3bde77b88370c8a33241844db383c633046d94ef783c6330477b4f9f9b76) (q (ReplayFast.packedGroup 6 0x3d1c7b693378d1e3cda994cf351e8e4ca299acce919d641ba999cc9b192e4cc68048fbb20bf358c759532f9f8a3ef479a8bff26394cb69958c07180a2ffc996932f180e2ffc678824d0caa417c7e293271ddd4cbe168928d1dde3312996d32b180a2ffc996932b172a301c5ff8cf102ae4a4482f4cc5a0be33143bc8797032533166608cc51b394cb69468daea65741d47fc53298d1e3ef2993cf3725294c9669d8d5f1de14c8e3fd8015242a3704807893920dd4c86299858922ae372c837531f9cb24a9a81bcbff206d4c7694a8eeea47b1ca462f8c6121f21cec196923d24fa3ab463e90d89d533024603908904c63aa298dcc9b192e16f47ba5319a632301c6028bff252a3db46798cf121163bbc77a531997fe36aa98bcce70f8236d27f6ce8914323fb27c5ce891c6a3e2a7ccce7d1c6a3e62785cc6b1d123c2a754cb7100e23aa298ac69b1ce6315c80d8ff112ad40666918e7d203140ce6af8c6b20654176038856d14522cb4225905c9b0b01c42b68a290ef201446c250519cee395482853139c323a0c213866ea03f321c80f4fb38b223a247d950d59bca211c00790d4a62330b442386f916694c3e6f2867717564352986cde70cee204c3d24f5d994205ac5838f5ca617356c2aa88ad17894c266f380eb142e1e92983cc2d01d607b459a5305985a2bd455c8b34a607181c54e80daa603106c26c80daa5ff356c20d89a317894bf66f3874b00c21e9297dcc2d0e9613c459a52f99bca1a143fa90d4a5ef379c34284570f494bd665088f50a7a3d72979c8f51116036a978cd5b11ea03ec5e252ef9bca07d486a52ed9bce094c3d252eb985a0bb459a52e999420d0c7ae52e7994202fc7ae52e599421d1c7ae52e39ab613f45e25065849a39dc420858920c941f670b907ca0c3219c5f790609dd3348c73e8e6119ce38d473987950aee276477482f4a00f38d473e8591200d3fee741890d1ff53c366158c511e193e76650871b1f394b866758e7506994b7e6758e750ea54b767438d2b10e14b6e6158e7d08e14b666158e7d10554b5e6158e7d16f13b8e62c8e831dc54b5674d8d3301a54b4e5f08e7105814b4674389fca59f3a143054f7198ca3dc2966ce9b18c21a4a965ce81016d4b26740885ea58f39d45f989aca58b38647418824a58738647418072a5833864741846aa57f30ac73e8b78a57b30ac73e8674a57738647418264a5733864741866ea56f3a846ab8ba2a56b3a846ab80209d233a4469a8602a5673a0c69385eaa5633a0c6938ab0a55f3a0423352ad9d02208a955ce831a4e0782954ce7119c229ca953ce351cfa2672784ce7d1e114a9671a8e7d1581333e73e8e35199d4a8e73e8e3505e94a8673e8e350bed3a2e6968e8b1a6e22625fbce9117ee2ce2719cde107e60a04719529f80e215b4514879720b94a766f08a451c6537465fb8dd09fe731947f951359c061a145069134a17b31ac0b58a4321794a6e63585550d1a42f294ccc6b07e609fc85e4fe998d623d441a90bca2ef31ac0c390bc9b8f26cc1048dc70e261ff278ec9b31e3a082283ac9b31b8e41d27a8cbad07ce45dc7a84db1975a0f9c7f48db09eab2eb48bb8f54a07f2eb47f4903e9e372eb40768f1a9e730f9c79c846f0b694a5e1f38db101da19ca7b6c1e31eda1bca7f3cfe703c53fe67fc81e2a52b078c19a83cea527078c29a85d4a5230b9c44f86d90aa136be173889f10fe36ba947c2e70db205527b1cf63069541061a583d506c1425e21d804b11a226326c6c43b0712363484b4fd38876012c6c687ee9e4b3c9421d4f2d9e5a10ea849c3890b0a424c594806c9b170e240258d8b09cd3e3e1c4851f212d3d3e7a78388a12b42541b883889f07060c13d8f8f1f0537366e682a703053dae0c18f8f1ed5361e6c3873904f540ae13d8fd320554246184808d21222a240a34f1f861222ec8208f1e9e8f0c247a38146a51b00f4379528b8986031436288ee9f033e042614fab818a21d47d588eea01340240624f4b9e9619a42c25289903e16127c2c08d1f0a3e7a7b0cf6113f54a1e4fd805b01454a16025851f0fdd423e02589cf13193f168478fc49887211c3418c429ba7211c2908dd2a507211c48c5281908e125293fc84700b149f64238b68a4f7211c493510b8cee06048854dff8cee103c6ff50d18cee1e848684bcb8cee02f45e552798cee04846e952778cee09ba93ac67716b949ce33b87aea4e319dc15d526f8cee09e26b7c16b125e35ba6a2c16b0c1a351268fc16b0a76347a936c16b0ecd49ae0b58bbaa4d305ac36852678aaa08346a252658aaa04ec68f4bcd8aaa2b6c5e64e298aaa225471452638aaa0472930c5550d65497e2aa8780a4bb1554414525b8aaa132a92cc55509a1495e1f984071a89393e1f980951c9d49561f980e11c51494e1f982a2a4a30fcc459524f87e60af28a9c0eb1522454a926c0eb138237fa925c0eb02f2310a605c0eb129e302a858c0eb06d642c2924c0eb063e374a923c0eb165d4916075877ca48703ac1304c9f95ea26ac64f524195ea28ec6214f0195ea160c780523f95ea0a4a91ecaf502e148ee57a877aa4732bd41be52378c0e0a1c72752358c0e23c468f52338c0e20348a24cfb8c0e179467d52318c0e12345e6522f8c0e075c714522d8c0e23b2915c607038548a630382c4a44f181c54650b78836) (ReplayFast.packedGroup 6 0x4ce499e8f3520ea4ee47fc942b1f7a383c3478241230241347a78d671ad63f5c59d8c59245550f626d943b9c4a470aa1cce0f18b2368a915d3db269e48ac7d252df9baa2fc48d4522ba586368c75982271d5d5076709817318923c3aa08cdf123514d3683f940911b6508e9618c511f7a3d4a8b0cfc30eea118c7a18e971a5e34a48b0824123024134a118cf519fa09346818f4f269a048c5c093e328224a22a11d161048246048268fc30eea118c7a193db269e31a47d293391e9e359c6b58fd722c209048c0904d1f861dd42318f4326723d3c83a8ff91ad6359c699943327b64d3c6348fa51d2e36b46978d291986508c777928d283a4584120918120ea3fe46d694231dde4a3459d933d1e6a324c88d82d1277214c4771541d9d663abca0e8fc505a250ac0918b81014a3dcc944922b201150766b58d670eca507288dd04d1f861dd42318f4326723d3c83a8ff91ace34cc9ed934f18d23e9474b8dad1a5e34a4661942b02462e040528f7325123eec915cf3b0a8210d49158f592236371419d92dea84745841209181209a3f0c3ba84631e864ce47a790751ff250cc9ed934f18d23e946d694231f8a0b44a158dd52849508e59d8d6b1ace506ca1154379ad6359ca1a8f62a2c33f0c3479433209a4604347917f1ff23f0c74b8dad199234bc6638d291b5245840ab82d12856048c9f18f3b19f615028b0c68f1f8636b48b08cfd049a340ca099326a2c336a47e18dbb267e3a7474b8d2b199234bc6638d29231648847b28233086a458479d815327c618849d38577222950d6a168eb6a67b36b4a188ebca86750cc67a933d1e9d50ce6d68ebd1f7a3cd4a18cf6d17f24e12a17cfbb201250b66498eb2a8572e5494891df28532fe4946542798aa1872a12cbf1163a46a2a11d42325824b1461c8df1163a46a2a11d41b15862cec5f88b1d235243746fe8df1197a4b0c7598c3b27823abaa10c0dd235231048e1541f98962774960541da8362b0c59d90dd0e2e30a475992c1258a3abc61d8df32385506e31283c128333acc757541791b63b8c61490dca82b321c30e5327a64e477aa09cdbb267e36a474b8d2f1a52048c5c093e32126504679d940f9b8a3d6421a540da3023d0c74b8d2f1a523ddc7cd8f3b1ee618844e98f6728123622a05cd2b1a5244642a7910ea81334ac694879513b24462a03c17320aa4fec49092c2a80b321c40c851ca8073b2488a540197d63be29ffcc6118be43729fecf7d25454fee2de862507823dd29fcd2f50bea44129fbcd431f863d7c31283c118d236447b153f58d1e3d3c78acf1504814fce79a9294a7e333247708cc31b0b41145e18bc7179236129f7c01126c14fb66eb93d8a7d728c49f253e9a52a3ef479a53e79a7a4d629f2cf6524b634ac6948cc3200638be88783591c5d364e79a91811b263ef29f1cdc908c636ec6e68f7326a34d447a753e1989a4f7e0a490d2a6a71a8c9ed8d3d26a54f7662a84c10c394f6e6dd904f212a41349a84bc5a46a30b46ad86070e022f129ecc5ed23394c066f39300a69f350c69e934ea7af319c79253d5a2c649c449053d39abe022494d511b9a5e34ac88d53d18c2e257c8b653cf99e633c48e853cda6562e546038c0517fe36bc9468cf319e2422c9488ef4a79731a47fa86a2a793410c35153c798aa31649dc8f52a78b0e64249916ca703399c38d8a5f25ea4e029e1cb7100e2422491753c18eca18948e153bf9f423bb29a5cc4f26954ef65ff8c051eda36aa9ddc42725754ee67e28fbca76f33d49124db39bce0fcc16a80da9d7341fc75c8db323a14ed671090f0a7674a4c8ee8adf1b554ec63ba8c671b1a3c9479986a2a75f0d7c75953ad92d6089c6c853ab9cbe3b6e1468d2306fe339c6b68ee1203236d44b28cd5176600548ec8ed71db6352c9514edb9ce634dc6988d5f19ce0dfc76d8994a7530a3452791df19894e9e7c2904d0eea3d3c2318da91e863d9a9d2cbe717423be28a4cfc922e2452427a839f23fa2fda8a4cfc922e213d48a453a39eda36aa9d0cec325454e7e30b8a31060a445479d88fb1ef13c5e9498daa9f3f3e7c00885ed1e2d373e6e78f9e9f2f3e5c837539da52a36ba9cdce0d25794e667d28f60a72f413481581431f094e5674b9122a6af38949ab5393922209549c8cf731f094e3e38b90f6a71b383c87f538b9c1a4af29c4c1cf25794e1e97d809f20b545f68be8f35270b4a547775383990e46ca9c0c5f521014dfe28d849126f54df60088f72a6f74a347775375a52a4dd29bcce61199d4dde7f3929317f236aa9bacdaf26da47729b9d179172a4a345fc928ea6e32f0c5e3936f96e24a7a9b6cbf91ed942568279095209a4dae8c08da8a6d327e4977536796ce1e3446653658dc63c029b1ce2725dd4d865f78ddf23394d7e85b846d224d4d7620e91c29faf16f47eb535b9d5e3264759535998ce3f4a9abd1711fb213d45fb53559dda3c9a9a9cc67212d4d468c0933ea69f3d846338f2ca23b23ec88e534d9e8e36b49958b9517fe4a428c2d31b193a326c64b91851ec241046b28d691f014c6e98d8c9d1f494d2e5b3901ea6934a545ff8daea68f365c044861722594d1662f8c6121f6201c87c534398ca317c6438598a6832ffc9498daaa67f09047d0868f267b3cdc81b533b9b5a476282fd05f1d6d4ce65ff8dab265630149468eef1b5a)))) (q (q (ReplayFast.packedGroup 6 0x3a5c6978d29141e478446a84191ee64a246e2872f1d8e511aa07d3e715ce18841dd872923c23dcc9448d89281e41daa2dcf6728b650fc634941328a62fe48bc928d19ea4f6c9a78fa5252a3cd4a2282711b92340c67e8b9521323a5c50791e11baa383c8b18acd251237149f580a6a8b731a4a09945317f245e49468cf517fe3d3c94a909928ae4f9aa2cd3db269e31a47d28dad1a864fc462b8be9281220bc4108b6d1f52511491d8f5f1e6a4a5499e8c9f23be283c9a993fb258637c458e91ee993f48ec5ff8dd51c1e47bc9618da31952327aa2bd3db269e3e9479a94451676366c9ed934f1f4a3cd4a228df1284951569d692c2a88f3cec74c92dea8a74264a1f8c6928264f6c9a78fa51b5a4e1479a9445105e2e54947944927e151466cc9104a89b410c7998f4ea893315c5f590daa82741d47fc5099a132504ca248f34a8973d545f593e0a89309043478fbca13350fc74b8dad1a5e34a48c0904d2132504c79a93b9287e4f6c9a78c691f4a3cd4a22944927e241d4417944b281231347aa544ba87e4f6c9a78c691f4a3cd4a22918128924fc47e18f331b92118c7a18d431ebe20bc6d68eef28964f9ca268f6728a2514a84cc775286642642318fc5181e2ffc821932b1e862e5499c8cfd1a061954486929126a6048c5738b8127c63d9c9448dc5014e1cbc9f28ec70d3a3cea84cd181209a4f6c9a7943f18d23e94a098f35288a20bc6d68f4f19ea426483a8ff9172a511c83a8ff927b64d3ca1f8c691f4a3cd4a22882f17f24a348bc93f1281231347aa54479dde4a3c94693f11802511c1318be727c23d52a29d0cb20ea3fe494681491ea9514683a8ff9172a3724231904d1d2e36b46978d2919fa340c32a929102462e047b992891b8a029c39793e51d8e1a7479d544f97c233246618c0104864172a26d0751ff22e546e484631b5a33246638ae70c421ca49488f731b12195483b8f9b2319512e86590751ff2243494681491ea9512683a8ff9172a45e49478bf9251a195448691e127ce3754a1253278b8a10744eb9330a88f3cd4a22882f0486432a866c8190235432e8658c39219951169ed934f1a863ea498d8f5f1f7a3f0c3478241230241347a78d671ad63f5aa09d43f1b7636b46a19037252a4e1499e917919ea33f468193f117d2504ca1f929522f24fc46d69385105e316ca0454139f523d7c7e18f4f209a4604120900b0caa24348ef93531baa504c74c91ef16da316ca04cbe921b550fe634943f1a863d7c83a8ff91e66372423190431b5a3d8ca048ff51d6e3acca228f351f7a1a3c1209181209a3d3ca23943f20863ccc6a18f5f28123d8c7fa8eb3288a3cd47de868f048246048268f4f20ea3fe46d6940d264e50fc8218f331a863d7ca048eb71ec63fd475994451e6a3ef43478241230241347a793f71b92118c7d48ac316763d647b980fd21ba32f462c92c0a88f4ee40ab82d103a650ac9f381231eb23dcaa10cc870a393d666739181209a37242318f431d2e33246978cc71a521c6c79d89f50a8210d492c8cfb1eb240b467e8d030aee37147b383bb251150366a18f5f1ec63fd47598fa91676383c62c8da2a88b350c7af8fa9167636b49c2933d22c2155c0ab94451c1e31646d154459baa36ec7e2900b048246048269433284a4f9aa04cd43287e3d7c7b18fa91e66410c6498eb32846502479a8dad270a510c8b05409a0ea3fe46e484631d2e36b46648cc71f7a4ee4347815705a2074c120918f28564604935904d1e9e4f9c0918b81014a3dcc9448d891cd6279472e872b2101508e62c8d431ebe3ea459d94231d3250249618df31916470aa11cd431ebe3ea459d8f33208636b4a1183eb288a41d47fc8b951f522cec6e484631b5a33246639181209a3d3c9f38625258637cc6f88e0d1c1e458479c940d231a0934a109290a88b09043478fbd1e6a4e148b08dd51c1e4b0c6548bf12351508e6a18f5f1ec6324c75990751ff23ea459d8f331b92118c74b8dad199234bc6638d292846511483a8ff9172a37242318fa9167636b46648cc70c4a4b0c6f88e0d1c1e458479a8f391f7a1a3c120940d231a0934a129290a88b4f9c3708557267a4884a158f35086a11b47078fbd1e764b0c3478ea7048245b48c08247209a3dcc4b49288a847350c7af8fa916763ccc8218dad1e9e41348c082410d1e3ef479a9295270a4cf412691df1c1e37549618ca917e246a2a21c6e325bd4d3683a8f54a813350c7af90751ff23ea479990431b5a1894a0490751ff22cec6d6934d1e6a3ef43478241230241347a793e70aae4b7c777928d213e3d529a6cdad270a37545f891a8a813458479a8fbd0d1e09048c0904d1e9e4c9e9f394418dc2155ca1551619b5a4a5499e824d23bd50fe9ed934f1b5a3f0c63487751f4a118c7a1943f1f861dd42318f4322c234c4a2091611d3234c46dd8dad19fa09346818157264e3f0c9ed934f28663d3c7e28c6126362b0c46d90dca64f41348c082410d1e402c993918104821a3c6dd933f27b64d3c6348fa51f863a5c83f8e0f15ce2e0405293a7212637140538f6528163a7ca04918104821a3c9ed934f1f4a41fc59d934d28861e54a11862507824cc2a21cd2b1a5215dc88a54098b7a40247de9409269a3d4c1ba8c5124f640eaa20d339267a3d3c79a904d230209043478fbca87f4d4c37081d30aae) (q (ReplayFast.packedGroup 6 0x9043478fbca7cb5194a1f929522f24f92a1cccf528c33d3c7de946fa09a51bc3475463a3024134a268a7726a54f965fd8ee1199206d4822517f9eb24f6c9a78fa5281a51945fc8bfb17fe50fc7478e97282636ec6d68cc91a5e34a4770917f267a4a3479a9179288a41145f493e52302518c8268fc528654f961208da920163d3c54d942b1baa46a474c82b1274e4f944fa8f3b111a37328bfccf5121a3c567a78f15201551be8c082409eb35034a328bf917f650fc7478e9728262e546648d431a5e34a47708fc31e663d7c6e48fa908c63d0c7ac8fc31e665034a328bf9287e504ca378f351f7a4ee4347890d04824a34a30917ea8df5034a328bfb1b7633247709295267a45e44869045201651bc1204f59a7ce29940668f591e6a3ef49dc868f048246047b3904d287233f4681865527ca27d40538dc525121f2453d8b811b123dcc8f08e6b208a44bc5f48de1235150e6a098cc91dc24a348bc8a7720893d66a1f946517f63324770929522f229dc822517fa2f24fc2a06cc69281a0904347917f28ca2ffc7ac8da91e9e50fca1c942326a6071ca3593db269e3e9474786312056364c79a9445167650946f892c318963d526c9ce971a5634b499e916119fa340c67f8b8122ce424c1578f6f1b895036a328bff1eb250fca1c942326a6071c9ed934f1f4a46048268f4f1ace35ac7eb8b3b284a37c462c92c2a8473d64a359423289a50348268d9322c150e67ac946b27b64d3c7d2946517fe155ca20933d1e6a51147de8b3b0d1e09048c0904d1e9e359c6b594391d66510c7574f59a8d651946a18fc31e663d7ca118fa9281a3adc8b08f351f7a1a3c120944127ce50948c08dc908c637747ac8f72a883504ca208daca8d751945fd943f19923b84a3593a528e6090434793f3208a51e4a328bff28d64e94a1f94731b523d3c120868f27e651d49d38bfb1dc233248228e8f1d2e04dc8159229267a3ef479a547994ee4d4aa3bce990c2e46a46ee8dcca45334ac6968d291986340c67f9228a8eb51945fd943f19923b841589044a7e745e47de93f2a8e71dd423193db269e3e945fc8bfb17fe3a5ca098cc91dc246048268f4f19ea34c46998d671ad64a347eb9179208a0ac4a389353038e0334a08547197d23a3c697821b282246a47538ddd22da3da479f53a5a8d651945fd8bff287e3a3c74b8d2b1992350c6968ee11ebe51347d4904d105e05cc8c082410d1e3ef479a9295267a45e4a338d0319fe411462b8be905624e9ca2989171da2459c8158a8b2285514e83f8d2b1a5244548878b4f1d3e514aa35d4651a863f0c7af8fa9287e51ac9f381c7019a50449f8917928ae4a52a23cf670481504659d8c5717d25044961546b9f865194a358fc31e6637242318f431a863d7c7d4946517f250fc7478e9728262e546978d2923024134a238f331b92118c7a18d431ebe3ea40b9907528ca2fe45fd943f1d1e3a5ca098d2b1992331c6948ee1141e4cf4946918b22f23d948228c5705623d9c88a910f169e3a7c9d25447a8ce4a3467e8d03288e33fc6818cfd230241347e18f331b92118ca1f8e8f1d2e504c5ca8d2b1a5a51c4158943ea8e34fc48f08419251237140538f5722ce08c47e054479ece4f944fa80a71b8a4a24a3793f123c225a4a238f72a8d709043478fbd1e6a4a5499e8a0f28cd51be7e18f331b92118ca1f8e97281d51a674c8617235237747b954679a863d7c7d48b3b1ec62fec6d68cc91dc245e48ef90451baa383c62b8be923524b0c6d18ca91b214e969d28f38a8cb50fca098b95251e5194634946728d251bca098b95251e5194634946703a63f14a35546f8d864d4aa36c157267151a66d693851e6a410c7998fbd27721a3c0e98241230241347a786c327cd519ea098b95251e51946d693851e6a50fc9ed934f1f4a511459d94671f861dd42318f4328d24ce4126855720ea4a449a98e0f038e4b0c6258f54a8d351a4a338fc31b5a4e1479a8f4f209a4604120868f1f7951ae6d693851f7a3cd2a34d4671b5a4e1479a93db269e3e94a228b3b28263bbca1f8cf5251a41d4a3494131b5a35ac6b393851e6a4f6c9a78fa5288a2cec5ca928f28ca1b849488e0f18b248aaa34d353038e507c7aa5467a8262e5494794651b5a4e1479a943f1d1e3a5c6958cc9198e34a48218f331f7a508c6e4868f281a118c12092911e8646043708153049a41348c58f4f1eca4f9c88a8a651ecd3ec67d88f3aa8cb50fc0da93f0a8c74604826877508c63d0c747890d153610b499c8f4f1a6234cc8b6867127ca0ac49d354619b92118c7a18e8f1d2e3324663890d1536462c9f282b11ecd517e4b5945d844e5062717ccff1a0646047e1877508c63d0c7478d2b1a5a34a466182b114ee04dc7b38e2f26a5503e67f8d0323023d0c7478d2b1a5a34a466182b114ee04dc7b393e71c5f3f04914ca0f22ce06cc15792291eee38bc88a545ba7e2504ca27928ca8a73d4c9d2ce0d257d513e59d882f18ae2fac8a18c25289e4ae49d290999be24672a1fd43f2132514ca2c945317f2504c8bc9295251a3cd467a8fbd1b921a3c23182411e864604826945b1a8631a4a09945317f245e49468cf517fe46048268f4f1f863d7c6e484631a0633f45ca8e97281e46048268c692826514c5fc9179251a33d46e4846327b64d3c7d292951e6a51146818cfd172a) (ReplayFast.packedGroup 6 0x4d32a3cced322d13d666258e0f258551669d28d431f863d7c7d48ac3167631a47b1946b28ca504c5ca8dad28b2055c2ab938525224f9c79a93b91c1e4fdc88090df258a1d9465e8d90a8b34e946a18fc31ebe3ea4561827118d23d8ca35946528262e546d6945903a63bbc94893e7251a3d64a3c90fb18464122a2cd3a51a863f0c7af8fa91676504c5ca8dad270a3bbc9488f35251a4ee484f934ca8f33f0c6348d431ebe3d8c3b28ff50b8a3aca9d2cd431f863d7c7d48b3b20ea51aca098dad1cee1b84168824d22c24f9c7778f35251a4ee49fb941f1ea93d6688090df0e2e3d6264fcdd5271a2a044378c69193d51aea358dad1a864e945ff947919ea3d3c826918104821a3c9f98fbd27e23cd494a9459121a19548ef8ed914ee4d4c7af8fa904364b7a76cd3a517fe51aca3c8cf51e9e41348c082410d1e4fcc9f88dad1f7a3cd494a94590caa477c6ea890d17e2519483f8d431db23ea47af9353163a47bc5b69409189a40fa76ccbfd17f620bc13894092196412476c8bd4a8b351e49d28bff28d633d47a7904d230209043478fbd1e6a4a549f993f119fe340c5f894651b5a34ac696943328b2315c7478a77026e0ac481593a722ce06cc157922d1eee4504826918104821a3c7de8bf11a86283c9a98f5f1f5205cca298e2f1b9d45068a091df24523754707845921fe3734437888d23dd38be6ee888d235151e69d28bf928d6504c9ed934f1b5a3af49468f6d22f23cd49f88c691f4a503ca229479274a2fe46d68ebd1eda3cd49ed934f18d23e94a22827128264a348bc93f128d65194a2c8e2f05623cd4634940f14ee4d4c9ed934f1f4a511435a947104821a3c7de4e2fa85637549c65479a86651e453b9353153650ac10d92dea8f32fe46d68ebd1eda3cd49ed934f18d23e94a22882f18b650225eacbd504c5515e735813d24d64412a38cbff0eea118c8c0904d1e9e34c46999470a74b51ac9ed934f1b5a364c9f88beb274a41d49c28f3518d23e94a079445105e515c6d693a5270a3cd49ed934f18d23e94a22946b281e364c9f8877508c63d0ca329413172a51e453b82b126a6283c9488e0f1f7a1a3c12091811ece38bc22c911b1ee551e662b8dad270a3cd49ed934f18d23e94a22882f17d6436aa2bd45726a629dc86d8c4d1ea9512e2ad8fc8a74b51ac6c993f117d65194a0993db269e36b49d28a772896364c9f8941327b64d3c6d6947918d23e94a228eef289e4a32a3ccdad1e6a4e12a25d433270a3bbc79a928d18d230046018fa5281e51149a98271153650ac82481df04c6375c5d0919c9e473c8c8b453a59b264fc4a0993db269e36b49d28c691e6a3e94a22882f1dde41d4a25928ca8e7318462f90faa74b4e146d654339b763f148058241230250cc826540fa89a51bc7de4d93a8262e54947545b94323dca9f2ce1321fd51aea3593e528b63f0c6a18f5f1f52504c6d68d9327e229dc9f3940f121a2a6ca15821b25bd503ea35945b27ca364c9f88a7727ce0ac47e18f331b92118c7a18d431ebe3ea46dd8dad20164ee41208f3523023d9c94a933d281e283c22c91df1ee6223496f4d9397f2350c7e18f5f1f52504c5ca917927e64a347e2890d0caa4f9c8f08bf39baa5092a35d3e528d63f0c6a18f5f1f5220bc62d9408a8d74f945fc945b1f86504c5ca93f122f24fcc9468fc5121a19549f391e11a863d7c7d48dd528494f96a2d946528262e546d693e527ce51ac9c2928f1e6a4fc49dc8655252229dc5f9546ba7ca4f9ca098b951b5a3bbc94793f114ee504c946933d1a863f0c7af8fa9105e41d4a254bf39f86350c7af8fa920ea2fcc7aa53fda7fa3f2aa11d2a31efa42ea67ecdd728c72fbc9ec543f83be41225f9cc4d04e220bc6648cc32196436c8248be10c8e2f9c5f9905ca7cb516c6a18fc31ebe3ea4138882f20ea5194a098b951b5a33246619457267a3bbc9478f35251a4fc49dc8c0118062a6ca159049183e077c82e8be7228631347aa546783be098a88dc2711bb2404aa2bcdad121a4e14a24d3b91e69516e7e18d431ebe3ea4a2d93e727ee512458e941127e245e4a2b9294a893516c9f39413172a4a3c9f88a771f86350c7af8fa9105e5122a2bcc6928ad516ea2d8fc31a863d7c7d48b3b18d23d8ca329413172a283c88d9467252a3cd47de868f04824f948f0945927e2315ca068d891f863ccc6e484631e8650fa88dd45b1f863ccc6e484631e86350c7af8fa9167620bc6348f6328262e546d69385251e3cd49f88fbd18ae1a3ca0682411b1250fca2453e59f86350c7af8fa904e237549c6543fa81e0ac47a0545b9f863ccc6e484631a863d7c7d48b3b18d23d8ca098dad1d7a3324663945b17f24a347b6922122f2519c79a843527e23ef462b8be90d1e50341208d89230241dc7b98ddd111a46a27acceb30eca3fd2a2dcfc31a863d7c7d49413172a36b4777928f28b550367088da325863acc0168ff4a8cb36eca328bff281a3d64a1f8f1518d24f947ac940d22fd4f969ed934f1f4a4cf479a944527ca50fc7ac940d28ca2ffca098dad23024134a198f4f289a3f14698935305a2446ca21942aa7cb09043478fbc9e2b33d40ab8f14a87f3d64a06943f22fe1b0c9f3517f83a6155c9dc8f3526793d66634946517fe50fc7ac917f27ca3cd4a1c8f3517f22feca098cc91dc24a348bc904528c6))) (q (ReplayFast.packedGroup 6 0x5252a4fd47b230209043478fbd207d52767658570a74b2fc46278b3b275a4b0c9608df1025e46a49d28eb2a9373f0c6a1944f1ebe3ea4417947b29334604120868f27e650269f88c5b036a5022a3dcd431f863d7c7d4944f1c5e2fc49f38f331b92118ca328cc91a5e331c694947b28d23dcc52a8f3b0a8204f47638cfb104e44a42a68d6f281739bc7ae5497a30209547b953939a863f0c7af8fa9289e38bc9f3882f1e6637242318dad27263a5ca2793e71f863ccc6e484631e86350c7af8fa904e220bc6349413172a205412a84591b1248a494a8f351f7a1a3c1208f67292e47846ea8e1721fd4e4e7b9918104821a3c9f98fbd2922525c79a821b27264a5496f91dea92f4fc41589490a45336b48ef8dd524515256a4a90a6a8f7350c7af8fa91c5e2fc47998dc908c651946978d2928d251ec7b953e586460a64a1a54939d2e513c9f38fc31e6637242318d431ebe3ea41388c691b7636b49dc900b1e6a090494a91811ee6205412a8d8923be385c6ea90fea8f74484a45cf691e7543de87b8f02a8ab44847ae8a2a9c5f2fc47175491a7e23134a0493f0a89f4f9c6348fc320ea350c7af8dad289e4e1479a949128e24ee4a068f54a9233f0c6348dad270a3cd47de868f048246046a18f5f1f52267c7998dc908c641d47b194651a82330c6438ce706fe3d546279491189e3f0c6348dad270a3cd47de868f04823bbc6a18f5f1f522cec83a8f6328ca504c5ca93ad28aa522ca3d92c325224a347028e0d1b8e524c79c5491a7723494a488e9727ca429475b8c931d6625642a692b1001a0f947e390291f2a496c92f92630ae236d48ad916b15f6185c95b8fc11ee642dc4f18819291214746c48e9f1cba15741b38139292e38aa9f2cdad1dde4e146a18fc31ebe3ea413890751e665194a098b951992331c8c7928d1d9e429c83c92911cb24f9479c54919a4a0dfc6738c691a863f0c7af8f63292234947e18f331992331c661918b231e40a492d8f651d9e36d4a0590a720f23964715540d9d4e350c7e18f5f1f522cec6348f63189650349608d89025e0c8c7595497a01e4a82a4acee5224d524e49c8d23127e42bc6e58db4a81736b49c28d431f863d7c7d4817320ea504c5ca900328161e541c98e9f1e724a4470992bea923429475b8c931d6615344ac91271dca4ac2a47cec1256152366438d431f863d7c7d4899f189e4d9aa45cc871f863ccc6e484631e86350c7af8fa9167631a47b193ad18b250346c4855d1ece50fe433943ea913388464384db290f1f348e154859bb2520e5598fd8a903099c7a29080a8ff2acc875547d9afa449aa3dd3ad283d51d648883932029513ea098b95251e4fc45f58fc31a863d7c7d4882f18b606d486d5471a8e23d8a88dc7cd06ce3622a38c49b0b3e50d2914ce1721fd45065f582b121b548b69f586712241515662c9454a8cf1b1c3e68d90a87f350c7e18f5f1f52267c08d8c6f0c395146a289110a0373d9488a4c2182a2459aa20cc592819404e72c9078a1ef42147a952c58292450aa35cfc720f145fe3b08eac9e2b3ef43478241230241347a78d671ad650628b0cfbd0d1e09048c0904d1e9e359c6b58ed8a837171420e8d90a8ab383ca2a5465a8ca506c8b08dd51e2a4f6c9a78c691f4a5114138917f281e51aca12935303a64e34a194f15a83645848bf946b17fe51949ed934f1b76350c79a933d0aae3c54962941b17fe45fc79a933d22c236eca358f151baa5194138938ca58b3ea47af8c6926a63e949fd8e0f1baa2fe458e8bf1235a42c48f7923b258a2bd42d852c5816611044378f59258a437c87b90fd197a18c48098ba72595404e74d8c6105114586a0d917f28d6458479a901328664f6c9a78c691f4a5104a0793531842511459d9075284a37c49618c4b1ea94dae9a88fc126d530865ff8fbd0d1e09048c0904d1e9e359c610517fa2fe350c7e18f5f1f52506c80d8dd52849406e8bf8fc31a863d7c7d48ac318d23d8ca0d946b28ca458479a901327724fdc58e90f718772ceca128dfd1be24b0c9628c3b197a2f569e08d90a027504c6d6815705a250aa8bfcfc31a863d7c7d48271283651aca3293e7288245fc6ea8e0f20254e963718ff4a83736b49c28f35283646049ed934f1b5a4e1479a8c69274a1dd42318f4328d62f54a198157267241347a78d6b1ace51947d2944504e2504c777928d172a0b4494893e520ea3ce472c8d25281e406c9a98ac30d8650fc9d387950aee4ff44ec932728cd506e120868f1f793b662e2841d2831519e88090df0e2e1d94a0c53e5980630049f290491bae519aa1fcc03180209c4a1f8cfd04c52f569d28dad270a3cd4634940f20364d4c9ed934f1f4a511459d8eef28d65194a098b9517aa09349488e0f11b631649614bd5a7b64d3c6348fa5288a2b0c59d877508c63d0ca099339251a2f549ed934f1f4a359c6b5941b1db12f567a7904d230209043478fbc9db33b8c61486c3220130866b5941aa0374e94a3581d3286631649d2946b0aae51946d693851e6a4f6c9a78c691f4a5114138944103a650cca098eef251a2cec80d8c21209150dea1b9460a69b4a548ef53518eea118c6dd902b1f824d42a2cc16924761cec88090df0e2e1d947e853a5a8262e546d693a528b24e1477792910d86350c7e18f5f1f522ceca35941327ce155c8bf928d213e) (q (ReplayFast.packedGroup 6 0x4d4483a8afb02a2459c0d98ecb19ce456c8ae8d2307265072a04d4a3296e219c6dd89e3286631644178e8f1b5a350c94a9385267a502467a946126a22bec9d28e2f294633d49f1817328ca36b46958d2d02a211648b39011055e3a647bb92df28a6477a9d2d3531ebe4e947b154c3a98641d47aa541da522507479c4c9fa94650cc3ba84631e86504c99c928d2976507aa61d4a320fe4cf4a30903ea96f4f6c9a78fa5294650cc6d6907f296e4f6c9a78fa52946530c64f949f28c241d47aa549f933e528ca198c59190e1dd42318f43267252ec08d8c6f0c39327ea61903f20fd52dea228f35270a40fc5f893db269e3e947ba8c59190e51dca5b837525022d9c08d54b797e23dd42de8c59295e4b046f8812f235a3eb43718d631d5d4d963718bf11be637c49b291aca8ef3dd462c8e19247648fca5792c1023637bc4f99240a97b383c95c54c3a94650cc6d68d4329864f6c9a78fa5297a33d4a519477296e528c9ed934f1f4a52f4a3b946120ea33d49fa899f05ee2ceca198c59190e5194a098b951b5a327c9f8949f2456528c67a8c59133e527ca3084f928ca3ef43478241230241347a78c6118ca325c64d8db920ea22a40b98c591d9a24fc9c58f389d9b3b346918f391c1a5302766cce719ea528ca328d2b1a5a34a47668db51d5e1fec00a8eb31da23ddc2a693f71b76428c9a88afb22cd36e66dc906117de36ec9a18911002252fc9f1522ba522383c7ac92b92626368c7538227024e3a046e38f152662318c62f941d1e7238d46918ee72456153409c935f1d2e20542ae93e3295a36ea9afd12726be099c7508f450a3a3a7c81054c3a6a63d7ca078f631e6a4e949c254bf8c2e52faa60c04925ad327ea51882f286631645f590daa8c333d4a305477a7b64d3c7d294bd19ea20bca51943318b251946d68f35206e4a549c2940917e238bc9f19477297e3a5c12a8c9f23bd52fe1bf8cf51a8634bc6968d291e7640444fa8f9b0a9a496476e919aa97b267c59d94a3286631646438e190eea118c7a194131b5a4ce499e8f352976507c96092c302364a346f789f31dde2fc48d954bb844e25ac78a54b9911a37748f75461a06e5182a5bcbff28c152966958d2929494fd6a098b95251e4fcc5ff93f4a96b36b494a938522f2524296ac52725a951de6988f4f28ed3dd62de822712d63dd2a59c459202152c62bb93fca7831b0c46d8c59190e4f6c9a78fa529462cec561899f25864b0408d8df319764f04a588f3527fe3c52a58cc8718b2236c59d92c31be64f04361899f02364b0465d8def158638646d68ebd206e3db48e08c03283e505c983809f236552be2de8c592586368c1138f74a95b2acc85654ab8f2a405261dc22712d63f429fbcd2b1a5228c4a52c9112229527e13680f126a236ec40c901e9b771dd42318f431b763d9c99f93a6a717073c9c5505f9ec60f04312905ea88331447068da2a947350c7e18f5f18d2528ca2094351b12527c7d4899f1ec61b0ca278ff51f6a3acaa1acf630e561aa4a1a4bd5a89e3adaa20d49f0d86527ca499440a947527c36194a320ea3d546348d431f863d7ca518bd51b1241fca5282410d1e3ef481f4bd597aa4fdc69294a320ea519472e90790fe63b1c7aa949f1a863f0c7af8fa91e6637242318dad20fe4a549c28b1d1c5e4b7c8ef90771ee64604120868f1f7a40fa9fbd4a320ea3d54a51949f18d2350c7e18f5f1ec63ea46d6907f270a40fc9dc93f7187552a618890dca88341fca2093b9207d2f56a518d431f863d7c7d4882f20ea3d54a04cdad252a4e148bc9408a883321c7e18c69293e350c7af8f6328363ea44cf8b3b18b25104961811b1be632ec5ea54a7a51e4fc2a52cd431f863d7c6348fa9293e513c75b91811e6637242318f4315863d8c6d69295270a509458e8e2f1baa52947b991df0e523e747b34c3b95862c7461d90dca93336b457386212932477a6c8cb8714fe3642a52ccb321be3acc5c38ff4a947524ca4f54a19cde40b438d925925c9525673392f4a8f7391483c5499a0ee3dca9c9cf572095524e6a18fc31ebe3ea44cf8c691ec61b0ca0d8c4f190e2d9c08d54699f3a3dcaa20d49f1a863f0c7af8fa916764fdc960540da51a45e2a27c76519162e1ca27549f9a863f0c7af8fa9167631a47b1907f27ce527ca38940d27ca3624a2093b9207d4f969f28f62a89f38748e1540d98d2350c7e18f5f27ce527ca388dbb281a402c1209181289e3ccc6e484631f5234bc6948bf11c5e5234a3494931ee6362479d8323053235bc09e549fa89e4f9c7e18f331b92118c6a18f5f1f5241fca4f93931c5e5264a3d8d431f863d7c7d48c69102a3624a4d8eb71cde4002a3dcf73230209043478fbd207d52667e18d43289e3d7c7d4882f2932350c7e18f5f1f52513c9c98e2f293e3a5c9f382711e6637242318c6920ea3dcc40a82551b1248a47aa9294a937321c37194879c3a521a9c9d49f1f86350ca2793e71e6637242318c691ebe3d8c7d494651b5a34b46948e2f27264e94a498d25291a362472e881506ce41e47b9800d230249641208edd0d1e3adc7de944328cf3cd49a6548d98d2350c7e18f5f1ec6519ca46549fa0fe527c9f3949b06fe3f0c6a1944f18d23d7c7b18fa928ca36ec6d6947b230209043478fbd1e6a4a5499e93a5201634948528eb71926510c75991df0a9a) (ReplayFast.packedGroup 6 0x4f6c9a78fa5294636b483f8f35207e4e146278bf126463d4ca72899f15c202742de94b920aa4f8ca068e312012057483b89f50a8240a479e94e322b5539683f8dad29923cd49c293231ea61304a3294b72922412c81f8c4f10ce321c69294a31a5634b428e93dd1d422064753936b1e46429a7e5cdbb072640546da876b0ff6005410792151eee494c7678fcb205e455435d900f2031538e68291249e472bec7915323a8ca52dca4894c92096339c72d8cf51a4a4f6c9a78fa51a4e528c6a18e35127e4c8c6da8e31041e3bc49f18ecf1ac238bc8028fd6a64735046619322a9c34994985cc2d26154c8e49f9019264636d2825d4912946412c2bb8dbaa9af2b9ca6b504ba946412ca4893db269e3e94a22899f2992518483a87c126d653347aa504ba0fe40fc6d68f35270a412c58e8bf1206e321c747949129461f049b5881929c21c84570923f25024e2c8f7873b21ba37f446291c51fa15386627901ea09741fc81f94912946350c627837f0f824d4c9b58f5f10323ea44cf901ea56b24fc951521d9f8e4b9aa6ecc8926c550a66d68ebd1a863a3c1bf87c10aee4d4c9b58dbb1ebe503c40c8fa91ec63cd462788a9133e3db43458b45285214747598c851fe95326a5194c9267a3cd4a0794dd0d864d4aa6fcf3d1fb953769ed934f1f4a4cf479a944502e6528c83a94c91d1e52dca488d2528ca504c6d688671b765374a1594df294653244f1936b10ce36eca5b94911a4a51943ca921d001a40a498b521da922339ca329491296e3494a648e8f2946219c6dd89e326d6350472c879520f240146da90150ff604c4768921d256a412aa6fcf391c26315478754dd8726244467390149dbf349485383931dbd53269ed934f1f4a5324a228f352679536e25f8a81271648fc08d54d98eca38745c391f0a9af43ac87785ed126a098aa6acaf9219d51f6915947d21015326a5193db269e3e94a64877508c63d0c99c933d1e6a534c83a8f54a9a74584643899f189e2d9c08d54d18e9e363aa67ce1b236553366278819203d532e7098c5509824afaa64c99f02e652dca488d25294651946648cc7267a41d479a940f26a63d541bf8c8726be531c3f98fc70ae24f048e954c7989e3cd4a5b946520f2380472c8e511b8e3ce454a804920794b5689092d522d5531662a80c3257d52b63ca8fcaa6bf313c7538b670235530e73f8e091b8d52fe81492e4a96b281c9545429819220f40b090e6a81b385443992bea923528c6c99491281a29dc9f84d93a2f2364ca14929517fe50e479a53f5814a43faa06d4a3281a33d49fa93f129224f6c9a78fa51b5a41fc5f594b5105e1edc4108b6d2636511491f8f35270a2c748f78dfd207e3134643938b1d9a52faa5ad4a3281a52d4a308cf520ea3d54a5193f527e23134a6154b5a0fe3cd4a5a903ea97f47c47e850a39bb617b4a60cdd3235d2f565ea8d88a81b50a49f88beb27b64d3c7d2933d281a41d47aa538b8b8a10747e8536b8eea118c9b5540da8524fc4a098dad267a3cd4a22882f281a4f849bd4ecd8b8a36e622f811aa923528ca488db919ea4fd40da93f09b7350a49f881b5292148ae6958d411a5234f47b29261221e400c1ac91549a5f167c8ed5491a9224f6c9a78fa5296e350c697922b292134be7d48f5f26a634bca05c49b2453167c7eb4ddd9d3e4ff2a48d3db269e3e94a4894451e6a4cf2a4fcbff287134bea518cf527ea4fc46d694451e6a4e145f492950b7a51946978d29293e2db40378ddd297249c49f192291e7604f47638827224244a452a854d28163f5aa4fd4451e6a41fca5a903ea213442478152299d2e205412a9229201148aea518cf527ea4fc45f5882f24565184a4f90daa45720bc83f8f35296a40faa4fd075189a3d529d2cc09287151ae72c946aa92320bca1493f118b62fac86d5429a82645e4a148d92a96752cc7b9540da8262fe4a069490a8a738948f8543b9f5250ec75b4ddda9463a6430b91ef1bba4f8a9ffc93f20494f066988d3322d53c564818819217d52de63494a328664f6c9a78dad20fe3e94a5b8f15296e528ca198dad16762b0c62c88db0d864b0c9e08df1284a4e1479a93ff28713c562de931b288a4fec79a9385267a2c7467a8f151d1e12bc6dd903f17e23cd494a93db269e3e94a518dad1a5e34a46258c9f06ea15bc923927b23de37f46f08ddd1baa4d449f191df1d5e39bc50c94531d9244ba78acb1d27b64d3c7d294451e6a4a549fd931b0b7a41fc78a8cf5163a2fc4a518dad1a5e34a42b7923b248e47bc39d8dfd1bc237746ea90dd21be4f8c8ef8e9b06823a5c849838f26a23714757872f1cde3b1c8974f15993e40faa5dd0b10165327e5f88c4b25864b046f98df1025e42c48d58fd126a3322c8e354c397d6436a603cc07287152de9ed934f1f4a528ca198dad1a56350c69694b71d1e530c7d494451ebe3cd49a99295270a4cf48bc8cf513c606d49a893f115f605448b381b310ca3b2c76a94a310ce36eca228f35252a45e40da93f11eea321c5f885bd1d1e51946d68d2d1a52086c6738edd22ba3abc1c9936523be52bc6ea9409a47646b2a61d4c3294652dc4338dbb036a278ca198c59190e2cec74793db269e3e94a048f35281e4d4c64f8bff29764b0c9609365025e3c5264fcf351676528ca329413172a36b46958d2d1dde4a3c9f88c9f19ea))))) (q (q (q (ReplayFast.packedGroup 6 0x55fe2eb864325b155f66fa91ecaaf7232c42293a2aaf3046404d937aaaef4a3456f8eeeaaeb35848ea55739c2e55c687f8acd22c555be6b58d671fae55b6827908f1ada3d846348fa4a007109c8019312aad732747d59040a153377c85455699d2e413423183bb0c424a247b98b491c62448a78acfc10f6e482478a55679d9e4012ab2c6552779558e3ba84631e8655847a78cf719f2422c9b8955f1e8e1a3a9b8d37117923bd2ab0d3191e6a3ef47a3868eaabf3af4aad8bff17f23ef47a78f3519ea3db2aaecc671e593eae2de8c9b192e3eac6b1928aaab73ef4aaccf352639555e6eb8c491c2643fc54092391e1d55569de8cf319e24dc46ce520198961edc410920124764c4c96355538b223f8c7d9933aaaa3258c86d90fb2a9f490c05950a987d242a49248082aa9b35848c9554b9d1e257ca5b554981723c52aa3c23f0c9a488aaa2ce13189205cc7875543a94e3d3c7798ebaaa8331345f381490c36450a962cc4d17ce4b12a99ce592a65549e0ab9526aa7f3a5c88a4ec599ce15dc34b88fb22b63b1488a553d9f5216f42298f5f1d62461c6b28d6919323e02a9dcb8b199e54e678991769f5f16f47d75537991a32446ff53899892384c9c45533aa664c7aa9ad2a72a670d6495055318aee39643ca9018aa5f37349cfc459273d54b66b090e0aa57527488f5529a1fe458c56692c6aa4f39648125525a25a26a489955239c1217a48b153158292277498a55219c2642142f492391502458a9eac9c90bd2383c9ea92b8aa3f05cc95f551985a254648ab50539c1a3124842905326255476673837f0dc236d2a8dcce705a2544ca8cd0291cb6545e006902eaa2b3abc0169008aa2715dc6da55119abe1c2c85e550f9f42541ea8391dcaa072fe47d09502aa1b175c02492d8a9f3377ca7c4fe59fca41ba6f3d005232d4bce6f392f2a6ab4d54a73550b9de6539aa84cebd2a0f4d549495505949e367aa81cef31fcd54066ef94ff87d246726adcd5b1aaa4752a7ecb7120b953ee7188255222153e61f491eca827240ca0954f7837e3eb2a7ace05262553ce0b9919d257e3a1474f9116a9e3357c7f454e99bbe53a2a77d12706ba44a2a76cfa905ee3dfc7e48e211b1153ae6468c91236d53a61f491ed02de3c3aa73d2931b554ffe72f93fea007201c95d5371a6e23bd2a63c24d108241946e59156a7b73e848238cc51d7a3bb47939292998b4dc466254a79de64d029becfa11dd94cae9958b9517fe4a42a09c33921915336a6694a3282636b49be94a328262e545fc861b294d4df694691791dde538e38f93f0a8ff2354a3f54cda946504c6d68ebd299a364c9f894e3299a364c9f88beb2946504c6d68ebd26fa53346c993f117d64f6c9a7933d1e6a31a47d2944518b606d44178ef8a6fb4a347b691df190e06d4777907517f62ff4608849128664df46dd8a311e6a4f6c9a78c691f4a51144cf882f18b64324a6390031d4e046c637861ca007244472d8f3527b64d3c6348fa5288a267c0b994a31cf234ac6949079001a3d94801910f169e3a7c79c851d25b212ec7aa54e3a9c62faca518d4311964d4c7af8fa9105e316c0da8ef8a9c74a347b68f35281e4d4c4228eeea6c300449b04f238fe6200c72d8f3527b64d3c6348fa5288a267ca518e79214e3a9c30e8e9f168a01246dd8f39169e4a8aa63cf3527b64d3c6348fa5288a267c0b98d211eaa3ce402492d9097614729becf3527b64d3c6348fa5288a20bc0da8c5b17d643249ec82630c8e3d52a66d4cd17d6350c7e18f5f1f5220bc7998dc908c631a483a94a3282636b475e8cc9198e06d49be94cd1f86350c0da8c5b17d63d7c7d4882f1df14df69468f6d23be3cd47de868f048246047778cfb17f62ff460885411eaa52348068d8904c641dc9be919ca99b4fc48bc9413172a4a345fc928ea64720bc5f582b127da40341315465a192240c9b554b79f82412e48190c8a9cb38546c4541d969e4ff2a3ccab30c4243aaa48c8fd1f97322497754a398d2528aa64c57122d5528ea519413172a4f6c9a78dad1f4a532483a8fcb292251e4a229461293e50747aa5479a92241fc7a9804920fe52447a98dad1e6a4e147e5929523be37545f8903f189e40dc643903b145e05bc92291ef0d3e1b8c10d9478a923524467394a329ca36ec82594c919ea52dc6928d2728ca350c71a8e590f2a4c8c6da54e5990e412ca649075296e524469293db269e3e94a518d2b1a5a219ca72944528c22d140b9899f1eaa313ca66935f0a3a4daca638ea11e4553964338fcb190e36b483f8f35206e4a549c291df17e2375481f8c4f29ca5244673904b299233d4a5b8d251a4e51946a18e351cb2538c83f903f189e52446738dad29923cd49c28fcb252a477c6ea8bf110ce321c8258cf5296e34949ed934f1f4a528ca328afb1a124dac8178819001a4964a73907f207e313c4cf901ea9cf16f45a2851d15c252e48f793e30dc640b475754e3a646456aa72cf5329961304517816f248a47bc34f86e328f341b47e853239766083c7788ecf1ac240148ed4fcba0965324a5b94911a4a528ca328d41198634f472d8ce71f965194a5b94912992412c6738c8720ea34949ed934f1f4a528c6958d2d10ce4c8ca229461168a267c7aa94cd189e4dac28e8afb1d4251e48ad5323a8ca52dca4894c92096339c72d8cf51a4a) (q (ReplayFast.packedGroup 6 0x56ae7768f1aa9d32fbc0088ddf23d9412e6268137209556a67ee8feb9fd644528cdcccf0062370aabac8032aea466a7f8ce0d189a277428d92b91fe24b12758cbef233e3ac457a85249d6348e42eb802b18de4b627f6cfa12a11566ea73959b1e4d461e2f68dd2a337200c76b8d5b23354a2e7d09508ab373e84776535ba3aa46de61692e2991b20bc5f891a91316436aa00cbeb05623be2ad0d0431e663d3c82691811f423bb478d95a12802410c7998f4f209a46046468fa11dda3c9c9498ebd208e3bdc9b8953d236e33141268bcf1b3a14cc4208ce71ad24d6cad0940120863ccc7a7904d230232347d08eed1e4e4a4c75e90471dee4dc4a9e91b7198a09345e78d9d1082422ca738ddb18ba267c59d817317de378c6b4959b1ac639dc6248f5f2516349478f8e0d190e53ac8d98ff5230e1b8ca4d92bb2876362459f89f31b9a398c81e811b1d3e13047478fed274d4a2e126904d23022f3c77b8fa11dda3c9c9498ebd26e23674299884119ce422ca738ddb18ba54f417b8de31ad2455ca63820f1d2e3b3c94594eb1fea1b8c7588f5f1cc6526c6c44eb1a64238c46e680111fb14d6e94b8e351cbe348c9ff932122ae259472395a58ff64c947fe51b7a0863ccc7a7904d23023c9ca738bcf1b3a16248db8f1aab43410c7998f4f209a46047d08eed1e4e4a4ca818daaab4f396c8024c8da0863ccc7a7904d23023e847768c8d1e3530968a18c25257132368218f331e9e41348c08bcf1dee3e847768f2725263af49b8908b17de378c6ce90472a7a5004646858929ce31746ed91b7198a339c4208533049a569c6228d231a4a4a5c78f8e0d29d6568471893611b995686ad08c5d2a7a267c59d95a51aca4d6c6d092bb1d66109c7588f1d191639548d9906f13e6255408d90291d1e4572ad3cc8d2802410c7998f4f209a46047d08eed1e4e4a4c75e90472a7a3bdc9b88bcf1b3a1624a7391b7198a0934299884119ce422c6ed899f05ee455ca638bb3002a3a5c6e08ed72b4e410c7998f4f209a46045e78ef71f423bb479392931d7a4dc46ce8c8d208e5004a9e858929ce46dc6628533049a21046739157041e3b3c00a8dc1298e3a5c5d9908b1bb631745f78de318924a2cad48e971bb62fbc8218f331e9e349c72d906f1c9653a2ad4cf1f29d65684ad48bb32a7a2cec71f8e411caa356c78e8ef1084e35849ad92baab5341bc7258e4729d1569e94b8e351cbe4ad48378e9f1c8e38c46ad8dcd2b363d7c778888d0022311c6b08fd929da3abc7748c4f1d664e9c433906cab4b3d7c7b195a3aa7a2cec75993ad1b4156867d28452a9d338c46ad8dcd1ebe2234a74801129da1dac9d3528b9f42381c7068f1d1e3e1aec7e651b7a0863ccc7a7904d23022f3c8458ddb17de36744178c4d26c246749ec8dcf1d0a233c5d093a7235243240c88e79120642bc8159397203725542db901a991b410c7998f4f209a46047d08eed1e4e4a4ca818daaa6b7461c64a935aa30f089c9d68eaeab3f00b4a0c55979cb62104a8d95130ff6005490b8dc1255e1e448374faf8a364f82a9ed53d192a3ebaa00d40120863ccc7a7904d23023e847768f1a9e632ecc76387fb243644cc798912ca97f375c5f7871f233a233c8d45401a0863ccc7a7904d23023bdc5e794011ad23e848238eed1e4e4a4c75e91dd26e2422c6ce8de31bae3d7c7d48cfd2b2a4e9c6628ce70d2e15dca5f853329ce565c62e92971a4642e41078ecf2b3a567aa5fd0431e663d3c82691811f423bb479394bea803410c7998f4f209a460477b8bcf2802461c7eb8fa1208e3bb479392931d7a47749b8908b1b3a33f4aca93a7198a339c34b8577191a14cca739597252e348c77490b9285e005470b8ed71fae267c59d8c87189e526c7578eb308be1b1c4668da11d3e566478f4c8da09a460494995031b55461ea0090431e663d3c82691811dee2f3c22991871f4a32346488c9519323e84a9e8eb3208e3bb479392931d7a47749b8908b1b3a378c6eb8cfd274e565466294bf0a66539c62e91b71c26385c94b8ee92515567e78f8e0f2766510ca758ff4ab3b348c0ab8e592009566e3f18f5eab33396466755979f423bb479394e719ce375c5f78173210a467478e88cf25be39e456f915d1e3e083c6928e510d763b3c81754bfa09a460494995031b5556566eb882f17d63134aca5401a0863ccc7a7904d23023e847768f27252650048ee5595a33a2e8486d871f29cd50068218f331e9e41348c08bcf1dee3e847768f2725263af49b88d9d2116411c6b08ca11cca3594a008c4f17de4a4c0da953d105e436c38f8daaa8033314673953d19fa4e9c34b8577280214cca7395951bc6321c5f78c4f18ba46cc4cf817319ce375c6b08e13257a4d848ce84331b9a233c5d0871b1cde4b7c08d8e791d4e52faacad2971c6a348c77890b8a97f52fc8ae5401a526540c6d555919fae267c76c85bb2b21564e4b1959321b650045f4937aab27232c422937aab232d9c77f55899c0e5622ac7c24d267156360e7864325b1562e28a9494994f312c6b58d672ada20645a2851d1dfe329c4b59418ab132a5481e558785220c549d155858a3612449d15583919621148f955819c62052447295812246068c94482030a26433aac0ce751692433c28992889f3338c473b82551f31504e6269412a96f313474785b7296d) (ReplayFast.packedGroup 6 0x57a68c0904d0eea118c7a18f470d1e3d3c7de8ebb2bbe3d4c1468d23209e31a46b69183250e410479a92951ace3f5c7d28f6119ce39e4aa18daf2bd246048268f4f18d239e40e9956f189e46048268ce71e9e35b4691828d1c9a349c71a904f1f4a3d8475d8f270eea118c7a18f470d1e426c6f98e091e0606dc98f88031e263b5c27191b723aa311c52a8d5f0f3242e47968cd7066610143618fc11032574c74f81452bc1574eae9851ca13746048268ce71e9e35b4691828d1c9a555c85c8cd719aa4c7c40183f51e263b542718dd7209a3d3c5f7877508c6426c7b990671ffd57a68058e0f1896427c0b483752476482439d95e9213e2484938923b13ba312c8c0904d1e9e35b475d8f2719ce0fac7078dd7051a348c3ba84631e863d1c3478bef233e40749ea85ed1d2e3c0c7b395cb2a6957a6ab793952aae5774af190b8aabb461469d955cabcf312c707910911b63d62af2ce8f0f823f0464390cca1fb3a5c2d090fd131e4a22af1ce351e9e34dc698904f1766005476a8ed72bc64c946af8e3f1216352c66755e39bae2fbc79684051ba5578685d8f669fff4e9c2f68ae71ba61b2487f50679ada0c1483390bb1abe3ffa726ce591a4e38d43fd8015264a3b5c7fe8965254d555e6eb877508c63a3c2bb87c1274e3f045738c871032536c87f55dfa30241347a78d671fae39e4aa1877508c63d0c7a38c492bbe0b4480589dd2b99577e6249181209a1a3c7de8f35252a35b48278c691f4a3d84aa18daf1c26576caef8e132302413469a8d3119ce39e43ba84631e86349c69281d32ade426c7b995571ece15dc18290670596035c5e28f9b1c96393489955dfa016442484f55c9ab923f02aeece7106663f04318831129522aac3b290bf02c23e02aedcbef188e357c79684052bb3151c6c7555795ce555aaebd0bb220557567078c512579426e6eb909b29d221ba9ccd399211d574e987809caba33b5c00a9412ab9f0e6488a5395878218947c04e75990e1b0c08d50cf82d218c486794591cea4e52a54c6312951573670692b906ea49ec7874f919f222ecaad6ce592b59572e6918f131dae3ecc00a8cd72171433e0648311219d3e466ad8ef0a5c7200c76b92e323a956e669d8dc2a827339c6da5535836e394ca9a50719f424d52ac0ce591c6a349498f90191dae29548db9192a2130dd493d8f0e9f33349434b8e592a62544c0db87fb041e485c76792af205d566eacd8f992b361dd42318f431e8e4424ac08bfd230241343ba84631e863d1c347955f198a56dc6268ddb17e241c415885ed23da49e45b68b570aca504c86d8ff3182a321c2cc5071989a2ffc8c0904d1e9e33e467b877508c63d0c7a3868f2abe4dc46ce8fbd1e6a34dc69a8d331a62550c6ed8bf11ece06448388e792b0a2114805956f1cb606d448895b916da412c8648fc11ce2050c5bd91671f22447a838cc4d298156063478fbd17f240fc7f35109aa06566a7ccd5032302558c82655b9a9d256e47b994dfa9be1502ae4c14322cd56e6a7491ed1ee63a1450c8f3aab6f2ff4826877508c63d0c7a3868f2abe33147de8f3526ea313438f94c0ab6b17b48a0927900dd3fc60b78f0eaa73064448890aea983376c5f894c121b62db48f688cf23dd548e0b7957ea62b47b40b754c19bb62fc410d8ba12981566eacd9181209a558c98a877508c63d0c99c5315ab364604826877508c63d0c7a3868f1e9e359c6348dab1fae3ef479a8f6d262a46048268f4f0eea118c7a18f470d1e3ef475d903f230241345e0877508c63d0c7a3868f2abe33145f78c4d2a462f048c0904d0eea118c7a18f470d1e557c6628c4d1e9e31a47de8f3519f233dc9b88d9d1d763c9c69a8d312a861edc4108b6d00de48eca748f732a722db4a748821247201bc626868f17de3fc4842900b1e0656d42f695b71e1d54e67a99539209a3d3c67c877508c63d0c7a3868f2abe33dc9b88d9d149e49cc8fd8ebb1e4e2f046628bef2b724e9c2f692791bd237c4ae488cb1836305cab78f991cf606dc88455c9856234845278e5f209a3aec79387752b9247ec8fc8149189a2394ac08e7b077e31dc83855819a42293c72f87752a0a3e647ca956f12aa5602ae4cf03036e54147cc8f952ade2554ab490eb18e643a2a9cd00b2b0a277461d92c0aa4706d477c5315a30241347a78dab0d1e3ef479a8f6d1ada3e947b08ebb26ea40fc5e09181209a1a3caaf8cc50c36375c7a78cf919ee4dc46ce8fbd1d763c9c5f79543209e1dd42318f43189a4c54aa0900b10422db4037923929d247b49388f731d0a17b420295231ece3cb47818d971ca256cc7a98d21006254e466755c7a9d205bc85955c59d2e0954854d0a91ee53ac6a74816f1e194b265f78ddf29d249e40b78a7116ae42142cc92c918663ac2a94d4f52a51570e6908e591aca167cad7800d20f157068429528ab7f0f043128fd0ab7b28c44888a9b223d56ee488911e9fb746047b98f431fb63d9aadccd21149e397c7188ebb1e4e35b43ba8a192b5e25547ee91231cf22a6c3c8956f2b023c0aadbcdf124f156d63c88e5b23023dcc7188f431ece064450c912303523b1c79f55399abe54e2ad9ce131e1d3ece27191131f6656c60189194ab5f3e548038ccf0062499aad6d02f001a2ea47ca9007199e00c492b54d18bda2fbc64494d0988705a41ba92fb1885))) (q (ReplayFast.packedGroup 6 0x46dc8c98d5f0f323ff40e090baa19b321c62790ccaa4711cc8b355c18cbe39ac8955541a0162b7c84f93a2ab6f550c7d091810eea118c7a18f470d1e557c5e0882f198a56dc6d58fbd1e6a4dd4aa08f6caadf41348c095031f424d5287ec2b121b556feadf877508c63d0c7a3868f21fa55bc63495c121fa2fe47f3877508c63d0c7a3868f1f7a40faab7d50323024134aaf95e0ab7f558c8269181179e3bdc7f6959ba6e2422aae0d5c1198243f45fc8fe71e4e2ffc6ed877508c63d0c7a3868f17de566ca818fbd1dda4604826955f1e9e4dc46988d3319ce56fcab793ab06fe334c7a993a7189217b4a91556fab362fbc3ba84631e863d1c87e8ddb2b822fe47f38f271dda540c8c0904d2b7e2ffc7a78d6d212a460c94390411ace1a3c7de8f352ade2c749ca8d6d10822fbcacb93a70bda57ac7a98c492a4747b4a9155eb9a4a349caf555dd989e5432adfcbff1e9e1b84adf956ea72b402cac3939523de15bc64f55bf963a2ffc73c82d123de46ac805856f2b7e327aae0d0fd0eea118c7a18f470d1e2fe47f3959b2b82540c7de8f3526ea40fc5ff8f4f1ada42548c192872082359c7eb8fa51ec21dd42318f431e8e1a3c7de95431bb62fbc7ff95dd19ce1dd42318f4317fe42547a78f470d1e3ef47ff8d6d23064a1c8208d671fae3e947b091812a86376c5fc8bef1bc62f0c04d8b1d236246bc8f791ab24de461c2b7852d1ea63d9c8388d230aee402caf190b919aa0ccc98f8fc11e2618c484d938b21bd5776ab795dd1ada2ffc84a9183250e41046b38ddb17de39e40e9951b20155776aee837f19ce35b469b8d3117de349c69294131766393476a8f531892576c778890b190e38dc74295d91e5957768058adf2a35570687e904d2302540a937d05524e249bc5df8e132b813da6760902eabcb349467386972b5a544c7a98bb3041e312476795db205e39048ea50719896383c62e8da31eb253d47c086e3194a46c49868dfeaa37312c5ff8c872a3605a41ba856f18764a048f786e3043636e47c0551b9896383c6d1951b1eb143f63ba84631e863d1c3478c6921fa41c49a08fbd207d41c68389181209a31a487e877508c63d0c7a3868f1e9e3aec7de903ea7bb321c43393dcabbf321c62a84c127ba415c95f50fd8eea118c7a1933921fa577c8389181209a1dd42318f431e8e1a3caaf95e119824dc48278bef2b363d3c6988d331ace35b475d8fd71f4a3ef47b095e519ce0dfc9d58f531892334c9d385ed29a23cb42eb864325b205bca7491ed1ee6378412a8f68abcb41c48c0904d1e9e36ac3ba84631e863d1c3478fbd1e6a3db46b6904f23064a1c8208d671d7634dc69a8d331a62566caaf95e121fa2104aef95432ade57948389181209a3d3c3ba84631e863d1c3478fbd1d7635b4acd955f2bc243f442095df1a4e3494aee959b1a4a349c8389181209a3d3cab7877508c63d0c7a3868f1ada413c6b38fd71f4a3d84aaf95e121fa2104aef8c4919ce565c9d384af29a23cb471b9325262e175c3218fc125b2287c6438edaabbb57ac7a955e5a016312c4ee9587272a507c0b4837524764824940873b19ce5794aee915d0ff62ecc00a8ed11d8e3704ae691811d123f6c2ad94a92b9157369d384af2b9a51647a98e5f2ad13da69a38f69223d334e4208911223e19c42b890291e7a45746699538aa37089c7c055eb99ce57aaacbcce71a4a396c6938d6d1ace2104acb951b0aee544c76f8e4b1c761fec1078ecb264a3f7c90b926d232a4abc03d90e10f2223ac89e55eda62a421276dca2f248a4e2c34f811aa1fb577c8389181209a1dd42318f431e8e1a3caaf95e12a86566c87e877508c63d0c99c50fd9e9e34c46998ebb1b563ef479a8f6d26ea375c7ff90fd0eea118c7a19181209a3d3c6348ebb1e8e1a3c7de8fff1a6634c4aaf8cc126e23b6c6928d270eea118c7a19181209a3d3c75d8f470d1e3ef47ff8d6d19ce57b408c877508c63d0c8c0904d1e9e3aec7de8fff1bae3c9c69a8d331892384c7f890cf2a42555c7b3901d1e06504c9ea95e8abdb57ac7a94edbaade3b6c6928dd71892384c7f890cf1ece40740788e972bd93b6e7a98e591db543f68058e0f1896272484f8375124244248c392711ea63d9c69190fd209a413c8c18f4f1ada31a46b38fd70eea118c7a18f470d1e3ef475d8e0f1896427c8848f5306ea05a4691923b0e7648244e4928720823e947b0939519ce555caee95e322ad43f6ab790fd01e2447ca4e9412abdb504ca4e8fb8abd756047268cd522ad4f567b780149fff0a3434b8f531fe23d9a833cd9925cd579e0ca95e69fe317b46eb8bef1892384c8f68ff0abbf41c48c0904d0eea118c7a18f470d1e557caf095df20ce1a3c9a08fbd207d419e7a78ebb1f7a40faaf0c77508c63d0c99c8f4f19ee33e4ae9d3711b39382685c95b1802a3b2c76b8f09038256c28c3cdd717de461a84dce9717023ecc47d9288a19f384c54092391e1d57a674b8b81251227fc88e55df8eea118c7a193392b36339c73c907123024134aa1904f23061dd42318f431e8e1a3c7a78d331a6e359c6b68ebb18d236ac7de8f35250e3db482095df1ea638d4691828d2bd20b443708e5f201655bc62589dd272a507c0b4837524764824940873b2bba579485c87fb002a3b446e08ed7204633744b2916724ae3f049928e47219d) (q (ReplayFast.packedGroup 6 0x17b48cf92392afd54b62c48e5b298e3b7ca9c93210ed6392ca9693969ed3055c35d8f68a7571f448825529a30e1a1c36483752a51573e04d8b1d2361423eadc8f61211d56f67d094e71dda3c9a9cbcce71a4e055c7c89156aa5f17b4008952f274d46e6a738eed1e4d2f36af08cf319e24a2c9b88d9d1f422f34ad5539998d24e625e6cbcd105e4f6c6268fa12a86529c5f791b91bb63bb48ce93d926c2412c7938c8d1cf23e642488f1f1cb64e5a8dccfa129ce3bb47934fcd92aa06a4aa9cf652aa5406e7a98e35149e34848378955075a3e547ab94e11d9e4c7c0cb8317205e33746869166a72f40ac6e693a71b9e4e5c0c88fdd060a406a79fcdd723392f367d095e119e233cc5e68f3f27b52f366ce93711d7a3bcc9494d2f97de53a48f68dcd0bda38c46e79124ab6b2fbcada4f3f9f423cfca738eed1e4d4bb62c4815112be064448895390286255479e8f650ae244541cc911eab1f320486b4f3fabc23cfc6268fa12a8641345f795a11bb6530460a958f189a53042488f1f1cb6211473c8fa11dda1624a53909519ea064497681911d123134a6084911e3e396c4228e791bb631742c485bd1f42529c84a8bef1cfa374c4aa81a9075a497c7b292611d9e34bc78e90852bda48e45d088212096432463693971ce22f32976d2971a424bb47e68d0d237228c4488953912aa3cf47ca8f650ae254ccade8cdd2b9d46e66908e5b20f2466cadc91b91005563e7c282b10bda492493c880b0ee601bc8258ff3190e166271ccbef0bda31348cf92392afd4bb60c88589001a2ea47ca8dc11faa466a697cec7239e06447448e5b17de33d435d92ab1a5e34ec69f95b9146224449cf87a31b9a4554a74911316da412c9cb4d2f9a5e46e67538ec7189a31a49cc91db1f5a35c46ba8c87036a117c775811b1b9a53a45704bcd979a39ec33c4dd397de378c5e18fd51fba42bc63495b91b9a1dac9cc8011201257b46e98e151c424bb48dc4f3f989a3e847f68f991dda3c9a7ccd29329ce1c7c8ee4feda982539c9be8f26abc35784ab1904d23022f3c77b908b1fda4dc287ecbef21f946be62594f4aadf2cfc81e55ad9a4256b27b4cd251ca23da46da55e1abc255bc3ba84631e863d1c8d74e098aee38228d7c68f235e3d3c75d8fbd207d46be34793411f7a40faaf0c77508c63d0c7a3868f2ade557caf08cc126e2550c7d091af1f323cfcac78e38ab7f39a47f44e399c723aec7938d6d1a6a34c472f8d231c6a21048c09543209e1a3cadf899f167656843ba84631e86339c9d595eb2016312c66b8e5f1a4638d40db902310060fd47898ed71f2a3f7c90b84e30fd625548db4cd79e0638148018cd71ece4c5c00a8ed72046259466c9257264a391c6e0906ea62f1dd42319413262e3a3c6538fc099af339c69195131d86466a71cc77508c63d0c99c8f4eab1f46bc79f8e5f1f32348c71a956f0eea118c7a18f470d1e557caf095432b7e2cec73c82d10dc2563c8058f4f189653d46988d351ada3aec7938f03036e408c40183f51e263b5c7ca8fdf242e138c3f58955236d567ea178e112586368cacf52ad97162a1c8ec51b7802a3b1c3c8884119ce46dc9569083227638f471c8e3b23aa448c52a8d5f0f3242e48ec913319ae353c47584b12bad3cfeab7877508c63d0c7a3868f2a863e845f795bf02e63cfcad095bf0eea118c7a18f472ade46bc7cc94eb0d1e557caf088412a863e848278ce70aee4ce47a78d311a66359c75d8cd31f7a565c79a8f5320164c4cac3956d0aee2104870942f0ed63edc6e1531398921dd42318f4326723d3c75d8f271a6a34c459d94f526263c0c7ed8e551c5e537a79fcf6726723d3c75d8fbd1ea631249ec8df11e1d43860b990aaa9d7550c827868f17de378c59d877508c63d0c73c82d10dc2563c8058f4f1c32359c6b68ebb1f7a3d4ca208e0d26263acc7ed8ddb284a46a4a7593990dc63aba989cc491c1a277495c4f99aade550c7d08bc10eea118c7a18f470d1e557c5f795bf105e33146268f990eea118c7a18f470d1e55bcaaf91af2a863e84af095bf03224ce47a78d311a6a3aec7938fbd26263d4c72f90e12ade1dd42318f432b7e2f047a3868f2abe33147de8f35105e39e496250e1a6c2537a7cccf670bda50048ce8ddb1fb736ac79b8f6ca9bf3a248c08f7329be3f6a962cc4d258a5506a6093a2a6270644744918102e642149b08f031ee63f6c72a87911c622864adbc5411e7a448a918c19117de20bcad0877508c64d848a190db1ee639c453b8a19246256e47d9539b989a2cec0b9882f273638348a18749257146beab7877508c63d0c8d795bf2ade56dcaa18fa123021dd42318f431e8e1a3caaf95e11676359c75d8fbd1e6a4dd467e8f67262639e4aa0857719ce1a5c6eb8fbd1e4e2fbc0b98d251f32544c7a98015041e312470990851eee3b3c93693611e0653cc7b98e5108b2197c8709078a6271dd42318f432ade550c7d095bf19fa3d9c2bb8ce71e8e1a3caaf95e10d2e375c7de8f351d763c9c6b68d671a6a34c48c08b3b26263d0c67e8f671bae2fbc1388c491c264d8487f8e971e7e3b24a7953139ea64e54691900b1c1e312c84f93131b463db47818eb31b5654d4a1294431c5e572c7578f7308b255b28d7d3391e9d4e5671a857719ce1a5c6938d251c9a42e466b8cd5263e0fd47898ed709c6) (ReplayFast.packedGroup 6 0x2fbc60695a1218a56a47a98fe1201648049ce85891cbe466caf08cf319e21dd42318f431e8e1a3c5e69181209a557c9b88d9d19ea3d3c7de8f35181a2ffc9a0903f2a863f848059201273a1624ad095a91ea62fbc6308c65218a3134793904f1cf2283c95c882f167652dca7a9231036e3c0a8cdd537263655747d992b92b8716548474fb38b2254e451889111e7a3eca95ccc9d1936325c62f8c61209a413c8c18bef263655748479287208229dca968f8116da490ca7480b31ee643747538f9ca40338646268bef1bc62efc6eb8e0f0d3648048a190db1742187c93c8921236a18ec95c4fe1abc233cc678877508c63d0c7a3868f179a4604826955f26e2367467a8f4f26823ef4ad095432b523d4c2c88bef18c2319481f90c51e6a2ffc8278d211cb23f84af08cf5179a46048268f4f26821dd42318f431e8e1a3c7de95a12a8633cc678955f26e23674ad48f531cb234842c88bef18c2319481f90c5189a326c7598c97209e570c5f78e791a0224348cd882f1e7e2e8486d519b9cb2348462f8c612636557484795af14ee003486d92b324863a9c05990dcab87570c41793611e7e412ca5b8f731d0a2e847e090db14a644248cd91b11005570e72c8d2118be318498d955d2b5e00348cb81b520f2570c753908f14a6553c86d4fe1a73a162432a95372aba3f84ad78a7712aa3c5483794091bc25102884c61708b2054488a8fa7223d553eaa790dcab532fbc6308c650d1e3ef49a0903f218a313479a8bff2b5231345f78de3181a375c7098ec5194e4424826904f189a384caeb8bef193a329c8258fc102a252dc64d8c9723062434a3d8c4d02e656caa3dd55d28f64a1c68c90411f02167c28a916b104e4bd473795c6a8f7327464d8c9723064614aae92872082576c7c0859f0a2a45ac2b8947b104d44268058e190d36442486d9143297a49bc30f863b236956a69ce8589032256a40c88bef18c231948628c9b18be303474186551cb606d496455a9a01638347588f7314320c14ad48eb11ee60c1450c8e3126823c9c6328c61209a413c5f78e79141e4e6c829931b1e06423c72a8a7722463c547f555a9a15e25547b29115223252dc74f882124724afa964cc4d17de3c54a0492c91ee6286418295a8a18b3a1c0a190c51f81502674280111ee62864ad4544197de492440593429e2b52dc2db8f14aa6f06445f7882f26c2412ca5b8f731f8228641828fdd02863faa7f0ce5b193a326c64b9183263655748479287208228c44888fbf1f0151ee7e3947b25e94e669b08f72994f208491c8f0ea36346dc6e18eaf1abe1c2c0188d8f9cda3fa2796c617193a326c64b9183230a55747969287208234e46af93471b2e02247c089f5027a3d74930929b0532457aadcd08f263605cc788552d94ee165486d55c7ab8e3dcaaebd08f263605cc78750c5826e240c82590c524121eda900ce0f00de49c4ab8920122c5461e22892391e1d56f641092391e213b166eb8bef14a629dc937806f21b52f367d08bcd2b55573e6ed8bef2b9e026c938927921fe55c47428e971d8a424a5e6d5e11f423bb45e68cf319e24a2c9b88d9d2b7a312c6248f1f2a4e4a5aadecbcd19ce57847d095bd1dda3c9c9498ddb19e633c494593711b3a14ccaa1904d181a56848c38bcd2bc23e84ade8eed1e4e4a4c6ed8cf319e24a2c9b88d9d2a864134a538bef181a5684aeb8bcd2bc23e84ade8cf319e24a2c9b88d9d294e568466b93a702ae34946738eed1e4e4a4c2999543294e1a5c2bb95130ff62ecc00a820f243637047bb926d1ed23c74a968ec71bb614cc84a8bef210a57b482a952f2b9e34945f78cf50d4656e48ed8d61272e38dc84b8c89080a151c6c7552daa5a4772aebcf1f2baa4774aeb824d0b1238346738ddb0a6642543518e890d2e15dc8ae8015041e370483295391d2e373c008888d236205cc17b8e2f1f920a447018e27212e357c38590bd0bae329a8d8c88d00221a5c67385770a6609348ae80151b8241943b58e970b1254e47068ddb212a2fbc6f191b11aca4e6414891ef0ade366a9ccc5bd1c1a4e647d69009190e030c097906aa363383462e90951fae46dc14891b123de42c47f095370ade3f64a2091c0abaf3e142f6919f247255fa8c3d2971c6a348c146918719e633c494593711b3a0a346918e3519ce3e847768f271bb614cca53909517de15dc85c87fb1766005490b921b1d8e370476b8f772a6a3c747268f1f1c0a109caeb939f1b9a2234a0493b30b12397c7ea51879f0a549c78f91870aae455c00a8ed724a654a49ff8e5f298e4c8495a896506ce391c992907aa30f0a346918e3519ce3bb479392931bb614cca53909517de461c12693ff1cbe4c847189157036e391c6e693251e3a22346e18e05084e0a44a0451878bda376c5f791dd2766383c8c390a324f20dd43718c691b4646faa94cbbf23ba4ecc7079528aa4f0a346918e3519ce14cc0ab9527272e455c4b28d551abe495c00a5409a8124ae2aebd5d727660a4472f919aabaf4ae459d856f1fae47bc58e91b69c9b14cc691828d19ce15dc85c8bb31c6a349c6ad8e4c994f3a7c81e53178d2e339c2bb8533049a45747ef9216a36f56e49cc52179cca35847c84fdf849a39047259320abab38346ed8c5d17de378c56f910924de4ae48d88ae3119e46d48cf8b3f2472575266bcddb17de)))) (q (q (ReplayFast.packedGroup 6 0x458cab892c7147a48e4787517d9d4e20bc921931b0166437484755e1a9c20032823cbcd1b7e41348c08bcf1dee411c82691811f425784ad55047a1164dc47d08b71208e45f45fd8da520b957868269181179e3bdc5e6928b26e23674af08bc12b5233147d08bef23723bcc8269181179e3bdc94593711b3a21042998d2512b2546468e8d1b272d3bce78f933b2abe3bcc6ed9529108209342998e8919ce15dc8ae80151b8241946e794e902de3c32a94cf850bda47b40b78f0ca37341348c08bcf1dee2f3494593711b3a57845e095a9198a14cc7d094a7181a35a4a838dd723723c7c6258eed1e4e4a4ca739529274e5754704955e9de73bcca73533b908209342998d691c6a348c72f8ce7204a455c99089651766391c992933a9c13348c34b8ce70aee3824ad290b912ca39245d9820f267600c4a8855d5989657528dcd04d23024a2c5e095a9198a2f3c77b93711b3a3e84af091b92a4e2f3482695e123024a2c5e095a9198a46e40ab8959179e3bdc9b88d9d1f4235a4ad086a32b5a557c709869702ae34946938dd70a66529c84a8bef1ad6339c2bb95cf2a263da43fd8bb3002a083c78e921b1d8e3ddc76795ed200a1014a978e41264a425aa93cf852a4e312466b51b9a3023e848dc5527aa4e557aad4d04d23023134ad48bcd209a46049458fa11b96557c64e95e1179e3bdc9b88d9d1fda541c2c494a71ad2256432a8d212b5a569c7c2800d07ca41cc7ca922319aa367aad4cf1f2b52539c9be8f269b9741348c08c4d1b963274af0904d23022f3c77b8bcd25164dc46ce8fa12b423fb4a8395631cb619544ac8589189a41348c08fa1294e42545f78e3918ba376ca6088451ba60eb46e092691d9e4aac6bc8d772322218466a902b2276412c78e8e07194d374e7448e5b0caa42bc6e98dcf26c216f271cd04d2302539c9be8f26aac73e14ab18ddb1c71372e78f95a9209a4604ab1555d9b82464264ed04d23023e847f69507179e3bdc94593711b3a293caaf904d23023e847f69507179e3bdc94593711b3a06447c295631bb638e2ad4c4912981557e7769296aac7539c9be8f26a0e717b45f78c0d162640ac8258b6d23da376c8394fed989a41348c08e771fda3e649be8f26a6af136c9ab55a58aee348c71a8e0921722594ad255e1a09a4604a818fa126a92f365e695e12302558c82655e1abc233c46798bcd21164dc47d09508979b1dd423195a12bc23d0c7a38bcd23024134aa18cf51e9e33cc678868f2abe4dc46ce8bc12b52331464e84f92682326c7598c9717fe413c9b08f732aba339c299868f1f7a3cd434b85771b9615dc34b8b3b19ce14cc3478fbd207e3c9caa28f531a463934aa890b920163abc3fd8bb3002a312c707921b1d8e3b5c7bb939f2a6a46dc8018f029b974e741268a191b9555768308f669b9745746e59064993b327464d8c972302413482791832aba4a1c8208f8119ce14cc3478fbd268240fc79a8bff1e863f8467385330d1e3ef49a0903f1e6a2ffc8c086970aee55447a9931726821a3c7de85330d2e15dcaa88f531ac2399498d8ce7207e3c9c8c0904d209e375c798931b23024134827855702ae423caf3900a9e6345743fd8bb3002a486c7638f771e621a3c5f780111d6257b48058f691e053cc67b983050e3639bc9cf8f31211e392caf38d991f214c5e9ce824d262e4574692801520163704758945b20c93f867b38fe10bda2fbc6eb927916ae41827f0d39d049a21047f08c492afe05bc8f390609fc33d4c71a8d23242e455a6cccd25201555466b08e6519ce38d46918f9121713f36a9c8a3112223f32ad4d5e10eea118c7a18f470d1e33d45e69181209a3d3c7de9341207e3cd45ff8cf319e2557c9b88d9d2a863034ad095a91ece55443ba84631e862f34ad48f670bda0ac4af08f470d1e33d48c0904d1e9e3ef49a0903f189a3cd46798cf12abe4dc46ce8c6518be2ffc5f78d271b3217b41588dd7288136669ce85890caa396c6cc882f02e613e49ec904b219216646f08df11f8239c46238fe12035366672d95e10caa33cc678877508c63d0c7a3868f179a4604826955f26e236742c485ed19ea3d3c7de9341207e327464d8c97209e460c5f795a12636557494390411f023664abf816f23ce41826cccf531a42293c6cc908f2ad225540d483ad1f2a3b3c66790791d3e4ab4753923d2ad555468059201273a55442f682b1189a4d047938c9d1936325c6328c5f18c24134827918317de118c73c8a0f21fa20bc4108b6d24864c6caae923b23ce53a4059908f250e53d42cc8f73268a43748208f03188e0eec3948ea71f023eac72a928906764e02aa8d55109f24182aa8c589056231349a08c9d1936325c62f8c61209a413c8c18bef08c64c6caae928720823e046b0955126363134826904f17de39f4a688eb12b7a3dcca968e31211e095479655519ea6293c72f9551189a2fbc28a95c523ce4182ae2cb6d2096552c7e081512b8a3caaaa8d08f0b2a54b4aa895692486188439481a901663dccab590dd0e363a9ca4a519b989a185caa5825502a23cae8578f2b223d3f866268f0eaad3118c83795691c6242a26cccd611cb6167c28a90a70fe62ea497a8dc11b3241baad4d5e10eea118c7a18f470d1e33d45e69181209a3d3c7de9341207e313479a8bff19e633c4aaf93711b3a31946309543209e) (q (ReplayFast.packedGroup 6 0x4332a01cd351a62500c79d508f9cba1e8c83c5201989e1f349b351839cd220549e9905390024412928d2511f363de479d4cc5a11a3312687cebd1fe23c9c94953f3a7e64fc25e4d34f189e35ac6348b671f4a3f5c76c899f02354a7e7c78f5f0d45529ea818fa126a93f3e5e78ef71b3a4dc47d095089ec34f9c9a990431ec2219c9d34f61a81e3cd46c9933d1d1e54c40da93f0aa63528c73c8d41198634843ca8ce72a623da66da8f690ff64854807534f88a61a8c633904f269e2f347b08d3b1e493d86827934f179a3d847e7533f99ea3fe49b95095972a3fe683a8ff8a09f413c8269181212a4cfca534bc7978e2f0c5b88bc9253d57965e78ef72b35576e7f485f4a30b385c8b15187a532035aa95ce371abe4992aebcbfd26534ca498e4ff19dda3d1c8055119a23228fc88950cf9c62475aa64cecb299155165f88ddb27b13ac668290aeab431534a7755eb9c8e41baaddcd331a6256ea9bdc31505224deaa1ecc8b287951b61b39120a9ef322c65292f8aa2b16f4a8a90091ac653da659d0091c423abca8a84db26a152ee7129350a9eb312ca7a8f1c9bab37545f884af15ce2c74a5d8cb29c1308c452090ee97b7339c2ab837f22b541262578ae720922f6c8774dbd990e316443394af1eea0dd4940861c99ff15dc673951319fe42e2a98cce702ae54c2a2ecc591b46517496152359c1e2cec625909f251a3bbc56f94431b465062abbc9c92aed347e4338f752bbd550e67381571a4a349c67a954324ca347c91a800d041e456c6848dbd0936167c8cc554382ae358402a8fd712b2126c2a68fdb1b794eee70293ba9eff2d4c8ea51499efe45226dfcc532b6555967088da3258600b47e8555b9e4e539aa6ac71729a9411e62b8bef1bb612448234fdb9dca45aa612cc570a363092823cc8d23392f363ba84631e862f346b590471e9e4d047a3868f1f7a40fc3ba84631e862f346b590471e9e55847a3868f1f7a3cd47ed8bff2ab63024aaa9565198a4d046df8f5326764d246eb85332a863e845f78d691c123d9c2f6927916ae41826dfcbcd1b7e35ac8238f4f0eea118c7a195611e8e1a3c7de8f351fb62ffcaad8c092aca3314a3695eb1c1a312caaa95431f42460482795a11d623dccaa28f352bd638346258533268230147ff90cf1fe206547b395d70a9a03c422c952aaa8b4d24aa28f67230e4182aa2c8410a66286483289552052346e673857722b954ae67386172a564572af5cc051cf209348679348a8db411c5e6877508c63d0c6b58f4f17fe3d1c347955b181255946628fbd1e6a55549a095431ad2402ca3695eb208e2f343ba84631e8635ac7a78bff1e8e1a3caad8c092aca3314aa1900b1a4a3f6c4ac8fbd1e6a55542998d1b208e2f343ba84631e8635ac7a7956117fe3d1c347955b18125594662954320163f6c4ac946d1f7a3cd4aaa8fa12682413c6b48fff1fe23d9c6248d251a4e14cc9a09545230a576caf28d0f272d346e9a488412a32347468d9396abd73d4c14695eaaacb2f346b590471e9e1dd42318f431e8e1a3c7de9341207e3f6c3ba84631e862f346b590471e9e55847a3868f1f7a3cd46048bff2ab65554aa18fa123024d0460295a12aca414c7a99183201648049a4908f179a35ac8238f4f26821dd42318f432ac23d1c3478fbd2b42550c7d08c0917fe556c79a95551fb655948298f53180a460c80592012692397c2c48c4d23022fbc6b4904f18ca31848628fb32a6e56d498d95c2a11f3d9c84784f920c1423e1588a4f0b1231345f7904f08c64c6c847854d2a9617b46ef9440aa973dcc30b82551e56552c5b691e720c1423e6268bef211e1654ada51839fb62f346b590471e9e30243ba84631e8655845ff8f470d1e556c7de8f352aaa550c7d0918117de35a48279183250e2564ad68e591a423d9c80282b1001a1fcc5d48f951b82333c74f92ad27da4d242c48a4f20de42bc7188e9721514fb62f68bef1bae4fb48f6956b075212648755053989a1a3c7de8f3523022fbc8278c0508c63d0c82992011d624d247b985892b7a31946308191218a286418290af12aa3d9488a8e8f1e2956f67b382b12b7a412ca9690c91f8256e47388b1312be185c12a919b223e334433885711eae48cc6c09164a0a71a3c7de8f352302413c65184631e86402c8298959189a46045f78c65180a31847a18ec51c263fc4ad895d7194e3d9c7b9854d2a96185c22c904b218a0c147dc8fc10ae221848848ccd2465414e9a48e5b20a62fbc6328c5f180a31840c890c52a6e4c6c9648a77026e423c9768fc0a0a73d9c626957f02de479c8305565989a3f6c3ba84631e862f346b590471e9e55847a3868f1f7a3cd4aa18bef2682413c60295a11cf2559473c8c4d17de3014829900b24024e6c70693492636283c8478ca72a5955967a99565201648049a48a0f2b6b317c63081b521b620bc921931b0166423c46d90dcaacb3f6c6808e790eea118c7a18bcd1ad6411c7a795611e8e1a3c7de8f3518122ffcaad95552a863e845f78c5f18c2413c6b495a12aca39644868d212692375cada8f672b5e00340da92b322fa436a829cc4d180a559448693491d8a384caeb50039c0a400aad2cd232b4956c6a74816f2b653f6e823877508c63d0c5e68d6b1e9e3d1c3478c0517fe3f6aad2d5a52a263354ad850cf9c1e312c6eb90cf20a6) (ReplayFast.packedGroup 6 0x40fcae1899f16ce3bfa5e4d5911e662f343518bc9269e35ac6b38c691f4a1e34a1795911e6a56b42ae881506ce33425e4d2851d76359c81f8c870d862f22963c1d320f156469a78f33179a31a47de868f1e8e56b474b8fa52b86267c07b86a31ad6359c6739591258e3dac6338f251abe461c9439091194e50bc8be8fbd0d1e4a1c4339090a2fb45f49a78f3318d23e943518d6b1ace33dc7538ed928be4a149dc8d271a4a074ca648efd211d45f677f8c7915664362653d5c307ee35ac6b394891d5e3acc69bc6c706be3ab2943d34f230e2f3479986a318ce3c946af959118d23ef43478f471e8656b474b8fa52b860fdc6b58d670e164a1c06b8d37285e329c94285a122fa3d2a69bc5631cd24a628c3d34f179a3ccc3518c671e4a357cac88c691f7a1a3c7d28d6b1ace3a7c3c68b45285e4244734870b230d4bbe0a292eeab234d3c7998bcd18d23ef43478f471f4a570c4cf86a31ad6359c3e0837f0aee361c94290911db236965a28fb2a58f4d3c7998bcd18d23ef43478f471e8656b474b8fa52b860fdc3518d6b1ace4b1c9a78c691f4a35ac6b38da5269e2f346348d671ad63e9476c95911f7a1a3c7a38f432b5a3a5cae180f719f233dc32f8a5f21223d2c2dd8d3724aa2dc45a281850bda436269bd5c3133e03dc79986a31a6e34cc06b82af250e357c79281e5028a3bfc86c8ea11d0e09f47468d869b4b329ca1752c7a50a205422c829d285e42447a58b0b22fb036475692338f9a48ca653d34f18d2329c7d25591a69e3ccc5e68c691f7a1a3c7a38f432b5a3a5c7d295c3133e2b0c07b86a31ad6359c69b8d3319f233dc742808902fe3c948488c8326d20514a1792ef102a057452f8e23250a3d2c7578ed90b763acc77f90d902223a840348e872202361cac88e8d24aa0aba8c3d187250d4e6e00a8ed7256953266998d312992332a668ccf92a962f1c67b8ef52116570c6d48cf526ea4d8467e8ec59ed63d9a976ce5f2545512e6ef801128954b26ae18d6b1ace29fca279418a89738844e9944aab5b56b47998bcd0d46339c6338f2525924bb47b58ec52b5a4bb47b595c326c22dc2762d34f1abe2f346348fa52b86267c6b58d671a6e34c467c8cf723a2367492a882726e2035c762954b121650f479a870b1d5e3ef4759868f074e42445a288671dfd333662a804911994bb6976934f199a3ccc5e68c691f4a1a8c75d8f271ad6359c7538ed928be4a147f88d2519a14bb66d48ccd179a3ccc3518c671e4a56b49648cf91e8e1a3c7de8f352a962f1c67b8ef51b3a4bb47b38867179a3ccc6668c670d463c947a38c8719f21a3c7de8f352a962f1c67b8ef51b3a39a4ae1899f1d763c9c6d4939b1e8e1a3c7de8ebb1ace2f2481f539ba50a56c430e8c4518b23fc43d18cd0a5db1a5c7db55b19d3e2d148198f66a5934d3c7998bcd18d23e94ae1899f0d4636a48c08d6b1ace3a3c1bf85770f824a1476c92c91ece2d147d98eff1f060e9ca1e9418a5934d3c6b38d6b18d23e9476c95c3133e361c7d98b4521221a3c7de8d671ad63b64ae1899f1d76433481f4ec5a69e3ccc6348fa50d4635ac6b38d331a623a9c76c8ec4a8bf35ac6b3945e99a334cc69881d3211e3b948944ccda69e35ac6b38bcd18d23e94a1795ad19f233dc666934f19ce35ac6b38f33179a31a47d2942f2b5a570c3518ebb1a6e34c46688b712b8610149b44cd19e4a357c66892c9269e35ac6b38f3318d23e94a1795c3133e1a8cad88ed5104e220c9368d6b1ace34cc698916d1f723e22ad8d5b125094b26485870b190e4594964934f18d23e9464391652b86267c75d8fb510ce42443478fbd207d4b267598eaf29123dac7a3868f1f7a40fa666d1d11b3a209c9b8954b1e6a3ef43478f471ed64d3c7fc8f3318d23e94ae183f70d4633d43c68cd1199a3ccc3518d331a623a9c4eb8ec4999b41f4653942b250a1b84adc51098d8e117c4664ca7ab86267c6b58d672b631b0ca278fb528313b168b69284a2cb1e34ae1899f1ad6359c5b38c4f24022334919ceaf0d8e3aca668d34f1e6631a47d295c3133e1a8c6b58d671d1e0dfc7da92851d66513c757519b9a46333aac8d34f20ea2dc46348fa51ad6359c67a95912b8633d404d81191b563db479a8fbd0d1e33f48485591a6ea3cd47de868f21220514ac88f549997456c6658db49a9f42046a79104ab7334cc698837f223d54b6ae181731d7633d479a8f5326ea384cade4f1599fa4dd2adecc55257d56b663395ac9f6307947e555ad9e662f343518f252b5a34d469880891abe3ec494355ada69e2f3479986a32b5a4a147928d971c6e31a47d295c3133e3aec7938d6b1ace34d46988e8f19ce02246af87c11e7627d42a08ed927a63a7c6438fb30c3a361c6228c592b7a349c5e255bd9a7a3fc29d7d3af1d5d55ae04d93a2a7db06547ac55ad86fe2f3479986a31e4a56b404493eca15321043709412a7db365c69a8d311e764f4c4fa55ad979a3ccc3518f251a6a34c46a38d4b1e7627d492c92879a6e34c4673890aa883570c59d8d6b1ace3834a2e554b9d7a33d4a1855c3a69e35ac6b38fd718d23e929b4cc831c3e4da2adad34f07ee267c6d491811ada35ac6b38d351a623ceca0189f502860d2447d8f6524ce40e46348e9f0fa23e94a1789d71f663f047a587c901b23ab27d9c741218b1eb477f50cd93c6))) (q (q (ReplayFast.packedGroup 6 0x54b6a1790752b2254b46298c49198a3d54aa553ef97de4fbcae18df123394fbe62a95c302e63c3a5e4c5b71f6d56de7318d351a6238c4adb95c0a13305cc84c90b2ab133124ac44ec580923b147318bc927de56446628be718a633e45e18cf71dea36747998bcd2b8620bc3518ebb1e4e3ca46d48d351a623c546f88e071c1a467474295ad22fa398c5e695c3105e3ccc3518da923023aec7938191275635b469a8d311a9d4eae7b58f731e8e3fc4231868f1e061e449d580071e7a42bc73c8a9b21b629dc94253ab981e4eac9d8517da1223d9c347900b1ed63c0c79d8e310f22150479e91251cf22a6c86d87c52509329e69a8d311bc2377c8958f6aa50f570c79986a31cd639a47b58f251bbe082c8ce4ec597923b14ac88cc52b8605cc6df4ec5a7de56446628be72b8635b469a8d3119ea4dd479a8fbd0d1e3d1c84880491e2a38046f8919d1d0a56b47b58d4f9cd63cec09e926b220a353c3e88d44abb7576c88253efab2233145f395c30c863c546f893d89793552c79a8fbd0d1e2f247fc954b1e6a3ef43478f471e86118cae1817319ea4fbc62a8ec4a7df50ac7318c5500924b6c9f78e63181e4b240c88fb727614fbe6e38e07257d2f2684886432b86267c0b98c5529e34b6463d901e9e573cac54d93b8a5b74d3c7998bcd18d23e94ae1899f0d4635ac6b38e8f25b639a43e891050bea28fca7852db9e4a320c30e8ed914624a12762ce132b8605cc787556b953644a2a20d34f1ff23a9caa58f3518a63ccc6348fa50d4633d40249571250a1e8c9dc937f288155c6ae1899f0f8a5052964ccf919ee47442fa91891ada4b246a293ab9cd24eaa964c8eb0d9a40828b2d34f18d23e946b58d6722ca50bc96495711ff237c4ac88bcd2b8620bc79986a319ea384cab58f351f7a1a3c7a38ec528560d9c0ae876b250a3dac84892db26c6314cac94ec59e8e5644ae18cf919ee2f1c77a8cc521162f9c8ce95ad1ed6197c2f69090aad756445e695c31b5233e467b8cf52a9655ac9ba8bc71dea33140ae908b17ce4d849ec8ec4aae34d3c83a8d6b1ace31a47d29165285e3aec7a98f391f7a1a3c67c954b178e33dc77a908b1e8e570c67a957126ea2f2467c954b178e33dc77a908b27de570a5e4cf6b0cbe33f4848557199f2552c5e38cf71dea422c7a395c302ba4d847b552dba6c2570aad6d3612b854b269a78d6b1ace31a47d29165285e4b24ad68ff92b224b6c9b18f152a963cd47de868f1e8e570c67a93611ed6197c0ae909119fa50aaad6d34f20ea4b246b58d671e662f346348fa522ca50bc74b95912b8603dc3518ebb19f233dc7a98f391f7a552c3478bc71dea33147a3908b2b5a4a1453b95712122197c5e452dbab8605cc62992be9e2b570c0b98cc518a64afaab8c5ed21d54b2683a959125924d3c6b58d671e662f346348fa522ca50bc3519571250a1574ac8864321221a3c7de8f352a963c5466252c99e72552c78a8cc4aae34d3c83a8ff91ad6359c6348fa522ca50bcac895c304e233d4ab88f1520ea570c0b98f3918a63c3aab8ccc52a963cd479c8fbd0d1e3d1c7a193630c86424432f876b0f4e3daca158f4b1bbe55e4ab85363a67e33e467b8b7119a336148454f15a69e33e4aa58bc719ee3bd48458d6b1ace31a47d29165285e570c75d8cf51e2a570c0b990b29e2b3d4c7de868f1e8e4d847b5865f02ba3c548485165a0ea564499f8cf919ee459483a9591179a570c17b8f330d4633d46688fbd0d1e3d1c9b18df11c2a385c79c93752a9633145f39501250a512c7b58a1927b242429b1d34f20ea3ccc74b8cd11f7a1a3c7a38f432b222f346348fa52b8609c43518cf526c64d3c7998e9719a23ef43478bcd18d23e94ae183f702e61a8c11e93af25924a1496d95c317de3d1c6fe8e2127b23dac22c9090a5b743cc63f92daa6c73ce4aa58cc52b5a4d8c9428dfd1c424b247b593af0872424450c86ad26ea3d2c5299570a6c74d3c7998e97179a31a47d295c307ee1a8cad6928525923aaa8b2cb7121164dc46c2954b1e72314ca96545f9ad6359c53f8b87283154b670a95c302e63c3aa80cbe71e8e570c4888255212254047b55187989a2f9cae1882f21b556b67a395c32b5a570c67a8cfd26c24dd412a8f6aab5b424422c8bc9a7de3daa9d7d5c307ee35ac6b393ae99a35644ae181731d763cd47a9954b1c2a42cc66253af9d563ab470e93aea19f365c867556b99f2552c5e38cf71dea422c74b95c304e23ccc3518cf50aba1dac94293751bae384c87f901d2ad556469a78ebb2b2233447a98c55179256b474b8c691f4a570c1fb81731ad6359c8c3934f1e662f3475d959119a23d4c62a8bc918d23e94ae1899f0d4635ac6b3952d250a3b64a2f934f1ace35ac7998bcd18d23e94351952d250a3b6475d959119a23d4c62a95c3133e0e9c73a545f9d663abc64286c30c39461ea178d37206a3acc63f8eaf0f9a3ab2a96ccd117925644ad683672a5933469a78bcd1e661a8c66892851a462f2467c95911e6a552c5e38cf71dea422c6ce95ad18d23e94ae1899f1e5235ac6b38c87230e313c5b388cd0a3a517c4339165190e570c6d48d6b1ace10149b49363285e157440a8ec4a2cb3c948b2942f0aba39845c59091199e402c7ca81d3001a423a8c3d591207e3aea668d34f2b222f246348fa51d7635ac6b38ed90d86) (ReplayFast.packedGroup 6 0x4a1ca178f472b8656449bf936326c23dac6628f4304e21a8c67a8d3508b22864356928528563d2cabc8dd72ae534d67fc952d19f24cfc67b959126fe4d8c5e190451b3a3d1cae193611ed62fbc6628d351a6233d49d78f33179a3d1cae1959126fe4d8c9b08f6b2a5a1a8c69a8d311d0a101479d8f2513ea00c46cb93d2a75f46746eb942b1cbe4ebca968d6d1f2a401c9338031246d4ebe4fa83051e7537a684885ed19fa4f64a158dfd1bc237a46f88e5f149e4ebca488f251b2e541465353afa69e3ccc6348fa50d4609549d79284a46f365c9e952879ff23ccc7a395c32b224dfc9b193611ed62fbc67c933f19ee2f0c8228d9d198a54b45e686a31ada34d46988cf51cc24a1c91b8ff91cc22fbc71a95c31a6a34c467b8cf519fa4f64a158de11bd2293c0ae9505225548de848865f13b248dc4ec865f0b22398469a8d311c6256dcae08cd9260627d291bd42b1bae467474284051e763c944fa95af1a324a6a981cf95254954164fa85411f2a3cf48918cd90f2254149818d15246d517e7ca9052aa773984734953aa6ff4dfca2f934f1e662f3463486a3250a359c6b58fa51db255c4ae1899f18de39d2a2fd07528be31347aa537f98b64dfcae1882f19f233dc6fa925516e22f9c0da90daa2cb2f9c1db90da9beb4d3c6fa909104ce279c63491652a5a56447d28d6b1ace34cc6988cf5036a28c48b693c11222157489f942f1cb21e349a78c691f4a35ac6b38d331a62567c919942f0aba4b6c8b64df5a6fe570c41783b717d6436a919cd6b1ace48ca8b2cc5b1d4e570c4cf81b5190e567c637811aa6ff3fe49a7945f1e6a54b46348fa51ad6359c67c8cf719ea39e49bf8e7922ca3d1cae18d351a6634c46fa909126c23dac22c83052916447a9bfcb71211647449b887f326fe4ee4690908f202650bc7538c5b0f1a06d4acfd5c3133e321c30e4df598b62f9cae1882f1df60edc5a28de317862f04ae1899f181e321c9ec95450a3a37d48d28b67262246caa35d46b0ae145965f38f472b86267c07b882f1d1e28c44af90911b0e2d1462d90c9190e17b428e876321ad55ee67a957aa8bf517c5e68f330d4633d48b28cf92a962f1c67b8ef52116570c4178cf52b3e28c48488efb1eda55146d5559f99f2552c5e38cf71dea422c67a8f1526ea39e4ae1882f2b3e33e45e38cf71dea422c6ce952d1ada5404add86712aa6209aacfd0911df63db4aa28daaa8bf06d462d8cf92a962f1c67b8ef521162f9cae1882f21b54596abd92849e2b33d430d871f274554b683a9591179a3aeca968f531e723ef4aa5868f198a316c78a916520ea5644a968f392a96331467c8bc719ee3bd484595c3105e33d477d8f6d2a8a36aa8b2d0911d1e33e4aa58bc719ee3bd48458be72b8620bc79986a319ea436c77c8f6d1b5621145189284ab273b948474f15a0ea33e4a968f392a962f1c67b8ef5211656446628be71d763d4c7de868f2b8620bc67a8f1520ea3aeca968f531f7a1a3c7a38f4308c633e479c954b178e33dc77a908b2b2233145f395c3181e4ec4ac98e85159e46746ef8f6aab2741d49a78d6b1ace31a47d29593285e3aeca968f531f7a1a3c7a38f4308c6303c8b28f392a964ec43e88cf9178e33dc77a908b1b3a570c69a8d3120720db47638f3b28bd3c568488f151df646747b68ddb1b55517e9b08f6aab2741d49a7952d1e72552c75d8f531f7a1a3cac88cc518d23e94ac98e8f28be424467c954b178e33dc77a908b17ce570c4cf882f1ad6359c67a8efb18b63ed47b690db1d6636ac7578c15290f3214a43545fa0ea4d3cac98bcd1e661a8ca9695911e72552c6628c691f4a28c4942945f0f1a316cab85593a0ea2f3479986a318ce3c9475d952d1ea63ef434795932122567c94293ef19f23ce4aa58bc719ee3bd48459591198a2f9c6ce8f4722ca570c1388cf5233a3a14ada8cf92a962f1c67b8ef521164d84ae155b59ed656d40c893751c2e294c9fa53efa0ea33e4a968f392a962f1c67b8ef52116367475d8f531f7a1a3c7a391652b8633d46eb8ddf26ea3dac0c88acf2b69567e9a790751e663aeca968f531f7a1a3cac99091179a1a8c6338f251d4a3d1cac88f392a9633148b28c691f4a567c9f78df119f2552c5e38cf71dea422c5f38d9d2b862cec4178d331a6233d46eb8ddb1bbe4dd46d58f6b03223db45679403184a336c79553efa0ea33e4a968f392a962f1c67b8ef5211656446628be72b864674742907519f254b479c954b178e33dc77a908b1d763d4c7de868f1e8e4594ae18d351a62209c7638f3b26c23daaacfd5c3167635ac6b38d331a623ee4acf5593a0ea33e4a968f392a962f1c67b8ef5211656446628be72b8620bc67a8f15233a376c6d58efb1ed94ebe21c945f0e524eba78ad07519f254b479c954b178e33dc77a85ed2115567e88f93b91cf2315cacf552da69e31a47d28d6b1ace54b48b295c302e63c5462a95932b864fbc7628ea7133e31ec18d8cccab27012496c4f159ff24594ac895c302e633e467b8cf521164d8c9b88f151ff233dc67c908b26e2552c79a8fbd0d1e3ccc5b891d1104e56449b18c53179a570c0b9882f0d4634cc6988cf52b2641d467b8cf921164dc4aa58f3516e2398c5e6959126c651049648dc72b8605cc8428f54ab2742443219593257e4a1470693b90f4655aa78acdbf2855)) (q (ReplayFast.packedGroup 6 0x4b84a615139a6fe4134a518e790aba449c6e484631b5a3af4a3e854d048e39ac7b692891ee6305c4b48dd9227149b69bf800d24b21fcc6a18d2d1a523b748ed522ba6fe41d40b992591b92118c6d6907f1a8634b4694922b24da3d4c79c9461252a3f0c8ef8f5f1f7a303c6c4868f27ce090422c91811ee63b74a448eb6a76b16f4a9e931b18d23f0c7d29461288a012479a929523be384c6078d6b26a628bc93d8a33276a157422c900927c641f43639436a76b4d3ca9e8c691f4a511479a8c0f26a6528c73c90791d9e28ac0069029224e4cf49a7953d18d23e94a228f35181e4d4c6858bda9acf41d4a508dad1a8631a47e1953d1ebe05cca38943527ce49b479c934ca94341d483f8dad29424d3c6d68c551ace477c94a8f3518d23e94a2281732772383478754a19ea63ce494a91df1e664ee2ad9d34f18d23e94a2281732866503c7068d6a9acf31546b381732b65359e9a7953d18d23f0c7d29433288a3cd479954378f9a3f429a6cc0f2699519e6d693e923bd49b69a78fa51b5a350ca728f5f1ad649b47099466a9cb5394ac9526da6fe3f0c6b58e1526663d3c826918104821a3c7de53a7a0ea4d3c6d68d431c0239749d3934f26fe39747008e45294639e483f8d4324da4d3c83a8e511cba380472294a31b5a350c6348fa5288a05cc6b58f5f1b12531479c8dc7252a50dc7fa87cd190a38746b35437a6fe4d3c6348fa5288a0fdc6e4846329463ad4a1b8f631b123ef475986c70d1e324c58c82411d6e460467390011ac24f9ca5080c1276a3dca936cf351ea640dc6078c552b263d7c6348fc31ad601249a98fa51e9e05cc0b7905524f616f404e8a33201249b43e68c851c3a41f489b861d119a47c49f18e97044625fc74c90112126111c815526da69e3e948008eaea74f477c94a8f351e7231a4ac98fa51ebe51140b98d6aab87321c46655938fc63ea40b994c51b12325464c93309acf470c60a8eee9ad73f0ca3080492b79303ea518dad01364c72799d4a31b5a2b7c98e55599b5a528c0ca809b27725562a30d07520fe3d4c79c9461267933d6a15949f25214dfe83a937f294639e467a933d1e663f0ca668d2b1a52303c6b58d672b263a3cae18e9f10ce1b0c02493a726a63ce43ca90bb1a464ff40728f651cc2396493686711f124f02ae1d0751ff233d49bf8dad2b8650aca66933d20763ce469195931d1e528c73c8f331f86303c43386c3274e4d4c6739474ab874d3c83a8ff919ea4dfca66933d20763ce469195931d1e3ccc7e1877508c631a47d294a31cf236b4ae183f71b5246046078d6b1ace34cc698957926a655dca198e5910ce4e9c3ca93fd13b250bc919907d296555de7fc937f294636b467a9576a0773fe49bf8dad2b8605cc67a903b2b263a3c799937f294639e47e18cf5299a303c43386c3274e4d4c1c995bb1f4e4fda81dd42b18aa40eaa6ecbaf29b9564e9a79075209e4dfc69e8f332b26370c67a933d26f63ce479a8c691f4a3f0cae1899f181e3154643804922c21872ac9d34f20ea33d49bf933d26f63ce47998c691f4a528c73c8fc3299a570c4cf8d6b1ace34cc698959320ea33d49bf933d26f63ce47068c512b8605cc7875593a866349462a8c8700920dfc30e8ea7246645acac9942ea6f73ccc9bf8cf5299a4dec9a790751e664dfc6348cf5267a3cd47d28fc32b86303ca698f54a6f74d4c1bf9075190e33d49bf94cd1a463ccca518e79267a3f0cae1899f1a6634c47aa937b28664d7ca35916aa6f74d3c83a8ff926fe3ccc6d694a319ea4dec9a98e83299a348c6348fa51cf24cf47e195c31ad6359c6998d311eaa339ca1492352856397c49f8db5002a083c8148ed724da19c495a95b922d61dfc7c4537fa6fe1a3c7de8f3519ea570cac8954b198a33e45e38cf71dea422c7948ebb2016561462b8be7105e436c6128df117424672612d59126fe1a3c7de8f352a9633147948ebb2016315c67a958519f22f1c67b8ef521162f9cae18b3b105e3094aa0552d98ae2f9c4178f3f1742436a75dcebb1d1e54b46908cf926fe1a3c7de8f352a962f1c67b8ef51b3a56446628f33179a1a8c67a90cb1cf23c54abd9375250a293ca0a800d0fe63e546b692eca1973aec67c937f0d1e3ef479a954b178e33dc77a908b2b2233147478be72b8620bc62d90da9d774d3ca968d212b224dfc3478fbd1e6a552c6628cf9178e33dc77a908b17ce36747998bcd18d23e94ae18271105e1a8c6b58d6719ea3aec9ba8dd71e7e3c547428ba1080a52fc8658f251b56357ca9d8f6d285e307c8c24ebbaa5a33e49bf868f1f7a3cd4aa58bc719ee3bd46ce8a4f1a4256446628f33179a1a8c75d937f0d1e3ef479a954b2b2206d46624ebb9d7639e4abd928518b650540068ecf1f2a28ac97693c11d3e3a9cacf4ebb99f24dfc3478fbd1e6a552c5e38cf71dea422cac88cc51d76461c81f5415a69e56449bf868f1f7a3cd4aa58cc518b654b46908c691f4a35ac6b3908f202650bc753878d2b3d35b69a7959126fe1a3c7de8f352a963314a968c691f4a570c4cf8d6d1ad6359c74f92ad285e48cc62d9414a67f2a6c84753638e163fa29bfd34f1ff256449bf936317de33e499f8cf7178641146ce8cc51e663d1ca968e35179a31a47d295c30d4635ac6b38cf526c23dac943942f1bd24d3c7fc8d6b1ace3ccc5e68c691f4a) (ReplayFast.packedGroup 6 0x3494a5094a31cf24c6c9da8d1f274e41e4006902919ce36d268fcfc318aa347c715504f98aa05cc96c899f190e31ec28e529f9b92118c7a18f6704824a7aa50ce73294641fca508e770726413c6928dc322a252841c98e092932219cabf8e0d281a577c0b98f7518d23e92a4ccdc908c63d0c83f8dbb1ece3f0c120953d0d1e05cc7de9498a2a345447e285531f7a48e4704957f179640faabfd07f2afe3d42a4cd40d1ea538266e484631e8641fc5a28f6704821a3c7de80491ea5370ea5195931b8612bc7048e0d100e577a6e1cdc908c63d0c6d68dbb1ece3f0c120953d02e654246e1900a9c1341fca198fc51f7a524c81f5593a0fe3d4c79c8d672771413e82794a1072637242318f43294639e483f8d432b263d4c79c946118d24a547e1953d1ebe3ef407b868f048246047b3904d1c1252647e1953d01ee1ca421c84af205952666c48e631ace4ee485387f317520f947638f45293241dc7b984af15664d84a3c90e9229e3a7c2c3928900c6408488289e51e4538266e484631e8652841c9907f2b263d4c63494611f863ef434782411ece350c7af8f39209e3824ac98dc908c63d0ca50839320fe3d4c7de868f04823d9c5a28f511b92118c83f8f5328c23f0c7de868f04824604a50904f1e724f9ca678f7306ce41347a183931ece54f407b94a31cf236b475e8ab326c2453c2158935234243b47b681bb25120e3c3268dc5224d38266c4843927ce350c7e18f5f2a7a31a4a518dad1c124e148528c151eb63ada791ce67244951e625794789acf528c6b38dac9eb73874645802d238537167ad8dc4a99f0d9c73194a31cf238c483b85411d8e3cf44139125224e341c99e557fa8c252846e484631e860e4c83f8f531f863ef434782411ece54f44cf8c4f16ce407aa2bce6328ae41da8d0cc19182e4682ac9d04f29420e4c6e484631e86564c7e1957f1ece0904024929f8d1e3ef4a9e817320fe2f2c81f4bd598aa1b0c643941b0c392f2e62485d725b155fe83f957f0c863f0ca9e8173281a2f2c704903ea05b43bc87589350bda453a704cce71b5a3f0ca9e80f71b92118ca518e791a8634b46948fbd27721a3c8538241001a1fcc1f28ecf230240a492c8ec71456456c7048fc32a7a03dc6a18f5f18d2372423184af28f23dcc816907717a938269f38edd244a4cf49c2854d15f65514a778fc1229e3a5c7044bcb9eaa55fe7e1953d02e63124abf514fa0ae33d41314e7b9cf64b62ac9d4a1072636ec8278c552b26347c7155151a2a22fe48a74d1f98d23e9468f8c691f4a511479a931b1e9e528c73c90a7001a2ea48148dc1190e219c72d8cf520ae190ca518e791b5a339c8ad933d270a341457d8c1126d6206428e8ae1013a34bc82a958d1795347e68f94329c5731a47d29593288a38aa68fce0d1a3d3e3e9bf8f8f253e4f2ca678fa8aaf34dfc94f4ff99ff255e2abad37f2ae94dce7fc9372a0eb41d479153c99abe4ec29f1d37f27c550ae7fc942a9b174dfc3ba8d8b27924a126c6d37f1b194c6e98d934ea12b42548f04cfba6fe33ea8c5d37f231548869bf9220a51b3fe49464f39a0ea3ce28c6d37f231935be9bf8d6ea32f4dfc8cb5199a6fe4662912d37f2449476e9bf91daa31f4dfc8c7528fa12a4a3a8e9d37f23a548ae9bf8f8ea52342549484f51a0ea3d427aad0751ea93e967d2934e9e9f4dfc7a74f05a6fe3c126e4d37f1b91564e62a864302e64b644cf8c7b203d33d66d68bfb2639415e6d68bfd26394f665f793d8a81b383462892be9c5740fc83f504fa6fe413c7158ea729420e4c6e484631e8641fc9e3940d26fe36b4a84953d133e2cec6a18f5f1d4e37242318f4327ba36ec7b38c6904825394347900b27ca3ef470693e71e6a366c98e540d9ea651847de868f048250fc7b34dc39c1a31447874d6785224c72a1fcc87287d413e9a78e2b29420e4c6348fc31f4a5184a198dbb1c1a314432192bf02e6347a715d4a1072638ac81b904f26fe52841c98ea71b92118c7a1907f1a8654f47af899f07ee359c7a9946118d23ef4a3894350d1e4f9c6c482411ece16ec58587291dfe31dc756504f9f8651846dd93b59d4e4ed46498c85209e267c9ee504fa69e413c62a864318d23e947538d3d0b7a3eb424d872b1b8640242dd940d20ae18729dad34f18aa31a47d28ea7276a328c67a934f18d23e9475386a91fae267c9ee4cf5a7ba267c04e85bd20aa503480453b5a69e4dfc7d28d431fa228bca0693310e561aa40d754c59c2a53126b3cd431ebe31a4a1a94e49c5741d46a18f3918d238ac7af943529c938ae7e18dbb20ea4d3c79a8c691f4a51144cf8f391d4e4f72a50d34f1ff242546d694a11a4a38ac6b39461276a3cd46348fa5281e51140b98d6b1c2633d29dad34f1ace5184a508dad1a864a548ef8e13181e4ed4ac98c6928694ed67af8c691ad64d4c7d28173281538ae9a7937f294639e46d68cc3274e41e4006925b1c564ed463481731d9e28ac00690292456493c62a8f0f26fe36b4709932b28ce384c93694a31cf21574893947d1a162f6aa3ecff9285636b2936d3e720ea36b48ef929529263d52a33cf4f209a4604120868f28cd493e83a82711d9e28ac5d48f45249e428400694a31cf241fc6d68cc31ea63ce4a30929523be3ef4607868f27ce09042ae9181224e49b4a3e854d1b0635f412391391c7a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5284916558d9ea63ce47de929520ee538c3479179277209049f88e5b2b1a46046268c87036a41b428e8eb31d4220642a68ffb1f8200345bd9392a7d706d430e522da99a528c73c8d43146248b49f585150ce256848cb515598d23ac49d389111a863d7c7b190372a7a05cca5094cd22aa2444518911b1f8e50349dc8e5b1ff545567598c9322aa3ada71dce551c753ac681b907f1d6240fa8aaca31294639e46958d411a5234f46b08515224219c44138f6524c252548aa910ea237528c73c8d430ae2449c890854d0a2a46629d3d0372a3e37242318f4320fe3d9c120868f1f7a3d4c758903ea06f547c6e484631e8640dc9d3918104821a3c7de907f00923d4a81bcf6704821a3c7de9036a74f410ca50904d1e9e4e9c81b8fbd2b864f9c84180491e714e9e9d39043209a3d3ca50911b208641347a78c692b1e3a7c6a18f5f2a7a3724231891100923ce4ac6914f291a3624a2b9398a2374f9c84180491e714e9ea5094e300923ce2ae1cc691a863d7ca5094711f8a41dcae18f38a06f41fc0248f529c13515c7b9504f8136294c8275479a94633247708cc30b2a0a44827558faa7a20bc91c94a100923ce494a917927e206d4806958d9ea241fa91cd4a1294633247708cc317d6304c827d28f1b09547ea5194a11b5a547c79a93851822413ca308d9327e2314c1588beb0c8648e482794612942364c9f88dad2a3e3cd49c2864318ba415c62982b117d630acac68a2f02de4154922806f08c243248068bd925f6435c18d905aab1b41fcac6903ea473453c2f6919f23da48e41d4958f25b1547e82794612942364c9f88c5305622fac74494cd18d2547c9d28c071f4a37c4a22864327b220bc0b992d904c62f5c864504fa09e52847e1953d28f2538c79c86432942538c79c817319923b846618f551c125284a718f55206e3ce40b9882f1b5a2fac158900d274e4afc70992909c133614947909527124e9a827cfc32a7a05cc41794a1294641fc6d68f351ea64a549c2864322f2304c9d393f10562314c8648bd725b1538ea518dad252a4e148bc94e323bd51e67e1953d105e5284a51907f1b5a40dca3c86431e72413c7a85479a8f24ee47048c691a863f0c7af8f632a7a267ca5094cd294639e4a1f8867190e3a9ca0d851d214e4f9c6588ecf1d6628ac7fa854d223653ba81bd4a120fe4e2c94a917927e231346298f50a7173ce46248f549c13396c6348d431f863d7c7b1953d133e3a24a5094cd294639e46228e09287e219c6438ea7283614749f38cb11d663fd42a68ffb0f9a3b3c6c48a2b06ce53baa3ccfc32a7a05cca5090771e72190ca065077a94636b494a938522f212449f853b598d2350c7e18f5f1ec64eb4a1f504fa52a4e148bc8c1327e20ac48069545229d4e9ea518c1127b24e9a73dc36729de341c8574fbf8ae2396ca518e791a8628c44888fbf1cf54e9e5fd8bfd04c53ac67e1953d02e62f2a71dd0a11b8238ea841d4a31b5a4a549c29179210538ee49c8e3aa53f528c6d69291212a420e42293f09cf756848cc4e3b9c764492a32cd2b1a52443c74785b728c938ee71d8e7b21055286a508c691a863f0c7af8f63253e0dfc9f3941b0aee38243e0953d133e3a3c6e4846320fe321c30e8c551ea63ef4347824123023ecc7e054a1a9424a7c74794611d6237cc70a8e13274e54f40b9899f18aa15dc70492d9190e31ec28e53a7a74e190c2bb8dbaa74f50cc9d38e8f209d4e9e9d38c691f4a3494a518e791b5a16f498d944520123cd494a91df0aee36ec9da90a70fe63b1c83b93e3190e295434e94790ab652544a8806b1d5e4e2c78053a786fe4d4a758d29f1d62518474493a71e6a3154a8f53a7a8c24a7c32193a7206e35ac5178c5518d23a3caef837f2716564a758c5771b754e9ea9e81732b79528694f94a11ace41fcad98f5318a23834ac9929f294241fcad98f532b86314470690371d1e528c0788dbb0c86577ca0687bb274d56ce6b38d1f06fe4f9aa50d29f1e6a3ce4ae18c511c1a15dca8f4f339b5a4a5479991deaa3f36ec6348fa50c86547ca225593a6a654f40b98f0ea53f4a7cac9946118a23834a5094a31b5a339cad99295206e359c79991df267a3ac40b99055274e54f404e87bb26a652949ee8dba9d63564ca308049253e564ca308c511c1a4afaa52d4a31cf2332466394a512223c1475884e2a74f28bc82a892118d230ec95d4d1fa06e3d3c826918104821a3c7de55b3a53e564ca308e832b663cd280ad28d1ddd564e6d6929f2b863ce4799929523be3a0cac993e72942528c73c8d2b1992331c6948ce7202a3a7c70490bb1222347a80ad29f1a863f0c62c8c691ebe3d8c9d695c320fe54f44cf8c87119a2d9c7a855c39f8631a46a18f5f1ec64eb462c953d133e05cc7068049207a570c7fa8c8518f62332ae1cc592a7a2cec9d692bb133e3acc65d95c297c72f8c5ef91b2a53f41fc94f8f53277234946a194611f863d7c83f8c692942528c73c8f5119ce5234a498db51b124f9c1078ecf211d347e2718f05267a3ac679e8eb0a53f315483f929f2a7a05cc68f8d252772543481f4d1fa02a347a94fcd1f1f8650cc6929015a942528c73c8d2b1a8234a469e8ce72a26405400a8f7724a642ec2b191549a3f382468f8c8718aa54f40b992d9133e4a7c4338c7b0a39347e7e18dbb2866347c433904e9a3f) (q (ReplayFast.packedGroup 6 0x4a54ad98c871a863d7c7b18dad2a7a267c81b8dc908c63d0c68f8fbd27721a3c6908e59048236549f39083181e506c36191df287e187449f8ddd1ecd36568c090371a42349c6a18f5f1c6a37242318f43294639e46968d29198651c4809800d0fe63b3c7e3902924b2497451590431ece3654673915b1dba53848ed805522d6342ca5a4d95a52a54f417b8d431ebe372423194a31b5a5334a71911b1dde09541b38c11182a3dcc6ca8d88a08740dca518e791a42404c7e3933d2a623efca7155b3a06e37242318f43294639e483f8c592b66410c6a18f5f1ec64eb462c8c872a7a267c6e48463294636b473981b50b2a124434d90770236187479a8f5508be3a7c948940f1f7a523475993e70d1e36247fa824127ca0d9ca1e8e092301410e6a18f5f1ec64eb462c8c872a7a267c17b90431b92118c7a190cd16ce046c73a88cd1d1e086c5d088671d3e568ca9e8b3b1a863d7c81b8dc908c63d0c6b18ff52876470c6f98e031c3a4aec6c484271cc2405c79a940f1f7a371c9f3868f02724f94120910723023d9c9358fc11ee615745159056ab473accad18c931be638046f88e0f1c223adc80b91491b12399c79a940f1f7a4f9c34793e5200209049f891811ece51a484a55b39eaa40fc6b390771e6656cc68f8fbd1a46339c9da93e70d1e51d4a235057940e4f4280bd037294639e483b8f331a46339c95a893f202d4fde81b8b4f27ed4e965fe928f274a4fc40da8bfd251e4e949f890571e6a316c6348fa5288a20bc5f08bdf21914e966d690571e6a4e94a8f8be506fe4f9c3e094a097cb15dca8fd0371a46415c79a8c691b5a4e947e18fbd0d1e09046a18f5f1ec63e94a228dc908c63d0ca8f8be51ece1e54a308d8924723acc7fa8e1d2222415c79a8c691b5a4e947e18d431ebe3d8c91c8eb31fea37242318f431f7a1a3c1208be51ece51843e68d88a223444474b90571e6a31a46d68fbd0d1e09048c0904d1f4a51141fb8bfd206e3724231891108b216849488f732512385c83e90f11d3e22149fe8e531b8d4446a2793e6a473372423190571e6a31a46d693a51f863ef43478241230248e47e08d431ebe547c7a18be51ece51846c490370f2a3a5c6918e3519263adc88890571e6a31a46a18dad274a3f0c7af8f631f4a51141fb899f206e36448bf93fd1d3e3ab465a90c0a2233b9c9f350c18e823bfa8bfcdad17fa40dc72c8e5f2ab24a4291cd0571e6a31a46a18dad274a3f0c7af951f1b92118c7a18fbd0d1e09045f28f6728c2362481b87951d2e348c91c9181209a3d8c7d2944507ee528c73c8d2b1a5a34a457d91590ff600547688f7722ce42ec0a88b1306ae3a7c9f38eb3251236448bf4be5a06e348c91c8e35294639e46958d431a5a2f9457d8ce722b61fec5d98ed122ce2c4c90b91da97cb372423190571e6a3ef4347824123023f0411890571e6a31a47d2944511522f945f0868b1eaa287c860551fa06e348c91c90571e6a31a46d68fbd0d1e09048c0904d1f4a511407b8bfd1b92118c7a194a31cf234ac696951f2522397c49f8ce7295636d47b387fb002a3b446e08ed7222242bc9768e31071e341c6828e9f1ee64a248b381bb1f8209f4559823121b1547e6a18dad20ae3cd49d28fc318d23ef434782411ebe37242318f4319ce52ac7b3951f1d4e35aca1a94711b124f9c24c944c9ad73a9c82b8f351b5a4e947de8fc518b250faa8fcdc908c63d0c82b8f3518d236b49d28fc31f7a1a3c1208ce729563d9c6a190371a463d7c7b194a31cf2547c67394ab206e348c91c8dad20ae3cd49d294a31cf200347e390292236456c9f38afb2941547e8098fc5275a3164a1f52399b5a2ff4601928d1ddd52ae81b8d23294639e4a55544da0ae3cd46348fa5288a0fdc4cf84390b763ab463b8efea943372423190571e6a31a46d693a51f863ef4347824123023f047a18f671a863d7c7b18fa5288a267ca0d8da4a8c340dc7308d230f2a27642bb93fca74b300c5fe93a5202951be9998fbd1e9e51ba81bd0371f865184a508d9327e2314c64381b5009251344cf851d247231ec96c544da47240dc7e1946100925134a508d9327e2314ca8f8dbb18d23e94a6694a31cf241fc79385bd263651148048f4f1e6a4134841907729c646049a994331cc61dac12087a30d1e35ac7038f030d764fca91cd4a1206e3f0c6c993f1036a321ca30804918a630ac6348fa5247236b40b98a2f02de4154a22809d00de3cd428e9057270a317482d90c90a7e4beaa26d0371f865184a508d9327e2314c634823d289a05cc51790552636027464381b50c3a3ed4a1b544da06e3f0ca30823d1c2a52846c993f118a64afa81bd51f2942533483f8f271a86410ca9e8f5f02e640dca2694a1274e4f9c8418d43206e31a47af8f6317aa3ce2a26cd9328c236eca26943927e2413479a8c53230241dca71824128661a3c95f8e151c0e3c0c63486bb1cb6528c73c8d89286a1dac9f9ce3b17524aaa827d4a319923b84661904eab87156c87c4bd5aa7a267c5ea53a798d240dca9e899f1a863d7ca50907f274e3a9ca3895c327e6321c9e393eaa74f4e9c6a18f5f18d23d8c81b953d133e5284a668dc908c641fcac693a718d240dca9e83f71a863d7c6e484631d623ef43478241230241348aa8e970aba11642d08d891ee64a2470a8e2101b243ca8aad155274e) (ReplayFast.packedGroup 6 0x1574a5554ad9f8640dc74f8b45295a36ea9a6cfc3206e3a7c5a2934d25d933d66d68bfb180233d4777928d180e3cd2841cf3328653da67d28f6921063cd4a22899f206e56cc7e19479286639646908d272946364c9f883af18b6413c94f8c8720ea3d548338fc3206e38d474f8b451b762d3c9fe92ed032e295476b935aa69b2d3c6dd4f699ed24d347b495b31f863e94a5895810d86321c62c8d6711b6187479a899f28895606a1995811eaa4cf29a6cf5526993da6ad98fc31ed256cc7e18fa5206e36b4a2280f728563e94a2295b3198e3f0c6dd899f189e2d9c80f542ba856527c6039559252254c49d285bb168a535aa98cdbb0aee54c27b4cf35267a4d346b395812865342619690f8ab03349c81b893f1cbe348c71a94a31cf2339cac08a551a124e5aac0d4a31cf2349c81b95811a4635046618f689a1353846849516998f56cca589037127e397c6738fa5288a0fdc6918fc3294639e46648cc70aee544c9fe94ab1766276474b8a19264e51bc9f18e21226e3844a19953123a552c681b893f1cbe348c7e18e9f168a52c46dd506796ce147288dc571206e397ca518e791a8653bc88d854d1a0e10a452a919920ce449273dd037294639e46a08d3d25da39ec83d542ba94636b47fc942aa69b4d346d655599b5a528caac91df25224a541489448a91b384495d540f86ce449a6eecb4f25d956ce6a18f5f206e38d4a518e792b66377479a8f55281e4ee4a4694931a4e3484a3890131b1200343f983e51d9e28aca669037294639e4ad98ddd1e6a4ee46908f55281e524c6a18f5f28e2404c7678a2b1f7a1a3c12091811f8e52346c48c4f1b92118c7a18a551ac201548b591212332281c2ae8fc11ece278c9d654cda9c2339c2268197299a52548b5854d276d3776ad98d431ebe40dc71a94a31cf241fc6ee819714aa36e4a0d929522f237746dc837f27e2257c5188da514aa065c74795b31b5a5424a9e882f1a863d7c81b8e351b92118c7a194a31cf24f9ca468d8927ca4eb47b382412016349c69095e0a83740fc9dc8d271a4251c4af0d5e120254f9e5f5904b26d536e66d28ddd14aa065c74795b3190e350c7af8f632a7a267c81b8e35294639e483f8db91b4a37746a18f5f1ec637242318f431a3e3ef49f3868f2106506c1208577287d36e681f94932866349c6908e5929c2003480290131d663a9c6dc543fa87e3d9a6d2cddd252a45e46a18f5f1ec654f44cf8dc908c63d0c83f8cc91dc2330c62d8c4f1b0a40fc1bf85770f82347c7de93e70d1e506c12091811ece36947e04ddda52a45e4ad98dad206e38d4a518e7920fe33246a18ee1198637746228c5b189e361481f8ce71a3e3ef49dc868f1cb209046ca93e7181e477c49f8db50ff6083c90b95672449377694a91792b66350c7af8f631b5a542481b8e351b92118c7a194a31cf241fc6648ee11986377481f8f61273652346c493e528da3adc6498eb31dba06d44f188671b0a410c6918ce71f82456c50389d91ece09048058d27211e00347678ed329c13b766a18f5f1ec63d8483f8ddd207e4e6ca468d8927ca51b475b8c931d6656cc6438dad2a1254f44cf8dc908c63b746a18f5f1ec63d8483f8ddd207e4e6ca468d8927ca51b475b8c931d6656cc6d695092a7a40dc71a8dc908c63d0ca518e79275a410c7fa8e9f155252146a18f5f27ca3d8c6d69509294639e48ad8eb319263adc6b08e670a2a3d748008a2b288e5332a42cfc11952521481b8e611b92118c7a194a31cf234ac69486710ae2099c7b28fc71e8a459c88790211ece35fc12092ab20155216a42844d00aa4cf42a694ef06ce15748b394e31ece0034691824129c2402c688937f1a42396471a8d2723aa49943f98de6a90b4a5417b88a91b92118ca518e791b5a3af48b591211d36153474b8367102a3db48ef8f731832376485f889b1fb13fd6643899f16ce147276ed43f219a18748218fc11d3e456a769ca2b00aa45aa8b3d0371cc237242318f43294639e41b3855d29c63d9c6918241200a402aa36d4a31cf2358473385151eba4004515946d29c5511e0a8916aa2b740dca518e791a5634b4503915b206e39846e484631e86528c73c86710ae2099c7ab8fc71e8a52d46bd8d8120424aac2ae9446a2b745aca77844d06ce4cf4a718d2315f6456c7699166a88f511c80550439b5a54248c08f850482410c80554b59a5634b4a5a53adaa7a2d14643899f16ce14729cdcf6120fe377481f92952b66321c6a18f5f1ec654f44cf9037294639e46958d2d28663484a389013208600346dd8f5710ce4e6c9d69037294639e4ad994331a42350c7af947120262ea47a2800d24be3e543f98e591a82330c74f8b0b254236248078edd2a7a0bdc6d68ff5027232a488390211cd63a5c1b393e3290a477a9d6c51d20da3a8440c8eb326d652d65038e8c9dbb476c6b0958aa737321c6958d2d219a046c9b58ea108be3a345038eb29ec341fc6ee903f252a56cc6438d431ebe3d8ca9e899f206e528c73c8dad292650cc6908e591ec2420c607941b0d86339c8ef861d127e3a7c9cd8db49ec356cc83f8ddd207e524ca198c872a7a267c81b8f611dba40dc72c8d2120fe377481f9295190e350c7af8f632a7a267c6d6933d1dde54c4a718b4f27fa3a7c4ec906d1b123acca4d8ff49dbb36ec5a28b670a39524ea4993e69bbb))) (q (ReplayFast.packedGroup 6 0x2b7c8ef8bfb20aa24849dd8e0d185605cc7d4931b251255e42318c691f4a16f40b78e1925ee47d470e8e2520123dcc1b38e31268d528e6e481731f524c6c944957908c63d0c7a3868f1f7a3cd498e528998d23e946b28d691fad323e6e481731f52314482a92eb02de38646158c8720b62fc498d957908c63d0c7a3868f1f7a40fca734bf5a63a2f1aaaacc692aaa2f046288c2b20aa38649758bef190e46d2aaac1732aaa32442de8fa51d5e2f0c5e08e0d18a230ac82a809d12424c6c0b78e191d063dd464292bb187e416c4f98ccca7af3d7c9eb4c919ac63eb47d255559932383482a892102e628bc98d8c3b1b41344e64b944f1f5255e2745cc5f18ca166276acc97193650628e6d1cd1daa3a2c485535798c2317c87c53339b124cccabc4d3f979a34fc69c8f251b1a3ad47af50598e164a6a80acbff180a405261fcc3f18724162990c24d10824c82835ce8320d5325664a8c9726ad4c9671b9324a0db313c8364fdf9082344c7ef50039896400a95ace5f1a464ad2a7ed08929f930266049554a613324498452f1985a4bc2986cbf526194bde64892f6a5fb2fd497e52f399da4bca6d9cced1b653a2e6ac8ce51d152fde6318c8f17ed37466478c631ba13d7e7af86a29b9b4a246e653979a4a4e5aa0bc315282d40966919024a19f38dc86754c78a66531aa8ccd252a31544e6739512a1472fbc8514edf85a23b7a766cc4f1d994d9e6279366a58f34949634d378f1a34da81bc4c12b79459662d9164aa5b1a6ca96504b97d6412aa86cc4f2a194d966459364a8231244a0853539c263c3a9aecc8526b94eee62593baa977136ca5d50139a42404aa99cd212a653cfe5f38f3ea9732fc4a5c532d9d064cb298fcd21263d4dbe846936e9ed321148d45431a8623af26d3cc6924564ec43518d3b1b4d41362de8eaf1f493d3e2de931b1f0d4cf683f94e71f7a3d4a83fcbf91f7a3d4c7f35201990a48025e6cdc917993f0e5d48f45220956ce70881bf1b41440e3ad9103215d520e26d94829b9331a46e484631e8656cc7e1907f267a4ce479a8f4f209a4604120868f1f7941fead98fc320fe313c6438f6926a63e9481b8e35294639e469587fb07ca245c6c98d2319ce0dfc77394ad17b636d457d893f26d6278c40c94ab0a3a3cd44cf8f331fae5674a194d939a56245cad98fc320fe321c7b493531b264fc462d81b51b5a4fdc6dd8b4519ea257c9b593e71032347c4104cf5ab663f0c67a93a51b264fc47b493531a5606d45f5875f1f4a40dc6648d2d1a52330c9a68d171a32348448594330c2e41dc9f18f351eaa5114417900d26c241729a6d0371b5a397cad98fc31b264fc469583e5181a33d47b493531f4a4e94a518e79269a267c940931b234a12449149432a69b56cc6d68d2b07ea4d347e18d9327e206d462d846d07ca321c7b49353294639e46a194790c3a2194753946f06ce53bc890854d0a2a476aa37d5b31f863e9481b94a31cf23a9c809943320ee049ca378f349a3f48fc28e507fa0fe3d5468f903ea453404c80292289b5b56cc7e18d9327e206d469583e5190e3e9481b94a31cf236b469e94e31e6a3d54a22949f133e4a4434d943326be404a695d5b31ed24d4c7e18d931f4a34ac6968ed1242a34f47708b451b7628c484193f129c6316c5f581b51e6a3d54a22882f2192412c7388c2126d53b8697f95b31f86485469e8ed11ed24d4c6c98fa5206e38d4a518e791992350c7708cc32a8648547688c872b663f0c67a8f6926a63e949d28dad1a5634b47398c5b036a538c79a8f55288a527c4cf92910a3a4c8c75088191b764dac5188e8caa873614673837f1dce4edc2a695432b663f0c6958d2d10ce278c6dd936b15f6548aaa1d543133e51d46438c591e6614747aa95b31ed24d4c7e18ea1103252d49b55475a866349ca3a9013001a3b3c7699264a10756cc7b493531f862d146dd8a31206e528c73c8ce7295a1e542718ecb2a25550e1bf90371c6a350ca2295431e6a420a97fcc2d25fd34f66c99037294636b46918d2127e250cc34d8491252148567689215190e56cc7b493531f86364c7d290371a5634b469e8c451a4634849f89433036a41dc79a8f55288a20bc4cf925317d640dc72f95b31ed24d4c7e18e7d1a8234a46618e9f168a36ec5188911169e51947c584e3201e3cf449c8fd4a4a71474750881924a64daa69eced1242a56cc7e18cf51ed24d4c6c98fa51a7a4fc40da941d1b26485469e93f1181a4e9481b94a31cf2267c940931b234a1244a199475202600345d48ecf1f8e3e549308dc11456446c7df8e7b04524e945f590371cbe364ca518e7920fe3324661899f0e422b8434f931b288a483c9218f4f207e30448068d2f20b95076a3c8e9f168a36ec518941ca8f356cc7e18d9327e206d462d8c871ed24d4c7d28d2b1a5a147430e8ea1196251e475395b31ed24d4c7e18fa5206e528c73c901317523f1c6e0911b1f7e3a5c12a83671b764f8c55990eb01ee25442de931b180e3f42a3cd43320ee3dd47aa882f27ce494e4af8e8d82a23a32a3acd430b3e126c9db4d3da06e397ca518e791a82330c69e8ce706fe24fca3a951d20320054814900f1b823b5c929867112724bb473d90af154641eaa0ed0371cbe5072603c7cd201152aead98f6926a60dfc6738fc31f4a51144cf851d02362d141e28dbb28de) (q (ReplayFast.packedGroup 6 0x4c4408d89cd248134ae7a9907f252633cc6788ebd2ba552be98e8dab1eda472e6798cf12ba54e8e2ab93a2a35732646498d651d6d46d698e959b2745304e6438df117e2304c97d8721236a46aa609cbf1190e37c46f79241249646b434f91b58436046a975d2eb236932ae70c817302de41544908c691f4a501c6558c1325d6472c62c8f75190e52bc9608def0a62416c5f88d2aa6532c748d651cba3963a7c82a8173195631a47d2809d18b23dd464383a71199472e6e48bcd02e64a247d48f5f23964a149949055280e304c9758c691f4a32ac6518fd7263655e42318f431e8e1a3c7de8c8f24f628cc49085bd02de3864826951520123844a518bf118b2321c95d905b197237ec3c6910ca8ab44347568e031d2e5152a51cbcd1b9205cc2de8fa918d23e94647931b251255e42318f431e8e1a3c7de8cab19463f5c60993291ebe472c942904d20123844a8a9055124234ac60d8c592575472e18a82911a5541368268e671ac20a6428a94950bea44141b391dd207e4a4a609c17318d23e947ba8c12aba357446674c1382e616f46348fa51956415449095b3201204bc625809d1b424eec9608e011c1e304c6e48bcd189632ac097905512424b046d08e0f1c0205cc7d48c691f4a328c7eb85bd2b664024733931b251255e42318f431e8e1a3c7de8c8f1ebe027451791f9248a2fe46068315183a306428d92850532117c8e58ea329463a7c4668c3318fe0892609cc131d3e117c64388cc982737245e681731f5231a47d28cab19463f5c9448f5f1a560a4494282990922304c5fd8e791cce4c6cabc84631e863d1c3478fbd1e6a4a54647945f19e633c49ed91df276633149b88f271ea6348c6ce8f032752333c29981b710063e5476b90251002005468e910528261cfc97a53db9b9233c467981731f524c6c944957908c63d0c0b78367220a20040038e291e7a2dc42c490652a7244949ed8f671c624604a7c8f72a8bf41fca189375198a0d9ca2f92b4a9473cd494a910710023e547908eef267a4ad46624f219e6a4a546d74cab82e631a498d8a2f1fa232ac7908dc9179a528c82a892102e63ea4634931b145e3f446558ca9277632bc6478c3b251255e42318f431e8e1a3c7de956518963e947d68f35252a3d7c04e8bf913ba507c771851b250a36bc6e483231e8e1a3c1b392cd1d3e2d9c4664f218dc634aa966d2cd198a539c797cfbd1e4e3d4c78192b502723e544009020a59b3ef479a93849957528c625817318d24c6c5178fd11f4a4154490927b195634ac4ee91fd1eea32148e24cb3a526483675e8cc4995705cc634931b145e3f44655817318d23e949068f75196532ae0b98c691f4a415449092451eea32146c994ae99674154490817318d24c6c5178fd12946312c8fe924526a147f66f98ca5257548365e68dc902e63ea46348fa51f5a55949448f5f05224a141918c1318222fe46478c3b263655e42318f431e8e1a3c7de904d1d4a528c6258a2f1fa249ec02e9055013a483490591fd02de38643dd83b1084e4bf46598dfb1c06388c6558e251e4a416c6e889f3219a233480f92cd1d3e31c46398f2f230645cc7b98dcd23023e144a690331e4132ce9228cb302dd5596a518c4b02e631a498d8a2f1fa23e9482a89210b7a49140b78e192a2a40249dd8e111c3a559497e92bb183634ac6088c15196747d461e91c69a5737240b98fa926364a24abc84631e863d1c3478fbd1e6a501c5178bf5241d528e61d817318d24c6c5178fd11f4a324493d8a3320aa02742de9245294634aca8a90091966384470e955526a23a6410d8ee7297616948868c771dfd52ee5e681731f524c6c944957908c646047b98f5f1dce52ec7a1927b146601747b39147060a3a543a2910d1d3e27e47928d5f1b2e42f4382813d1f193b9e93d8a331d5552ee93d8a331d2e3aaa695cdc902e63ea498d92892af2118c7a18f470d1e3ef46958ebd207e4a4a695cdc902e63ea498d92892af2118c7a18f470d1e3ef46958bef207e30fa695cd2b191e30ec82694ba9b2737cc8e354bb979a528c8c081731f5231a498d8a2f1fa2322c82a940725d63e947d692891ebe55e4231924502de386462c8f7520b652ec6fd8de51ee65554792928517160c8c8c14d2b991e36c261fd59b26ed41367318e6123ba3d4c94954a39b923e84ad54c3ba65205cc82a89211c1e31a4a578fa4a65337240b994071f524c6c944957908c63d0c93d89c915be46949948bc6aaab322c0b98c691f4a49149fd8765238d323e0b98c8f280f37247d4931b251255e42318f432bae4232647cbcd02e63ea4634931b25123d7c7069055124228bc6479407250a55546488c3b1b41501e6e481731f5231a498d92892af2118c7a18f470d1e3ef479a8e0d18a23e9493d9407062a0a4498e8bc7234955560b99289191e31a498d8e0d18a24154490927b145e55545e394a302e631a498d8a2f187655545e3817318d241349448c8f1c1a3144615931b20aa0274490816f1c323a0c96192bb187e4eec60892f723ea32ac8da89f31999528e8d289dd18764aeaacdccf319e2566aaaacbcd1b9205cc7d48c6918ce41349448c8f263655e42318f431e8e1a3c7de8f35252a3d7c792955516e23834628905512423af4a848fa12302528c5fc8f6d19e633c471489f51a5605cc634931b187628ba695d2c31822) (ReplayFast.packedGroup 6 0x2f365e68c871f5231a46488ee308c63d0c9448f5f1dda3e848c08f6710ce41b45709281065a389c74b836700c60574942909d1ee6171408895c2979b3c9c94b92931d7a2f1c61f8f251e3e3d9c433906d0e42027434f9273277e331495a8f9510022f348824d0b9dc6118c7a18f470d1e3ef47a99027252e3bb47d092931d7a34ac5b88bc3190e3d9c433906d0e42027434f9273277e331469290a7175237046858ee308c63d0c7b388671799342e832933c979b3a5c5e653bfa4862fbca03931b280245949078c1124913c966909027214e00343f98f95199e3ae2813c655204d2f3677184631e8643ac7b34e27a93e398c7338ee308c64a247d48f5f220a17d46b0946f07321c6caed8f731886389c97c506b825e41aaa4fce631cce3ea477184631e863d1c3478fbd25123a14a4f8bcd1b923a147318e671dc6118c7a18fa925123d7c20285ed1e4a35747a795db19ea1f4494b8f67277d527e5b88ca31a56460467a949f1d0a398c7338ee308c64a247d48f5f03ca2acc6218f731aba342aa4fcf670ed62d3c88288011f2a4bb468c95db27ad342e0ae95daabaf3724aeb54a79b92529a7e7cdc91f9d56966e495a49a1f37246874ff19b923fc2956cdc925594a2e6e4928aa72b37249ca55af9b9256baab0cdc92ac1540e6e49502a4f73724a81550f9b92543a9e7cdc9279d3a466e48cef1d214f0e6e493c29fa73f4c5e65285a50a2f327a3cdc91e8d46566e491949ffb37247fe51d99b924762933cdc924cd35166e48d44a31337248c44c439e4a2f32714cdc91c5142466e49090a3a337248e84fa19b923e8278fcdc91e3d3d3e77184630ed605747cf530f9b9234f46348c9108be321c77184631e863a9c9f38d75119a2b8404e869f248e368478f8ff11a1e46047939297187e2f345f78cf51cce3b8c23192891f523d7ca748f7302ba4c547928405261e37f492453159c6248dc04489f5225934f66348c911f4a16f469e9009262a027482a92bea62b2f346e48d611cce39f47d48c691922117c6438ee308c63d0c9448f5f1f4a16f428e88cd1d1e1b0c0da8ba1139a278c4338ea71eea4a1428a946f25ce1fcc41393151e9e0d9c54d8c42a62b4c5493d91210aba3d9c78f8e5d258d4c566e48ee308c63d0c7a3868f1f7a3cd494a94ab198a2dc48ef8dd7262a4e927a7cdc91dc6118c7a18f1f1e9e342c7b354e39e4e472c9bb4d3d88be321c36388cd013a415495f546f9ac24bd2a3cceed1e4e3c5aa05cc6928163e9283bc64320ed350e3e893d69fdf31a47d28f751c221e3495d8fef11994f8e6e48ee308c63d0c7a3868f1f7a3d4c9f19076a45348fc0354d8f9ac21c2c6c7505d979a3ea46348c911dc6118c9448f5f20ba380c7108e1f1ee63c945678d5d1fd141768fa910d16324bf2a22cde31786501c98d872115c2483c5f6905aa187231486153e39b923b8c2318f431e8e1a3c7de8f271ea63bb43218f671f4141de6558e0d257d4d3614c949499871624a9c4d298aba40ca696c78d201133268e59376a74b384c62492be9a3f415404e88cc9b7738dc6dd53e798d23e9439586a91fad4d8e6af8e6926c533d69448fa917164f5a6ddc7f31dfa4fde6748ced23ad47ee8fd8e0b18d24c6c01f84d3221a37ac70e90871fa136b66418e1f119a443493b809c97d337247998c4b1dc6118c7a18f470d1e3ef479a9243248e434ca0f8be9295d4fc66af8d9722ed56766e48ee308c63d0c7a3868f1f7a3cd494a937523be472aa19cf2726ed3cce6e48ee308c63d0c7a3868f1f7a3cd428d8491295d52ae6e4922f1dc6118c7a18f470d1e3ef479a8be2a6d74a247d494ad80624f5a7c6c64729f942f66e48ee308c63d0c7a3868f1f7a3cd494a9179198a2f8c9888d8599e636146ce4e95862a507aa5dcdc9179e3bdc94595d29dcf2d9c77f522f9b9233cc678922e9f23339c7c88ccaa81b32aca064ee3a5123b8aaaacddb05225092771cfa9263655e2ab2c00d2052332a61dd2931e2e3af48ee94bf198932be517816f29f34bec82d4dbf95362f8c99e8dbf26e94f6e4868959256134ae7a98d2b29cd342e6e48f4301e224443708d0b1fe23c7c793918126ee3f04a518cb982a2449a685c6e112220e4c0788d251dbe429c6858cdf0fe62ea48e98dc119d642ba9b6d29523be47746d7959b26d9523e5fd8c01295d3d269de933d2af23d243474d0b9a4a528c8938d0b1a1a523c8ac54a38ce2209c8149412a4f7074c2ab8c411e4e32849dc8f35277a4c147a18f8708c5323e6348fa4a60b37247f854139b924f3c34b853322ba345ca094c139d4e358c6b286cd0fa24f5c6348f631d66171460993589883155c9bb4c139b92399c6b28d610a2a499c9725359a6b22f3275aceb518ce36325f1d4311989310e73391210ae2209c7e392f51a32423a7a7cdc9190e3fc494b8c550a3a06d46878cc4a62333c479bcf372861328e6e48fa12a1257929ebd3d71799326664c8ca31fae3e92649d2c11b9232ec2988c931c324c4459d83750ade501c7a7928108c6321c08d8f43043627347a38c430d1e378c6fc8fbd23de3cd48da5311997614c470c8da31bde4c445f18bfd18252f8e4cf8c9b17c631044e6811a97c7321c8d98be3260a468c5e18f5523694c466e48def1926326ca038f4f08c6321c7a18f470d1e3ef479a8c1317ea302c8d291a30d3e)))) (q (q (ReplayFast.packedGroup 6 0x38647088c5924523fbc925853117e2483a828cee308c63d0c7a3900b2b5553ee21c8c551c2a4b5a9dfcc9908724a247d48f5f190e4424570809d277e49dc6218d371aba53ea884cc4f221153ee9448fa91ebe1ca494285231d2e326421c8e891dc6118c7a18f470d1e3ef46278d3d1c2a384470594fb1ea64a5c90a8eed1e063fc47d0940b20a246029dfcc89277d538e77184631e863fc468794e2a0a3118c7b9906b1c6206a48289376a7c73a2477184631e863d1c8ee950725264f8c805506b9cde270c97a51ef9dc6118c7a18f470d1e3ef479a91ee9a7b3ea46348c911cca3b8c2318f431e8e1a3c7de92891ebe3e942de8c8708be34f4835930f20121b1c466872115c2027434f927726524a1488592211f5231a464885bd1f4a4c3c804910b25123d7c9949285190e41ac69e8eb91f5231a464885bd1f4a4c3c80492891ebe4ca49428c8708be1b1c466809d24ee41548358d3d1dc6118c7a18f470d1e3ef479a927117f20d7c6d68ead221a310c74b8e031c4235747b989c3159e40bc7f8940b28aa4ba40e9890d25324dac6df5455a81628c4a2a502f9e4e4a5c9498fe726d63af481991caa4e331a464885bd1f4a4c3c8049329190e117c36388cd0e423b8c2318f431e8e1a3c7de8f35280e4c6c5fa920f15f20d7c9384eb9a3023e84a5d8f1f1e3a557ca058e511a4256bc0069013121a529a910cd3729f63d4c94b92931dda3fc475e8fa1281646047b38523277e2f1c7b98c43198a3584673871b1cde38dc6928bc525cd53ee6438c691922117c36388cd0d3e1c8477184631e863d1c65b94fb190e31a4648845f0d8e233434f924315c23b8c2318f4320ba3d9c7d0928b29763c74a058cbf198206dc9108b7117de502c7718463051a53a46628f73036a436c73789c31cf2404ca3787f2a4434c7c1fa8f95001a404c4869220a9f73c7c7f8900b1a1e3d9c7938f1d178e12642918e53198a541c7b986e1127e53ec4aa81a91f2a3ae40db9022a0bb502c7d48ee308c63d0c7a3868f1f7a3cd49448f5f0932148c7b98e6f13864efc6218d5d25ea1fcc80991ef953624349ba53bf9c3e079497c4bc790ce2f1c9218beb201a4dbc2f693be996f46047c28fa119464a2ca5d8f1f1e3a2f0c2f693bf036e502c72c8cc5258e0a340068f95263d442e643845f0d8e233404e927723f61c82938ce8918d232443638c87119a027493b927524e24a04756910d20d247247108489184630748b19146a653321c6348c9108be16f47d2930f20121b1c46687211dc6118c7a18f470d1e3ef479a940726364ca43618c69192216f47d2930f20121b1c643845f119a027493b922925020cb4570872120d634f477184631e863d1c3478fbd18ba2fc458e910b1e4e3d4c7768ff11f42348472c9181196e47bc73c835f1a6e0d4439490c71ece3a049b5905d0fe640ba885cb1d17e22fe462e86c3190e117c36388cd013a49dc3909209240a2b849498fe71d7a566c5df8ddb288a47bc1af8d3706a21ca43e490c70c762cfc8f6910b113642fc968532997ea483c57c871706be431a65bd069182232dc86e52299bf60d7c886530f9f5231a46488c8720d6117c77184631e863d1c9448f5f261e48a475393e7053223347f8900b1a1e4a14390923f1e4e541c5e38c3f1bae2fbc8cf93291e2d48a669e8c691922321c835935f261e399c77184631e863d1c3478fbd1e6a4a548bc9407245234f46348c91190e41ac9af930f1cce350c770908308be321c9448fa91ebe31a4a03931b1d2e1574684928523021b0c76694db1f42328c390950717862f4c80e95c321fd420e71391049dc3350c7338c871f5231a464892891ebe3b847308e27220a1574684928523021b0c7668fa119462b84a838bef1bae47b2770cd431cce31a46488ee308c63d0c94b8eed1fe23e8472e91811dc23574684870b2bb53b867d4928927ad48a690a8cf5278644148838e9711b2428c5b88ca3291e46047b394fd213a219c2c3906d245243ba8cfd40726360464ae150a39cce33d49e191051d2e31a464890a3233e31a46488c871dc6118c7a18f6710ce17b4836809d24e643aa8cfcf1f1a42333c7ca800d20264acc68094a6a147321c77184631e8652ec7b388670bda41b404e927321d54f0e67a8c6919223b8c2318f432786428c8cf94bb0bda3d9a8cfcc8718d2324477184631e862fbc85194bb1ece56744338dd7233d4f0e0038fc71002496c7ca85f5190e3ea477184631e863d1c3478fbd1e6a4a247af8b7119464db49e18eb91ece3c9c4338ff120da3484809809d254639e493892731c5a41249639284a14720047ca85f519ea399c77184631e86333c68c8d211a464bd478f8ff11a1e331474c8f671e4e3e6485194e6a42b321c77184631e863d1c3478fbd1a563d4c94b8b7125263bb45f791dd1f42375c7b388670bda467e836923f233d4d7e77184631e8639747308ff1252d570e04d920e9c4f350c7d492890bea4d8c9eb4bcd8bea350c9448fa926c64f5a684cc871dc6118c9448fa91ebe3a5c2ae865f0f4e4a147b9909d0b8a1b0c766855b02224a046844d43a5123ea46a1530f9f5231a46488c8720d634f477184631e864a24987949f179a33d494b8ff11a86342a5e6cd3d261e527c7318e6718d23244643906b1dc6118c7a18bcd1cc6399c3b591050bea363c7d4928927ad) (q (ReplayFast.packedGroup 6 0x3c847b38b451cc239f47f9869f248e4eec8f491eb189631a47a3868f1f7a3cd47d28ca11fae47f46348fa519423f5ca5d91811dc6118c7a18f470d1e3ef479a948f19ea39f49a893bb1d724a54a03931b0dc6136c8f98f73213e20549668daea3fb47c46f98dfd23fa36f474089dd236a2b7caae913b26ed52ae757930f1c1e52ac9b64fef8c764b02a8accf51cc24d44a55d30d1002001c7ca92b529553fce7f990cd190e312c7d48c691dc6118c7a18f470d1e3ef47d285bd2a2a3264097845f1fde233408d90091d3e012474781b526a2399c9d08f53252e4a4c7768ebd1f4233148c08f6718823f042ae93771972372479c8d6529463d22a8acfa918d23e947d68ff3219a321c6258ee308c63d0c9448f5f0b7a545474f80490f1a40246338b671886046c7348e8f036a444c7308fa71ece3e84a5d928b1dda3314793828d1882348cae84f219e423e9a761ccab28ef383402492d69fff501c6348ee308c63d0c7a3868f1f7a3cd494a917916e2523ca7e8c4b1f4a2fac0da8f330c8e3ffc64394769fff20848694f219dc6118c6348fa50b7a380c7358e671ee63abc26d91f0a7433b8c2318f431cc23e9c7b38f851f4252ec9458fc11dda33141998f27051a310469193a122b13e9e73093510aba2f348825113a6a23b8c2318f431e8e1a3c7de8f53252e34ac9498eed1d7a3e8466291811ece1a5c6208fc10aba050c50391131f4e449aa8acc8718962d9c4664eb9989631a47d28ae1190e3dd475c8e9f16ce233275cc56f18d23e947ba8ae11fe63ae46259515181a427c4ee941f0a364aec73c8e0d1dc6118c7a18f470d1e3ef479a8f211ffe4cf45f18d23169e4ad476195129fff3b8c2318f431ece529a790cee308c63d0c7a3868f1f7a3c82a8ac56f1f5231a47d28f7515c23fcc86695151dc6118c7a18f470d1e3ef479a8eb925123d7c98e8f17295e3c9c7768fa123023d9c7e08fff15c23fcc77184631e8631a475c8f171e4e3bb47d08f671e8e1a3c7de8f35295e3e947ba90cd23023f04a8a81910ed6468a7ffd39d27da3d64942869b0aba33148d18fff16e14d466348fa506460a647eb530d86ce4a247d491051cd24f5a8d1d2891f522f249eb551598d23b8c2318f431e8e1a3c7de8f351d722fd43298b6d0ade312c70c8fa5280e4c6c2de90092a2a451470895b327764b0c4ee8c91236a302c8d391a31d5e378c5f7930d191638749a892411bfe1d9431d8dd70436432483153e39dc6118c7a183670aba4f8c7b3950ea28b31a47d285bd20125454a464eb998d23e947ba8ae10ade312c6558fa918d23b8c2318f431e8e1a3c7de8f3525123d7c7d285bd2776327c942905d15be124475c92bb1b423a046488fad1d5e451475c8c11182a124456f8bfb189638646348ee308c63d0c7a3868f1f7a3cd47d285bd2aba402470e9351261249346f18c2b16e24db49e790bd1a562ecc691893f2a3945169bb8be326ea4804804832306ce451477184631e863d1c3478e7d19ea3cba8a2cf0f20fd55762a68c11182a124456f8ee308c63d0c7a3868f2aba3c9c7768f031f42451472b8cf5230204e41918c8b1dc6118c7a18f470d1e3ef479a9227220e40847018e6b06ce15747808f7326da3d9c0f78ac72441557673c929327663af41b38cc523961624aae5145864615342488adf1cf23a0c77184631e863d1c3478fbd1e6a4a5409c91451e4e3d4c7768fa11a123b8c2318f4306ce24e491790bd20ee3d9c6a18cc324524082684d3e323be3d9c662855d01e2528c89351459cf24a4c9d98ebd06ce24e4662955d239548beaae922f279e15c40d49145224e0de485751458f3e4512aaec5332aba419275ccc11182a124456f8e7917f23b8c2318f431e8e1a3c6348fa50b7a37cc7008e111c1a402475c85bd18d23e9470890091c1a38042488adf1cf2312c77184631e863d1c3478fbd1e6a32447338299190e43347f9845f119a046c74f8e8f28be32247938eed1f4246047b38fc11a120544882910b224d3ae67eb8eaf19163c040f78ac722764a4c7f393b31d7a15341b38cc5239614cc832933b0b12299c94b922316de3c0a89dc3231dc6118c7a18f470d1e3ef479a8f271ea63bb47818cf51f4204e489d88011f2a489c5f192b526e944ee8c08ee308c63d0c7a3868f1f7a3cd488390211cd60d9c2ae8f7326da48847b3522796de33c46798801000e38a491381b7227548861f48c94a27710f489d510ba4d628aa644c5bd18d23e9470890091c024a4c9d98ebd06ce33148e5910520ca48a679e800699673d4c659505d989631a47d285bd25864b049b2812f19223aba64fcc6926362c741488c9e9fe731a47d28867168a3dd4773527f968a0614877527d968a49f487750d9968a321c0c28c691f4a16f4a7d802701b232447578e1d0f9a3ab4519882d24fa47c446790d8a50710e42de8c691f4a53ec6488eaf191617b4941927f24fa2fbc7f985ed08724a0493e90d70b7a31a47d294fb19223abc654843918f23bfa7f9c5991fe61a2c86b50c58f9a4312a7dd4fb1a6e219c51992811f6953ee43386c708720d7c7da809d0d3e49dc83494fb16e22fbc2f69248a9f7219c7da809d24ee4154a0393bf0e424bec34f8ae1074e4a247d48f5f0e524a143638c87193210e477184631e863d1c3478fbd1e6a4c6ca4794bb230253ec695905d29c6) (ReplayFast.packedGroup 6 0x4c6c61491f31822560c04d8bf118ba319c3618c8718d246b48fb8ecd25021c848ff91f9189e117c76d869f0b7a3e9475791e723ca3fcc6188c7f218631cc63e920518fa48248b88ee308c63d0c7a3868f1f7a3cd494a9179280e23145a390c729fa18ec85f889b249148167b8859925b2481465e83bf17b24b4a902c32d240a478c87c91bb150a1f244e992d1177e4b3a861d40722e24c6c61491f301361b0c6438c69235a47dc76692810e424824627845f1db61a7c2de8fa51d5e47947f990c31ee22314873863b23920d7c36d8c711a7a57748a950c38b7a31a47d291ad1d5e4c6c8fb940722e230a48f9809b18fe30c43618c871d9a1c84904845f2186321c36191e7280e45c498d8c2923e62fc42cc8c112b06026c73c8c5d18ce31a48d691f71d9a1c848ff91f9189e117c76d92810d3e16f47d28eaf1fe648446278ff306be1b6c6388d3d2a1a454a908d21100921e348048f4d23762efc65e92d3077d34b6a22924b185637bc7a68d2d265152e6a5c90b121ba37c46ed88c526523dc45a292cf0b3131fe3618c871d9a027493b92810d3e117c6278ff30bae31fc01f8c75167e34f48e4915306a234da8ddc32d21f2431c19892f7237649341f8913498531b0c643931b18d246b48fb8ecd25020cb439091f908be313c57c8717239231fc61451ada35a1b0c6438c4f23e22d9c08d9281065a1c848fc869f1bfa45c477184631e863d1c3478fbd1e6a4a548bc940721be482c5f785ed2491482ea7e842b1851437e3618c87189e47c45b3811b25020cb486f809d24ea1c8490591f918d24c6ca6d91e91c4a374470e8dfd1be645c46148c7f1902458c8cf8c17183a45328d6cc4f190e47c46f98e2326361b0c6348b671db646b43618c87189e47c47118b6702364a04196923f25123ea47af8c430b7a31a47d28e1d201238947018dfd19423f5c7f991711dc6118ca03931b1d3e01245a2935f1e9e47cc6af90df1d2e35dc40085f5228a4a6a8d6cdcd02364a04196923f0d3e16f47d28e1d201238947018dfd19423fcc8b88ee308c63d0ca0391f317e246b473c809b2b063d3474a940722e24c6c8f98bf10bda492274acf4f184f350c67a8f67252e3e847764f4d9dc6118c7a18f470d1e3ef479a8b7126da538c69590bd27ce33d48098ebf256945367a6914ca2c7437c86e85131846458c8a64c29983243746148c27077d306660c8c1b077d37362eb903c9d73357c91b929b1ee61c2c7c250dfa1be307487c4f4fa6be4a247d48f5f188631a47d28fd723ca45c47718463280e4c6c5f891ad1cf2026cac18f4f1ee23ae42318e9721f226f46e687a714be4e4275ccd77100248dc7b98bcd1f093d3e9448fa91ebe310c8f391e31dc6118c7a18f470d1e3ef479a92950b32357c74292cf253600344008d771e9e541c8ef900b198a4f9c9fd4dcd9b9a427432f8f84a7f7349483c4d77a20a35dc8984ff398d23e946258ff327f63ae41ba928116ce39d275ccc691f4a3fcc9fd8eb922e2501c98d8e95193e47ca8a2d36301124e427f9d2891f523d7c9428c691f4a3dd47f9559da3d247ac771846318d23e942de8e6b1cce3dcc75780111bbe3252a8acee308c63d0c7a3868f1f7a34aca8a959ca907328c8c08ee308c63d0c7a3868f1f7a3cd474b8367102a4db47b98dd9290545c677184631e863d1c3478fbd1e6a2fec5fa4bf7a3d247ac7e485c117ee45c27f9ceb9189631a477184631e863d1c3478fbd1e6a3e94a03931b0b7a321c7f9869f2502491c8a28c4b19563b8c2318f431e8e1a3c7de8fff28ee3ffc7f9869f248e321c75c8c4b1c323b8c2318f431e8e1a3c7de8de317de416c82e8c4b19563834024956f257541766958f5320ba4a4c5fc8daaa0bb3fcc34f924717864174a038eb9263647cc56f8ddb1896378c6438e1917de416c7ff87211f5231a49dd92fd19563a0c77184631e863d1c34792891ebe3e948fa940717864c6c8f98c151bb62fbc9a88c8718d23b8c2318f431e8e1a3c7de8fa50b7a37cc70691f11ea63abc9d9949f249147d695d8da123ea3a0459f8fad23ee380c711955d188649ec83f93e32b6240f2a3bcb7128ee34aa8a2d009228a56cc4ee91f71c3a47143718bf523e5417675c9407263641727ffcff30d3e491c75c940726363ffc5b88bc320ba3fcc34f8fff16e23fbc6f18bc319ea398473e92472776321c75c940726363ccc6608cbf19ea39849a88c0d213e517c9868cfb000d517e77184631e863d1c3478fbd1e6a4dd2799d1f31bb63ccc6348ee308c63d0c7a3868f1f7a3cd494a8b711786501c98d91f315be4ea460a8cf51cc239f49a88fa50b7a37cc8f88eaf1cce517c6448f271e0606dc9528f2110053cce56f93510e4231a434f924727764bf475c8c4b1c323b8c2318f431e8e1a3c7de8f351f4a4c6c95d8da123ea3a047d691f71c065574a2f505da83e41748f94f218a2a51ba7f7cc4b1d72378c6438e1917de416c5e19407263606d47f784910a3647ca7f7d2472486312c7f790d29fff3fcc34f9247190e3ae46258e191ffe378c5f7905b1e4206d47998fef17d13c865f794bb230233d477184631e863c847b385ed2a2a56746eb92489fff52ec8c08cf51cc24d446438eb9189631a477184631e863d1c3478fbd1e6a3e942de8fff1e423d9c5a294ab29763b8c2318f431d72321c8c08cf51ffe))) (q (q (ReplayFast.packedGroup 6 0x398c9af950700924e945b38d1ea1b33d9c4338b451dce027482a8bcb26be4a5c67a9107220a279474b909d030a16f46348fa521b2402493e886d157a2d146438ee308c63d0c7a3868f1f7a3cd4a03931b24fe254403583a9240e48fc8f3861d27ba3bfc61c8c59189e0e9c63b87ad237a3dc45fa935f1dc6118c7a18f470d1e3ef479a929522f2501c2f68ab316e23744a478d2b29c645d4a7e8cf527ce1fc481f8f2526d92fd62cc86e309b62fd48d28dd122e6308c8ba4e279e3e3b8c2318f4323d32d148f4549fa61e3ea46348c9108be3fcca718b711e3e4604ace92891ebe46b494293511db6313c6438ee308c63d0c7a088cd0e42027434f90551f463d9c2ae8d4322093d069a88ee308c63d0c74f8b451e824412987cc4f1fe638049af8049261d3b6e9448fa91ebe46b49428ff31dc6118c7a18c691f4a16f47538edb19321b1c8048e67293e3a7c0248b4526be53a478f8f670aba389c882549f8b7a3ea46348fa51db61b1c8048cb119323a9c9448f5f235a4a146278c87293e3a24433851d0e42027434f905524e63e8cac5930d2bba4852a4fcedb1932313c69e85bd1f5231a47d286c720123a9c9448f5f235a4a147f98ee308c63d0c7038f9f286647a478f54e99fe64d7c7338ee308c63d0ca1991050aba4e447b394e91945485664c8c4f242a527c685530d90ce3a246278d3d1c02399c7f98ee308c63d0c7a3868f1f7a3cd467a930d220a428c40a8ca326da4604a3f8f72ab173a2464c8c4f1a7a38047f9958b1cee532c9e192149f473a246278d3d1c023fcc77184631e86538c7f88d0f16e22f1caee8cc5252e428c67a92b51f464c328f4cbcd1ecd3e7e6138c99189e34f47008e671fe63b8c2318f43261a44142ae8f67242a428c65154339dc6118c7a180070bea3f1c68c908f121a529c7138f669c0f38047538ee308c63d0c7d492891c0e384ca198f671f42328ca5d8f1f1e3a541c8f7879106ce4f5c6ae8f9f03521454a4a4f9f97de37c47008ee308c644947188f9f23d950ce7338ea71dc6118c7a18f471826157488280071e7a562ca71900b1e3a541c3c88191215e3b8c2318f4323de283c7f89432ab17001c7e385f523de41e468ccd192b153b6e76d931b1f5231a48fb92891ebe46b49428ff318ce310c8f480491fe64a247d48f5f235a4a146348fa5263647dc76d8c67188647a42de87cd201239a47538ee308c63d0c6af8f911ece15746a1870b2bb640cca414f91a5123ea47af8c671886357c71b8b67235a4a146278c871fe652ec78f928b1a4e2f2c82a809d0a3a3a3c0da8cc51a4a074c7c854839cba538a8f4c5bd18d23e943e690091d4e4d7c61391e91d0a39a477184631e86357c75c95db00221574a4151e98b7a31a47d287cd2012309c75391e923d63b8c2318f431e8e1a3c7de8f351d7232546ef8dd916e2328c9b68d2b1ece0d9c5a794f6a9073d9c65154f794623eda7d3cc271dc6118c7a18f470d1e3ef45f78b71194634ac7d38f669d734e448294c279dc6118c7a18c26a723157440a9390a0a739a475c90529db716f47d48c691f4a4c6c8fb87cd201232a475392891ebe46b494291e723ca47ac6278c871fe6501c4338b451db60794a7b4edb98862d9c80f809d20aa49cc76d8c4f16ce407c04e9055168a219c8d68c872906175c8f15483a4e638042de8fa918d23e9480492891ebe4a148f391e523d63b8c2318f431e8e1a3c7de8c67188639a46af95152906501c2cc8f710d16435a76dcdcd26be54546af90d10b323dc434590d6a1cf032487350d19cd23b8c2318f431e8e1a3c7de94839d0a17b45b894831a5633d4aed5515a2e23b8c2318f431e8e1a3c7de8f35252a45e4a03931b17e22fbc5f591f316e253f4a8a81df069e24d421590d0a35b31a498d91ad0b8a10748fb51ad8d86313c643917118d23e94a03931b0b7a46b43b28b1d1d5e47dc8f98ecd08be2be438b869f25023b6c8e4832d18522d1469e8fdd29f63fcc36d95dd22a530a662786c3235a4c6c634876523ee501c8b88b1d23e6117c6438ecd0e2e4a0457c91c9065a16f47d28eaf185204648809329280e45c498d8b1d23e604643618c690eca47dc6438ecd0e42027c34f8ee308c63d0c7a3868f1f7a3cd494a91791be21e2ca6a834f29fa233c924532998e24ca2614cc4f0d86501c8b8931b235a2c748f98c8718d21d948fb8ecd0d3e490c22f809f185245c4a03931b2b064f7a614c71725022be48e48ea3065a30342de8fa51d5e156c7f98ee308c63d0c7a3868f1f7a3cd494a8c2923023d9c7b98e6f26aa538c6d78e5b143244c469e94b90b7a31a47d291ad0eca3abc98d91f70d86321c766855b1dc6118c7b98ff329c6027493b887b1a5a4f9c7ce4d2d9a6e4022a5cd10115fe40249f38f9c9853501c8b8931b163a47cc60694a6a3c72d1462792d89fbb04645739100a26331a47d285bd1d3e1e348048e2722614d5677184631e863d1c3478fbd1e6a2f8c77184631e863d1c9aa8697198232fc77184631e863d1c3478fbd1e6a4a546d791d31cb60b440d48fdca6ab402c9aa51ad8d86321c98d8c69235a47dc7669281065a1a7c2de8fa51d5e479c8f291e3189e45c4a038c67185247cc5f894b9280e45c498d8c2923e62fc462e86c3190e31a48d691f71d9a1a7c2de8fa51d5e313c7f98e790136560c696940722e2) (ReplayFast.packedGroup 6 0x479e80491e718d23e947eb91ad16da05bc6278ff326a242a46518ee308c63d0c8548f671a8615749a88fa9235a05bc6278ff32512562c6a192891f5201249af93d71cd23d049b185f4ab17562c7d48d43251217d49b193d6ab174f5c73491051c0237349af4ca39f423c7c72e8ca31752562c02493a52b1247bca838f1d06ce29b471d94a6ab173974613958a99473e847768f2719462fbc9458ffb258e3f9c66281b51df1479e94286c316ce40c2854d1ad15c2313c6438867168a2d9c28e4ec19f4252ec78f928b2a0e331469292c71d8242a2acece6927ad3b6e8d68ae1189e321c5b388ccab173e84ac551ad990e3ea463492891ebe3e942de91ad250a3b6cace91e71d3e01245a2878d20124e44a0594e8a7233abca298fa925124e449eb51e79db6313c6438c692636479c8fb845f119a027482a8bcb1d1216f47d48c691f4a479c757931b23ee451c80492891ebe46b4942959d28163e7aac5d4bb2abe34846678f95001a3feca53545389b6514a7cfd4331f3d3a2676d8c87189e4c6c7d48c6923ce47dc22f88cd013a49cc82a85bd1f4a3abc8a3900925123d7c8d692852b3a502c744958b261a2f2c90a51e7ab3a16f47d48c691f4a451c8048e5d25123d7c8d6928528163b6c8f391e523d6313c64394071a7a37cc7128cad1c46310c5b388cd013a41549398dcd2722219ca8a8d5f21a216647b8868b21ad34f676d8c8723e234f446792f89a7b321c76d91f11a7a501c8b8931b0dc647cc7d492891ebe310c10d8eb9119e4a247d48f5f235a4a142de8c691f4a451c804809d20aa478ca8a8b670d3e490c39091f92b3a39746278c19013a49cc64090d6983330646068d5f23f6436260ccc0d28163b8c2318f431e8e1a3c7de8f35258e30649f08be29d7316f47d48c691f4a451c80492891ebe310c6438edb23e2136cace8e5d235a4a14a058ee308c63d0c75c8d43184e3d9c7c853919cba502c77184632722309c82951fb801a3e547348e5d1a4e33d46908ccf1b75436677184631e863d1c347933ca3c7175c8f14d3d9db6313c6438b671199451e76d8c8726ce4a247d48f5f235a4a14ace940b1a4e3b6c6278c871fe63b8c2318c691f4a16f48a392891f523d7c8d692852b3a502c6278ff318d23b8c2318f431e8e1a3c7de8fa5263616f474c8d3d1d321c848fc8c4f22e231a477184631e863d1c3478fbd1e6a4a548bc8fa5280e4c6c65084db0dc63f5c8f990d923f6027493b92891f523d7c8d692852b3a502c76d8c4f1fe63b8c2318e011c2e382c8f792091d2e3ab4a4b8d212026003465b8f73053a036484e54979dc6118c7a18f470d1e3ef47a9955f25263e84a4b91dca3f747ec6f18c3129fa10ac1a78b67170947ee76d90d918d23e946508fd70dc6136c70e8e1b1d32027493b87212b3a46b489b91fb1d2e501c8b8931b23e6303404e92891f523d7c9428ee308c63d0c7a3868f25ee37fc6338de118864efc7768f031f4229b472891811ee63fdc99e53bf9e4e539a69eceaf23ee34f49df8df31c02385c70a8e0b23de2fdc74c940b190e3b8c23192891f523d7c6909013001a1fcc65b8e9b25ea41ac7368f7318860c2c97c4bf79a563d4c94b92931dda3c0c8ee8fa10f223d9ca9c89111e7a15c45189120a28f439c7578d3d1be638046f88e171c16451c8f78d21202600343f98cb71d3641ac7b98bf7175e00446218b7123ad451ea058c691dc6118c7a18f470d1e3ef498d8df31c02385c70a8e0b23e247bc6958f53252e47dc9498eed1e064efc8ee8fa10f223d9ca9c83ad1d9e4aac35d933ca3af39b46dd50e79c3a47c274dd2891f5235749eb5209ab3a4a247d48f5f235a4a148f78c0d1dc6118c7a18f470d1e4cf4390920925123ea47af91ad250a5674a058c4f1fe63b8c2318d21202600347678a2b2252448474d8a07048e3a3c5b38cb7213a3f041c590e6996f1a7c3909289230232dcad794ba9fef365c71b8d271a423fdc00687f31f2a3b1c8eb912d19da352c6a68ccf1df9436604e90552155567676d91ad189e321c7f98ee308c63d0c6348fa50b7a3fc4ace90090f1a43648a385bd18d23e94ace90090f1a3fcc77184631e863d1c8058edb189e321c68f8e011ca634f478e8eaf1c3a47c47d18721013a49dc8fd4d1f9fe63c7c77184631e8643647b385bd1f5231a47d2959d20121e347f88f272526538c7a3900b1db64a247af91ad250a313c6438d1f26d6164470b8e0b2a0e3c743c881b7254a3e544aa91e89a3f34f47578e1d23e21b8c6d55147a52e385469e8eaf1c3a47c426d8fa3013a415493a9277274a443489b8745228d3e8e6278c87043618728f4cfd526ed527e0db92a4a1b316f46348fa52b3a40247f98ee308c63d0c7f88f2725263b6c643931b29f647dc70e91f10dc636aaacecff31e3e4604a718b711dc6118c7a18f4720163ea46348ff11db64a247af91ad250a3e949a8959d21b23fcc78f8ee308c63d0ca4f91e9293e3ea46348c9108be4a247af91ad250a4d447f98ee308c63d0c78f8edb189e321c4668721013a1a7c82a8fa3179a3d9a86ccfd721b23fcc77184631e863c7c76d8d1f1fe6389c4008f9529c63b8c2318f431a1e3fc462788671dce1c8404e869f178e41546628bcb26be4a5c67a919a9a3f2f347b350d9a1b24a247d48f5f235a4a1476d8c4f190e3fcc2ae8d431aee)) (q (ReplayFast.packedGroup 6 0x354c6a8921ea7f70b449fd4f5d9a8e36ea76fc5771dbd4ba65f582b120194086319832320413e5e3c88a4f036e3e5c98f51939c6a3494693931f2032200c76b8a5525e2464a84fd1ad1676427a7c3d22b1f0e4f2c7da8eb2a1ef3c9c8d681731f7a43da654d1ad1676312c7078adf235232a4961526b9cae04e48835333a35a05cc62493529e0f33cc6788e2899c7338c66f91d4a74b3d0c23193a518ce3c1c64793331cba506475a8e691a4e357c9358f4308c6319c75a8d5f274a3c1c6479333121a2a6c72e94191cd2349c71b8ee3133e41b428a88270bea4b949748f5d25ce420488292591f360cec74f8d4b1b66393c674929d231e3cec6728cdf1e820adc4858c87188a389a935d42d048e2794840880103e249ac931930b14564f1494d8e9f0fa2520464381d31cf231b47a184631dc6267c62284eb216e3a8495b901f0a3a4f4484881b51ed61a3c6628e2f27d23bbaa40d52b089a065c8b653339cba506475a8e692666520499994190fe63b3c68c8a2b285a091ca775481a5565204a168d19123e209c2fa94ef2102193419d92aea903091c4f2948129dd4cce72e94191d6a39a483c87f317523d14840910513ca351c836942c991f319c75a8d3b18d24ccc6474f079e86118c6338eb5274a3c1c9a3942d048e126c8948f4308c6319c9a38f071d4a3ad469d93a5191e185c7b58f6f1536243496a8c129edf185c6338eb5285a126c1238ea51a763b8c0b994ef0ae2209c1338fc7239e3dbc8098e9118262ffc6028ec1277a52bc11f911ca25344a44868a9b1e86118c6338eb51abe1c2c5188fb90ce215c441392591d8e4e2c7b58d9719de33ec6728cdf121544a68948571104e11b47e390131abe1c2c518942709364f6c4ac93cf2a8e345c43091cca84f321c3c68ee302e63b044cf9377277a369ca4392010f9a086ca138f50a7173a946338eb51a76323c60992d59d4a2ffc6028db7251a0c846d753479e0e4e949a38f4308c63c1c32684471b0e167c6338eb51aba39b46b18ee3133e1454836870b14624b942e8882725364b5474f803103a6278c3d68c870a3a316c9c58be2a68f14542cf8f4308c6319c75a8d5d1cda4bd44138a3122d93c1e7838c67274a3d0c2318ee302e64d1c7b593370b3e3d0c2318c671d6a357473693471d4a349c71b8c6d274a145483692e525d24b9c41388571fe62f1466f8b53032e4a6c7dc91211a062a6c67d8e3319da393c72c915ea66f50b46d3824709364cdc72d8a9b1f3e3484a7785711f8e3fec9de8ec19d823d5299bcbff1d4a323c6db85230642424499b939ca25f32fc660918a9fe7167c7a1846318ce3ad46ae906d10ae209c736851525ca3a9463693a51dc6267c6228d2122be1e34643929b278a111c6c387ad13c614729a3cea51e86118c6338eb51c6e31b49d28d97268e3c1c9d28f4308c6358c1238da70f1a126c7528f4308c6319c75a8c6d1dc6267c30b8ff3188a3484643912f0ce2389c8b64ff398ce3ad40448d5f0936365c6938ff30fe63b3c7638a2b19de53bc77e890d197e474a9a3d42d1aba167c4e192e720d64b9497488571f36022491b934719de390c7a08d2122bd3d067e38d27178a41e466f890d19f5389e9e88e8f1b0e1eb428e512fa4c2457c91b4ff389363b8c4cf93db277a3cd47de868f21223d546278b67203d3c1e6938f4308c6319c75a8e371a7631a49d28ee307ee267c64b8ca11c3a55e4a169471048e3c1ca448ee29e0f3dac6cb8c850f9a521c3c6821b01123bfc30e90c51d4231dc6228d87221a257c9e88e010ce215c47838f571f8e3fcc9ed8cfa99df33bc674912e9f3f2a6c8538ecf145653ba9d2cf4308c6323c7718e970742253414e8f6b1b6e319c75a8c691a7655e46c494891ed63d0c2318e97191e36dc69d922b27963762760d0ab1e713aae708802d1d552f366338eb49bb3319c77183f7285a31a46508c8f1b6e55e47c38d891a6e3aca6dbcdb71bbe37649e64c1398d23b8cabc8da7291236227f9cce519c23c62836ce6d0a2a4bd29d0cc671d692efe5df92931d7a30fa668cb7119e633c466854f198aa190c4cf817329e14c3e9498c412419506614c8323285936362dd85c51dfd50b675a8c8f1a7631a476a95791b4e50b47b14eb598d23ad46c68fa527ae325c64d8d651ad250627d3c7d11d6a31a47d293d71aca35a46338ed51b1946be8d68b3b235d479e77184631e863d1c34793111f7a3cd47ca8ccf1c5233cca1851ed9bae2fbc2f691eca9b302249f84c8b991653628d6cc691f4a16f464391ad15c2479c6488fa71f5231a48f38c9108be46b45708c4f190e3b8c2318f4325123d7c733930f274241b446686c310ce3a9c9428ff31ece304c2ae8bcd22093fce9448fa91ebe31a48f38c91190e46b457093a120da1b0c942845f189e23347538867036a3a3c987816f1fe63c7c76093a51f3d3e9e804878d22114e868f3930f1cce3ea46348c91235a2db46278ff325123d7c74f8049168a4e8475385c5082a4a147d38e271e823e84a5d8f1f2516557c6908ccf1f2a00349639013198a39e486d53a1968a012474f91e7261e399c7d48c691922117c8d68ae1189e321c9448f5f219a046c73a8e8f036a4a147138f411f424e84aaf4e27a6a22d148f38ff32866389a8f3d1ad15c2313c7d48c6925123d7c7d285bd1d5e479c3e6878d1db5) (ReplayFast.packedGroup 6 0x3d0c7a3868f1f7a46b49448f5f241a34746af8a551886079471190d5238a1d94942903f206d483671a8d2725f6003462d8c451dc6118c7a18f470d1e3ef48d6903f29c24a4c673920ca4873fc478d5037a52642049878ebd199633127e8cc451dc6118c7a18f470d1e3ef48d690052566340481f9376a5f7219c5a28c871dc6118c7a18f470d1e3ef48d69407263618743908ae125f63f447d48c87168a219c30e90370d3e490c570924919163b8c2318f431e8e1a3c7de92891ebe16f464c94fb1ac240249af904d23da467c5b892851a56538c28a92e51a4233d4a4a91e70fe63964a059013258e39e48a08cc4a09b16f4a7d90091f52321c5a288670c3a40dc8d68c991dc6118c7a18f470d1e3ef49448f5f209a16f4a7d9009190e2d14433861d280e46b439092fb15c23b8c2318f431e8e1a3c7de929d19ea34ac7a98b71248e3174a73529d8b7a53ec8048c87168a219c30e929d1cba46b464c8d6125020cb4a03872125f61a7c645917126364fe42de94fb20123ea46438b4510ce187494e8e5d1932399c8d68d61280e1c8497d928115c2492464592891ebe45c498d8e792b063d342f692471bee317497c91a518861c5c60d83a723923a8c88388010bea520494d53f9a7f2483c62e8bf1163a42c46fc924aa09b4a148268cf51b613f467e88e1b248e2dc481f9080a06f02749399055280e46b439092fb15c2219c5a28c871dc6118c7a18f470d1e3ef479a929522f245c4615903729fa4b5c6f692d920b62f7439190d6a33f4a04196872122e2501c98d8ae7233e026c6ea519fa33e4e3c8d253f99cce1c5c9c790dd1d2e3a649fc5247990e378c5f7905aa4933ea44338b45190e3b8c2318f431e8e1a3c7de92891ebe46b498d85bd1d06386462c861d0e422b8434f92812492491ca7c91bd190e2d144338c590c3a1a7c923809d24ee1c8490191ad263653ec708948d1fa24aec9658e1d09a644328ded00919ea46f49239407235a4bec62c8e19190e45c498d8def190e2fc4371924b1bf647c26f7d1a5257637cc6f79386a37b3abc8de8c9327ba3b8c2318f431e8e1a3c7de8f3523da27246d953dda53a41349425387a70e47c2645cfa910ce2d1464392891ebe45c4a03931b0b7a3a9c645928526a24024a7d8c911d5e4f7462c8e110c3a2b8434f928121ce491c37192bb23494f76771846325123ea47af8c8b250a502c7a18ff1235a3c6a645cea710ce2d146438ee308c63d0c2de8c8b193253ec7328d6120124f9c94e93dd0c3a4fac6178c37188a3164a7c8d0f29c638d467a8cc526f2339c9714c8b9d4e219c5a28c871dc6118c7a18f470d1e3ef479a929522f246b48b894070b7a32447578e1b0eca322c9f38e91168a321c62a93dd15c202748f890551be64afa748ce91188a187481f8f1b0e421a7c9408bbf1fe24bec923832d29fa505ca224e9199161d9470d8fa910ce321c77184631e863d1c8d692891ebe501c748872115c21a7c94092fb28a647c4923832d1be637ec7118c43187e45c4a03931b1b36505c9074c3f9abe402c6438ee308c65424776955f1e4e420461f953b17de022482d8f7318b24fa2748c867168a321c77184631e863d1c8d6861d18b2402cad5529d9dc6118c7a191ad22e2501c98d87210d3e491c94e8b1d241e3a448d68c59062a324a748cff11e354a7677184631e8646b494e8c591fe23c6a94ed281065a1a7c92388671dc6118c7a18f470d1e3ef479a91ad253a501c8d6872125f62b846438ee308c63d0c6f18bef20b638647f88f1aa53b2dc4a718c93282e0a44a57524998aa40dc5b88ec329c540de04e90550d3e2fbc2f690371be24922a7cc867168a321c77184631e863d1c3478fbd235a501c695929716e23fc46f18bef18b2187439094f915c1322e4338b450b7a40243948c8b105a2b8494e8eac99f7330465f8fc7214e195467d557da35a187c5d08bef1bc6501c0b7957d195d304e72e86a920f14b567af8eff133e3ea27b7cc671d6933866918e6113b23ba49518ce123a2200a628ce0d18a23c3a894c7952a254d1ead593332abd3bbe38f8f16a9ff377c5f394fe99934a4c75e8cc9204e42bc2c49376a7d3460478f53fb9cb64fea9f5cc5b190e4faa9e8c1b517c5337e66f8ce122ad407e0038f3d1002283c7838589215d4ade6b28d691d663aba750d2851fa634ec7af50b7998232fc8c55481873251ba931c54d22d54d366c58c8f269a369a713cf470d1d3d066b18eb6a80b46b44cf94049b6f3d9c7d051c198d22cec70c8c8718b2368c96191b3044e4c1c8e04fa59b6e3e9276aced51f4932466348c90a8bb51747d2505f98d2417aa1dcc69287550bea178fa49eeb3dd47d253e598d24f92993d3271f4950d66349434a8e331a4a384eb798d23ada7ddcfbb1f493abe7578fa49ec731a47b14fad9f5a3e928decc692379339663491c09fa331a47e85331a6623e92804d0091f4936266348d8897e7026c5f952e59cce358428a92e4a203384462b92c2a71f1c5c9c7894722013cee24c91369fb73a5c89053dba7b615344868fdaa53b31dc77f4fa598d23e9275fcccf1d7e404a6dac37f1b69574e5e78ef72516574a899c0892265393e78984e3222d36ce56f91b49a9702247f452bba5764b0a7cdce6302ba441295dcc1b257541168228d9ca4b34acc6809078a1034a4c75e8cc89aa3))))) (q (q (q (ReplayFast.packedGroup 6 0x3b3c963908f200a167ca1790ab2b5540268048f431b0e118c9158c6118ca55227dacd891f6a362465094bb285d3ed67dd8d651ebd3cee82c959d0f1a316c0da93eb28421f345b38c7b1f0e40d47a89340a80f2ffc98e4eaba9c638747554f099e12337485d4f0ba9c63ab48868e971c063c2a7b7cd3b1edd35ce7718c590d8635cc5b88bef280e3cec9dc93571bb6467482c8c55188a2dc474284051d6a3ed4647953b1b613cee64d8f3aa6af40fc78b540799ea501c62c86c3190e358c6b28b7117de3a9c7598f632af231849a093571d1643747428405002239e475a8e3726363a5c62a8d711aea1aa464787c91ea2396c7328cc1195e3d0c7b58f4b1c623a4ca928f97260210d2657cf470d1e3ef481f531ba77240faa03ccf50d86358c6b28ea7280e1b0c6508c9b2636316435493b9217a3b8c5f991dd207e4a4a98dd395191d501e7598f632af231845ff935721ba03047aa939ca17b4ee481f8f16a72b41647c34f3ba0b232843548f87191d3da67718be7163a376c7b451019f52165488053e798ce50b2899cd97226552ee6b48f5ea9db46b462d81b51df1377e6ef94eca497551477151239cd21f44a884db79e823d8a9a5d05926953d067a08eb29967316c62a8cb299233174a854e8b9f5a3a2a977d22b1f7a40fc9a04c839dc6320c3fb92ee9d5f399c14c91049c372dc48408fbd1ea54f36ace9319279a3aa49c48f38a9c70fdc7715059933e3b8a67acac31dc5326637e8ee2a6a30bdc771500991523b8a7d6c4f91dc54bee07b8ee29f532cec77152898f063b8aacec1731dc549261388ee2a35b20bc771cee3235a118c7a192492b3a4a247d493d725f616f47d690090aba4d4464c8cf520b156767b38fa12b554d462de8fad20124bec9a88c9919ea39849448fa91002567488250599abe39a482c52fba5123ea47af928525f61b0c64385bd29c6386c7578c911b6e448ca71924b18ba52ea6dbc69f074e046a70dd12329c64bec70d924b1b6d448e77184631e863d1c3478fbd235a2dc481f908099d333a46759122a9c716f47d690091932398477184631e863d1c3478fbd235a3114a7193e71e7640fc84054e398b2326477184631e863fc4a718f27272952ee77184631e863d1c3478fbd235a40fc78b4c999f52321c9448f5f1932315402494bb217a32640248c551856321c8d694070b7a2fbc98d8caf192232c40248c552b7a32446588bef1d86012462a8c2b0b7a3eb48049249190e46b4a038ded1be2381c9758ae124f156f6ade90552afa0274a104caf9d5e386c657924b25d61a7c95f92d91be231ec93c531b8b7a3264024931b1c3637b47578c9119ca4914ade4ce580923154643869f074e233298dcbef1932012462a8c2b190e46b4a03931b195e492c34f861d119a086c1d38c7b19ca364c81e50bd96e23b8c2318f4321023d1c3478fbd235a40faa5dd2850d864bec30e809d0d3e4154a5d8ded2b7952ee77184631e863d1c3478fbd235a31549258b71207e420293cd27917425082761cc551d85326677184631e863d1c3478fbd235a36c26dbc69f190e1b0c8188c6f0c393eb677184631e863d1c3478fbd235a3eb462a8db11f5a3b8c2318f431e8e1a3c7de91ad1b6e40fc9ca4db79f523eb462c8c5b188a36dc64c92491dc6118c7a192891ebe52eca7190bd1ece39643ca936b2546200c6c78c431f524a2463593d69f5b36dc7d6878d260e471c6fb8ded270e027493b835f22194e1e6db8fad0f1a321c1d388cca60f36dc7d6878d190e1a7c1d388cca38f46b477184631e863d1c3478fbd24962dc481f90809b6f16f46488eaf1b6e471c77184631e863d1c3478fbd235a386c9258b71207e42028e3cdb70b7a32447578e1d1f5a1e34643869f238e086c30e524b97de378c64391ad280e4c1c9254db79b6e4e1c77184631e863d1c3478fbd235a40fc9ca4db79dc6118c7a18f470d1e3ef48d6903f21014e5662c8c5b1dc6118c7a18f47235a4e5480595aaa72b4a4c75e8cc524923b8c2318f43235a4a24ad593951b6d4e1e2de8c911d5e4e1c77184631e863d1c3478fbd235a36c29c3ce1d1f5a531462a8c2b1c36321c8d69407145e4e1c0b74fad8b7a3eb2924c5bd24923dd48048fad8d8e1f347d64f759dc6118c7a18f470d1e3ef48d6903f1eea3974752924925f6219c5a28c871dc6118c7a18f470d1e3ef479a929522f246b48b8940726362efca7e8de317de17b46458c5b24e5322e9498ebd21023dd49448fa91ebe492497d9285191633149878ce71a4a0dfcab292c6a4e749cc03792eb1df631748d35273a4e649d493c90eb21ae377c6eb88ff22953dd69248f751dc6118c7a191ad1fe23c6a97dc5bd0b8a10747d6cc911d5d492677184631e8646b49248fad24924bec62a85bd248653ec804935f235a31146458ee308c63d0c7a3868f1f7a414479d903f21013eb67f88f1a9e7733d465f8cc126f23e54006918b2507404c68092b2a0a346b477184631e863d1c3478fbd1b61490e97d8c552492219c5a28ee308c63d0c7a3868f1f7a16f46488eaf248638049af90091c3a414472d8e591a563d4c5b89293250647745198f3aa0a349248d69050a487492477184631e8646b492192fb18aa3b8c2318f431e8e1a3c7de91ad1b62322c97d8fad1fa2003481485bd19223abc7d48c5b188a2d146438ee308c6) (q (ReplayFast.packedGroup 6 0x5226a448ee2a6a34d44a254fcb9f963b8aa6ed4dd1dc54da69b48ee29ceb416473a4c6998d25392a62d59d29895516aa28ee2a9c7538c69b4ccda0b233327d9d0591f65480682c92009f633ec47715047a08e3b8a924d24925f641228b2d1ad22c954b6a968ee2a19b416486650039f52400a646cc8d1dc54216ace9084a7b34f647715401a35a5002962d1ad25895656aca8ee29e7f3cfc77154bfa97e3b8aa9bd1812a6e3b8aa86d59d2a194e26ace9388a9e753cc7715463a8c63b8a67eccfd1dc53b3682c8ecca937526c771541f9f52507a9f0d1ad27c1513ea278ee2a84b50947715411a8223b8a717ce2f1dc5436e8d690da99eb33d4a395353ab3a4d4a7accfa91eb1510ea218ee2a33b46747715361a6c23b8a9aed35d1dc546a68d48ee29f073e0c8c04f739ee646026d0cfa91b41368e7d48da2a15756748555289a512421a7e0cfc123013f3e7b38fcea6cf41649b34fad9f5a4d0a83ed4e320f94e36924938ca68b33d49a251c3a3863b8a8d9d1b31dc540368d6900c9df346b477c4f0fab3a3c3a859d59d216541a6a719068a06341648185035ab3a40d281ed59d207941867d690609fb34d447ec5173993245ca96cd59d25b14b5eace92d6a5873ea496152c19f524b028a1d1ad22854af6ace92bca26f538c89b4eada9c63ab2886d4e322193f269a88fc8a1ff492487f50fb99ea43ea87cccf521f143d69a890f4a15b4d4485650f3a9c643ca877d2fb21dd43b697d90eca1d74bec8755519a0b2046a7fed0590c3932468d690daa1af4bec86b4effa0b23bfa945d059119951e682c851ca1a746b486950c9a35a432277dd1ad1df54fb67d488db27d935766ae93829813501c60455e5a0b23ea422f8c4f025e25ac08d92c11d1e39e4890538398ce3ad29b8d2c71989367682c8c4f08be25ac46654a79dc62dc45f78f1309c62d4c85d8191233a375c6ed939c9eff4bc47bf55d39bae376c9484f0980623c24667836d1c8a3fa27bcced71eee3c262c88f08a2673de48994cb1a0b21874658851caa0f1f449b14fa1a016557a78fd0471dc546068c08fcf9f9e3c7c7d095092a0e3314ae994a70caa36727e7cfcf1f425424a838cc526e2539c7768f26aa0f574ca838fa12ba64e0c2ab94a6aa0f3c7c0ab94a6a707574c9c18e0f2a0e0934a5353839f523b8c9c18c4b2a1257945f795d31cf2368ca3c8ddb2aaa46a494286e31b6d574e9c195d325163e846488cc519ce3ff442095191e3e4b7ca8c8f1f2706383462452df9896557c71a8d2325be1fec5d9801525fe370476b9023036e336478e95eb1c0a356c9928db520bd3126ace8c490092373282fcfa927ae4d6482f8ef725854b7eae9928b192233147fe884119ce455c29994a6aa33574c9458c91198a3ff4a538fdf9a4a210467385331fbe54648ab939712b21fec90b8d55276d3ff69458c91198a3e84ae995071ffa3e84a8393471f524e0c6258fcf2ba64a2c6488cc51f42541ca5385331bae339c5f78e351a460a348ab8bb3242e4b7c75b8eed1952556a96fd2df1ab63bb471f8f27204a4ecc0db94f4a5bf3b8c7d48ce71a4614cc1469157205219c471a92170ff6541c70793b71ebe3bb479394e72766555496f92c3250a3a64753837f24c53ff678f8d27268e464e6928ce71c6a0a3472c919312ca33548ab87fb17664c946ad8ffc99233b8c9c18c4d1f9e3e845f78de319225524aaf90991dc656747e78fa1270639ccaa4955f2a162f3cace8f111f9d2f3e78f8d9d210a3c7472a8bef18663bb479394e71bb63da45e792ab233a3a847e987f31d0a42ac5e58d891abe3a7cadf5099a3660c6c84c550b9dc62fbc202919d1bb6542aaa4cd9d1cbe3f3c7d095491d7e3c7c9b894e71dda3c9aaa4cee32a9238d47e78fa11922529c9c18c4d17de378c73891b3188e545c7e78fa126e2539c7768f26aa2f3c7c6938d210d765384a8b5371a08e3b8aaa4cfa127063c74aa48ee31f9e2fbc7d08c911bc64e0c6268f1d1b3a4dc473891b30636311cae98a4f1c6a529c2c48d271a4253844aa906f1bc24672aa4cf1f235e1244a738eed1e4d39c677191ad1f9e574c7d08d9d149e38d4a538589270631345f78c33185a3bb479394e71bb646748238ba11e3e43246938d211ce214fcaa49079001a1fcc1f28f952a56356c9518d511ff9552682c8ea70235367677193831f9e3e84a8395951dda3c9a9b8d3831f423afc78f91af0922539c7768f269d7f46b477190591f9e574c68b8bef270631346f18fa119223bb479394e71bb646745d0831b219246cc29f851d02363a7c7538ebe98cb3a7c91b4db590820dfc71a8d231cbe36d480c87fb176625948ea8d5f1ff94e0e7d095aa9adf083c6b78d3b26b138667718e1918b24e0a77bc29128f157ae71f95ea9b6f4adc6db8f5eaa332104a8c4fcf96e23f3a5e7cbcf1dee31949b88d9d1536396caa48ee3235a56745f88a9b1dee2f3c0068ba907ca38a46e08b71211e376c7d093d92a123314629919d26c23a145d090c91ce2540cad585891986412c8428f851e3a1aecaa3922302a23e0c30b825524a155268478ee317e257946ed92ab06364672632cfa12a114aae8d68ee32b3a41645f68fa12a1233146298de318ba46cc6ed919d17424324a8195ab210a14fc78e86bb25563a9c08d508fab3a2a6c72d8fa11082339c6928db5041e) (ReplayFast.packedGroup 6 0x557c9ec8fcf18a62fb49498ebd0322283c4888cc312aa06a48148f65239e3b1ca09939f198a315c9b0919d29e63dcc74290f308c6445c7d38c8ea1d7477499995aa98174ddca738c5321022dc49498ebd1816539c62992931d7a42045b890eb29ce4204aa28b70a1d73f3c875855d21022dc4a738ddb17da330465f93410a661a5c67385571a363c14a5187fb1766005490d8ec71b824e7c83293b3235238bc74c8f732242118c9f28deaa1d73c7c6624c0ba2ca331498793952a8a3f3a9cacce7210214cc5b894e71bb62fb46608cbf25264d0434b8d1b1e0a1fec5d9801524363b1c6e0939f198647749d991a91c5e510c10d8f7308c64e546475165a1022dc482394e698a742045b88a3124963f3a652d29323ba42045b894e71bb62fb470793b3189632a46d18db698af315c6298ca49dc736dc9424efb8f820ccc8ae5289991e521c6d34deb9ede55e2a02c9e3280932967f89296a1c742045b88589187543968728d6321c543ce70a8e111f41382e70584d3007e3ab48798ca51bd64a246db5481a9023fa29b7cead29c61f346db537599d2474a754cea917862f049ba922b168a321c4338cfd0bda4dbc62d8efb24964fac77191651962302c86b90eb1b6e20444bc88ff0f9a452a9b7d36f198a3bfc7549545270941165f18cf319e24112754d37524564dbc87b8eff252a45e47548867190e2dc45a2800d1f8e3c1c7148be318b62fac9f592e9286243246588fbd17ae2f646db868f25b2435c7d887cd1e8e3d447428ab31d6a323c7b58b8b27e13aa67549375292a219c87b8c5b2696566ca788e7920263d42754ccd117c53bfe9a58f54a6eb418498c934b1ea94b5e98c92d71e713b562cf849b1da9566e5f58c90a6df4dbcacd8c6118be4dd49b7959b280e3cd47de868f1e8e317c6318c611dfe3aa49d28d8d20114dd66c5937521f6003477f8b711e0e40529bad375191d566e9158f6f168a219c77f959b1c0239746478f871c3a1f3496a910cab37566c0068b71292a349483c8157279201c4844918aa5ab31dc96a559b96e238a478393c8a6df3bfc5b8936f2b364f246308c6318be55849d28d8d2b362dc49b793c91a4a39cc5a28d271cba40246c5932d243a4e0a996d0791cf249249965463883a36da9bac5bb26e943ee6c68e5d18be31846928e7320f24b1c73c932d1b162b9c2dd90fa9b1b1cac3548ed4a74b3d0c4338c8f126a4dd46c593a51e96009c06c9172a6eb1ca499390f8a43b357c9ce50099cba2dc46928d27258e4e0c6af939ca7934f24a4a90091cba48748048e5d292a4f246928b451a4e3ec475a939d269641e496393fb1eaa39e46c5924926e948766d38e67243a48ac6db8b45074e363290ecd8b0a2a4874963500990ce2d146478f87126a521c46790d6a92b3dbcabc886728e250d46c58c8f289e3e1a77fcf6f20c255e477f943524ca323a77fcf6f168a219c8308eff292a41849e48f6f2af234946938e5b2012518c83093c91a4a349c93293a127f638dc0068ce729c1518e647943527f64e749c1549599fa52540ab937526963d52a4ace5d20c2339c9e48d251a4e41e400687f32052525472e8d2520f200345a2906119ce4f246938fb11d6a38dca7054959b4e525434e8ccb28c64e746fe8c831d693bfe64793951a2638743e694871b163bfc74c81d306fe31dc756910d1d2e38048908ee5258d3ec67118fb0a73b39a46dd500985a23dbc8309579197e3304804926527f61fcc7ef91d2a013330465f82d1191e50d49fd87f31fbe474a87bd08116e2492c78b52659ede55e4a388d8b0d86513c9ca4c2d9a4a30b472e8d27200a0034673926498273bbc0da8c90a06f4a4c75e8cc519ce40da842cc5526a535de7ca88011e263dbc75791991aee39a49c15509aa12362c5b88be7189a1f147b48f171e4e3bb48428c1311b6171420e8db7245643dc80593b91fe23cd4804939d190e3a2c830840521223ad43b58191179143de6c58c4d0f8a43dc74f931ca1ef362c609841d0b8a36dc9158c6318c22dc462687c5210a236c87b8ea71ed22f9ca848c871d163a14202801119223ad473c89791cd2357c5b3950d2536576ca3c800d100231c46399013220e45cc79c88d91e9639549ce531d96ce508272ac15d1ee5304e6268d8b16ce39d27e1c6a91f86304a842cbe714a632429aec76526b954266c58c8f0f8a4c9c728cb670f1a3bfa7e5c4051f9543de7b490f71cb2394472d9509273a371c8428f38a1ef3c5c9dc8fc51e6a4e7472f8e5521ed542679a8e5b1ed24e725e6c03117992f465b88ddb189a32325e9ceb52a76323a806cb71201a2f4c5e8859121221a3c7e78f4308c63ef479a9295051a2f0c9d48cc52a12501c805922b1896383c98e8ca915be368c6db500d96e21644848868f1f7a3cd45f78b71149e46746eb8ddb273938a65b88071211238a2a18cf35207e50c45f1936f17d606d48065059844e25ac6db54ffa52a477c7ac8adf263956769dc93bb1b8d3146ace8c509dc753fc77153eba0b24faaa10d05928413b06ace8ec0a38347047714fafa35a3ebaa46cfa92919431682c90c4a5d346b497454f1a9e23b8a5f9cbf31dc5363682c8d8c9b9b56746e65109a0b244227c3d0591f0d4eee7d493ba987730ec771509da13a4602a43d4871dc52f2eace8bcaab673ea4ad95555aaaa3b8aa1ed43d1dc5))) (q (ReplayFast.packedGroup 6 0x4c5418089f5034644ca896ce6d0e360224896506da2b243dc84892931d7a41b466292971e86118c9a0922b18b6547464381b527d64cec6588db7044e402cad5501f9bb64672a8ed2971e86118c7b793412af248ac9498ebd20da3314a8e915921ee42448408b7117de32fc62d81b500924e0c80f8a4f1922557c875900aaa3b3a9c9f28fb50f1a4faa836d341252e3d0c231922b1ede55e48408c8720da3a9c9f28fb50f1a5474673821b290e36dc1d394e325163a5c9bb8c45298d41b694b8f4308c64d049158c671d6a31048408841197e407c1bf951d13c6361c199915d176640a4338922b1abe086c8368da727ce521c503940f1f6954768ac90f7212254749bad37518b231547d05375990e456487b9091252e3d0c2319341245650847fe8cb118f636dc113900b25b2557a80fce9f0f1a3ed47318e6906ce441400385f5203e3cf49ba5159a52e3d0c2319159270540c68188db6a2b34a5c8ac8fcb1875406612693769f973d0c2318c411b16420473c8b711e2e376ca124c3ba2b24a5c7a1846325263af48408b71198a30ec5fc94e698773c5c7f38c3b141e41f26efcfb50642377a8acd2971e86118ca7392931d7a42049bb915920523f2c6628f6520fa4064605891103222dc46ed8bed1a2e4454742919c9a2f4d0494b8f4308c648aca7392931d7a42049bb915920523f2c6628f6520fa406460589110322345c1d6870b22464312a09d4871f0d445688a81430172361a862d039222a3ed474f81431b0e43147c34c0ba1024a5c7a18463146241f27e5c6970a66346a8acd4e726ee4a5c7a1846325263af4840895522b225549bb908116e23f2c6618c3b26824a5c7a1846324564ddc7e58c0b1f6a27d4180895521021a5c0789413002a3ddc7ec8e9f273e52247b54fd9a6ee3f2c0789413002a3ddc840869713ea0c045b894e71bb64a5c7a1846326821c2c6c7939f2072369c7b58e9705ae00447ec51599766345c83e8cc50d2e14cc2bb915c9a2f4ddc8408cc320321a5c29980f122bb457468b9158a033420461d8b7098171f449b14fcba52e255484092931d7a3d0c23194e720fa331434b8d8b26ee4d049158b7117e647742c490af14321dac7b593511f6941f66c58f6916e15426a848cc4a9134d049159293210252246db86c729c641f44e991dd1986362a70fce1f1f954a5e9a092972456118c60592931d7a42045b88cc1197e40648ee8cfd1f9e16448bd928514624ddca7394bf198a4c3c6918ce70a6633fc78287fb1766005490d8ec72b4a3b5c9cf8e3f199e3dcc74f803129ba310a8bdcc0b22f64dda80cd297181640649498ebd18165474662908126824a5c915846316e2539c78d90471fe14066942917b26ed4a5e60592931d7a42045b89297203242045b8953921022dc47a392931d7a565460590810b224a5c5188f471ce631046918ce7206e1fec5d980152052486c7638ed71eee54d49cf95a51c7e42dc6678e9f179a118c7b989d9188228c47da9395201656ac78e83211c15565666295952a5a402cad5553999fa3f3a80cd1dd149e54746628be720324ddca738589141e376ca9c8fcd233a25540d48f6f00223d948e78ec708c64e7c7b95019a1ee3f3aa8ed081149e397c71a8c4106fe348c673951d20321fec5d9801519b24bfc6e095eb1ab636d2ad2cd230b2238d46ad95a4a677313c5b39420a52f4a5c605937722f738d48bd908116e22f0c9498ebd29ce376c7b48bf3284a33148ee93a91cf2348c2998ce72676397c8ab93210ff62ecc90b8e471ab64eda94bcc0b252e3fc49bb8e3525263af4840909d051a348c2998d6f2102348c1468b7119fa3f3c67f8577002a3b5c78493589adf477499d824d1add42769498ebd21022dc46628c3b1b16118c78d4f099abe1c2c7844c8da4964d847e78a191ee53c6e78d908116e2539c5f68ddb1cbe4674626924b191a3f3c73c9536a52f302c9498ebd21022dc49bb94e7252e4a4c75e908116e2427474b93771c6a4a4c75e9081051a348c299938d267609346b7509d998a30ec875909ca52f4a5c87f8f1f198935be6739157242e35ba87fcd2319ce531a94bd29321022dc46f18bc1268247749d98e0f194a2fbc8e050eb89223c5a84ecd8b08c642747b98e2f1e2d4e3694991dd21022dc46eb93b32719302e8408b7129ce2fb46ed8c0b21d64a5c8758e9721022dc4a738ddb1e8e4a4c87f908116e2539c6ed90eb21022dc49a093d926c23f3c3b58a191ee6118c7b78c692af143fe8ee8e1321fe4ecc8059346a52f4a5c7f8919d1d5642045b8955529cd3aae6c5846326c2233c7b991a9276642769428d8b1d2e28640ae81a31f9e3ed484e8eab087203646db81bf1d59315e36193271f6f321c7fe50eba1022dc4a7390eb24963f3a875d37721d6302c7a3857721021a5c2998b7129ce376c5f69293233a101446791a91cf2346c00a8dc120ca47749d98bf320164d64750955f1f6e31a2875d2931d7a420466290eb23ba0644605937729ce42045b892931d7a33147b48c5721c62fb47a38f5f1d1e324473c84911f3242bc805950b075a557c7508fd3224631a27afd08116e2539c9498ebd198a302c7a38f69250a4d6469d8f5f22ca3edc8798d88a1d7539c84094bf16e14596859929722ca3fc2605cf472526302c805955f21d642045b8937729ce376c7a38c0b2016) (q (ReplayFast.packedGroup 6 0x1a3c7fd8c8f1ede55e47b18d631d664f9c486947120f22ea46e087f31aba2ffc9b98be7210a45e494a8f3527723ef43478ffb1e8e24347b7957928e248ac9e7906b16e23dac44680111986377c84a52f59d524242722ce450a2a4bd2958c90d0fe6209c9588d0d29dd4f9e6228d211e723d5464386c708be01249454ffb921a3dbcabc94711cba3aa48488fa70aba3fec9f38e671d5e3f0c68c85f49ff739747fd8ba91f8e3d1488290211cd24652842d179210a3d0c23192951e6a3ef43478f6f17fe55e45f3937319e63adc9f386e30a9a510c84a8a0f1dfe424451889111c32330c79e8571224e4f949444e19a10a3d0c2318f6f17fe55e46798eb7288642545f39179252a3cd47de868f1dfe42444888a3126e6283c9f3854d0dc63c1c3389127290e4f94647544395be510a77fd1791dfe4a52679d179210a3d0c23192951e6a3ef43478f6f17fe55e47b1937319e233cc6b18eb31c3242147a184631ede2ffcabc8f631ac63acc5f3851522f24a5479a8fbd0d1e4dcc6198c2f22b2425450794e7210a3d0c2318f6f17fe55e47b18d631d6630bc8ac909517ce30cc8bc92951e6a3ef4347937318ba4dcc5f390851e86118c7b78bff2af23d8c6b18eb3185e456484a8a0f0a2a35746509179252a3cd47de868f1d3a55148488cc303524d34ad98f5498bb3c1c4fa867118ba283c28a8a31122244846b88eeb26c1539e5b88f0712aa19c4a7390911462244488f91211a0e4f948578c8f169e531479c4e199c32378c61e8c35185637945b88f391a7e3ad48c48e6d1a8a317270ccbf11c31317684894e7968a219c6585361a6c23daa8acce0f15be368a842d1792a233d1c3478fbd1e6a4a525f3d17917ce54447de868f210a362c5ff9031245542162318f431e8d2f9e79a9294aa2345e47aa9294a5274a4c79a4d459ede2f34a888d44a1033cdc6624fe799d2463a7beca550f32393a88ccb4f1bba3df488c4e4f9c9e4a8a75ecd5b24cd3c9e7939026a527389c7de5027a04e4a4c75e8fe7198a316c8408b7117ce42142318f4322b2378ca738c5d190e43dca5f81b51ed246cc7e791dd0322396c9b08c8d219254dc7b98cc91f2625540d48f65239e3b1c3d6939f26b23194a104f3f9f6a3eec2cf9284a04f4a4c75e8fe7198a316c8408b7117ce456473c902723ba3cfc5d08c909fcf45647f3815726ed3f9ea738ce722b2349484284631e86349c8408b7125262fe47f385331fbe477467e8bf31f9e1a5c68d87fb17660054992921b1d8e3ddc9a0939f26b14d069b08f72a10b45648409293210a47749a090271fbe4dda9a0d2931d7a331462d908116e22f9c9a081b5192142169a092931d7a42045b890851dde362c6208dd6a10b33145f38f3f18b62e846484eef97e6539a9a0d34124563dbcabc915921022dc46f192931d7a2fbc6438eef23ba396c8428cc518b606d480f8e85080a233c8648eb528263c5c6af8fb518ba41f41b394351cd246ccaed8e9f28424cec3d68f92a03f42045b88bef203e3c5a842d2931dde477484091591cf23f7c9bb4eef9cf24a4c75e8eef198a375e8408b711bae2fbc8ce908116e210148428eb51d0a456469290f7268248ac7b7957919ce2e844678d5f28262f4c7da8e5d286a39a483c800d0fe640a494d8ccb1c361a74a374e1b9cba369c9f38fa71d3e3f3c848868f1f7a386c6958f5327623114659900519ce00348148ccb0f820dfc6c38d8b083a3eca9d8cde31ede369c64293e7276238dc6a38bef1f1e2fbc9498ebd182630b466254638b8a518a836cc77221945668ac929320da47748408b71252e33f484895ab21022dc494b8bef252641b48ee93411bc62f049d98e0f238156ae80595aaa52f4a4c83691dd22b24d0494b8f4308c648ac6528d132122402caaf8ecd1d0a4a5c7a18463268248ac77d8fb5252641b48ee8ebd21024e0c5e893752101557e999955ea6eb348c6af953a9df74a5c7a184631d9a4d049008ba11f0d2f466628eef17a23c5a766d06d21022dc494991dd1bae2fbc8ce4d13a0da42045b8929319fa4772836d2971e86118c8368d8b25263af48ac90f721221a3c7de9081268248ac6898fb51d9a3bec94b8f4308c641b46c5934124561b0c6898fb52762456487b90911d3e2e2c9ba4efb9df61b0c6438f4308c64d049d88d5f1cd248ac7b79579210240647658db122ee3a9c0448f6b0ab64d44a1d8d731b6e0e9c73a4db1a0321b0c7a1846326824ec46af8e6921023b2c00391771f360e647b592e726a2369a77dccc520fa3c5a765cce710823c4c76592b51df6361c3d68db100923154a104ecda52e3d0c2319341245641b46c590318d86313c5b39031190e1b0c7665351883a50f2689d2971e86118c9a093b120da362c7b7908116e2344c9a88da71ed638c474f92369c634a5c8408b711e86118c8368d8b26a23dac718934124563dbc6898db706be29fc8348ead1d2e1f247a58b49224a4a5c7a1846320da362c3e48f4b1d2e42045b893511ed638c49a093b11ede344c6d38e6d25263af4a928e5f1c024a5c7a1846320da362c9a0922b1ede344c6db8a7f22b243dc848910121663e82a92ccc50e360224a9285411e7a41949bb5125a24a4a5c8408b711e86118c8368d8b26a23dac71893411ede344c6d393b103523b1c8965125a24a39e4a128f16a46f38c4736871b246e) (ReplayFast.packedGroup 6 0x358c9ce93829ac74acc99f8d63232e496c7168ead2705465e40091971afe441c7349382a51b4a349158d8b206253b280acd2719ce4b1ca70800ca51b362ca1a8d211cb234fca4d937924b253b49518bf918123cd47de868f212237743ca928d0d86362a946cc4f180a2ffc9468daf202a2fac52990daa02b40546625259a79e1fcc92c4e239abe4e0a9aece2326b93006600929522f25062a76d0271a7e526c72c8d2125464de45fc903f1eaa3ef460092950d1e45e48488ddd0f2a47748228beb29da316c0da94af0e3e32426b1cd631cce4fdc48f85f5255e2d2c88353f799c64fdc8e9549b97164e0a69fcd3f18d64e0a69fcc8f1cb23484a1a8d271c6a34fc75a8d5f293600343f98ba91d9e3e5492e925f1eae53848508a2b062e11340cb8ce70f1a39b4a168dbb204e3dbca1a8d21190e39645fc95af231e42449ed868f1b163ef44eb9367207d36ee6dd8efd1e0e3d7485a8e3d1b2e33ac950900f14da39fc7518d7d1af63c648b6878d289e275c7d98da721ea3e0a8b6cd8b22da45ac74b86b526de4e2c99c922aa937348472c9435256641e4680949b19421e346438ef924563e1c6db86c3036a44246c58f55258e2f8aa4dd4351cb2348495990791a0250d43c68ef91b4e4804a27949b0f9a3d546c5938527d64dc299ccf6b267139b6736946e9df350d49de90151eaa4cec36181b526e2362a6bbc55d1aed506682281b517d6324477c94189c232b7ca5750d38c8e434aa38d02728e23f6c6c58c8720d23ad47288bf91abe38446478e691cc2460c8368ead24563f3c8488f6b0d1e50f47de8da71b6e40fca4092e50a2a0e9c4b58da1104e4a6caf295191be637c47428e9704363f22756ce691abe1c2c2ae95da9c23321c7088ead0f1a049ca46928b245631dc604910d1e6a38847de8f6b1c4d41b67308e691ca22fe46048f351f7a1a3c848855d220a4d8c2fa51839cc23ad4a388fdb1b1639448c14fdb990e3f6a834d4711d6a3944834906d20d251c475690271d6a2fe401890910d1e321c7de953b207d41b66478b8b1cc2321c8c18d8b1fb71b0c46d8e7518de3ff2756ce111d6a3944643878d024e435c94592c322323a3c63b8e791b16357c6a58ead0c2e209c7ed5069a8e23ad45fc90691d3e2e2c0188c8f1f9e049c7088f6b190e4a2c710906ca0d32dc45f79471190e41a4a388eb518be326c75a947118be2d9c7938e61190e2fe49dd8e752a32362c0da8ba1043640346948fcf21223dac347943d1e0642b4a4f4c9b9936409c75a8bf91a5242443478fbd207d41a6647878d024e435c9458ba118ee41a48ce4c5f9cc22dc45f78bf911b6089c4b58d8b1b6e34a49158fcf2122317c7b5868f002242b47de8fad199e3cd40da8d23280e3312694ce691a5142b67348d5f1ca2200c6bb94811d2e369c63190acaa77049c9b3543d844e50f2a0cc71f295d51c68138c4f18b24ee481f4e519e4e409c7768bf91ca250d4a3894191d6a311462c8c5b278e402c7e293b9171639846af909117863cd49b1870b252a200ca9d91791b1950667288ea72832326a6c6d2a30f2a4112a1ace51286a36346f5547198d64e0a8daceed1e4d2fee5e18f470d1d2f0e6008fbd1e6930066008bc317f646d2947d471251d2ff65fe8fbd1e69575eaeb908c97fb2f045fe4c9b9b1644646378e749ca3409c6478e511e8e1a3c7de8c9b207d333663d8ccc9ca3409c647878d1d4e39449159265192e323a932d48d24ca4ee481f548d990e3164a4690d72516086c65d94871b6d325e7538c8726cd39467288d8b191e325c64dcea7190e4d9a64bcc97193636dc5fc92ef1daa2ffc51890f918b242f287cd0f9179a1e3475393eb190e2ffc9478ffd25162e844e693691d6a31dc6af870b20d24d5c3858d5f179a42f42c88e111e154d5e6048f35277238447858795233a33146689014a5df424434792eea1f3409c3c68ea7190e4f1c9458c7b206a3d42728cc8f1ca2317c7538c610d8643e4052878d223231547a187c91e963a5c6338fb31d6a4d5c6c35119990e1b0c7fe4e51991e3a9c3618e50a6af409c7538bf9190e1b0c7fe8c4526ae3ef434790911eaa3d44320803122324d229abcbff26ad43d662f8c631c42274c87a8df1226d472e8e5928c9a97365c6a54bf9a04e2fe463c8ea927722d146438867278e32c47fe82271b6e48ac83092d72632383479c4c79a706219c63c8c8f08722fe475493b921af321c62c81271ff931e65fc8fbd0d1e3d1c7548e6117164ee45a28c8710ce3164a3c8ffd18f23a9c46d8d8b23063dac55990d697f3409c9a5903ea3bb4a546d791df23ba2fe48e58f6c97fb2ff460191b4a1df24d4877850921d92f9e4b58da0a6e7089c642928aaaf320546bb5511974251e29edcd27261654ac0cb844d27b5354e9518d53254d463e65f8cc1231d3d766a48f5ca8e345e4a3884631e865442949d293252951c65ff94711ede55e475b937317ce42148bc92951e6a4ee47de868f1ff6526c647547197fe4dcc5f3908522f24a5479a93b91f7a1a3c7fd8c8f121a3dbcabc947127ce4ac47a38e971ac63574a388f6f20d63dac72289111bb139167549090a5631fcc8098ec0a7cf45e494a90851e6a4ee45ff937317ce3ef43478ffb191e3dbcabc8f631ac63acc9f38d5d28e24ac472292f522f24a548428f3527722ffc9b98be71f7a)))) (q (q (ReplayFast.packedGroup 6 0x3f044308bf91e8643347e08c87189e3c4c27183f51da2200c9788e351d3e31b4637934b2a323f3c7478ba10b22050c6ab94a7217647646a691d49fd33ef481f4f7f8f323dfa99ecf431e8e1a3c897933d1f2a56626a5cf4317f23ed474f8c67168a310c7e78d5f1a961c2c6c78f731fd23eec7018c85121e470a692cf43204e3d1c3478d2517964a82692cfbd207d4a8669392a119ce34949e88e351cb2464c1468157225e3e5498594e11aa654aca0252a1a5423942a02cd5524cd4f468138f431e8e1a3c7de8f52a50700348978e591a424a0a950cf43204e3d1c3478fbd207e4a848138f35207e4cec9e890271e862fe481f8f351cb234845b88bef2696313c99d94051f9e3a3c10d81b51f8233140a18861270a376c8d48e79202600347ab95af1aaf355c6ac91689ca33d0c8138f470d1e3ef47a952a19d4e321c5b38c4f25153ab63e88eac97f73d0c5fd55d7abae3d0e7a18bf988c6409c5fc92a11ca242443478fbd220a3d4a728ce51191e4a8470f922b1812531479c522ba04e394464792a1245644246db8f51190e3944647878d1c2a315481e8c7b2515387e8138b711ca2323c3c692a1190e387c75a8e371abe3b0479d903524562ffc6029407277a33142bb86970a664e5c68093c71b164e8c8ae80151b82330c9a493531ea63d44a9d93b8a06b409c6438e51191e4a848848db71ea2315466690349b6f394464787cd0d8e36da882d0271ca2323c855903e9ca339448828eed1b164ee481392a11ea631540248f352232518c9158f0f2631441681392a117f24414848868f1f7a3d4c7768d8b207e1b0c024933aa20b3bb46c591050ed63d54a3c93830bea3d5488287a70cbe1dac74b8fa71cba50d47768d8b25423ad4734910720621b0c751922b2676318463193cd18e645cc5f78f4b1f5a00447b953839f4e4d8c9c15479a54240c4361922b279a2fbc2028fac9eab409c882876b1dda362c95086c3190e3d547a8804918aa51e488c8c7b28c640f49158e13269144167d38e5d286a44142fa936327053bb68138e5125422fe47768f531f7a4ee434794351cba42447d38ead27053bb677680491e1f315478792d91be231ec5f78c872a224672776cf271ca23bb45fc8fc517f22ff472e94351f4e3ab49c14bfda1221a3c5b88bfd17863ef479a929522f253f49ce902717862ff47de8f35252a45e4a7e9389207d4e768ee8c6727393f1680593b91f8a424479a8bfd17864a5498c91791bd653f49f28c671f4e3ad475687df1c02315495e539d9d6a357c3ef939d188a012496c539d9cba349c9ce933ea81b427c7088f58a6f3146c9bc4e51a04e4a845fc8e511d3e3e9c848868f1f7a50347a94e51a04e394474192a1278e2fe47d28eb51fb6362ca38906900923d4c7a88fbd0d1e42447568d291cae3024ace9059245541a68138fa528e23a0c95093c71fb6362c75a8c871ca22fe4834902717f2383481e83d11b9a40fc7de8dc70d1e395c7569090a0d33d4c7a88fbd16ce1a3c945909120b234a4604922aa8e3409c74192a1278e3ce47aa80491c1a37327d2cc6b27054a867938eed17f24a847d29091201651c479392a11dda2fe47d2909120161a3c7de8f3520d2302491590591d3e526ca468c8ea8e3319ca384bcd9ef6463a834cf2725423bb45fc8fa52122402c8348c6b27054de624894ae9f4b3e949bc8c8f179a4a843c6947121ae2e849b44fa5a04e3e9495093b9207d4de67289379179a398475693829f4b4de45e68e511f4a398475693829f4b4de49508c8f1f4a3b5c00a8c4f0f1a44249158bff180a4a445b885911ed6387c98e9069036a4ee49978cc51e6a4e8ca895291991e3e94884922b1e26138c9bc8a3125222d3c4888fe327053e966478fa5221248aa900c61b295d4426643878d221248046db4fa5991e4de45188fa51ed63c227d2cc8f179a4a846048f3527721e34a3893691742435a784cf0927053dae5b892a1188a348c3c6931d1c3e06d4834932f19894a466048f35180a2ffc9488fbd0d1e3d1c95093b9191e3dac5e683051f4a4e0c6af8d9725313e969bc861708b239445188267224239e40938f589ed73dac1908fa4a52336bc94891caa6f3362c9bc8d3f254254249dc8d8b25424de4a388c6b270554268138d8b1e6a40fca84903124554de6950949b1a0134fe79390271a7e4ad469192a11dda2fe46808e6126f24a8c3ca90910d1e402c7de8f35207e4fb48ee4d01a04e1b0c6804d3fa04e4a844018d3f1e4e4a847768bf91ede3a7c5e692ad20f134fe3618d3f1cc2340269fd02725421b0c6438d3f204e394469186c31dae00547ca880110064bc467392a11c6a441474b935d1e4e348c9508eed17f233d49a28e79201644a4848535da45640c481f93b928e24d746d393cb1cca55d2680cc871a7d41e68488c8f0d86435c8054d3f991e4c9c3c68ffd21ae313c9dc903ea20b44147349382a54338d46938d212542200c9788d3f19ce47546af93829a7f4a844018d3f293641e49b19382a0f3409c6908e591a7e526c95090791b162fe4848868f1f7a3cd481f9509206248aaa84cc09280e542283cd027286a3e5400692b320f2340473c8bf91aee55e47e790911ed61a3c7178fbd1e6e36ac79a903f198a3db45f581b527c14a8669f949b1cb23484a1a8d271c6a3dbc9bc92a12546388c92c928d202a) (q (ReplayFast.packedGroup 6 0x3d4c3478fbd25263cd481f93bb1e0653fc52787911ea61a3c9dd8f03036e312c7308cc5254a0fd489790cda19a3f04430921f02864d2c7e74cc5990e3a7c4ec8ffd10ce3f3aa7fd4ff198a411ca968dae97f73d4c3478fbd204d463672e8f53231a46d4963900b17f638447a98e5d236a402c6c292b51d3e27647e78f6318b2321c4338ffd19623d0295acd251ea6361472e91b520163d4c3478fbd1e6a348c71a8ce7256a3d8c707909f1eb22f9c7a052b5a3ba4ad44018f951dae4bc44008e6b17f250f475b8e652a9938466c48fe91c223a7ca5693849c234b1c7a9868f1f7a3cd46c48d2318b238448ee8e5f127e4ad47ca8ed71ef6255400a8cdf0dc23f6c7504e1198b2383c7088da323be4b0a708c9c91c21337e66f933523113d061138f409b0b3d4c72e91b52016361474f89d917163f3c9eb88672bb631647db4d859a4a361479a8f530d1e3ef26c2cf531cba46d48058d851cc2427c8ee893f256a200c7ca93cf12aa2004ac394511d4136166258d85235e35946b495db256e3ea49b2941f295d3ea67d4945ca35f3d4c34791af1e0639846918e3526b2200c7ca88011cd231b48ec53599cc2348c951879526963f3a750cea118d64d62a28c3670dc2514284fd09f1c212fee7a9868f1f7a39748c68bfb1a493616097896b25813cde9478f530d1e331479b93111b092fae9478f530d1e2fbc5f58cd121012fee9478f53236a402c79a8bfb036a3ebe5f58c4b1f5e52bc78f849121a6575a734d3cf1cd2357c93593f71cca476a8c6cf530d1e4634ac28f530d1e3ed47bc8ee926963f3a7bccf530d1e3ef48134fb59b123ef47f490271f6a31ac9eb4fb59cba3fc47da8c431ef23a7c6258c871b3a2d9c9b99330a31b3ef481f4f799ef24d2c7e74f79851a348c6608cbf0aee1c2c7bc801519fe4632774cd231cc23ba44ec8533179a333aac2cf530d1e56146339058ab0b36247de8fe9204e40fcac28c6b27ad56165b892951cba3fc46c48fb5188656145278e5f189600c489785891fb63a847ea8911146225547b28fe2ab0b4d2c7e75295a52639747f89295198a54b478f8daea25f3d4c3478fbd1e6a44bc5f195851f2a46bca4f8f02abb725acaed50599ea61a3c82c8e5d17964a147e789d90b2239847a9868f231e39745e592851f9e40e48d58ff118da46544ec85911cc24d8c7568803254a06dc8015195a32a310c7a9868f13b2164473092a5036e2fb281cce5d17964a147e789d90b2239847a9868f2072398c2c48c431fe2312c65491591f2a25547ea503996e23d4c72e8ff118962f2c9428fcf13b21644730868f252640e47308ead1d424fb47b45039988632a48ac8f951e261574518867109c640e41cc93c51a0644828c7d12f231e3c9c7ca91231952310a8cacf1323294a167a9868f26963ef481f50599f7a40fa801cf530d1e3c0c80193bb20b24a12654d2a5036e2fb67819059277545667ed8ea0a70b3f3c643886718b232c47fe91df844e4cc2ae9ccfd249636ba94acc4b1ea61a3c7de8f35252a574c8ef938522b22fb4654933097973d4c3478fbd204d576e11392b69cc7357c7348e630ed61f44aed4e5d9cba34940248bca9dbf339c76f55db8e16576a692cf530d1e3ef481f4e5d9ea61a3c72e8fbd207e34947538f3f189e315c6378e749a4b4a3c7a9868f1cba3ef479a903f1a4a4b1c72c8d211c6a4a2c85c8e9f1cb2348492c928f1ea61a3c7de8fb5258a48047e791dd1bba200c7ca800d20262a6c94293271a9542e65fd8c671f6a310c6378d5f189e405485c9284a5174a3c7a9868f1cba3ef479a8d25258e4a2c7a9868f1f7a411481f528b97f63d4c3478fbd251640fa954cce71c6a1e542bb8d5310060fd47898ed71efe4aa285cd3271ce94a2e7f48d89251631ac9eb528b9f6a39646908e351886357c80a928b25094aa690984e3002a42ec95490b8a517313c62b5045836a4cea72ed28f1a4a4b1c6908d271ea61a3c72e90451d4e3ef479a903f251640fc6278c8727d606d46379518a5172fec9458e9f1f1a541c3ca8cf119c13e365a28fcea08b41144ec8f8d1f9d41168228f431e8e1a3c72e8d2124b23cdc6938fe723ba541c6628fbd240141167c68fcea517313c6438ea716ce4a2a949cf4325252fee5fd90449e4f3c9c7a193049fe33d0c7f88f26a7532fec9d44bf997f23dca7a9cf431e8d409e7a990269f832fe47e04fcf9e863f3aaebd5d717f653f2781cf031e4d40fe81f90269f1b3d0c7a3868f1f7a409c9a5903ea58b409c5fd95d71e6a40fc62692e929fa450e9259401295d480679a9201204e2fecaeb903f189a3cd45f5928f22864b147c655079c6a1e5467385771dd24a8c40183f51e263dfca838d5b2426138c85d91d9255327dc95452c79e86409c7a3868f1f7a3d4a900c71f24013f4e9638fd29e7f3ed479f92851942126ca174fe99aca35a4a174ebd801a3af43f951dd9e863d1c3478fe923b93f9e4ec8e351cba349c6ee876b169e200c7ca8f7b12aa00347f3933f19c635546af8d61289e357c6aa8b4f1cbe47640e08f7ca89f200c6ee89d926b24f5c75b944f1b113fa67de8f349a4b34940248fe8a3573d8c6b491ab1d653da66d791df1ed23312735ce6b1f353fa67a190271e8e1a3c7f48bf91e86349474f8d271e8e1a3c7288d211cb2333c99e8f9525063a9c7de90cd1e6a) (ReplayFast.packedGroup 4 0x1e54a118e4f29c22f144b783dd29b245ba69cc70b1abe00c469d8d391a42396492c8d271c6a30048ee8b4f1bba200c1fa8f951e264bc46c78ce3242648647688955001a138c8ea91db23a242d49598317032e33a46c18d8121762d8478c92dca8471c2c01885770f2a508a72ecc8726cd56be72c95af250546368c68f531cba46d4628900aa31b39748c68cbf258e4de47a991b520163a9c6c48f530d1e3ef479a91b5201634947308d231d4e312ca0691dd127e4b0c76b8cc525d936266c48fe9277634929bcd28f1ea6397465f91b5201646347538f371ea61a3c7de8f351a4a4de4a0f8faf295e086ca0853bb9ea61a3c7de8f351a464eeca068f0323ba394c49f92c31dae4a8ca56934b1f9d4b0e6258e790dc24b0c960941f1be204bca579365284a3b8a76bcf951dae3dec4aa801519bd32fe8c68ea71cba3d4c3478cbf19822feca7f8fbd1fe24a54691828d207e4eec7818e53036e4a9c4018f951dae474c1b180150a662f6c87252959cba53fc7f88fe91ea61a3c7de8d8916e2330465f8ea7207e312c9dd92951e06293c0db87911cbe200c1fa90cd23a5397e5278e5f254a3a7ca568fcf190e219c7fe54ff998232fc7538f530d1e39847f88fbd29fe348c146903f27763c0c0db92a710060fd48e9843d219953fe7f88b711d4e))) (q (q (ReplayFast.packedGroup 3 0x357c6a4952b19ce1134ae98be319f6195485387eb25ce46643f98ba907ca25649ed92f31b82488c8679102a36b46d4963900b251e3a9c72e918ca51f4a3c7a9868f1f7a3cd492c8fcf25d23cdc9fd95d723b94fee72c8d2127f60b4449f800d17523b3c8148dc119bd575e8c68439251e33f424c90ef2bad4ba69748c4d2286575a92ccf530d1e3ef479a8d211cb249646938e351a72313c67392a91886349c75e90311fa5313e6278d211e6e30045f581b523ba39e4809800d1f2a377474f933aa55307049544beb989e3cdc5f581b5192134e66278d271cb2348471a918d1d4a00c46af870b1a7240542bb8edf19ce) (ReplayFast.packedGroup 2 0x3e5469095991d3e3d9471a8d27231a3d4c34795af0b2200c4a9995351aaa310c66e8f0329c2382c0cb8b532a7d3f3e7e78cfd27522dc42f68e591a422fbc9258c4d28024674ae98dab1eda378452786550b123f9485353a9a752354c98f81b719b233549858d3b20f54c2e7e7930b1a4e2dc48c68ea524ce)) (q (ReplayFast.packedGroup 1 0x319e6338d251ea646d47f88f530d1e3ef48138e591d4e463464393669cb339646908f530d1e3ef479a8b712526463475292831f2a4984acc8fcf2506) (ReplayFast.packedGroup 0 0x34948c690ab18ce34948c681271cb9)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x5000000002000040040041000000000020480000020040400000400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x5000000002000040040041000000000020480000020040400000400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
    exact Bool.eq_false_iff.mpr (fun a => (j6.mp) (eq.mp a))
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
    exact eq.mpr (j5.mpr trivial)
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
    exact Bool.eq_false_iff.mpr (fun a => (j10.mp) (eq.mp a))
  have b56 : plus l z d 56 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 56 = true ↔ _s 55 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 55 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j13.mpr trivial)
  have b78 : plus l z d 78 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 78 = true ↔ _s 13 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 13 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j14.mp) (eq.mp a))
  have b81 : plus l z d 81 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 81 = true ↔ _s 16 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 16 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j9.mp) (eq.mp a))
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
    exact eq.mpr (j8.mpr trivial)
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
    exact Bool.eq_false_iff.mpr (fun a => (j12.mp) (eq.mp a))
  exact peel_all [8,34,58,66,77,103,106,113,156,162,174,186,205,240,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b29,b33,b38,b51,b53,b56,b78,b81,b87,b93,b102,b120,b121]) rfl
