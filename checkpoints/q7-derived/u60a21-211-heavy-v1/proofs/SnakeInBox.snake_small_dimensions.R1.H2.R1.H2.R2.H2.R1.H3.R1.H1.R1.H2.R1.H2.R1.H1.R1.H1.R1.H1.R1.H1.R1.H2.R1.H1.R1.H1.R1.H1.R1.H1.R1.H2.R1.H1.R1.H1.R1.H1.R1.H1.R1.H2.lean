import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 119311441764563)) (leaf 1015176725534081272640691126410)) (.fork (leaf 4292909) (leaf 4506087))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 106115557138605)) (leaf 139105067163771)) (.fork (leaf 70927023611969) (leaf 99513654517813)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 53221707)) (leaf 133605897429091)) (.fork (leaf 112707257344069) (leaf 91818415939715))) (.fork (.fork (.fork (leaf 48453926946) (leaf 136904835899561)) (leaf 35736342700049)) (.fork (leaf 57449295) (leaf 4407683))))) (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 53286355050)) (leaf 56171187)) (.fork (leaf 136905641205941) (leaf 53401953))) (.fork (.fork (.fork (leaf 67627952005219) (leaf 137997098901595)) (leaf 4473301)) (.fork (leaf 4555201) (leaf 4342021)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 4563499)) (leaf 1188499817268446144018875940960)) (.fork (leaf 120406926319643) (leaf 767577834835439091427274178582))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 990414902064898750246649135120)) (.fork (leaf 35737416605737) (leaf 931005867666333557035696324664))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 57, 113, 121] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 54, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 16408554645524209763)) (leaf 124808194449539)) (.fork (leaf 812149115309177476872504115208) (leaf 56711925))) (.fork (.fork (.fork (leaf 4563499) (leaf 138005287166179)) (leaf 4424093)) (.fork (leaf 56908557) (leaf 140204578791547)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 445120127705)) (leaf 454248047345)) (.fork (leaf 4235779) (leaf 62129856700463))) (.fork (.fork (.fork (leaf 4538769) (leaf 4456849)) (leaf 4325657)) (.fork (leaf 732911281978543928618877485064) (leaf 100615985504407))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 447939044063)) (leaf 1084509830362490931464203714614)) (.fork (leaf 1049843277800734667185862017064) (leaf 478410187567))) (.fork (.fork (.fork (leaf 48934106603593) (leaf 1129071441495734758279226654792)) (leaf 46440415236)) (.fork (leaf 35738356211759) (leaf 4465183)))) (.fork (.fork (.fork (.fork (leaf 4489629) (leaf 97318389293101)) (leaf 103915996995637)) (.fork (leaf 110511187435657) (leaf 476665144109))) (.fork (.fork (leaf 4325683) (leaf 53002939)) (.fork (leaf 62129453998121) (leaf 39058595863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 57 49 113 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(incC true 11 22 4 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 35736342749209)) (leaf 48934106603603)) (.fork (leaf 767577834835412069279418597398) (leaf 138005152948451))) (.fork (.fork (.fork (leaf 470893077275) (leaf 4555261)) (leaf 103915996749877)) (.fork (leaf 4211023) (leaf 54893079)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 16084304263614980227)) (leaf 58384685)) (.fork (leaf 56187573) (leaf 4456873))) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 585)) (leaf 673482905652448238364382052360)) (.fork (leaf 86322065793051) (leaf 4309289))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 97318390276241)) (leaf 58006419)) (.fork (leaf 464852542219) (leaf 4571545))) (.fork (.fork (.fork (leaf 4456857) (leaf 110512261243017)) (leaf 4456945)) (.fork (leaf 1163737994057491022556762914902) (leaf 679)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 55040553)) (leaf 70927023743073)) (.fork (leaf 123709085556881) (leaf 950815326183454880137596502112))) (.fork (.fork (leaf 135805190037703) (leaf 18144022437911)) (.fork (leaf 4407759) (leaf 132506789388489))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(monoC true 19 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 140204444672215)) (leaf 121509793849421)) (.fork (leaf 44535388905489) (leaf 58384695))) (.fork (.fork (.fork (leaf 51809779796) (leaf 464584073995)) (leaf 871577492225609516479488393296)) (.fork (leaf 4424105) (leaf 123709890863261)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 136904835915945)) (leaf 469282267927)) (.fork (leaf 439213826761) (leaf 732911281978507899821858521096))) (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 827006209390692394298373619726)) (.fork (leaf 4522421) (leaf 136904298930391))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 43435608825863)) (leaf 4456961)) (.fork (leaf 50601672770) (leaf 44025258081))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 54499815)) (leaf 4407803)) (.fork (leaf 455456154355) (leaf 42951385169)))) (.fork (.fork (.fork (.fork (leaf 69823350956079) (leaf 53025075)) (leaf 42336097181701)) (.fork (leaf 76425118900227) (leaf 440556167885))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 681)) (.fork (leaf 29140078370853) (leaf 451026428647))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 85222151577731)) (leaf 54876693)) (.fork (leaf 453979579121) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 42817151055) (leaf 4260135)) (leaf 4596271)) (.fork (leaf 136901614297269) (leaf 140203907735759)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 469148033815)) (leaf 448073278175)) (.fork (leaf 141304358969569) (leaf 4424081))) (.fork (.fork (.fork (leaf 4424185) (leaf 53975463)) (leaf 35737416605713)) (.fork (leaf 80823433846787) (leaf 4211043))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 66524279136309)) (leaf 443509318355)) (.fork (leaf 1168683104938148213610415063128) (leaf 136903762043081))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 1158785629363652716749034913876)) (leaf 1084509830362490931463398277174)) (.fork (leaf 138003407855771) (leaf 136905775325399)))) (.fork (.fork (.fork (.fork (leaf 4440491) (leaf 1109271653573455062323789299776)) (leaf 4407799)) (.fork (leaf 4325697) (leaf 57252663))) (.fork (.fork (leaf 846815668756404478286534066198) (leaf 172)) (.fork (leaf 1010224360840251973481320841240) (leaf 140204578824415))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨(incC true 15 31 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(incC true 11 22 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 45099130993)) (leaf 139103322218701)) (.fork (leaf 673482905652448238364382035976) (leaf 4358465))) (.fork (.fork (.fork (leaf 58384681) (leaf 18144022454287)) (leaf 85218258313243)) (.fork (leaf 46734143692805) (leaf 128108474425541)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 140204578889967)) (leaf 436126442177)) (.fork (leaf 53823291506) (leaf 1104319288916514748262167855166))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 4473257)) (leaf 4555191)) (.fork (leaf 4227373) (leaf 67627683438643))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 103915728511021)) (leaf 439079592649)) (.fork (leaf 140204578660475) (leaf 136904835899593))) (.fork (.fork (.fork (leaf 43756789853) (leaf 4260113)) (leaf 732911280207620468745741565960)) (.fork (leaf 4424149) (leaf 48934106505287)))) (.fork (.fork (.fork (.fork (leaf 85218258280467) (leaf 4440501)) (leaf 52231030431771)) (.fork (leaf 1228113899115946189564484649072) (leaf 132506789404873))) (.fork (.fork (leaf 130307497500845) (leaf 26941189365777)) (.fork (leaf 4456887) (leaf 47830836387863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87, 79, 127, 31] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 4243717)) (leaf 140204578857083)) (.fork (leaf 469013799703) (leaf 136903761928345))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 66524279119897)) (leaf 18144022437905)) (.fork (leaf 101716972740661) (leaf 58384719)))) (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 673482905652448238364382052364)) (leaf 121510330736837)) (.fork (leaf 34638307647527) (leaf 470624609051))) (.fork (.fork (.fork (leaf 47832447049751) (leaf 56924943)) (leaf 62128917192781)) (.fork (leaf 80814775779332) (leaf 4555259))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 16516702610843853027)) (leaf 693292364427837485998026178568)) (.fork (leaf 990414902064898750246514917392) (leaf 1188499817268455153417690808416))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 1228113899115955198962762645616)) (leaf 1129071441495734758279361364040)) (.fork (leaf 136905372803273) (leaf 136905775440055)))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 1049843277800703140339202981928)) (leaf 653)) (.fork (leaf 1158785629363652716749034520660) (leaf 54319569))) (.fork (.fork (leaf 970605443289473469417939566600) (leaf 14844413698051)) (.fork (leaf 58186665) (leaf 43891023967))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,⟨(incC true 25 50 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [19, 23, 27, 31] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 113 117 125 (by decide) false) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 1257824460501553204927940493436)) (leaf 4309253)) (.fork (leaf 457201197817) (leaf 128108608643239))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 125909316690019)) (leaf 140204444672231)) (.fork (leaf 841863304062539150880236142612) (leaf 911196409186092210184164016176)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 30239724216359)) (leaf 66527500640329)) (.fork (leaf 4522497) (leaf 4243757))) (.fork (.fork (leaf 70926889525313) (leaf 1168690358751333830316596461656)) (.fork (leaf 434515632827) (leaf 140200686117023))))) (.fork (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 105015642841255)) (leaf 136904835801289)) (.fork (leaf 53332689936415) (leaf 134702322573365))) (.fork (.fork (.fork (leaf 52228882915343) (leaf 7129)) (leaf 41877512257)) (.fork (leaf 970605443289509498214958530568) (leaf 1138976170883411369896697168012)))) (.fork (.fork (.fork (.fork (leaf 4506029) (leaf 16516641038191779955)) (leaf 1049843277800734667185996464168)) (.fork (leaf 931005867408065628105368862776) (leaf 139104933028021))) (.fork (.fork (leaf 54663675) (leaf 4522493)) (.fork (leaf 68725718556749) (leaf 26))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 57 61 125 (by decide) false) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 50064736314)) (leaf 46732801122309)) (.fork (leaf 51407077454) (leaf 106115691389111))) (.fork (.fork (.fork (leaf 455724622579) (leaf 46173003905)) (leaf 1153833264669796396540917596242)) (.fork (leaf 16079734143533146123) (leaf 17044242358287)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 67627817787491)) (leaf 4260161)) (.fork (leaf 57105189) (leaf 4456897))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 871577492225609516479219892256)) (leaf 57269049)) (.fork (leaf 4243763) (leaf 56695539))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 55630449)) (leaf 69823350956063)) (.fork (leaf 575) (leaf 141303956119745))) (.fork (.fork (.fork (leaf 57285435) (leaf 58384705)) (leaf 455590388467)) (.fork (leaf 4506001) (leaf 141304358969585)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 4522395)) (leaf 114912858317001)) (.fork (leaf 29138736029701) (leaf 53188935))) (.fork (.fork (leaf 35738356211743) (leaf 1247920940039705221737177612408)) (.fork (leaf 68726792233005) (leaf 478275953455))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(monoC true 16 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(endC h 31 true (by decide))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 136904835670185)) (leaf 134702322458677)) (.fork (leaf 1010214688548219814063071363096) (leaf 4276579))) (.fork (.fork (.fork (leaf 4260137) (leaf 99509896421429)) (leaf 53332287332425)) (.fork (leaf 4424129) (leaf 124808731320451)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 58219437)) (leaf 4210999)) (.fork (leaf 693292364427837485998026178580) (leaf 463107498759))) (.fork (.fork (.fork (leaf 40132468775) (leaf 841863304062557166928214392852)) (leaf 136904835915977)) (.fork (leaf 72019286728707) (leaf 92919001391241))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 123709085556937)) (leaf 35737953542169)) (.fork (leaf 44) (leaf 70926889590897))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 87421711769627)) (leaf 4522465)) (.fork (leaf 1059748007188411278803332268172) (leaf 118210990497927)))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 125908377215173)) (leaf 4456921)) (.fork (leaf 121509793800269) (leaf 66527500509225))) (.fork (.fork (leaf 107211712913411) (leaf 66526963769417)) (.fork (leaf 136905372803303) (leaf 78624276406403))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 4440477)) (leaf 98)) (.fork (leaf 53205321) (leaf 4555265))) (.fork (.fork (.fork (leaf 4424193) (leaf 66528037642313)) (leaf 123709890928845)) (.fork (leaf 99517816021045) (leaf 4211027)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 4424089)) (leaf 4522491)) (.fork (leaf 113809185431687) (leaf 70925010083873))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 109410601984131)) (leaf 54335955)) (.fork (leaf 4309265) (leaf 137997233135739))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 119311307448473)) (leaf 4440573)) (.fork (leaf 48051224604) (leaf 4227345))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 112713163448397)) (leaf 106114751766697)) (.fork (leaf 85214231748619) (leaf 54155709)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 137996964618331)) (leaf 55958169)) (.fork (leaf 58384693) (leaf 56335047))) (.fork (.fork (leaf 17043571204103) (leaf 117110136316053)) (.fork (leaf 135805189939383) (leaf 101717107974297))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(endC h 25 true (by decide)),(monoC true 20 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [115, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 76424849481731)) (leaf 4522397)) (.fork (leaf 4276505) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 55450203) (leaf 47380054034)) (leaf 727958917284696619459446849542)) (.fork (leaf 130) (leaf 432904823479)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 649)) (leaf 141304224555201)) (.fork (leaf 57613155) (leaf 136905775554793))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 472369652513)) (.fork (leaf 767577834835439090877182820374) (leaf 4522393))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 454113813233)) (leaf 136904298930377)) (.fork (leaf 99516339658901) (leaf 112711552966797))) (.fork (.fork (.fork (leaf 99513654485029) (leaf 123709085573321)) (leaf 4506085)) (.fork (leaf 35737953558581) (leaf 140202699579599)))) (.fork (.fork (.fork (.fork (leaf 140204444672183) (leaf 141304358904033)) (leaf 55056939)) (.fork (leaf 1188499817268455153417153937504) (leaf 66528440148023))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 62128917192783)) (.fork (leaf 138005018599603) (leaf 1049828770395719859609753681960))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(incC true 27 55 10 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 58, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30238650327047) (leaf 109411541508227)) (leaf 132505178546321)) (.fork (leaf 4571573) (leaf 53746059))) (.fork (.fork (.fork (leaf 53598585) (leaf 58039191)) (leaf 4571537)) (.fork (leaf 112711552868493) (leaf 47782756376)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 62126769446957)) (leaf 114912724066449)) (.fork (leaf 4407767) (leaf 139105066262651))) (.fork (.fork (.fork (leaf 122) (leaf 473711993635)) (leaf 4506089)) (.fork (leaf 69826572574767) (leaf 127008962797667))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 438945358537)) (leaf 70926621139049)) (.fork (leaf 34636696870935) (leaf 4276553))) (.fork (.fork (.fork (leaf 4325761) (leaf 118207768879239)) (leaf 970605442699177659059233914888)) (.fork (leaf 121506572230797) (leaf 85218258280459)))) (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 133606435217507)) (leaf 58383297)) (.fork (leaf 448207512287) (leaf 26941055115281))) (.fork (.fork (leaf 53017886822) (leaf 4325717)) (.fork (leaf 5014110) (leaf 891386950410734484999266664520))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 3, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(monoC true 29 11 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(incC true 11 22 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 36, 116] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 443375084243)) (leaf 52822711)) (.fork (leaf 444985893593) (leaf 132505178579089))) (.fork (.fork (.fork (leaf 4489723) (leaf 140203907735783)) (leaf 56138415)) (.fork (leaf 935920755438411884356153589818) (leaf 452637237995)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 4342041)) (leaf 67627683438675)) (.fork (leaf 31339638497305) (leaf 4456929))) (.fork (.fork (leaf 112706183635021) (leaf 85221614641283)) (.fork (leaf 55401045) (leaf 70926620958809))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 4358445)) (leaf 106114751766673)) (.fork (leaf 70926889607261) (leaf 106115288703145))) (.fork (.fork (.fork (leaf 53926305) (leaf 1188490447982663666200514658400)) (leaf 72018749874179)) (.fork (leaf 131407143526567) (leaf 43433863553039)))) (.fork (.fork (.fork (.fork (leaf 460020114175) (leaf 121510330736797)) (leaf 30238650343447)) (.fork (leaf 141303956250817) (leaf 4473271))) (.fork (.fork (leaf 56548065) (leaf 1208304440598833875863278518376)) (.fork (leaf 4505993) (leaf 133605898084451))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 1163730740281207899548793618518)) (leaf 4440531)) (.fork (leaf 141304224751841) (leaf 18144022454295))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 53762445)) (leaf 112707257376845)) (.fork (leaf 83022322917507) (leaf 4506027)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 2163392811492445440261135065858036871672676356)) (leaf 131407277777123)) (.fork (leaf 136905775308983) (leaf 136904298930389))) (.fork (.fork (.fork (leaf 49796268086) (leaf 49259331630)) (leaf 141304358985919)) (.fork (leaf 4424161) (leaf 4391293))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 46574649350)) (leaf 4407783)) (.fork (leaf 137997233119323) (leaf 114912858316945))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 141303419248833)) (leaf 87421577486363)) (.fork (leaf 871577492225609516479488393248) (leaf 4571565)))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 72018481422339)) (leaf 53942691)) (.fork (leaf 52212482138) (leaf 62127843418185))) (.fork (.fork (leaf 4424177) (leaf 5021748)) (.fork (leaf 141304358985975) (leaf 30239321546759))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (missingC h 22 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 25841409253391) (leaf 4522453)) (leaf 123710025179351)) (.fork (leaf 53795217) (leaf 42414448713))) (.fork (.fork (.fork (leaf 435992208065) (leaf 737863646672391243276268879882)) (leaf 74225826193411)) (.fork (leaf 95111849844781) (leaf 4538781)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 4571571)) (leaf 4473241)) (.fork (leaf 4432411) (leaf 55417431))) (.fork (.fork (leaf 136905372803241) (leaf 52228882915351)) (.fork (leaf 66526426767385) (leaf 1188499817268455151218130681952))))) (.fork (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 767577834835439091427274276902)) (leaf 45631544647683)) (.fork (leaf 53008689) (leaf 134702322065461))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 53332287348761)) (leaf 110510650499207)) (.fork (leaf 68727329169461) (leaf 132504104607917)))) (.fork (.fork (.fork (.fork (leaf 4538837) (leaf 1208304440598833875863278780520)) (leaf 1054795642494563965795006758954)) (.fork (leaf 58399683) (leaf 4440499))) (.fork (.fork (leaf 58384665) (leaf 693292364427729395758477246472)) (.fork (leaf 52229017165851) (leaf 841863304062557166928214507588))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 7] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 5 (by decide)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 11 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 124807791796355)) (leaf 464718308107)) (.fork (leaf 4243837) (leaf 55777923))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 4366867)) (leaf 95115071070253)) (.fork (leaf 70926621089897) (leaf 4505987)))) (.fork (.fork (.fork (.fork (leaf 16512136888808595571) (leaf 130306155323469)) (leaf 46843117578)) (.fork (leaf 4571549) (leaf 466194883345))) (.fork (.fork (.fork (leaf 129207851573347) (leaf 106115288703129)) (leaf 121510062301261)) (.fork (leaf 1267728283084202655529647472768) (leaf 4424137))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 118209782145159)) (leaf 45501833335)) (.fork (leaf 57662313) (leaf 130305886822477))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 836910939368709853920291733522)) (leaf 135805190037671)) (.fork (leaf 4473315) (leaf 48933972287513)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 34636696870927)) (leaf 445254361817)) (.fork (leaf 464449839883) (leaf 84122371432583))) (.fork (.fork (leaf 44964896879) (leaf 55024167)) (.fork (leaf 4538839) (leaf 127004935774343))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 57 61 125 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 57730333745221)) (leaf 98416693764227)) (.fork (leaf 4473321) (leaf 46732801155093))) (.fork (.fork (.fork (leaf 54696447) (leaf 57629541)) (leaf 4227333)) (.fork (leaf 30238247673863) (leaf 4473299)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 53331750395921)) (leaf 629)) (.fork (leaf 4489725) (leaf 139104127590573))) (.fork (.fork (.fork (leaf 134702591025205) (leaf 140204577906811)) (leaf 15976151900248694787)) (.fork (leaf 1044890913106887354177939357734) (leaf 42280214599))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 4227369)) (leaf 639)) (.fork (leaf 58384725) (leaf 140204578693311))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 132507057823917)) (leaf 792339655980340863884071403552)) (.fork (leaf 473846227747) (leaf 693292364427837482149534138376)))) (.fork (.fork (.fork (.fork (leaf 467537224469) (leaf 48934106112023)) (leaf 99513654485013)) (.fork (leaf 437334549187) (leaf 4260121))) (.fork (.fork (leaf 123709622493337) (leaf 467805692693)) (.fork (leaf 54494462076) (leaf 762606125262424593148619816980))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 52] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(monoC true 27 8 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 112705378295821)) (leaf 1247920940039705215139034103928)) (.fork (leaf 92918464454791) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 693292363247137775041065943048)) (leaf 599)) (.fork (leaf 473577759523) (leaf 132506252353681)))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 53332287299657)) (leaf 130304007577645)) (.fork (leaf 45636067449) (leaf 58384765))) (.fork (.fork (.fork (leaf 139105067229307) (leaf 138003542139035)) (leaf 106115691372703)) (.fork (leaf 56531679) (leaf 132506252353741))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 1267728283084220674327277469824)) (leaf 4555181)) (.fork (leaf 99515801968661) (leaf 56498907))) (.fork (.fork (.fork (leaf 56367819) (leaf 437468783299)) (leaf 470758843163)) (.fork (leaf 70926889525345) (leaf 34638307647519)))) (.fork (.fork (.fork (.fork (leaf 99516876496949) (leaf 4358443)) (leaf 136905372803301)) (.fork (leaf 137997098901619) (leaf 1010224359954776731096469012504))) (.fork (.fork (leaf 55614063) (leaf 125907840344261)) (.fork (leaf 53331750395977) (leaf 55974555))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(incC true 4 8 3 (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 57990033)) (leaf 911196408632676376074215096368)) (.fork (leaf 58203051) (leaf 141304224768245))) (.fork (.fork (.fork (leaf 4588005) (leaf 4309347)) (leaf 671)) (.fork (leaf 58384761) (leaf 4407687)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 4571575)) (leaf 39035280089091)) (.fork (leaf 4588017) (leaf 132506252353743))) (.fork (.fork (leaf 57056031) (leaf 136905641074869)) (.fork (leaf 615) (leaf 138004750229731))))) (.fork (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 4555237)) (leaf 99509896388659)) (.fork (leaf 51132995575877) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 57793401) (leaf 732911281978543932467369508872)) (leaf 4268551)) (.fork (leaf 135801968320663) (leaf 66524816023605)))) (.fork (.fork (.fork (.fork (leaf 44535523155985) (leaf 53332287234073)) (leaf 990414901474535384244131266576)) (.fork (leaf 4538777) (leaf 29140078338053))) (.fork (.fork (leaf 7194383321030331514884) (leaf 4210983)) (.fork (leaf 4506061) (leaf 4473337))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 28 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [83, 75, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 40266702889)) (leaf 4210987)) (.fork (leaf 42334217707533) (leaf 4424073))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 123710025113807)) (leaf 4555235)) (.fork (leaf 655) (leaf 4407707)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 141304224686305)) (leaf 4276521)) (.fork (leaf 35737416622125) (leaf 451160662759))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 30239724199943)) (leaf 119311441764553)) (.fork (leaf 1129071441495703231432567619656) (leaf 4292929))))) (.fork (.fork (.fork (.fork (.fork (leaf 1267728283010415679234809266304) (leaf 140202833862863)) (leaf 1143928535060736335292688089166)) (.fork (leaf 4530727) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 135805726941411)) (leaf 31339772813337)) (.fork (leaf 91818818592899) (leaf 70926084087873)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 46734412161093)) (leaf 127005875314855)) (.fork (leaf 129207986053219) (leaf 141304224751857))) (.fork (.fork (leaf 4440533) (leaf 4571563)) (.fork (leaf 139100905971885) (leaf 70927023743041))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 35738356146207)) (leaf 965653078595662189055595044870)) (.fork (leaf 70927023349823) (leaf 133606032564323))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 4506057)) (leaf 132506789159081)) (.fork (leaf 55073325) (leaf 116008879808643)))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 70927023808609)) (leaf 53330676293649)) (.fork (leaf 641) (leaf 792339658304644129070137147424))) (.fork (.fork (leaf 109411004637315) (leaf 43488321625)) (.fork (leaf 940910596906454227163330347068) (leaf 53332555735117))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 4440571)) (leaf 4530727)) (.fork (leaf 4522451) (leaf 55990941))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 1105924)) (leaf 4301323)) (.fork (leaf 52883652708) (leaf 455858856691)))) (.fork (.fork (.fork (.fork (leaf 16404050496141025379) (leaf 5021876)) (leaf 56892171)) (.fork (leaf 4227417) (leaf 55810695))) (.fork (.fork (leaf 120407060602907) (leaf 62129722466349)) (.fork (leaf 645) (leaf 1109252612881106658073752371264))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 57 49 113 (by decide) true) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 66526963769429)) (leaf 95111849811981)) (.fork (leaf 851768033450251791294590943256) (leaf 4440451))) (.fork (.fork (.fork (leaf 16512198461460668643) (leaf 4456841)) (leaf 911196409186092209084383756336)) (.fork (leaf 4522457) (leaf 226)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 140200686117047)) (leaf 51944013910)) (.fork (leaf 1143928535577249675705230868558) (leaf 1267728283084220669928156954752))) (.fork (.fork (.fork (leaf 4571585) (leaf 4489665)) (leaf 476799378221)) (.fork (leaf 792339658304644129070137081888) (leaf 1158785629216065251710269030484))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 87421577420827)) (leaf 127008023060679)) (.fork (leaf 4292907) (leaf 54483429))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 57432909)) (leaf 139104127393965)) (.fork (leaf 101716973658265) (leaf 475188568873)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 58384737)) (leaf 4456927)) (.fork (leaf 70927023825015) (leaf 66528306077785))) (.fork (.fork (leaf 53565813) (leaf 69825498701855)) (.fork (leaf 4301323) (leaf 95118293082253))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 113 117 125 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 3 (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(endC h 47 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [58, 52, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 61027123585067)) (leaf 66526426865737)) (.fork (leaf 647) (leaf 100615582834823))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 54843921)) (leaf 473980461859)) (.fork (leaf 140204713140347) (leaf 112706183602245)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 139104664461493)) (leaf 138004616012003)) (.fork (leaf 136904298930329) (leaf 4440549))) (.fork (.fork (leaf 57729796874309) (leaf 4538755)) (.fork (leaf 114912724033613) (leaf 2698708711537573147103288501221146424141955106))))) (.fork (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 625)) (leaf 120407194820635)) (.fork (leaf 4456839) (leaf 39192829977))) (.fork (.fork (.fork (leaf 4538779) (leaf 11545744547843)) (leaf 767577834835439091427274276886)) (.fork (leaf 437603017411) (leaf 4555249)))) (.fork (.fork (.fork (.fork (leaf 846815668756404478836625522710) (leaf 812149115899509319876720754696)) (leaf 250)) (.fork (leaf 62127843385361) (leaf 472235418401))) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 4235779)) (.fork (leaf 99509627953173) (leaf 4407723))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 52] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel)),(carry (leavePort h 48 (sub (by decide)) [50, 51, 53, 57, 33, 17, 114, 115, 117, 121, 97, 81] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 1 (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 10] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 4588003)) (leaf 129208120270947)) (.fork (leaf 47834058006599) (leaf 43085619283))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 443777786579)) (leaf 4325755)) (.fork (leaf 132506789388457) (leaf 112705109844037)))) (.fork (.fork (.fork (.fork (leaf 141303956250857) (leaf 105014032031887)) (leaf 4588001)) (.fork (leaf 66526426865689) (leaf 1193447346517305449837751713954))) (.fork (.fork (.fork (leaf 450892194535) (leaf 657)) (leaf 141304224751809)) (.fork (leaf 123709622493385) (leaf 4456895))))) (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 1084509830141125496230477217846)) (leaf 87420906365063)) (.fork (leaf 99509896388629) (leaf 757673105447744466510940487698))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 141304224768237)) (leaf 25839664226311)) (.fork (leaf 101716973494325) (leaf 26941189365801)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 56875785)) (leaf 931005867666333555936184696888)) (.fork (leaf 4243811) (leaf 4334095))) (.fork (.fork (leaf 44535523156041) (leaf 58384727)) (.fork (leaf 4424169) (leaf 48934106603545))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(endC h 42 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1163737994057486516208356474966) (leaf 56154801)) (leaf 53332690001951)) (.fork (leaf 461496689413) (leaf 47245819920))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 4465183)) (leaf 70926889394241)) (.fork (leaf 48856629288) (leaf 50467438656)))) (.fork (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 53332287348821)) (leaf 110512261111943)) (.fork (leaf 127007083520135) (leaf 4342033))) (.fork (.fork (.fork (leaf 4325685) (leaf 4555257)) (leaf 55827081)) (.fork (leaf 138004481663099) (leaf 53385567))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 72019286745091)) (leaf 114912455172233)) (.fork (leaf 4555179) (leaf 4227433))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 56515293)) (leaf 54680061)) (.fork (leaf 61026049810471) (leaf 53689057392)))) (.fork (.fork (.fork (.fork (leaf 70926621089857) (leaf 117110136348821)) (leaf 4596271)) (.fork (leaf 68727597867061) (leaf 54628696190))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 141304358969537)) (.fork (leaf 457066963705) (leaf 466060649233))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 55] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 6 (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 57072417)) (leaf 4489643)) (.fork (leaf 4358513) (leaf 99513654485043))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 643)) (leaf 91819355463811)) (.fork (leaf 583) (leaf 1247918824308831417896466317432)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 461630923525)) (leaf 1158785629363639204299945443412)) (.fork (leaf 443643552467) (leaf 1228113899115955198964373520496))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 112705378295877)) (leaf 4506063)) (.fork (leaf 1104319288879598739917588643902) (leaf 72019286777859))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 107212249784323)) (leaf 4587989)) (.fork (leaf 127008828317795) (leaf 133))) (.fork (.fork (.fork (leaf 54352341) (leaf 66528305913909)) (leaf 136903762026697)) (.fork (leaf 4358505) (leaf 1143923699357457876775989264462)))) (.fork (.fork (.fork (.fork (leaf 123709890928797) (leaf 1247920940039705221737177874552)) (leaf 101717107974313)) (.fork (leaf 4588027) (leaf 5014111))) (.fork (.fork (leaf 31339772813353) (leaf 452771472107)) (.fork (leaf 99517413531813) (leaf 70925010280481))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 64, 16] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 4489645)) (leaf 57088803)) (.fork (leaf 132506789404841) (leaf 70927023825007))) (.fork (.fork (.fork (leaf 42145980485) (leaf 4374849)) (leaf 53331750412365)) (.fork (leaf 4555177) (leaf 53328528793617)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 85221748859011)) (leaf 123709622509769)) (.fork (leaf 132503030833297) (leaf 58384657))) (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 38655893521)) (.fork (leaf 139103053652125) (leaf 673482904471784551806394269704))))) (.fork (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 42334217674757)) (leaf 955748349207967563039883952259)) (.fork (leaf 1079557465668652625655670014100) (leaf 57826173))) (.fork (.fork (.fork (leaf 4571523) (leaf 931005867666333557036501762104)) (leaf 55433817)) (.fork (leaf 123710025162959) (leaf 119310501748873)))) (.fork (.fork (.fork (.fork (leaf 475054334761) (leaf 62125695688749)) (leaf 4456953)) (.fork (leaf 132505178595533) (leaf 827006209981051255601953849358))) (.fork (.fork (leaf 4489697) (leaf 475322802985)) (.fork (leaf 57645927) (leaf 58384753))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 100, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(endC h 55 true (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 52642485)) (leaf 137997233119347)) (.fork (leaf 623) (leaf 4424141))) (.fork (.fork (.fork (leaf 4506097) (leaf 4268551)) (leaf 452368769771)) (.fork (leaf 53959077) (leaf 133606166782051)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 136903762043093)) (leaf 4407719)) (.fork (leaf 68727060930605) (leaf 4522489))) (.fork (.fork (.fork (leaf 4571561) (leaf 103916265447477)) (leaf 56351433)) (.fork (leaf 132507057627309) (leaf 54712833))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 4489713)) (leaf 136905775440087)) (.fork (leaf 4440475) (leaf 138004481728683))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 633)) (leaf 53582199)) (.fork (leaf 4432411) (leaf 460154348287)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 990414902064898750246649167888)) (leaf 66526426882133)) (.fork (leaf 4358441) (leaf 4587991))) (.fork (.fork (leaf 807196751205662003570263212038) (leaf 742796666782183246296282071052)) (.fork (leaf 54303183) (leaf 16084238292916330507))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 43, 51, 3, 99] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 62127843434573)) (leaf 35736342749201)) (.fork (leaf 70926621024345) (leaf 4506023))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 120406926254107)) (leaf 136901614280857)) (.fork (leaf 4497955) (leaf 134702322327605)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 15971647750865510403)) (leaf 122608365592731)) (.fork (leaf 128106594902153) (leaf 4505999))) (.fork (.fork (leaf 4407791) (leaf 440690401997)) (.fork (leaf 24740152582149) (leaf 141303956250849))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 114912724066501)) (leaf 53332555767885)) (.fork (leaf 117111747322053) (leaf 871577492225609515379708264480))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 4407695)) (leaf 97318390243373)) (.fork (leaf 100615985488007) (leaf 1084492905179650891422031331382)))) (.fork (.fork (.fork (.fork (leaf 673) (leaf 4505991)) (leaf 1109271653573455062324326301760)) (.fork (leaf 123709622509721) (leaf 43354087511))) (.fork (.fork (leaf 4374801) (leaf 1010224360840251973481186525208)) (.fork (leaf 53778831) (leaf 990405230067978467210733617168))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [64, 52, 44] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(incC true 6 13 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1223161534459014884902751813742) (leaf 70926621089889)) (leaf 70926889607285)) (.fork (leaf 62125695672361) (leaf 4473289))) (.fork (.fork (.fork (leaf 4227393) (leaf 4440525)) (leaf 4456943)) (.fork (leaf 1223161534422098876556561989742) (leaf 4243797)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 985462537371051437238592258062)) (leaf 87421443301511)) (.fork (leaf 58022805) (leaf 1129071441200555326253214793800))) (.fork (.fork (.fork (leaf 4506083) (leaf 4407779)) (leaf 70927023808625)) (.fork (leaf 54532587) (leaf 135805324288227))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 4538849)) (leaf 43432789811215)) (.fork (leaf 1247920940039705221736103870584) (leaf 931005867666333557036501631032))) (.fork (.fork (.fork (leaf 476933612333) (leaf 99517815234611)) (leaf 14844816416771)) (.fork (leaf 665) (leaf 846815668756404478836625522758)))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 138005018534011)) (leaf 134705544077493)) (.fork (leaf 631) (leaf 125906229502117))) (.fork (.fork (leaf 57465681) (leaf 139103053717709)) (.fork (leaf 127008023044231) (leaf 57809787))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 87, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 26 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [107, 115, 67] (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 127007486189767)) (leaf 70926620958785)) (.fork (leaf 4587981) (leaf 110512261177481))) (.fork (.fork (.fork (leaf 114912723574861) (leaf 132506252353737)) (leaf 4440493)) (.fork (leaf 47830836371463) (leaf 467671458581)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 577)) (leaf 673482905652376172523805573128)) (.fork (leaf 4456905) (leaf 41743278143))) (.fork (.fork (leaf 136901614280873) (leaf 1109271653573446052925511303232)) (.fork (leaf 141304358772929) (leaf 123709085573325))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 92919001325703)) (leaf 4407743)) (.fork (leaf 53330676293663) (leaf 4587993))) (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 70926889590881)) (leaf 435857973953)) (.fork (leaf 1228113899115955198964373258352) (leaf 123709622395033)))) (.fork (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 1010224360840251973481320742936)) (leaf 841863303177095435342177665044)) (.fork (leaf 140204578824383) (leaf 38521659407))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 4211015)) (.fork (leaf 4587977) (leaf 139105067032699))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 3, 43] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2cda5d0c609166d2e7e1568b36973b1dcc59b4b9b88ca2cda5ccc10b166d2e5e4248b36972b152c59b4b9383ae2cda5c8c375166d2e3e59a867d166d2e3659a8319166d2e2e3f18b3697132cdc2718b34970f2cdc0ba8b34970b2cdc1238b3497072cdc3808b3497032cd41fd8b3696ff2cdc0588b3496fb2cdc4928b3496f72cdc30b8b3496f32cdc2398b3496ef2cdc4af8b3496eb2cdc379826493d727ac59b4b73966e094c59a4b71880a2cda5b7c623166d2db61628b3696d7195c0da4b698c06135429686d5044e209c09887d310aa0f9c0374b678ed609c25b2c3ab07c52d8e00a8b5f865e12f2593cb27164625e401c853b053e0aa4119815f0cc22cb25b0cac9108218842758ac5157e2d845918979164e2b2c562823302be2d5c33082dd165a100c15483210a7610dc121811116bd2d8614f80390486044459fc36b167e07325afc4b103992d6640b8ac516b12d7610c81cc96b7205c5acc88903992d5e5918979145a28a4119815f0cc22caa5aac54f12a52d4e45f85b704b12d464788b51135626b442e848300f210b25a8cb21101e036c39a807910ba26c42414b4f964625e4119815f0cc22cc25a6cb45139a137448e854f01522ccc4a9821500f2120c53b8254969718345a2c1db16931e9c10a88f1168e2d244d689b116892d265a4827d0d8a1e9c1718215126a01e452284829693036c216880f164226ac42e8a3f1482120c49a85e105c61b125a3c9af13662d164b58b2110ba2d0e39a880e96830a7c1b183f6967f12c439f4b3d94f22cf259cc8170b0a222439f8b38967b26242d7825496770ee42414b3986d62ae40e64b3591d62cd259bc5dd166b1b5c1e64b339396095453a893496632bf45818b2f87c628943734b2d944e28ac595c3e315f61b9a594cb29158e2102594c2a9144e210457f83e2964f2434592c8a5164725e417e4b218cae158258fc66309f52c7617f84fa96371f2427d4b19915213ea58bc59d09f52c561ee84fa962700ec27d4b11928e13ea587c63309f52c360ff84fa961713ec1d3818c961313ec46f818c960f13ec134818c960b13ec390818c960713ec20c818c960313ec3ff818c95ff13ec280818c95fb13ec0c9818c95f713ec19d818c95f313ec1fa871a95ef13ec055871a95eb13ec490871a95e713ec308871a95e3156c2e44aef83d21722576c6a30b912bae1c785c895d3014c2e44ae792c61722572c71b0c9e13ea571c71b0f6613ea570c71b097613ea56fc5430e352b760e8871a95b70db438d4ad992961c6a56bc6390e352b563cf871a95a7127438d4ad18e521c6a567c0cd0e352b36343871a95971c6c3f6841495931c6c0c18414958f1c6c4668414958b1c6c12b841495871c6c387841495831c6c2038414957f1c6c49c8414957b1c6c315841495771c6c165841495731c6c3c68414956f13ec0d480c6956b13ec1a480c6956713ec00d80c6956313ec4c980c6955f1c6c3928334955b1c6c210833495571c6c065833495531c6c4018334954f24042e44aa5856e1722551c77d0b912a8623685c8953f044c2e44a9d90a2172254dc5550b912a661b285c8952f17242498264952b17240958264952717244348264952317242b78264951f12bc0634a8d8286031a545c887018d2a261a680c6950f00840634a858802031a541c0c7125e1fe2540c0c705821fe253fc0c708f61fe253ec0c710b61fe253dc0c70aba1fe253cc0c703d61fe253bc0c707221fe253ac0c700aa1fe2539c0c712ca1fe2538c0c70e560cd2537c0c708460cd2536c0c7019e0cd2535c0c710120cd2534c6750b91299e18685c894cb1f6c2e44a63866a05ac0634a61866a22dc0634a5f866a16b40634a5d81b20cd252dc80d0669296628b833494af06ac19a4a5586960cd2529c01d066929464ca8334949f1a0419a4a4d863a0cd2525c7e50669292619a88570001291e19a81e50001291619a83890001290e19a804f0001290619a864b000128fe19a82f1000128f631b818c94770b6c0c64a3984da063251bc41f031928d60c689a309f528ce0c6868d09f528c6196818c945f063446a84fa945b063412e84fa9457063420784fa945306344a084fa944f063416984fa944b06343ca84fa944706343d48414944306342568414943f06340a08414943b0634442841494370f141324a198bd6099250bc28f04c9285620a84810e35284e0f88414942305241324a0f911a0992506c58904c9282e10f826494131b341324a0787820992502c8f704c9280e2f4826494030a2c13249ff8e8e09924fec26500d617224fdc26511c217224fcc5cf04c927de132841b0b9127d613285030b9127ce13281950b9127c6132833d0b9127be13280090b9127b613280bf0b9127ae1f8826493d313a43fc49e782f21fe24f2c8c30ff1278e2de87f893c309343fc49df8e0a1fe24eec3fd0ff1276e05a87f893b324a43fc49d78c3a1fe24eac7f90102031a4e9c7f90e9a031a4e8c7f901d2031a4e7c7f90a52031a4e6c7f906aa031a4e5c7f90056031a4e4c7f908fa00024e3c7f90abe00024e2c87704c9270e105826493830ebc13249bf800217643fc49bd896600024ddc97b000126e60008835066926de000853d066926d60008797066926ce0008867066926c6000856d066926be00083a5066926b60008069066926ae00088dd0669) (ReplayFast.packedGroup 6 0x174c64e4d3398322692698c98d015934be273819a9a5b12843934d2b96b213aa66dccdb04e134a62c7874f040933be67788409a4f25742604c7198e216fa692c8050e5a13d2691c09d07c62c8c2fb4c9d97e219a464e4d21854e014268fc98d160a11443738d1d8f8a0f62598c4cd04660a7c33b836308a20aa41ec859b0f8a2cc2682cc191a0932b62878cac9957061c6554ca990c232a266eccdd00452c9e59385b4969708b45a54cdf99be09425a7cb4f0bc52ca659484b09a370aa43b383630df534266848832967f2ca459f4cc3924626341544c7983a615dc63c8cc30d7a153c2a2827118d631046234d1984e2345e2a286bc9a2b2bcc57b82d89a272fb45788bf7107231d41518d11865e1502687c7b51a1b11ac0014cdb8726336a685c7d307cd34263738d078f8a1b82682ca1d14420012681c0b71a03048419b4cbb982e32ea63ccc79169533fe197861e99eb28ac5808b0716160f8c3738cf5108133f6370892310661f7a596c4cd07b2166c3e28b2c965711441ec859b0f8a2caa67dc95b04320732679c24b0bf132765de8c9c98f7239463d4c37986e0aa457e8ca50aa633cc1f14cf98df61d9a65ecb09197a0aa263dcbbd17f21f4464e4cd18cd63342642cb4b190a2d2463d870c99ef092c4954cf59866154c679c59b07ee114433b4cf18d321b22677c3f70aa531de63b88d099db2fb441c4c7b968e31ec1934b4797762d1a675c34f051933a614b812319cf01842ca4ce5824601844504b37980e2cda671cc1b01f52cd64988966966f0ed43608b37022e2cd2670cc1b0391337e4cc8cdd850a2d3e0a28b299652090c593c039164e2d3c14f4ccd813e1f4c666882699b7163c082844119b319ac3754cd787de0c3c14b8cc19982165266ac66b0726334e2c7844096b72d6c3f3803e99a308e40374b2586c62c9404e4ccf91821dea666c58f112e1104098866b198e08e4137806e99972f7c1304cc989ce1942663c94917a618d2662c7110f1d330e48e84dd08922284660c061100a048c39684f5081132fe204812300c132f65808b0b07c62d064208b231682154a63ccc79045932ee5388aaf156a2bdc0cb4cb981c6231a65bc8d1196b1b6405e856712e132ce39f84ea9653077c0888b2907ed32760388961193a1aea658c0e306d532be6148432995b170c655c93b03f232a632d83cf1695329e4b5885c994b2b1c4204ca3826201bc44b83e71943209c3e94c9f89ce063a64ec761057d326e3b6820499330cbc4274c9788d6043a636ca6718d932565dd818a992720140ce872d0fe1322664489ab10ba10b45a684490db225c42b380bd11a203444024c9194660eaa647cbbd157e0c9434282bd124e1e0429f8baf14be298c54c4c8d89f2293c1304c8b93822ff417d89d982aa27641144c899642203c06d8b4d08921b644b88567017a23440688804990f310449a4c85923a13742248c838db220144b880d10ace234405e4c81947e120a63fc95318fb153c378825498f708b463cc9710ace02f44688c7781a22012626cc4d135131d660c826f10aa2edc0974c73866e31a40c24c718682048442f4b4797ca1fd259dc9b516762d1a637cba504fe1d2c1cd4b33861e19041bd854f0de22cca636c62d030931ae5218a4716a131a646081a098cf299c578842905a21de262dcc5b0ef1319619789a898c71d8448f4c618362205449386ad0981317e1a783d098bb23041a04c5b923e1d844d04c5989ce143262bc62d0ef131563b081ca98a7072c3b084f698a31ab442f8927118220541a081b1179216fa627c61f189b0cbc00a4c4b868a11ac0074c4993520cbc4cd4c479492272c49a4c45923a153a621cb4509ba11240c04c4192a608525a5c181105a05b45a54c3f957e2b141b581cd1112038a594c841158e2bfc5828b2918661b9c5128a2b18792ca633b84510466166c14f8363165130f61f182a9164630ee14f8362987330cc3734b3f957e2b1459f4c3784660a7c1b183f70702154c4918841131a2bfc61ac4510b360f8a619c9790cc12c8e591815e964b2c9404a4b4581522d125a4c84d169130c632b889c985f02444824c2d8be20a4a615c751088530a60778828984f14cc0e14c2586be00d2611c9870ce1308618587d8983f13640b44c1d916a16aa60dc23b0ddd30661f580a4982f245c3034c1585561dc2609c463021130464a7863c981f0b7c3d14c0d894604da605c87b0af1302610786be980f0ecc03a4c0581aa202a601c513034930064c8867a97ff0c5c3f04bfd917e16da5fdc2450dfd2fe626f8b3497ef05c459a4bf591762cd25f9c5b316692fc61208b3497df1be459a4bed966a0f2c2e44beb966a02342e44aa7954e2cd25f4c52f16692f9e0df8b3497cb0d6c59a4be380622cd25f0c98316692f7e3368b3497bb0c2459a4bdb8faa2cd25ecc4d716692f5e0b38b3497ab09dc59a4bd3966a1cbc59b4bd1966a109459b4bcf966a034c59b4bcd966a144459b4bcb966a068c59b4bc9966a0d1c59b4bc7966a005c59b4bc5966a263c59b4bc3966a19e459b4bc1966a0c5459b4bbf966a138459b4bbd966a1b7c2e44bbb966a0f5c2e44bb991ce2cd25dbc5d516692ed613a8b349767195c2a64bb18cae0de25d7c65708ee0cd25d6c37d166d2eae4ab8b3697530b9c59b4ba7966e00dc1324ba5966e19cc1324ba39232)) (q (ReplayFast.packedGroup 6 0x2abc5548c330f8a166c34983e3174e32446e2cb8f175a04c45dc84969ba7074c2bb8c3f08a22b244208ac516ba1a645f58c6b042a2b2c5248a47144a28ac1f182a90b360d8c26686fb11b61d9c2cc818119ae04346ca85db188e3744298803312a6189c04c846914ca374a6eacc2f1b0a1af4021860309aa14b4045865314f2372416e82c315922c8c59f87e7007e13ac49889670daa209c3e9809f03a615dc1f38227118e30fc2fb845115962c342b882bd06d21e0c2908beb18d608545248a471baa30bc6c286bd0086180c26a852d0116194c53c8dc905ba0b0c5648b23167e1f9c01f84eb1262259c36a88270fa60f9c04f8227118e30fc2fb845107b22b2c5868571057a1e0c3448c1f151223b40988dc503a615dc61f845118d608545248a47144a0f8c2cd84cd11b6060466b810d1b2a176c623895308d2307c61785831b963074298835d07a6228c06e806f0c4e1c343bb8aa516a537163738c330f8a166c34983e3174e2eb450d8b649bab373c6ea8d850d7a010c30184d50a5a022c3298a791b920b7416188c715922c8c5658c3f08a230cc2cd83e303022cfc275893112ce1b5441387d3013e074c2bb88050e5a13d4204812300c2165414b830f18d6085462389530a9e1bc466b8469148e29240868d95174e0f643e28693128a30bc43a87e70bee2c342b882bd0c1e14845568aa914d22bac3bc8a1b0c5a37145b286270e4e2e0c6b78a0d00b937563738a2507c6166c26688db0302335c0868d950bb6311c4a984691ba2189c5328dd501ba374a6eacc2f155e2aa4019835d182a30746e58cc70261374e0d88bb50e19374639b88a30065373e6c286bd0086180c26a852d0116194c53c8dc905ba0b0c5648b3f0fce00fc275893112ce1b5441387d3013e074c2bb8227118e30fc2288acb161a15c415e83690a422fac6358aaf1552292452386130f5611bc1f181310b36331c5dc84cd1866307446d86e70302335c0868d950bb6261439b81b114ca189a6e6c52500dd372e6178aab1552372c292881b00de027404385589b972aac554853106ba0f4c45180dd00de079c31382e10e19372651483e31b0a1af4021860309aa14b40458653145a1b9c6e48c33118e166c2288c3e9b9329e416189cf05b9371e60c8aaf155204645f9879a9b8b30bc5d382ed12ba027401f8ba90c2632426e1c5d7065536465178a2d145236426e0cc0710f936fe61786d0968b2d1412a4dbd980208926ddcba501e228040fa4c85948609c42a286bd1802060463c8c8510fe0c9a621ca79188609526dcc38d086532ae0688caa9b6f333c0d04c7f8da62f2447f4b33861e0fbc0868b331b2609f42bf813d16a2291453b8c7f126936d636c89710ace02f446880d10aee21d4396872709ea2e646724db392a615fa6d8c90f0d7227e26d7c48b07b61e2c0fa89db00b936b62b5848a9b57122c2b5878a9b53301c2bd4da78f0a259a6d2c6d5104d368e4f581fa9b432e945cc842f00b92c9659282a89b3f195c0ec4d9d97d62ed45348731036135be6b782549943027c36a8ca09b372c1c4db82710302322435e8545013e1f4c41386d512ce24c44e782dc9b33304c5558aad0535365e22c8b810bf935ee6028d7a98af2bac62b4d95808a12a409e8b3b06f624d25acc585086e0c8405c81ed02a60a4401785a7108a1dac37582710cd62d6422084eb0b1e18841c94d9381b610b4407885d13562c826c8cc37165b2d0461c4b31965a2cc26c7c545041136364b886d89b1713d465fccbf0b292946608896114a2156267ec3e30dce1f1467e4d89942e0d4c06f4c3b954e302c3f54b57945e2d5c61d82a89b0f074c2bb4d85948632240c04d83954e302c4644b5595062a0453c830f1666220412a8b3b0de22d5449a4b2f80c62e0c3e04b2384662c8c6198b2e9b032ff408387370f6d32de0688cb69aff32b44024d7d88d60d126bdc7a5168d35e62098bcb11ad35de6058ba513ba27a42b149bd93d626f42b44d75980a1e946b54d6d98162e946b64d738ec6174407f4d7180fe2bac5fe8a4714860c9400782bd049625bc1a2810f119e25645fd8709113d35be5348beb0e6e146401f870d0e622ed40d84d6d90222e6c2b14d6b97761fd46b4cc4d16a5313e6ac8c4f16a531a61a08c6916a5359e60183a29acb2ff4501854702a9358e43a87269ac3145463a4d5f846617da6aec1650f8623626adcaa70b7e04743f54d5995522aac0f34d5797da10a457888389aab0af44cf8acc9aa7055c4834cd598162a9c3f54b67865e1fca66fc2dd19be07b40a98291005e169c4228b670dd62d8466a4b4195f62c0c58283e316820aa26a8c3950d8e0b2264ccc990fe5353e1378d4512c231c667b87b49a4f302c553895d18e2349a6a6c4090911352e01685d312c132966528a25186d34860b28d20997b2c2c4208b090aa632f41fb4d49982a2262672c40919ca0c9a6a3c34f014532f65838cbc9a8b2edc42a85ee997b32f45128a270dce0aa46198cf586c608cc14f4cbd99ea32f2666c8551999350e5d689a496bb2d740d94d3f899a34fa6a0c45107b234fe2cd87c5165d30fe56488410cee0fdc2a98c3e996322246584d3d8d32086269dc6d501d92ce659c84ea9a730a840058a309a6f205c2754d1f95522aac34f4ca596620fdc1c08553124632944208d1f055134d660c8338993b) (ReplayFast.packedGroup 6 0xf8c51382a906c60fdc2a98ac5157e32c40e64da18dce28ac154880506c61bec0c0844919ae04346ca8445188e254c2348da1100a361443a8727185e1f2c0b18dc50ecd36866d08b8d1b6a2e6c5ce870d013a372c5ce809d0f5e2e745b2809c9b972ed415d87670bde283c3d2839b085e189a6d0c445174a1aac4088d9d0e1931e64f5863102521f741d0844d166d2a265218d93169a11240c04a1797560a1c2634a87984a23f26e7cdcf0c8a02745d18d9d0e19373e5c68beb1ba62a6c1938b9f1b3a1c326e2c09d0e6237145b28dcf183a0aec3d8870d093620445b787e90549373e61186590982242c60a8713040a189c22f842f141a270c44c4b658aee1cb436c89710ace02f43f88b8d173236d45cd8b9117762a7c0de84f90e1a067415d8bb51af20dcc1e44dd79b0a1af4021860309aa14b4045865314f2372416e82c3118e30fc2288d3f0d262514564884116460a7c59f84eb1262259c36a88270fa6027c0e988750fce17dc5628b5d0d322b2c5868571057a0c945f5803f1bae2d9460f8dcf150e285c53c8d850d7a010c30184d50a5a022c3298dc905ba0b0c4638c3f08a22cfc275893112ce1b5441387d3013e074c69f857718d629245238a891b2a043466b818095132a1c5658beb159229e45868571057a0c944208ac51b0a1af4021860309aa14b404586531b920b7416188c716ba1a6461f8451164617dc14f8b3f09d624c44b386d5104e1f4c04f81d310ea1f9c01f8dd716ca373c5448227128a236c3498c7907c6166c61986e714560aa41b186fb0ece06045218d93169a112460f809f03a615dc63582151492272c49a880512a6176c66b8da108d21cdc6e58aa10c4d368660f85990065285e3938ba5142e36140e988750e4e2b244208ac516ba1a645658a2b05520d8c37d8767141e11146374a178dce30cc2cd83e3144e0aa41b186fb0ece285c5078c91170609fc02e4d3f9a7e0f6263ccc1f144e2e9c15483630df61d9c50b8c91175a23b40984a8795962fac5648a79161a15c415e832510822b146c286bd0086180c26a852d0116194c6e482dd0586231c5ae8699187e114459185f7167e13ac49889670daa209c3e9809f03a621d43f3803f1bae2d946e78a89183e15dc11383d91486364c5a68c6b042a29245238a871b0a027c0e988750aee290c6c98b4d18d608545248a47099a30cc4a288db0dce20140c0844919ae31e40868d95188e254c2348da11b952a1e2cd83e3144a1b9c40287c50e5a07f44a286930302112466b8c790db204344b88d95188e159c4a980bd08d21fc46d08a871816374c4648be10c0a2f8c386819d013a0374276807d1b2d2a1e4028ba7183e1c9c13f8a8713ea32445d688ed02612a1e2bb872d0db225c427a840909120e6c415899c9b4327ec54f8aa515460c9c3138da10e4d372e2ed8dcb1ba62f845f1870d013a037403e835c9b97176c6c2809f03a621d435e804307ce1c9c5d2827f088a0e6c1ae80330d56283460e8893182a36d4313806f0c7e313a6e9cc0b0b7d373e6e78dd30a4e25fc6e54dd387c6166c61986e711560c046e54dcf96460a7c6e74dcb8e4e02745518be30b7d2d966c286bd0086180c26a852d0116194c53c8dc905ba0b0c564884116460a7c59f87e7007e231c61f8451158a2d7434c8acb16ca373c5b28dd71b0a1af4021860309aa14b4045865314f2372416e82c315922c8c59f87e7007e13ac49889670daa209c3e9809f03a621d44638c3f0bee2b2c5868571057a0c945f58dcb1b0a074c43a8c3f08a22fac619859b07c6149c4bf8727013a2a8c5f185be9b971b9c4558301013a1c9c5f18aa30b7d373e6e78a2b09a2346a6e7c6e71866166c1f18a2706a6346a5b2cd850d7a010c30184d50a5a022c3298a791b920b741618ac9167e1f9c01f84eb1262259c36a88270fa6027c11388c7187e11445658b0d0ae20af41b4860f16ca373c6e581d30aee30fc2288c6b1492291c51283e30b36133446d818119ae04346ca85db1ba2189c5328c569b971b9c6198dcb0b36286c1f14b659b0a1af4021860309aa14b4045865314f2372416e82c315922104591829f167e1f9c01f84eb1262259c36a88270fa6027c11388c7187e11445628b5d0d322b2c5868571057a0da42908dcf16ca374c3734c57955a2aa462b4b65959630cc6e5859b07c6289c50b8d1a9baf30bc6eb8c1f1b9d375e6c286bd0086180c26a852d0116194c53c8dc905ba0b0c564884116460a7c4638c3f08a22b1455f8acb1bae2d945438acb159229e45868571057a04546178dd50d36214c5f18d850d7a010c30184d50a5a022c3298dc905ba0b0c4208b23053e2cfc3f3803f09d624c44b386d5104e1f4c04f81d30aee0f9c11388c7187e11445628b5d0d320da444a8c6b042a29245238a2514560f8c154859b06c6133437d88db0ece060466b810d1b2a176c623895308d216646e885310066189c60e80990e1a371c2f7813105c237326ebc6e71866166c1f18a2705520d8c1fb855306d6038c44481cc9b8b2abc554813117722fcc24b4b659baa30bc6c286bd0086180c26a852d0116194c53c8dc905ba0b0c5648b23053e2cfc3f3803f09d624c44b386d5104e1f4c04f8227118e30fc22883d915962c342b882bd06d214845578aa91ba61b9c61987c50b361a4c1f18ba7143637145b24dcb87b2))) (q (q (ReplayFast.packedGroup 6 0x5ca730c71105992d2e4b88b4a968712a45a14e5f91022d0e1dc8b42989f30446274c9b980a326a6e8cc231ba1352e6088d4a9b172eac6c54c9d98222bbc64e4d73980235ca4eccbfd13b136266148d889cbb308c4b64d45980235126a1cc191a85306e60d875e9cb730640024e599852256272bcc290d2d3956614837e9ca7308c02f4e5198460bd2609cc130535393e609844a9c9b304c3ab4e4b9802244a724cc1d0491391e5fe84f29c8b2ff44674e4397fa1702720cbfd0fdd38fe61285ec9c7b307410d4e3b97fa1eda71ccc1b004d301e60388469c6f301c2a44e359832125a719cbeb036138c661687169c5f30643cd4e2d983204ba715cc1905b138a661187bc9c4f30041e44e2598020222711cc2309813886611896c9c3f306c40e4e1d98360d4270dcc1b036d3866608838a9c2f30444b04e159822079a709cc1100a1384660085ee9c1f30442ac49b7936e10aa706cc2d12ed382e60382109c13301c09c4e07984a1f32702cc2d0b89380e61680c29c0330742dc4dff984626126fecc0101fd37ee60082a49bf3308c0e04df7984614c26facc2306b937ce60c81909be330b417c4def985a197a6f6cc11010937ae60888fa9bd330441104de79852037a6f2cc290a35378e61783829bc330bc0254ddf985e214a6eecc230cdd376e61180329bb32ff41144dcd98521ce26eacbfd113127d65fe84be96cb2ff42c84dcb97fa05526dacc130b61371660986f699632ef40384c3398221a7a50bcbfd030933a65d28ce89ba72a9c6e94dbb981636ea4decc051379360e5508d829b4730146d14d1f9822347a6accc111ab1356e6058d5a968f30145a34d1598323452663cc19198d35e66168d789a37300463f4b6b96ea2daa648cba719212cbe6168b2e9b2f30046cb4b8998321ff45c484fe991728446454d7b953a35ea61fcc3f07312ece5d98d1b0e36216427d4d1b9a36063447c84fa9a371054075871a97672ecc68d841510421c6a68dc18d010613ea5d9c71b023613ea6cecaa717c2374a665cc2905d1326e4f58b9f12e533ce0988897104d355e5198aad1552319c6ab8cf307e5365623585969b173064465843b134933a6605805d0456158a6e3cbb71b8d2d56603876e967b2a943168a6716a52c866038460996f32dc35e880503a615142bb8b21167a1cb410a810d09ea2d542048ce903012cf64028b3d0e5a362c3aa4d6f865e1bb26a4c82b140235b263cc21d05122c8a6e7c49b104e1a9436a4b5d81ba039407f4c8194ea29dc5a98c4f0d122ebc1a78780994f1a244d0834f0ec21fec29f8a9914c627b427e49b194c613f26c9c5e104fa10b46c989b1135a329a6c9cc811b25354e388878f073e354a656ccad10092cce1908402996f201465b8c4299af194c623c08b19bf14b46bfc4d50c06345e68b83ad1afd2d6609a8da19b422d646c88cde9b4332f45ac4d1780861af41b88d169913322435e8545149209c25a6c18114822d32644c1811482322268bcd8504e12cc633b8b3108a12c866358270937326e468b8b209373291c1384c41830228fc5a6cd9308922d32590c181147e32225a1cb431641375e6eb8c41137226b469f4dd7936a30fc49a4d3f92d62d4261fcc3f1a7e031c44883349a7f34fc3fc87cf018d34fe00088af066930fe61f8d3f0002168c19a4d3f8ff20c140634c3f818e053c19a4dc993fe30144f588b9172615a259fcc2d04bd2cee63582151492291c320895311022cec49a4b2395922c8c14f8b3f09d6361435e80430c061354296808b0ca631ac10a8acb14f22c342b8886b057a249c3c38dc905ba0b0c4638c3f08a217dc3f3893112ce1b54113882701da1f4c04f83e703a615dc69f8dd71b420604623895319ae11a40e98577100a1cb427a8409024601842ca8181052e0c3c6358215188e254c2a786f11486272c59989cd1512228436c89710912159c05e87f1066607f435b83690c1e0c942908beb155a2aa45ae8dcf18f227ec54a8a971542189c4ce810713861cc43bc8d6f1a9131e661789cb181607f45578aa91ba623245e48bcb17be2f843028be318120c9c386819d013a13b463c81f316da1d8c60e82870f3604c25aec80518160c945f58a7316ba25745518dd311921814604839696bb074c2bb8a8918d62924523872d16ba13d46ca8409021a048c1f78061061e165414b818096bb074c2bb872d09ea1024307832517d62ab455486d912e212245ae8be30c8a374c4fd8a95152e2a84313899d13861cc43bc8c150f7e326c0aa4b5d8a420c940e985770e5a13d4204812300c222846e78ac910822b145ae8699078e0da4198860b013a332c2908d9c99971c346658acb155e2aa45d98bab050e131c32f809b143e346a5d9c13101ae331c5dc8497183a0e1c5c784c70dca01ba665c32717762a6c6658bb3050e2dbc3b189d701fd2ece5f58aaf1552290c09880d7198e2ee41c381b114ca2eca665cccb158a2afc5578aa9184a23f450b813101ae0e1c6634da19bae361435e80430c061354296808b0ca629e46e482dd0586231c61f84511a7e25140fe86b715922104591829f167e13ac49889670daa209c3e9809f03a621d42bb80ed044e015c2fb8ac516ba1a645658b0d0ae20af40c4839d06d20cc429088951486364c5a68c6b042a29245238727174a368461f8451159221045658c330b36) (ReplayFast.packedGroup 6 0x335e6d38cd71b4a3e767328cb69f37251450d861309563a445c18f449f3327145b88e809f2f22e459b4d41899a35027cacf0719713e4e61a8a2b18713e465948f0495ef396c6a1841113913a4e63b8cb49db725142668edb186a357c0148ba91d25305e57b8c169f1f3ddc5178a2d145239a46788f1115fe2c146844f779eee28bc5168a291cd6330c57e8b031a113e365da8e109f172cec74f4a45948a30f27c4ca6b14da36f27c3ca2d14523e166af8d23148b2bec61c4d939b2629143138641027929165208a4516a13e0e55d8aef194d3af634480151d7a2d7c6b387a11b793e06223849f1eff39045b18dbc9efb2ed454e8a69168e35d43488f7b8b063d7a7bcca6917d629dc55d8abf15de329c7208b5314aa160c5d78f4e93a32f7c79349d393a6274461f8c3183e630c27bbca2d145213345954f7594ee29d46438d3e98a3299c32e8b529a9f304442a8d4e98c32fac6304c0b98162a9c6284c3192d6016c6184d6d8b022ff45068d6d1aa21eda6b5ca9d180a35aa693caa31846349a63dcae718f5397e02d848310ba24d41bd8e5e9687016c241885d0c4e01145a14d75953a2f946ba4f73974a302c1b085629a43129c6088d2099db28cc090891119d93dc6572846b0e3a26c27b7c9ed1206234c49e4f6d95f2142445e80ae9c6714241418e329ed72b941a787fb13613da64f685fb081624f27b3cb770ae60e143234f6594661d8422a8cec9ec72be43b086fd015d3d865728761019226c27afc761102a38ca7aecb7703c2191a7adc9ed04b624f27acca33012e33b27abca330bf233b27aacae5082e26c27a9c73d1c653d460708e329e9f10d47194c7f98021b0c24f8c7e98e72a746028be714ce2eec5fe863f091a209463982609abb2eec60284a71ab9344e51985df1a2530ae57a8c2b02b53d364f58c050d613d2e4f58c0512e531be5078c0b18dd3d266108ab3014d303e60781ce9e8f2e9460586aa9e8b2e94605805c9e872e94605839a9e8327ac60289729e7f27ac60285689e7b2e9460581f49e772e9460585629e73309c571801e9e6f300c29a4c17982e2ad42824f3598162a9c2774f3398162a9c4644f3198120e5a797cc090d513cb66058aa702fd3cae6138ae3063d3ca65fd8a61113d3c9e5dd8c050fe932566028c949e4b2eec60288d8991b30145dd8c8c9e4730145dd82609e4330145dd84f898db2a945fe8c6c9393305c4e489429e3f016c241885d0c82397a658c12110e632c278ec46b0aea32c2730c7610d7632c25a5c13319612d66402819d16b2175c3454cab900a32ac0ce4dc3900a2d646e14d4d933a0c9c6a68b4a99cf26747308ce69b1b26746a68d8c9953267405e8ca8998b0c9c662839f09853c6e1938b4b017a159a6a9cd5303013c660c08297061d3c5e0c0844909b93c5612a870d0b5e11a25a4c2550e1a1bc45a44f1384aa16bc0864d31855234c43b34cf599ea0aa2788c2a906260ad2599c36b007e1cfc3f34b4f86d60b745a78b329e1f0dac01f8b4f0d0532ce659836a997332e41b54c4785ba126c623893100ad337616e803f19ba100a656c2dd086e2cca59acb3505b9335e66b82c305b935fe09882051afe225c0764cdf99be089c0984d3b840a34ec6bf4d8f84e21c9c6c78cac99b309c466c81049a0f0f8c04e86e71a0e0ad2786c3e3013a166c3ad4d099a120f8a68ec09d0dce34743ad4d5f9abe0272785c6a50935342e0378d0b1a2d34f64208d3d03992c9e4208767164e154a678ccf110813c26420804900f53c1e44481cc96532ca40e64f05807e10dc3414f03807e205c3f34da18ece1f7c0564d2d9b4234b2509c6c71266284a5b5c6c708722daa780c6c70f213bfe2b5862514253bf62b5864c9df715ac11a4b0d82421e645864acd8242142c5664a998242114c54c4ef98242185277bc121134d3bd609085a89de711ac30081029de311ac0cf8acc9ddf11ac07c8a98936f11ac47789b6975f11ac3818bae9ddb11ac2c64eeb88d618ba774c46b0d5d3b9e23583ec9dcb11ac1f94ee3865e0d0c5664ee1865e02cc5d74edf865e088a76ec32f0e453b6e05d89369db302ec0f749f9920621b44fc4ed792060d5a76ac903042d3b4e48186289da3240c1674bd58a1208345ea4ecf8a121d7454c4ecd8a1205dc5d74ecb8a1222ca764c34f0ae22c32763c34f08ba040a542c34f0e162a12762c34f0e6626da761c34f09913b061a781ae9d7f0d3c23f4ebd869e123a75dc34f12dd3ae62fd878914253ade2fd83109d6b17ec2ff4eb38bf61c52758c5fb09493abe2fd85f29d5b15cc1638a12971715cc00c8b8a992315cc1018c909d5715cc40c8b6a9d5315cc38f4ea78e1a08f41584ea58e1a0fbc2344ea38e1a24745a44db3926a189c1bd813c9b2724d43138db31b253a863b0886b16193a7e3b0801315993a763b088e917a93a6e3b0853f15313a663b0824f15093a5e3b0861b175d3a563b0841c9d271e746484e918d263242518c50714613a3e0d38b8a9d1b0b545c54e8b840227e2744c3a913f13a1e24889f89d0b1d045b54e838a462daa740c06716d539fe0968b0c9cfb0b5c5864e7b892a2c3273cc807159939de1d88bd49ceb20dc54c4e7382f62a12738c8c5150939be13d89b69cdb16ec5d74e6b8fbe248a734c95b0d91399e0d988c69ccb1f4c04f4e6387de0432683cd0701ee)) (q (ReplayFast.packedGroup 6 0x41de80b8b31207226fc80350698e623ebc59290691d4a41dc5ce8a65128a07f453c9017143600a45d48e911e8e0fe44f08ffb1772318460e8d96a0ef30f46338d57047e2f4c719506995962d5c59881fd202e40ac65f8f1914ca0b443988faf164a29e45568aa9176a318471981e3047e3fec6338779175630f44fe802920d13ebe39882d114ca29e480b8b3b15962b248598ea517363ebc8498c611c463fec5e48bd316e6217c83b8dfd1aae2c3441887c7188d3ebe60e8faea1672ed415d8c60a1632cc44a28acb16ae405c8158a8915922c9c552862d15d636345328beb202e2a2456490ad20ad42be7f58ac5157e2ca459950ad940220ac79d8b9919ca2eec3d28ca716a542ae80b8b310d6e40e48038a0d202142a63988a6918c1429e67a814700fe4082852cbc91ebd428e67a85e70b0e40827f8c5e71fe142860a3807f1645412e82587789ae3003c7728aa114e6299c6148d709fd3177c7f4509f98ba367284ecb5f1f19426e2ab8e0ea1332ba484bcbef1ec935c63168c571ae2421a84acdc91925424e5dc88ed210a42467198456a11f2b1455f8b291965344e6898cf2a11b31747a9508b8eda3752844ca6915d62aac5568aa905ee393c3bc8709210f0edc59150838c26286c4bf9082a10b2abc5548bb917e638ba840d08119e9420e5d48e90a1030a2410e9020a0bb41746494c4b98963cca83fcac5157e2ca4659507d96de41ee4658d42a0ef31847118bd303ee2d9c59f5065954a29945f5873115d6419483b8c56a0f3212c7948e44a0ef2f3c767823ea0eb302c71150739772035c63050718efe0b84627506da0da33d2837cd2f1c662f246e9506d877e12d4810506b958a2afc7ff506987f23a42833c1591fe9419653487312012418e7728f4ea0c30efc25a8b22a0bf2f7c6e9505d9b92339282dca0320b3041c71d4b2d89a20d4c5964f9d9ff234a47ce504780fe051c1769022a01f27344e5900f1b2e2db48234d1f881a2a845ef8d1ea08b27344e581fd209a41440f94d1f8c7e347a815d02b20893ebe4e689cb209a07cc5b68faea0af2cec5648cef20762cc46d289451cca074c2bb8d25197e3524789cf191d493fe67fc8d3aa04b11bc699505594f24152824c6b703fa4122696cb3b139e31f453c8b349b0b36146968d63139e074c7328da5166a29e48125043a076410c6925039a07226247318f131e3229e465f9055939e4112807cb9f1bf9347e295900f1a3d414e6818c32a0a32db4827c9c51fcd41360be8d96a0972bc461e504996ca277c6cb504782fa07ca822cb351a4a410e6d285771cca074a6c3cff3202e40ec6d28d86a083056467c49bf928a1adc50689c31c7627944df8f3b139240fe5c08e80a07b212c591503b9b2232f459a50399b86354a4dfc9bf1492290c4e581d51cbd27d62688353103e3e124f9c6a11bcd2d965b289f313e940de7f58fe315922cc47bb8cef1a4a34ac2bb81d31cca369459a8b01160e350281ac3f920672eb474850319fd62b1455f8f07197140be5b681f2a05b3d145038d2519c940ae5838b01205333d4810d0211879409e63e8b3aa04b2cec6928cbf18f9408e6918d5f2043289461c4f1593123c5280fc9ff19354076500882b1e85402e61c8c3498df1d2c63789e91bb5406e59d8f191d4a273c7f98a891b0a2b246778b31128a406c7328da520162cd280dc1d30aee358c6928d491b1940667f58ac5157e2ca45995017958a2afc7ff501595562aa470c84671c1d404e50c86a1195d40464e189d8a01f340c791500d959233bc59886b7141a3762805cac5157e2ca46594ca194f22b245988cef1a4a34ac2bb8b351942074a804caad15522bac3c98778a00f29246358a43168736cc4d789b3136a2d0a802c9c3139a272c35b89f503aa07cc5b68fe6a0073c646928cbea0032ca45994fff965232ca7fecac51f21361e7328d871a493fee66f8ff9939e2cd27fbca03020e2d927faca03020e37527f9cfeb158a2afc7ca4ff18b0e2c8a7f7cfeb158a3c1c7814fed94160f846f24feb939e335a767cecf13da2b9428485cb13613fa65578aa917ee38d27f3c4f11d013f967af89a11c813f8e7338ac5159234f27f0ce4b1df61e2a7efcaef00da3c72729c5150f7e394a7eeca7d14f63a5a7edcab919653f666c885849faf282c5078fc719c93f5617283bb1ca53f4e4b5805b187e3b327e8c6130a4e3a427e7cbe71e413f367198c7c9f9729dc53a8bae9eeb3a947ba8b489f930d8479e4fc79a5a349258bcb1f162e39425a6ca7f1d9131065448c41169a3a5a7e2ce031932332a568c7cb03722cb262dcbe504262a741688a6716162c246358d6b16a61f0c52a89a1002a3a7c6328c5b15a23c8a62dcbfd156e2ac45778a6705a2316c3f74fc3842621fc7528d929f83342c6d28621166a0e4c65b8cd319a127264e0899713b138f66998e5b1c7a10441758eb3139138f66998e5b082238f27dfcdbd1f7b2d7c7a84fbb953a084c5f3898116a63ee66268f2299471454432826f1c2a331c3b28cba9a2f345c00884f119452da65b48d169f6f343c6de4fb59b4a34ec0808d0a9f671dfc0f18fb199e6342a6fac5db1be93ebe5cd8dfc9f5b2e6479f4fab82de3cfa7d4ca691ebd31f678c8c7c9f4f39947d38f9919e53e9e732801119e53e9678c8b489f473c5c5a24fa1935e26cc7cfc96b1e3d) (ReplayFast.packedGroup 6 0x371c7fd88cb1f3207cc0b78f4d07c22c9c7ca50199fd62b2c5628abf20da400285ed01720aa04a4855907715422a2465a90a11bb635c47b4cdd317be2f5c6728dc9192542fe8398ffa99cf29e480b8acb208a30741de8743164a42168428ffa937f2e843728f40a0ef405c81c9077137e228c803505780fa37f2806caa31ba6356c0a38d409bd337a41038c46937f2b244df90172072401c4e18acb1fd63f8c661900d202e40e482b9006a01b409c8068dc319cd26fe5988cef1fe542d65089010a113403c6724f9d8c420e4c7ce4ff9824e14ac665505793861adc80b8ddb14063762806d0172072401c8138cbf206e1adc7fa4ff789a241061c68de6a15b14947fd5077959241dc7f78cef215a2cc283bd0172072401c83b8acb1fd63f8c66190ab215a2cc481b8cbf204e41848204d5995562b145548abf19ee3bb47078d59055e38fa83bd0172072401c8558a8915962b244e1907715963fac7f18cc31fee405c81c9007138642ac7f58fe315961adc806906d12ba33e45088dd89fef40dc65f90271fee3ae432a50779fde33bc8218b31197e1adc78c902720ee339482b90a7164e28446ec505793862b246778b310d6e32f482b8b2714223762802cc251e4541068049040a15b1adc80b9039200e42b481390172072401c4e18dc320b6339a856c9c3202e1adc82d8ddaa0af42ac5ef86b7202e2a8c57590571ba6003c64b8ccb215a42ac55186b7202e2cec8028ea516ca36745fd845f001e3fe47728d95211142b629590b0a0ef28248085057a02e0bdc82b49fda11a3672806cacb1fd63f8c661900d202e40e480386b713fa1adc7fb49fda04e32fc4fe8cf9142240427fbd0172072401c7fb90171bb5415e7fc845f16c940368049027197e40dc8048dc3204e1adc67390172072401c4e18ff4a01342ac5518a690e6241bc11f9008a0672cc48198c3ca1732ac45598e5093a733247135093967a36dc66550aba02e42ac8219030a03723d4445900a93fb2d5c81550aba1562cec65f8c7c989b31347934f49887a3d226e2c2790d4202846e250aba15630bc80b8d8515923fcc6778b31128a40746ed50ab94f2405c6c28b3b159242ac5138a2b1fe6361c6778cbf0cee2cc478c894511b627f45938a0f20361d2c2cc8c6f1e8a11bc5348b9d17363fec7c28ea50232424a80dd0ab1fe62b244fe8b2719de2cc41318ac51652405c81c8a791fd62afc599901b105e05647fc9007035a265c85b8b73177234147fd501b958a2ca47f58abf16663fcc56489fd164e33bc598894503fa19dc6c38cbf202e361480d89d32171406e80b8d851fe62b244fe8b27141e33bc59886b72072406c80349fd94f2405c5628b291fe640e46c28feb157e27f4599900d11460f4c29b900721623fe46ed907720ad403680b8d851fe6361c65f8ac919de2cc481c900d200e42b485a500d938640324fecac919de2cc480b903913fa405c81c89be93fb419480350aba02e361485589fd0e9642fc75c811e93fb405c6c290ab14322b2c7f58fe3198629e459d89fd1ed220bc0d68ff9217a2ed485b9018a17b406485e90b7099a3ddc6508bd3177232fc6ab8ffb1e3230d47528bad037232445cd848516553da65658feb1fc6330c59d8f692166251480b8acb1592274c7f78cef19ea2b4482550b3a17a40627b4cf77194232fc78c8f6915922cc46778fef05a21cc42668a69141e286453c9017155a2aa45da90b31e9e31846af8ee503c62e740738c671ff63d1476d83f918693da67528b9b16563ae408f49fda02e36148558a0f143240e45d28feb1fc6401c4e1901b0d6e195435389691eee3b4c4e689fd203a3d147b48b7f1b6142fe80b901d1bb53ebe3d28f7c965713345078f4519d206e459550bd928a07f456490bd141e405c59d8acb16ae40ac65f8f191d4a3ebc5cd8b2501ce3d1285eccef206142ee4658b88a173283c59d89cf1e323a947d78b9b1e8a33a40dc80e71f0942de168873114d22ab45548f5f1e9e1ab4772903d9ca2319c81e504ba03a376a4e9cbb5018a29a453c9017155a2aa439882d11ebe3d3c63086ad1dca30743bf81e305de394463390b11ff62c8c465884b1ff237a47cc820710e2274c62349fd83721f2c69c501b82b2270c6ec4fd1922a3792855cac9215633bc8184ddb951241546c650778c5a2a945758a69176a0b8462b8b53076e06845918ccf0e123962834cbb911da315a85ac945202e361454490b520aa3632856c945202e18b45528aeb151241548568d8c98af29a48318c56a15b29a45f58a89159242b2858c9cf1f8142d659d8f191a923a92855d0171b0a2a245658b3116ae40ac4a290ab216a291480e8d8ca16b29a460a901715962d5c59d902b197e3c6459881fd155a2aa485a90b120d23fba855cacb16ae405c8158cbf166236145568aa9215641dc5328a451bb63f4480d8bb513fa38cc592823f2106412a855d01715962d5c59d902b197e3c6459881fd155a2aa48558a6521623fbc1689068a16b405c5989039137e401a6baca651ae9406e53c901a9fa32cc453c8acb076e23b461e8ffb14363f424fecbb516622b2c80b8a79155a2aa4719823f08ae1de46e389fd15e23fec61e8fd1975a3f426edca6515962d5c80b8b3111b629e432e848d1ff23f0413c8ddb1bfe11bc60e85e51e8f3fec8498b24948b33d418085271489)))) (q (q (q (ReplayFast.packedGroup 6 0x3fea7f4d0b51b0e32fc8138a65167642ac5508f1915923fcc6778b31158a2ca480b8feb157e3054168865d091a160c5998f9d1fd242c285ad0172072401c7f98ac91a5a2c9c6778b310d6e056485a4d2d9a5a405c8618ff32076369473281d30aee2b246778b3104c6361c65f8cbd158a2ca451090ab1fd62afc81390a1201241a468f8b331ff611bc85dc525217534b65448d871b1a405c81c900713862b247f98cef16621adc82d4f959fd62b1455f8f94a187405c86190432061430e8618a73167632fc63e50779dde3dc64f68f70a06f1e9479150899fd62b1455f8f94a10b003c3428d7d18aa2d4c842863f2111430e80b90c3204e32fc82190309b8f33246a250c3a1862b2c7f58fe31986405c59d8dc70b320f4c8589037202e430c6e383d32162166483b8a65182a42ac5508feb1fc62cec5448acb03fa34b47f88cf916ae40ac65f8f191d4a3d1c00786851afa31545a990851b6242227a3d0c3182a405c6e38d2d159616647f58fe319f22d5c8158f46a06f2cc481b8cf9197e328478c8ea5139627348064d2da02e430c6e39077182a42ac6b88f47208640c26e3d07714ca430c60a90ab15422b2c7f58fe31986405c59d8ac9155a2aa46e390171a5a32fc8218c909a5b04a40fe907714ca430c60a90ab1542405c7f58fe316762a245558aa91e3234b482a8da51cca074c2bb8c81202e41dc7f58fe316762b240e386dd1f3a42dc83b90ab15422cec56490a120ca35c47f78d9d19de3a945d69044a16f33e45938fef216e3a945d69044990342c468f8ff11d4a320400786851afa33dc62a8b530c7e33948078c1d1c1e309464d8a0b19ce33e2640d017216241540fe907714ca42ac5508aa715122b246408c1d201e33945dd8bdf0c7e374c6ad8b5316462c446534c81a15641dc55090ad202e42c482a8a651512290c640863f19ca407c6ed4dc7899a2cc481b8cef197e3fbc78c90611b8e31a47528c5719f220bc85f8f9d1ba6003c69787311dca121c81e4dc7a02e3fac7f190b10dba419467c501f82522b2c5649031203e33bc593809b16493fc653290ab15422ed45f082e118d22d4c8308ff1134206847af8c5d1df2371a68fd0172162415409490ab1512347c6728d71215642845509017151232d46e98ddb17ae4252634caa11b3a0b8463450b7a15641845da90b6a187430c5648b3119de42f2842cc1d210a35626afc09b201e407c78085a0a01b41dc5658feb1fc6330c81b90ab1512347c6728d711fd63f8c7bb901714f22cd46d28e6503a615dc5658cc3099a42ac83b8aa1151232d480690ad17ae357c649807d205e22b47688dc91bb5371e6ad8b131bbd32868558be120ee2b2c7f58fe3198635c4806508594f230740729084a15b42ac5f18ff11ba542f67f58ac5157e3c1c65c50bfa156418453c901715122f7c5f18ce51abe282c04d8c9b1da222b48078c1d050e42fa62bcacb1fd63f8c6619037197e409c5648b3119de3fbc8329076a187405c8619027197e410c7f58ac5157e3c1c65c501999e63992861d0172186410c81850c39486430c0078ee920ee299480c90ab154235f47228f2916a6365467b8ee70d0a405c6ed8c57217a04a40fe8b3b151232fc78c89cb139a36c467290ad1d4a32845d850ad93fe315453c87f711b641dc80b8feb1fc60b8485690b11842371c6cc8cf9184e28641f08caea187406480b90bd1e8e410c6484f47a15641dc5508a6520c6405c53c81fd16762a245658ac9197e3c6475290c119ca403c8188c1d00fa03947a38ceea18329948558aa1154e2b245dd8bdf1b62356c5a98b2315e2329a80cd01720ee299485e90ab15422cec2c1865d091a3e748589019197e3c647f4cfe91db61a147528bb51ebd3fa653c88db2156405c59d8f1904f23b6c7528bb517c236747198d5b185e115c7f45019a08640625bfcb9f14160f847a05063a156418c6ce50ad94ca29e480b8bb505c23d7c8588c1f11da42b46fc4db1a02e36c459d5063a1562ab45548bb517c2356c5918b111626418c3bc4db18f4a18fc6d84fe9964637fc7f490ac9b633a9476d90b098af41dc53290ab15422a9c8508d7115d618b47998dd3178e2f247678c5705660edc72c8b1d164540be6cb8b95064640bc6fe4edb91e6411285ed017217a409c65f904319233fac5628abf1f29412e5cf8f3e9e93388c7a48e509ed3282c04d8f40a0333fac5628abf1f292c5e7f58ac5157e3e5285ed0bd197e405c82a50bda0ee29948558aa1202e2b245568aa914863c6469690551b4a39940e98577217a376c58b800f0d0a34bc6be8ee51dd2121c80c8c551afa405c82a89cd139641dc5328a7921562a8459d8a8919ce3a945da8f5f0b062d4c17087a52162371c672501999de3fbc16890610e62319c7228e5116562c8a58bd07714ca42ac5508ac9162e04a4855907715422a2465a90191ed12c5e6778fef05a241843988f331ba6302c58b904a9657212c7944ce79afa405c82a907714ca04a40fe90ab15422a245648ce7216212345a9863f19ca403c60e8b2b1ab22c9c7f88c911fdd412e5e58d57164542ce8308c90965741dc53290ab15423fac5658ac5157e282c64d809b16522c945998c7919231cc483a4bad983a41dc5328a79202e2b2c1de87431e8d3286807901f183a309480a4dc793fe04a47f58acb158a2b2455f89bf164a) (ReplayFast.packedGroup 6 0x34fc5828cef1662414486b8fc0a1a7364465e8b351b4a399464489b921a643746a08d1918ee32d478b8c451d463e8469f90511f82369473289b919123c5c6228fa116a2273469f90d51b2615f45338945168a35246c78aa11d6226846508f9919bd43766c88cbd166a36947328c8913720e0433b8cef158e330c5138d19186e31dc65a8f17188a3a8c7d08d3f20a2435c7e050db8cee33ba86ccbdf1919435e6d28e651372322478b8c451f422d444e68d3f21aa364c2be8a67128a2d146a48d8f15423ac44d08ca11f32337a86ac6b72129434e6c88cbd166a36947328d1918ee32d478b8ea31b2232f459a8da51cca26e46448d1918ee32d478b8c451f4234fc4e68a3321a630dc35b9094a1a7364c61b894520a23f044dc8c891e2e31147d08b510afa299c5788bed15fe2d146a483b71b1e2a8475890d19342329c5e78f5ea19f2bfc33b8cee9b472e4c6d14e7797d62ed45348e76a19b10a484b50a9976a42a267eccbd1bd2369a6d1c8b91b453bd65858b071602289c5158cfd1de9354e6e18d529fd3280c60a84c51fd13bd67338d3d19e23bd2865cdfd11c6392a800cda7207637a27b9c36120023dca864ca3b0d2a36ae4ff83611b9236ac79e50c7997638aa862ca690e6242726cccc5d1ab542765da909d1ea1321e310839319a6273c59a8a81150634fc7d08f8b19b215da7d0cfa1136a321a817c9ff1e8134264ff89be9e2334247884f8b9f16273c59a4f8b94f2330463e4cfb94ee29d47d08b509cd3399c7348cfb1deb2ae465c4e1f90860f7c1ea8e1f1c6e3bd41e14d2196da1a9c4b480591da23aac77d8c909a97129c6a58d211f1542f660a87bf1fd13976534873106ee3d7c3568e5c9f1f3ddc7c78af7958e2bda641c9cf166a320c62150959406270408385191c75416650189c120b140f650e8a23171542fe533848d0c7e31366268a1698af2e541918e4a9c1f2f7c7074c37966213341c08cef186e39ac57f8b05145634226edc981191a327c5a54ca5899a329280fc9ff173e3eaa673c7312149383e70789d099373c9c707c2af1e4142965a98d6b214a2682807cc1d0e8641cc66f4bad94023cea85bc48d17be18fc6b54ca3870e328a640caeb1bbd32465cf8f41104635ca806cb9509da392a6b6c107105635b271cce1d100238e2650ca69177223b47af4fe1902213b45cd8fe11e7536c67a08e4b1bfa30943f48c1d1a73384c3b28c4695ef2b0c69e8e669d533aa47204a3b973227fc6e48dab1ee52dee53382d116a536be5338eb11d5335f45f08eb3801e30ea758c48d16a536b642a826f14a132c657785d319613d1e5b88b991d26273c5008ba506523d1c5ed8cab06c222e46e48863024a36b47588eb31d521e2c6828daf210a275c7048b3716f628ec57b8d389e8f2e645da8f8d1b7a30745ff863b19560d8445c8dc910c604947588ea91c122dec699502b9a3242ee85d8ea29a3f29347134af994d20edc5788e7795323d4a7b1cb771ec52bce5798af91ced3fe65758ff8981729a4398886518153a4e74990aca013311485dce931e2d418e43f8b46a16731dc78d504586523a02711cae515c23a6a72fc96b1cbd357e5db81e31c21430657582f7199542165c88f729e233c4467d4efd82523a047a08c0d184a385a76dcb711db537a678185851e0e2ae45994d9f9662098c33b8d051a66350c5d58d2315fa2c92762c9ff1f5a300c78382a71d892abe6e48caa9b7f0f846df4fcd943a288c7464edb86522dac74185cd1a0a3ae2856cf17168931e679d90018d2a3cf27d0cfa1190d364e7d08d929fd73fac5628abf20013fc65da8a690e6241844fe5039a07231e47f85039a11e40e480390ad211e3b6c81c9007218610bc6c289cf13862cec5568aa9148629e482a8a690e62418465f8f191d4a2f845da8fcd1ebe08fc22b891b02a21a145578dd31ff627ec54b8a9b0ef2305443287bf2162367c7ce89d911963e3402c8c1d05de3bf46f44edba04e361c65f50ad9386430c59d8ac9085e1cdc6c28fef19de40ec5988da50d6e39940e985771a4a32fc78c90271d4a2ed45f090ad164e28440ac89d89f3300447cc50ad94d2430c2178d8513862a245758aa32142374c0078685192e3d7c2c183b71cb22c8c3848d8d1f3a280c07989d898f3361c65f4d598e6229a45da8f4f10ca1dfc6058c791ab1302e611877f176a31827f8d0c31e32398c28c90069fd334a4696c76d1b9542d65d08b249bd7232c2928dea955f2abc55480d703c6331a855c3291a69430e8618d87197e2cec81390ab216a2a847f98ac91a5a2c9c78c8cef166219dc5628b291456289c7f58a89157e3fa47f88ea518162ccc8568ac516523fac55f8c0b1666405c76d90b11676361c65f8f19204e3fa47f88ea5216a29948558aa11a5a2b247f98cef166207f48428a88a15b42b48608f851b1a339403e8d5e9817405c76d90b11676430c6c38cbf1e32409c7f48ff11d4a42d453290ab15422b247f98cef1662171c65e8a1f145e288483087311816388c7288c1d096e308462387e919c53b6e59d8d87197e3c648138fe91fe23a9485a8a6521562a845648ff319de2cc45628b291fd62afc76d9045166630748594ff1a16a29948558aa11a5a2b248618ff319de2cc41318cbd158a2ca451090171fd62afc5da8ff120c642c43428f5f183e1cc44768b332176)) (q (ReplayFast.packedGroup 6 0x26b414089c90d4e3dbc4fc50fb89e22daa7cbcd1918ee32a2579c69118ca34347118af31cfd3abe7168e350b1632ea87cca09173e2db44e2851921f214645048b9f16da26ac32a86a700b23abc7688efb1f2e3cfa87cce3b21ae277c5b585a11c953e5e8068f369ef3346480450e79a3231da7bec69118ca34347118af31d422bc474d8f5593da3d52879c9c304622762869c6891f063552652cd91197a2cd46d28e65137232246528d1918ee32d478b8c451f422d444e68b03160a434c5a28beb176a29a487990b317762f9443f8f7d1b2232f459a8da51cca346463b8ca91b2232f459a8da51cca329468c90f3216631dc65a8c370d6e26e46448f17188a3e8469f89c5160a439c54f8a9b1b1e10bc7fa8159164d439e50190d31b2232f459a8da51cca26e46448ca51a3231dc65a8f17188a3e845a890f3216621fc5f28bbb168a29a45da8beb186e2514746804720ee1ed40078dbd205218ec6c790e719553df66c98a9d1efa3a343e18f79008e3b3c73c4a3781e6117c6ea50e7885e4212879cd91197a2cd46d28e65194a346463b8cb51e2e2d1486989b9191231147d08b51139a43cc63b8c3721ce32a2879cd930d8643dc6548da51cca34644dc8c8918ee32d478b8c451f4234fc5a88c3702522d1436190ed1b1e2c146d28e651372322463b8cb51e2e31147d08d3f16ea30dc4ff8ba519de2e644a2882b1e7609fc79e8b4516a21b0c534826321b62c0c57d8c011b223f345a090f3147200a451b8b27164a18b459e8be921e200544768b5f19be00447a38e3ca1ef2ed45508ced205143b65da8b7119be37246508cab02a2437e5ed90dea0532f846ad4ced94d2003c3428d7d1ebe43a62c18b52994b364465e8b351b4a399468c8c77194a32a2867ce3b13ca3cea652cd91197a2cd46d28e651a3231dc65a8ca514e642b287acc37128a30e45688dba994b364465e8b351b4a39944dc8c891a3231dc65a8f17188a3e845a889cd21a62d145f58a69194a364c36190f521a6364465e8b351b4a399468c8c77196a3c5c5a28c45139a32946c990cf176a30dc4a289ff21d22a5c5528aa11b1e20ac5cc8f3d19da40a2874c9ff21a6364465e8b351b4a399468c8c77196a3c5c5a28c45139a32946c990cf176a30dc4a290e91b2232f459a8da51cca26e46448c77196a3c5c6228fa116a21b0c5da8d3f186e04a45f08f991b92337c6558ca10c7605446de50e99b1e20ac5cc8f3b1e7a275c61790e921da27fc6c88cbd166a369473289b9191231dc65a8f17188a3e845a886c314d22ed469f8c37025243dc6c88cbd166a369473289b9191231dc65a8f17188a3e845a886c3186e18c4758801516be36f4708894d0c7618646238cab20461bd47cb50f79f8226fc7cc902321c6337a87ad0b317762f9454e8e7721ca2d4c71189a0a0533e4c1c090f3164e33e456390289f27289c7c950f383722b4461a50f18d862ed47a78f5f1afa054472390ef94a636f2676cc2f14d22bfc51983b7164e3d4c07387cb19da2fbc7c250ed97d2408c0b18029201543ae476909ca1d329a457883b715f23d4c5e88cec994b433c8698d91197a2cd46d28e651a3231dc65a8f17168a2ed461b89b9191231147d08d3f138a2d444a286b71406439c8598be510fe329454f8a9b1b1e20ac21790851e763fd46558b9d182a08c407981590c763f047da8b2715fe408c30c88251c4a31c47094ca5a1a6364465e8b351b4a39944dc8c891a3231dc65a8f17188a3e845a88c3721ce42cc43f8be517762d145348ca521cb29a45da8beb15f23a340238ecf1cfa41dc5794e8d976a3d4c7af8d011cd705446428a591b7939de5348bb50b06220c7a78f711ced2be65348beb076e2be47b88f4ea1cf31dc65a86b71b2232f459a8da51cca26e46448f17188a3e8469f8a03139227145a8812918023e6474089d91b92337c5c08c15046232ac7a08fc117b6309409d8d4ea19f364465e8b351b4a399468c8c77196a3c5c5a28a6917d626e46448c451f422d444e68c3721a60e0486790db15762b945608ae1158e330c50e8a23144e28ac5948c3921ce436c33b8d91197a2cd46d28e651a3231dc65a8f17168a29a44dc8c89188a3e8469f89c50d6e434c1c08e6b1406436c560838116522aec33b8d91197a2cd46d28e651a3231dc65a8f17168a26e46448c451f4234fc4e281290d6e434c66b862107263e6482d8d8113b2372466f842f166630541188159195623b46c78fb319f22f6c6934e6ba166329454f8a9b19f2363c0ac90dca1cf364c36190e71b2232f459a8da51cca26e469f8c3719ae27fc73589ff14d22dd44a28ba510562e6479e8e8d1e7630bc5b8827f19be2ccc16890e49cd7363c5508d91197a2cd46d28e6513722d443618a69176a34fc61b8129070239ac5f090e11f823e644df8cdf21c63c32873d0b317762a747be8e231cee29544d085831c8943960f19072a1c723b408c909ca1c32f843618daf1d621a2400a8ebf16be3cc486fc63b1b7943762178ff4994b26e46448d1918ee32d478b8c451f422d44859887f17ca2eec5a28bb517d6388c0a88691190a29646de4c37986e289c65250d3a1a6364465e8b351b4a399468c8c771951435e50489c8a1a7364465e8b351b4a39948698d1918ee32d478b8ea31b2232f459a8da51cca26e46448d1918ee32d478b8c451f42) (ReplayFast.packedGroup 6 0x3e0c6328d550f863c9a881cc331c0144368868d1913f13c265cd8a071e7d40f65e98f5ea21b44344dc8c891efa3e845a8903d0d8632dc68c89cf166a335c6528e9314ca3c2481e8d191d2644344dc8c891efa3e845a88cb7139e2cd465290eb220642ca784cfc11a2a2a7455090b31b1e3c246d58b99176a299436182d10b063d7c0a890df195643246f44dab9c8e0a546d5873111da337c76d8de89b572e645da8a6521e23d7c5ed84db0d5a32ac6d590c9185e3d246f44f7b9cce32e455c8d3c95e728642cc8de69a2b34647498a650d8632dc4e78b351cd6363c68a8bb514ca1b0c5798f7b178e39da579c5831fc934566d08f479d262ed44d08f5f183e00545af8beb11da011c66f8f4721662eec68a4e6b976a1b0c5f08e6b17c22ed453286c31ef6160c7f24e6b9b421a2400a81a11d7e2d7c62e90df1e6230ea7bdcbb514ca1b0c5298dbd1ef60542875ca6517d61b0c5dd8a9d17ca39dc8788eb1008e36c668a89a0a20729943618cd71a3232dc8818bb514ca2a8487051039b1e3c242468e4714ae39a45e58bdb212232ac8818cde9cd312344ff8c1114ca1b0c87890e7183e00445b88e849f7b2ed47c787311f793c265cc8bb50d12268400a8f5f16be437c6558dc9219204946e88cdf01ae01dc7848e691d9144065ef91009a2b388c6534e6995862d6a784cac116b53c3653290b6a07b40ac81e8cb71a3226e46448f7d1f422d448868ca51e1a3a4c5328beb15423c245508e9314ca2db44e78b3519ae27145cf8d391f8213c475581250dc637245bf8d0919562f5c73484cd01ba35cc6f48c1d0e863452784d0b304262f7c7848d309e1b20446c74da194ce2d4a64dc15d17b2326a784c15d14aa3c247204d3993fe2a842be8b9f14ca2db459a848d1d62268400a8ca119fe337c6e881250dc63d046b98c25183a1f1c69c503d96da32dc68c89cf166a335c4dc8c891efa3e845a889c5221a32947498beb14ca40f47e084f11d5612143718d491b1e2a846d08b6d138a13c475586e3024a13345cf8d091b922dfc6fe8cab1cd23074479874317ae34546f44da1a166084c698815d14aa32ac7208b95134237f4650874319bd34c65ef8bbb154227446b58c6511063d5473a4d1599be035c5dc8f511ea6344462e8d151ba612d44ae86451a8234c46d08a271e1940f668c8e9316da32dc4e78b75207a299485b8db1216540f66c78ba51736352408f8485207a3ae27cbcb6d16ea121481e8eac9b6327fc550857d14ca2db459a8b9f091a3ac44d08015194233fc66f8dd1024a1b8c6d850b7954215f45ef90b71d620574784c68903423afc62e90e59e6230ea6e3cdc708ad3e3e09d877f1a3534767558124a21b44347328da5190e443468e8e651b4a369c7c78f7721c934768868e651b4a18841c98cd319b2369c59a8ef51a3a39946d28b350c420e4c6698cd90aee34945808d41188636347328da5166a2c2c6d38e671dea3c245848ab1135a18841c98cd319b215dc7c58d93138a320c5018f971cca369459a8da71dea3ae432a4f979dae36044ec90f31ac6400460a815919a22f847cb4d1d9cca369459a8a790aee349465f8c431f4a36344d68e651b4a15dc7c58d93212a3ae432a50e59b4a369c7338cb915722aec69e4b6999420542666ce6519e6334c6668cd09f2f1dfc6938d30a21b44344dc8c891efa3e8469f8f97135a364c4dc8c891efa3e8469f8d191d2632dc4e78b3516a22da45f08a69176a2fac65b8b35137232247d08d3f16a2439476c8be114d2280c4e28d1d21e627647e08c15035a03cc09d8fb51d0a2dc487550e5a1662eec43f8a9b21ca2be47118af31cd52da66c78d5121662da4769510d9a3227e2885c1c51e7544260168e78a20f228c6ea51059a1a3574646802d1de1440e6e881251b91440661d90ff801e266c6868d5d191a00b47714edb938a11bc76d50fd9a3227e2848ca69176a23b48488c7493f331dc65450e794d243aa7fbc9691ba2351466f4dd1938a00445b88eaa9a5b280c0798d2c98e331c470a4ed39dae271435389691da63aac5c08ed49cbb1dfc8624ed7885e416276aca03105634862178f3a96d321fc5f28a6909e200445b48cdf11da42726a8cb99140620ac2178f3b1aa24162683cb99140620ac21790d71aa23cea875ccdf16d243aa742c13b14d22ed44e28e8516d63b442e68dc9195618ec6de87b502a233dc6508f5f19be0b9470a8c33183a30946998b831e8134765f08a6914062ed466b86550d4e25a47688eab17022dc48768f4119be04ec52688ed19423f047198151137e0f847138eb91cd204645138a2b1a3a341c6d08af117ee051c7ac4ed997c229a427880111f82337c5b4813b21d53df668c90089f2f3e5c7bc89cf1a3242ec4d68d93137232247d08b511efa346476c8c7719693b6665290ad173e32dc59a8cd714062db44e289ab212a146408386550d4e25a402c8ed91a423ad475b8ed11daa3b5c7558efb011e3f047a08c0d0e76265c1408707002235cc8658e4b1cd2309466f8c1d188e303c4f188ed177236d469d84c51cba29446f482bf1ba201f462a8e071c5a3fdc1a98bf717e6341a7becf7d21ce32d27beccb7166a2db468c89c5215a42cc84a85191ada2fac5348bbb12d201646c78eab1df62a6c5ef84f1002240347e08cdf1956129c5dc815d1efa27427b7c9c516ea))) (q (q (ReplayFast.packedGroup 6 0x2ed45348beb21fe3a4c50184f121e62f844e286a712d23b446e88eab1b92337c8768cab1942293c526889b07d21a1471b8b151e5943fe87f90b29da73b4c6c750ff97762a6c814800f0d0a41dc0238f5ea1fb321c6d28d9b1a1613c47328d19138a2db4755896913f242546434d9b9f1636947328d9b205643f46438d191d2626e46448f791f422d4409d8b03160a43fc6d28e651b3640ac87e8a03137232246438f791f422d4409d8c111a323a4c4e789c51aa2363c76c8be121ce2dc46e889691a5a27647da8c15035a3a1287fd0b317ca43fc6c78ed31dae00447fb8cdf0f6a054444a88ed1a1a31546ae8c7517f2355287fcbe516062c1454d90ff2051366e6438b6d1b4a39944dc8c891f163de47d08b511a32273c4e28d9b16062c1428c8c77195235b484a8d8f0caa1a9c4b480591d6a3b447558efb0e0e4034655889b17ae4404501851918222c1c5cf904b2196392c6fe8c03188e303c5ff89e3183a024c3b28db51c6e34ec76587750d9e3872880d0b3153644027c5cf8b1efa39946d28a7f139e2cd27c7cf8f10ca1dfc6a54fe98276271435b8f991a5a3fa46798d2910aa09bc6a2810118e12ade5fa8e609d6f228c2558dd89b6b03cc3b68d2d1b6a3adc32a4fc197da2bc46d84f81978e2f3c7c04a8194ce2a9c6d88e409a971ed40a88cf71a95310e5b68e809efb3e2c68c8a73215a31dc65a4f8b9f16321e6438da51cca26e46448d3f1efa3e8265bc9c5196d421650090849b5f2a846d74af79942054409d9091179635127c5cf8b15ee18841c98cd319b2310a884c48d2211310e2bb89cf166a310c6928d8c9f1718841c98cd319b215dc57b8f8b150229047d08fc1156e369c5aa8c43196a2c2c5848ab515621b0c6418577221a251462d8d311ac6280467e8be5153a2eec0ae8d7b0d220cc464f8c651a1a351c75f83ff0cfe1ed47aa4cfd99262e447b98cfc96ab273c59a4f2f930222c474f4f55802a315431d86c314ce3d547978b551c6e2f0c5df8bc11d3638944418aef0c86285c74f8e3514ae2b543ac83d52205369e7e08af70c420e4c6698cd90aee3e2c5408ab70d86320c68c8e651b4e271488689450252329477c910d0c420e4c6698cd915ee3f0455b85771f162a046418a67091a273c59a8ab11566310c7108d2521c233946b18b0104fe4002580c94514f13be666889cf166a310c65a8d2519ca3f9c5b98b8116e237246798c9321be1ed40a882f3199235f462a8c5d1df2121c4ff8b01156a2ac485c86c3167a2a846ce8da116f6377c1dd8119198d42e66b18a79105609fc79e8de9185e0b4485c4a7993fe2e644158f3a956f2bdc6418d19135a18841c98cd319b215dc7c5910d0d6e364c5018ab70c420e4c6698cd90aee2bdc7c58fc119063464540910d0276273c59a8ab1156a310c65a8d2514f233945f28f991b8d2ade8798cd09b8f30447328cf31b8e333253cc13b182239940948dc91f32324c6798ccd17b618ec5db885508ae399e6648e249f832bdc7e0910d15ee399c6418d191cca18841c98cd319b215dc7c58a81128a29e45588ab71602310c6928cbf1f4a41446688e6b091a299c2be8b6d1a4a32d44e28129154242dc7588ce5134200540d089ff173e37246318cff18ba3be47cc8e8119263bf46798c0d17ae0e1c2ab87791902374a7e0c9cf166936ae5dd848d14ce15f45538aa11b56285c52b8a5513a20cc464f8c6507fe3d5473a8aef0c86355468ac165186527ce50c8a0513e539ae6a48d629ccf18841c98cd319b215dc7c589ad0d6e364c7338a79139e2cd2733cd25197e42547d24af79b4a399468c89f915ee36947328e67205626e46448f791f422d4468c8e93139e44346528e6b1b1e34544158a01139e3a4c3618cd7138a25140948b9921da3f9c7e08f3b1e7a30bc34a8c0b1bd134568598a9d21d634547e04e6b954239aa57bcda51cca34644fc8da51cca3de44d68d931a323a4c733902b139e335c4dc8c891f422d4488686b7194a280c57b8d8f211643cc7e0508b976a251435b813b2116271409490ed1a0e3a02845d0b317ca39742178be50276304450189c5210a422c6558fb50c76437c0ae87b51a1a26dc6ae8bfb1baa228c5ad4cb784623762845ca0301e6422a57bca031d26273c35b8af717c2304409d8f9921cd2bde8798fc09ccf36947328d1913f236947328f79221a26b47338d93128a2bdc68c89cf221a41447e089b919123de47d08b511d2632dc7868d3921652bde6a48d8e9ccf36947328d1913f21adc84a510da21a321c6d28e65137232247be8ef59f4234fa698caa1154e34c2886d10d1cca369477a8e669eef286436e8fec9deb369c5178ef51669399e8868e651b4a369c7338f7715ee3dea733d10d1cca369459a8b0b1b4e2c046a08b09198633c47338cb9157234f257ccbbb153a2be2710c6c30efe38842b284871afa33247238a531f1d3dee6788f7a9a63299c69850e194ce2a845f08aa716162c2458086c321c236bc2468eb118d22f3c5e08689034231647c18ca71a8e3afc77c8e7915d63cc40328ddf0c761d646034d1d9a3a3722698cd311b56295472050d194ca2fac8688da09503273c59a8a8115063c467d08b50a213285c64ac01518b2319464a8165221143ee5b689c521f52bde7bb8af7145e28b45148e6715822bfc7884dab97be2a9c5dd8689002a) (ReplayFast.packedGroup 6 0x272c0f94d2da07634b465c8cbd05c242c45448acb16622d5c59a8da51cca074c2bb8d25215e37ac4ff8d8ca15f32f45658b57166a369473281d30aee349459882e121623fc465e8acb16ae2cd46d28e6503a615dc6928cbf167631f483290ae99af2d6c66b4ffb997a3fea78acd531e29337665e862119ba3f647824b4f997a2d3a599cb3319ad33c667c8cf09d4f3c7c7534e71997a39c2542ccbd15092c3665e8b0c9cf732f473d4e7f997a39fa73eccbd1cf93b2665e8ec89d4332f47504e73997a39ca623ccbd188d3a6665e8e98995b32f46564cc3998633c27d6ccbd16692d8665e8b6099732b246778ac51e0e32e26f5c9cb139a04a46f58fad197a37ac65f8b3b1f2605bc0f98f9918fa41a47fd4fad9f5a3d346c28c251b3a003c64b8aeb19953e4e6c68a889bd732f465f80c502522cec6b68f41173236146ce868518fa0f4c6f58ca11ff53f9e4e28fe69adb2b2484483e1164d3fc665f8b3b18fa422466b8129158a2b2455f8b2714160f847a08b99165236147f88b32a1b72e645038f409a5b430c6178d2d211230dc4a290db1ada2b1455f8ffe9adb36145cc8a0713b63cf286dca891b0e3392696cd2d20760b845448acb1592436c67790a7164e35b46c38ce49a5b2b14696504799e2330c8238cf921462c927b4cba11ed1429e853814700fe3e4a6b6cc370fee30bc80b8f77216142d685190b4a07740ec6b68aa11fee405c7738cbf20863e52773d0171b8635b459d8acb15923c647528b9f20aa3b9c742864517653b9e6778f949fef40ec5218ff71ba6003c7738bb11df6335c0078cf715122cec5658ac515922afc0948ff31b0e2ca46778cbf19ca3c645058ea5173e41547428f411666309423a90149df730dc7ca4d6d96762b1455f8d6d1d4a3c6465f8fff1d6b410c7ca4d6d958a2afc5948cb3198a3612789d0551e2542d685a8e849fef2f8c5c68a8915962b246c38ce51d0a33bc7ca4e858cee2cc40948f69164a3ed65138a2b1f09415606e90c2a077405c81d4cc59022430a81dcb3b159240c481d8b271b4a39940e985771a4a32fc78c8ea51a4a32fc81390c301ba41945d94dc39b862a246728cc520aa409a59cc811218532f665e8ff3167134b67838cb89bb328344e086b71886265c6ec4ed98ba639827efcbf91fbd376e5f38bf11bb5293e4e082fb1bb1349e5f08d2696732ce47c54da393fe368a829d0531c053f165f88ae71f893b463ac85a51af12ce665e8b38a1672fe485950ff96da3a02769c01518ca40da6cdcbe51e45439e5288cd0a04b2dc400890249d8b414466850259756206c8124f038c7e3c8a734cbe71ab934762cf838d1b99415e5b68ba320ad28ee6db8a4a9ba3339454e8c8c949739145258b5295ab2cfc56a8e02a14b282c7a04f978d8636824f9c82f13e534e65f186451ba5331e76e8d111976331a6c9cdd71b253b8e62290ed196a3c5a6dfcf0515862ca2741cd191d253d1e4dc8c8916a23e8468c9008936b2a6c5ef8bbb207218fc5328b53034231746ad8fc116453f8e54d8bdf1ebe1a146ad4bb39fd634c47c550dba1b62b1c6788bb3198532e666b8d371f162afc65c4cf1870233c45608cd71fc63e2c7838d3699e3335c7f18f8b19e234da78fcd531311335e4e78cd6936726cc4d7896b136a3c7a5b5c9b919123bd2829ce6109ed383e15384a71c1e05948294cd5a11a3352777cbbd15de3bba876cc7719b2358a780ce1910de384a704c7531c113aae4e690090a32364a698cf0f1e0a37a655c8b28a1672edc74e5035979a36f250dca1b206943ee5328beb1d6226847af80471d3537b60e388711bd939de53382d11c89321e5338eb099cf299454e8ce69f932e447e4503f92aa3a6a71ecd051c793dbe4a286b7141a2e944e28f6f207e433e506842f219d2c1e68687b51a893e2e7c58b07190e273c59a50eb94ce12347234f7397223dca884ca9d221132964d08b3ca21344247588a55192943f663b8f1aa1a72d7c86f5109891a2a745dd9109142e1f0c8694fe594ca1b0c7f24c879b4a399468c8c8713f14036276900d135b276c6d44c87990e3e2c6d28e651a323a4c7bc89ad21fa364c53289b919123e845a88a35194a43ac6858e771b4a399468c89b919123de47d08b511d262c0c58290fb059242cc5b690fb059216845328da51cca273c66b8b9f1a9235cc6c788f31bd20efc168900ea16742cc1098d311a92363a73bd02b0d8643dc6c78e771056280436184f1139e335c4e28b991d563c048768b6a9d570b240a68f3d1e7630bc34a8eab16e2337c6f482d103c642a273bd0b317762a7473b8f471b413aae27889c51d563a0c0928eb9137e3d045138dbea1d73e2c6d28e65190e3de44d690fd1b2634644e78cd7137232247d08b511d2627146528c110afa43ac24689b919123e2c7bc8fa116a215f468c8e9314ca2fac5818b051dc626e46448f8b190e3de47d08b511a323a4c4e78b07173e34e46c78ba51f2e3522771d0b317762a7475880151b623e0c0238ee30f864292875d02b176a43ac87b90b315ee363c4ff8cdf10562e640088b711ba228ec68e8125090a32ac79e8bdb0c76437c34a8e691cba225452b8ec51e0528ee5cc89ff14763cec655848517b6374487350fd9b4a399468c89f91b4a39947c590fd2056321c6cd8d0b09e226e46448f791f422d4468c8ed31d26)) (q (ReplayFast.packedGroup 6 0x2fbc6154fa9976a0edc7d44de9995a37a45a74abd9f162af45618ffe9a573e2c55d8ac11ffd2b268568d2519c92f361c98cf29a6f34dc7c5ca491f152cee5ce81631b7529265248b3b179a2f145648d2b2072299c75a8ac514862c343d28b3d1d7a35aa586cb0d198a361c65f4a4996762fac56490391d6a292452390c31d321e946524b0d961a405c6c24b3b95922bac81c8a671d6a2a745dd90c30f4a36c459e50c3959240e48618b3b1f8e331465f906504fe335a7e3cb0d159240e47e38d85197e3c4c6964b3b96762c348138f15197e2ce47e34b0d959240e475a8a9d1492291c5868ac91d6a40e454e8d712142417a586cb0d0f4a2b2c75a8bdf154e2b245758d2b2072299c54e8bbb1d662a9c5648aeb2072299c75a8a9d177636c2759ceb31c892b2e8138acb197e335c4ae905f1d321a12586cac9161a40e2564cac91fd62c9c7f9507b87f241ea695d0391fd62b24168862d164e361c6958fef197e2cd47898d85204e2ed42c18b2299af2b1466b8ffd20853fae81c8d87197e405c75a8feb1b0e32fc59d8abf14e631f27f5cfeb1e262cd43d28d85204e2ed459190f7210d2afe55f82d11b0e32fc8138a8921862cec6c38cbf13ba275c813908f202e26d48588c231d6a2a7478c8ff3186e171c5178fad143e28846628ea51b0a418482f900f001e31746718d7d1dd2217c6238e4514863ca439883771ca126d675a8a9d1b0e32fc80b80c1204e423c4da8d8520e2331255fcabf162d3dae4f68f6a9d6741dc5458eb2a0df41bc7ac4b239d6a40e48478fe315f22c8a544c7311d6a40e454e908f176a3d7c3d289a116f52b2e8618b3b01ba3c52789cf13167542be5ce8f3c98d725446cd508f94ca40e255fcabf197e423c8214abf957e31ac441813f182a42bc50c8acb159233bc67a8c370fee3ad45dd8a89208241ac6d250419b1a423c6c28aa715362f7c83b800f1ab6417c61c8c2f20812afe5448ac5157e28146c68da5165232ca635cf191cc642bc59d8eb517762a245658a49159231ac5218b3313f628445028b431b1a299c6d28fc717be2aa47fe90551d4a1e945a9868903423f046cc8ec8966741ac5998a891dca363478c90af14322b2c5648cef19ea30dc3fb8c291d6a2aac5568d85153641b482f8ad1001e42c46ca86dd165a309c75a90af1b0a2a6c5658ac919de41b482f899b16ce003c7758d0d0d0a2f7c5628a43184a24547908b251ace3b4c61b826316762d0407a8a391c0a35e45f98c1d05763fec83e8ea4984f32bc6dc8c270d4230e47ce884b18253b4e7508af121992cb650c8aab155a27cc6f38f9d184e0e34609884b18712cce78c90af14322b2c5648cef19ea30dc3fb8eb51676423c6c28a9b17be2ccc81c9055165a16645338ea51bca1e946128ed316a52cce5628abf16522cca772d06b1b492aa675a8a9b154e2b246778bbb15962ab45548a4320da417c007868518ba35f47728ee910be40e45338e4518ce41dc75080471ca22a345954ad19d6a26d481350af951242bc5688bfd20712b465658ac919de33d45688a0f143230dc3fb82631b222d841c98cd313e62bcc5658ac919de33d45688a0f174a286461b87f7128a0e3461c8b411d222b2c5648cef19ea2b4461b87f713e63ad46128c51158a2ca455f8cb32085314665f8b352072331454e8be50f4a40dc632801516f631447fe8f9c9d23379440981ad1d222e0c5c38f3d10763a1a579cde715e6373460a81ad132e1b7461290f5186e25145648cef1d6a2d841c98cd315962bec5a090331d222e0c5c78ba91e7a2c941b08be71ad232fc8218d2516b23ff42bb80f52102074c7028e6519a23bdc6948cf308ea217c72950f5987243d45128b83171a2e045cd8b9d187a35a471e8b2517de32fc8218d251ffa15dc8408d5703a6401c7328cd11a263a9a857cd8d20d63692729c84b1ca535a675a9039198a2a7453390370f4a35a2696d0651ff93ad675a90389b8705646f24eb59d6a2b1455f8b2919653ad675a90c3158a2b2455f8dc30c5a34b45c08ff3186e2c9c06287f705a219742468f9d216242bc7bb8fe7197237b459487d7166534b675a8d2d1b863ad43168d6d20623e52696c48d216140c65648c37164e04a48524eb59d6a40c46968b351fda422465f8cbc998b2cec78c8cc51d49422682190889fdb2b1455f8fec9d6b34b48188eb5167631f459d8cc51e323a9459a8dc3140e2e646278ac5157e42bc6ac8fec989f3d040948c371fe53fb65948b329b4b273c7d68da51cca074c2bb8d249d6b34b475a8cbe9a5b2b1455f8b291965424e5528aeb212532f68329026a06340c465e8d2d161932f665e8d84a04333d43a286cb20412c365538aa515962b245338aeb167a36c40d08bc718ba374c6ad8147161940c656490311fda423c6e15031964e40c27f6cfed1542405c6c24fed9fda34b45558ac515522afc5338eb1189e005467f8edf186611e471f4feda15e3fcc5058c3702523d045cf87f7167628646c39017197e42c46c28f190dba3fb45508ea5185e37ac7f84d2d9a5a2a846a98d2d154a40ec17090af20fe436c0948c371fe5354e80b8d84a0ff41fc6e14b5ba1b63392857cac5157e42bc5628abf1ada3ffc6e150af9ffe42c2696cd2d1b862b1455f8b2919652cd613f90c29a5b2b1455f8d2d165232ca65ecac5157e2ca46594cb9939a) (ReplayFast.packedGroup 6 0x2fa44fc89b919123e845a88ac50b8e251435b8a471bd228ac5138a1f144235fc5f98bef17e230d47ff8c390a7235e460e804d05763c2c69884271fe636046718d9313ae278487b8bad167135fe6f48393158a236c2e386b7143e28847028e030e92307415d861902323c2c6988cf3084e36046858c1b19c6364c1e9820713ae35fc6fc865d183e43c2830ca2b144e291c5178cbf1bd20e4c732906117e62fbc5f88cf3186a3ffc5b78c391eea14e45c48d78a0c339945178cbf1bd20e4c56285c7143e28847028e030e9230746e78b891eea2dbc679869d0fd234c47d6c42719c52e2660e8e651bd20e4c6698ac504c6288415d8619023234c46688cf3119611bc5c44e6197e23ffa58ccc37125a2c647ff8bbd17e239845a584f71d9e2f147024c3789a60f947ff50b19a5634dc81c8ab9196526d65f58a6715d636c4636508f958a25146a4505d996a2b14094905c9513336478b8577196a4176692905ca10f2b1409489ff17423cfa55fcbdd01ea3812531ca6314be3a6a738ca3f148239c2821c73114d241d27fec9ab1e2e31145864da39a4a2b140948cb519ca368c6495085958a25148424d21972207146904ad996e62ee468b8e809e572fbc57d858305ee426479584f715b2381259bc75309da2cda63dccd31cca3344679893f18f52c8e03e8dee9ff32a8c6358c9f05663fe259ac15d1e49433654b90cc9f6311d434e8fb09fdf2a842be8bb914ca3d7c4d08eb09fe71b0c7834df795de3f7c78e8cf30ba6342a6eecddd13ba37da7f5cf0b1b9e155c6854eb39542374a58ace03162a38c2565ca6516a5431e74a8c55218d42863c990a89ecb358c85d4d1d940a3472574cbdf153e2ba41838bf5191a1a447b282e51cc1362e5b88d8a9f1743b478d4dbf9b7e3e2a64aca4919293a0e5248e829e8f29247a34d319a623e2a884ca49221135c66988f8a9dc7292477150ed949243b2797ca491e5d3de65248f789b5729246d5510594924412815ca4920553f765248fdc9fa729247e94fcb94923f2a787cf0f1f153b865248ee09e0b3c147c54cd99492336273cca491cf135565248d549d3f292474f4ef194923bc2566ca49159939b65248e6c996732cc7c54baf94922eba74bca491d2d34665248d18967329246c74f159a5e30aa813caf11ec93a767b18e9c9e2730744be8e31053a373a696c47502762fa48624cd7988a3a8c7f28d92956f2bc42e98ab6a0cb3af45cc8f40991f2ef46474ed995de2fc476c4c8f8d0a323c537ca6b14de3a72766ca491d993f1e6228cfaa02f05946774d85846e33ba652ca011d7a3eaa861c5471cbd390e5a18b50989709fc80e4dc59b8a34a2766ca7714ea3b32547c5151a4d336e75e90daa0932924732896b1bd20e4c6698cd90aee349487c8cf720a2334482484a71a99412628c896b0d6e310c606899720922d9460e845f1a5204042628e149fb740946794de9945237a2561cac31f1528a67c58d2b14523f6a517ca49145e34946f48cda958f339478b8c4519f642b2634c77f05c203045508c691b3a2b1c52f868513363a645af8a6d1a353dd678c8f74951b2d247528cfa99b7336c2bb4ac795422b1c7148a8d151e312c7214ac78aca1ab46be8ac6948f19dc75a4f5b949243b2563ca491fba15f42238e47152a368257ec5a50cd23ffa7c8cf911f153ffe7ff8f8a96af292466c4a2d98fa364a514c677145228b45ab8afd1606402a6a0ca751983330463e4b31966235046614a7b99e2289481c4b5b9d7a1e945ad4a7d94fa29ec7884a259456289457f8ac718793a2e7ad8e8a9f8b34942a88d8d1881395e5248bb51f96347c7c64dd1997e3c647528ea31692364c78b8dd119f5326652482bb0e8a2c0c5758793193242a472b8ac91aaa2a7c7e24d879382364a662cf171d453af60948b311d692c364b58cfb1f45290e5f48be71d46339478b4c9987ca326277aca7d14f63bd2562cb311d6b3e2c561cd2b1fb7337c7ed8cee9987330c5638ac319dd2c9e5248a6902762bdc679848d1cca363c55090f718d22f845a990f10d122c4c7644f079b02364a60bcba100fa35ca7b6c00f17c62a8c6e94eaf907a09ac757509b84de426a5a7cf8b15862b0455c8cb3169e2d5c66f4c3f9af2380c2278bc9218d3ab650e8eac9c1f1f0c54d8e0ea153308c8544f83977a3e0a5aecc0116de2d726dcca05185236e27c0c6c315223e0275bca0d13863ada7cdca0d0a4e3e6a7b9ca011ee540de5f28a9d206d397e61f8e5e96ef2ddc7b64f6193da3d827b3ca231ecd3d765118f5c94e329c45248c169ec729bc7b14d379a6e2c9c7834cef9a6e33bc7835039964e161266fccef0b093c2e7858cdea17b280c85e4a8195422a026a7cc011a9d31866118c609f8b134c7e25073984641ca637c27f18dd424e3169092a1672ef48594ce785a2339a7f2cbb51fc93ef65348fbca17f2a7485f4a37938628da878ca6521e13aa65508ea89fc307147f04eb194ce3ac26e2c5f51b89412628c90489b03280c6c04c7b982231ea615caa11ba53b0e1f090a4949f28445274dd98b0237626d7c2e11b5d3fe654f8ff89f9328047e450a7a14e19da82fca9b20bd310e4e08c42a1331b2c84c4f7593963dd24e8ca9b13a13e7e6eb8f9e99f7375c67d4e578e8a07740c48e57163235e264cc745125a14e472b8c991af12bd657a8ec31d92))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c5c8764bd397d228546958bd3208143365f982f31dee054450a8d2b1c0638c458a829d1d4231fe58990c6a12f113c7ff4ef58cd216947ff4a7d94fa127c77a8be91f4239946f4839319a62b1484b899b16be31fa84bca8b093e2fa47d08e651bd20e4c5238a2b144e3cb46e987b9152e30e461a8af91a36054484b90cd0bbe2b3a63fcd1b1c4e04ec5db8cd119e60ca463f8d871d012b3e6988ff319e52be66f4839319a62b1409d8af89eb7293c5f48de90726334c66c85771f462b2465a8b171eb62a2c5678a3f14823a643428eb31b5e364a567ca4f1bd20e4c6698cd90aee2b247d18cb5158a1adc5678d931412270c64c8cb5159e364c5458be91f3e3cb45458a2f133634bc5b38b331bae363264ccc9317262bf44d68e3a9b5f2a2c6f4839319a633642bb8a2f1e5a36347cf905ca1cf27ac5628fcd13ee27c44b58de90726334c09486b71e823a044ec8c25181a30540dd90e6962f27ac5628ba517323f324d6cac50c62288c50f89d713592bf656286311446287c4f289df1b513e7e4e18a8b1f4239945158a27148e28bc6f48393158a1adc44d8d8d187230d45f78af11bae380c27b90970bbe10a46798d311fe6228c6b28f9e9baf270c6eb89b31f4228bc65f8f191cc637a41c98cd3158a1adc61b90b102b2359457e8e5f1fce3342567ca8b17d23e846f4839319a633642bb8a151a562a846e9899b1a5e35bc5af8b67159e375c4d98a2f197e3c647318de90726334c56286311446287c5c98b17181227846d78e0b19a21f747f38e5e962f2e4c6eb89b3145e32fc78c8e631bd20e4c6698ac50c62288c50f8dc11b521f745ff8e5f1a363f9c1708cd0959f324c5998acf17de2c5c44d8e7c959f266c5b38a8b154e2b547ff8acf191d34165c98ac50c62288c50f88b90ea6370258bcbc317e21ad47ff8ad716412cce50a8d2b1c0635e45f780f51cf92b7e21790849b4b34343478691166e2eec5f48a151a562fcc5db8da4949f2cdc5dd8be91f42399450a8de9072634ac5278adf161a3e7c5998a4f15be2c3465a8f9f166e2fa47d08de90726334c56282630d6e288450e8b17166e2fa47d08e651bd20e4c6698ac504c61adc5108a1d08de37cc6828525114e30346688dcf12a2326464f8add07fe2fc470c845b1ffd326681b8c6b1b2627ec0ea8b4a962f2ecc58b8b37180a2fa46f4839319a633642bb8a2b144e291c5178ac50d6e34ac5f78bf1186a3ffc61c8539051235e43478d0d206e364c6c689c3193242c40ac8d64962f2c5c81b8d931386349c65a8b3717d237a41c98cd319b215dc5178ac50c62288c4a88c6b193a3c9454d8c93180643b46c68b91001a3822693ccd1119608c472d89d9183e28345088f5b21621e4c6934b3399e62fcc5db8dd50d2234343478da59c0638c458a8ea117da2c4c74e829d218d375665a8b371bd20e4c6698ac50d6e40dc6c989c3198e151c501906b19a231ac54d8a9f21da42c421781591ba941ae4e182311ac9331e5178d8c9697270c39b910695bb285469586911a1a327c34783ff1c0638c458a8e1915ba3a847ff8b1116952b7e5178cbf18f9293e5178cbf18fa3e845ae8b3717d237a41c98cd319b215dc5178ac50d6e42b465a8a4f1bd20e4c7d08e651fe633cc5ae8ade949f2ecc5e98b17206e366c6c98a9b153e43b46c690b1085e42145278c93193a33425e9cbe9148e28ac5138bd317de2fc47088c351ffe0bcc61c8ef70a720a246bc4c9d966e3c942658865193a3ffa58bca151a561a44686868f2083380c58a821d1d412cde45889811ffd2d766f4839319a62b144a88af9a09e334256fcbb717e62fa46958a151c221ed40a882f31a1a3cbc77b8f251c623f7c56f8ffe9fe72b141318a21143a00442378e5a9ee737a41c98cd319b215dc50a8ac5128a34ac3da81511a1a3cbc7918f25153605748768f7319253e8650a8ac51a5626e46448d1920122dac7d08b7516a23fcc57c8b39174a3f345cd8b99172242ec87e8cab10fe057431d8b5d1a3240245b589c515f22ce45ba8ac5174a3f345cd90bb1bd20e4c30c81191a2e3a025aecd1b0f6a05446868f2f1e492be668c8af9151627e468c900916d62dd47f9900e95f3346463b8cb51e2e40245b58ac50d6e3a8c57c8a151a3231dc65a90ad1e2e3a8c8048b6b16ea3fcc4dc8c891f422d44562812903fa34ac5508b5d18ee32d48568a65158a18c450f8213195241c4601815d166e32aa5aed0fd173e3f346b989f113ee30748258f4121fe300c6128c0d201a32ac57a8d3101ba2d744be8e4b17fe41046b78b67162e291c6f48a2b144e03d414e8c391e1630d403b8cc6962f2c5c71850419336374c6ad85871cfd2be66c9909513f12a2e5238a2b144e179c2c3900a9f6f18ec43f815d1f6e274258bcbc3180d2bd669586451856266c1928b671af2380c07a8759053a2bd2806cac50c6207f45118a1f201941c65dd8aa1154e27446b5869118ca220c623cf611ce9403e68c8c77196a26e464490091f422d448568bad1a3240245b58ac50d6e364c50189c1201e2a8c858815913b1403e68c900916d6364c4e08c77196a42b456286b71ba6003c4cd8b5f1cae0aec7838d30975b1b0c5da8a651542374c007899b1afa2d7c8778e409fe72b145c68be31f9a2e9459c4fad8fd23eb26bfcd1918ee32d47bc89c517022db45b890bb215a) (ReplayFast.packedGroup 6 0x28740088d34957f3e7c7c58fa11cca28546f48393158a098c6958a21143a1a3c55f8bf317de33cc73d80f51af2307469a82731be52afe3478f9f1f16365c7d08e65142a37a41c98ac504c634ac5108a1d1c06381455f8c1d0eb239ec7ff8aed1eae307c03b8df319e53e2e6c3896b16ea293c7d08de90726334c5628129186e2cdc77a90b12082334478b8ea314fa2dfc7c54f9f9b0e2a2c7cf8f731a1a003c82f4f9f9b2e293c6f4839319a633642bb8a2f1f3e361c4b58b75149e3e846f4839319a62b1409481fd1f6232645458be31b2e361c4b58b75149e3e846f4839319a633642bb8ac5025207f467b900d15162f8c6c3896b16ea3e847328de90726334c66c8577158a04a45c98daf19ee361c4b58ac516ea2e7c7e689f721fe303409489f11e8230947d08e65145e37a41c98cd30e3207f46b98c91183a33445288d8d0e0e049c2628865216237146b84daf949e28bc65f8f191d4a36bc6c3896b1f4237a41c98cd3158a3e9c7f38cd09b5f361c4b58fa11bd20e4c6698ac51b5e3bd47f38cd09727324c5c98fcd13e227dc7a08e81184a30342788f9919a233cc5f98557177223b4629500d9e2e31147518b9f1ae63f348068c1d13e2324c8738f411b2630945508b331ba53ec665a8f17188a3a8c5cf8d731f9a30744f889f71e823a046128c0d192233447d88cf721ce29442468d929f63293c78b8ea315162f8c6c3896b0d1e380c562905104c6291c5158a27144228745f98bef17e230d47ff8c390a7235e460e8fb1002234d27d8cc1d1bd20e4c56285c7143e28846798fb11a1634c43248fad1fd53e7e6728f1b1e2e3a8c7cf8d7d172a2bd46494f9f949e28bc6728f171d46361c7d08a2f19ca3c5c622896b1bd20e4c6698ac51a9a29a482890d519a2364c2468aa114952e565ca900c99331a3c5458be31b0e25ac5ba8fa11cca37a41c98cd319b215dc562812915ea324c5c98fcd13e2413c7cc8f4119a233cc6128bf30aae380a57ac68f1516361c4b58fa11cca37a41c98cd3158a413c7cc8cd119e6155c7684c539c06314c71650119412228c8084fa79b0e25ac7d08de907262b142ab8fa69b5f2a2c5f18b331b5e374c5508d929b2f361c4b58b75148228fc5278fa11bd20e4c6698cd90aee28bc65f8ac5025207f47d28fa31ce239cc53e8cb51a1a3bdc8768a8b1ee633945cf8fcd13e227dc87f8c91201a35cc6688c93183a3b427b9cbe3166e2a6c6464d8793ba293c7308d871ee62dd453e8d9717ba3e845178cbf1bd20e4c6698ac50d6e41446688ef518ae2a2c5998ed10d1e13dc7e58c411b1a42546158a2c9b0f37a41c98cd319b215dc65a8c93172a40324eecf17188a33ec7d14e61945e32fc78c8ea519f63e92768cef517ba380c7688e6096672f744cd8d2f16ce2cca53ecac5174a2e6c7e64c579bd20e4c6698cd91ac63b8c67d8e9297a72f745458a9b17a5365e7b98fa11cca37a41c98cd3158a07f460e90ab1a6203746cb8f7320a22b126cbccd10c92373c3f48d96a15730747d08e651bd20e4c6698ac504c6288450e869d08ea33cc8558cd09ee728bc65f89cb149e3e847328f191cc637a41c98cd319b215dc56285c7143e28847ba8f731766273472f817d1ffa32d462b8c9314fa20444ee851921da361c60e87b119c6373a6c3cffd145e2b140948d8715162f7459b905f15ea003c7e58c309b0f2b1c80f8d8c94fb28bc65f89cb1e32398c4e68e5f1ffa32d46f4839319a633642bb8a4f1eea315c6498bdd02fa2b140fe8a7d17362e7c8768ac7154e2a2c54d8bbb166e365c60e90911e42132c7ff8bf115de414c701895520ee1a3a53eca2f197e272c78c8e63139a397c5278f7502fa2b140fe8e4a98af2b140fe8b95135a315a618ca2f197e28b27b9cde907263e847328a4f145e32fc7ba8f7301ca33cc66988f319a2026461889cb1e32398c4e68e5f02fa3ff453e8be317ce410253eccb517e637a41c98cd3158a07f453e8ef51bd20e4c6698cd90aee2b140fe8a8b1c061a3c0038fcb1a5e417c5648b9f1c9529f68768b9b1c953d6e1918e0a9ee7293c5178cbf1eea272c78c8e63158a07f44e680dd1cbe05f46cb4bd39e4642466868c9f212130c65278a2f197e3dd44e59097983a28bc65f8f191cc62b140fe89cd01ba397c0be8d96949f3e847328a2f197e3c647318de90726334c56285c704c6287c5108a1d149e307402682bb0c3204646e78d3119a233cc69a832913962be64e684271cbe0cfc6714b5d976a1b0c7084a4f949e2d7467d896b17d23e846f4839319a62b1457c8fe719a23e3477a82f31dee05443da8fa1149e2d7467d896b15f22ed45f48e651bd20e4c8628d311fe633cc5f988ed1fbe431c84b8e3096bb293c53a8a77145e32fc78c8e631bd20e4c6698ac50d6e31144e68f1713962d744b58c311a7e3a5c3488bd314ea29dc770899b17d228bc65f8f191cc62b1435b8a8b1d66374c5a18aa31386363485881591ac92f4e7719041166e40dc5a181d5138610bc5068e3aa1231a3c5994b5d988a3c5c65a8a4f176a2fa47d08a2f16ba311478b8a4f180a41045458fa11bd20e4c6698ac51fce33447d08e651bd20e4c6058d311fe633cc5f9909096bb339459b8b5d1c221ed40a882f31f963bdc5e98d8d1ee634c2527ca2f197e31f45278f5b14fa42b4820ca2f1bd20e4c6698cb519ca)) (q (ReplayFast.packedGroup 6 0x3d2a807d00f1e7d3a5662a8e95218e32ec24c8e2e9e7f13dc527909717ba361c5b98a2f1e7e3634620500f97e613dc62a80071a5e1a3c527909717ba361c5b98a2f197e37a41c98cd3158a1adc8078fd3137642345458eb31e7e3f2c7a38a2d140643cc6c08cd11ac22eca846cd87000e3324527909717ba2dcc6ea863b1c4d3cfe0038cc90c76389a6eac00719921a3c5c08b73145e32fc6f4839319a62b142e38945143e28847e58c571e8e20ac76a8a011cca3cec5168d7713ae389c708804105c2373c6688ce10ed2338a807c68f1a1a293c6c38de90726334c66c8a2f197e26ac7fe896b196a3f2c63b8f4718fa403c5178cbf0d1e26ac4b58fcb18fa3d1c7fe80071a5e34345278bdd1b0e2e04562812915163acc6188dd514062b1c0b78f3ea01f358c8078dd5158d403e5c08ca4949f2f746c38b73138e28bc65f8f191cc62b14094901917e6293c4b58f75139a397c807901f211e42345638c570d1e001c5dd8b3715362a9c5458d0d1a5e2f5479a88791f9d403e5278d87138e28bc65f8f191cc6273472f8d8d1ff92be65f9909717ba38c47ef90bd8eb23ffa846ca4f1b0e271c5178cbf1e32398c7ba89cd1cbe25ac80c8bf3212e2f745628129203e423c5638c57166e2a2c7014a4f9b0e406484b8a2f197e3c644dd8b6d21763a8c7528b491e2e32d45278bb3211a361c80c80d716de39945c08b731bd20e4c6698ac50d6e29a485e8a69128a1adc867882b1402364c79e82d1185e41ca85ed0ed1516318416890bd1b2542365178d8c949f361c5c08de90726334c66c8a2f149e2f746c38b73145e2b1435b8a8b1b1a29a44768d81211a364a527cd6304fe293c4158d8ca11b42347594b6f9a32402485d8b6d16d540666f483932031425e6c38de90726425c80c82bb1a62013484b8c1d1b0e271c5178cbf1e32398c6f48393158a171c50f8a2116de373c6798b7115f12dbe15d8d31009a425c60e8d87170237a456285c7128a287c5108e651a3240245b58b711e16109c4f48ce313ae2dbc68c8bdd1516403c4fc4b6f96723cec50089f8a03340645b68b6f12d633cc7328f46a03328bc65f8de907263dd485d8b712032346284bcc1d17ba361c5c089c7145e32fc78c8de90726334c56285c702521adc50f8a2102321a742ab888f1a62425c4b58b6d21763a8c7528b491a323c5c7328cd1196a373c4f4842719c6306c4eb82071a52293c8768f9f1516361c5b98c37154629a447690c11c660aca7cfd0b11d86322c6728d9302ba3f0c5329070a12f1a7469881191b0e271c7308b6d212d293e5178ac5128a3cec5008d8c93d32b142e38a1f144227844f48ce29b0f27546c3896b149e3e7c7c58bdd17ce2f0a7c5cf9f1f16361c4b58b751f4237a41c98cd3158a04a40fe86b7204e39a453e90ed1dc62c8478d8f13173e33dc7e68d7313e227dc60e90ff21ce30346488d9319a212345284e69a04e39a46178f9f1f16293c5178de90726334c66c8ac5128a42ec7518d631e2e2c5c6e8842f203a3632590c96b191a32a454e8d97a12a364a813ce69185e3e7c5278a2f1bd20e4c6698cd9158a25146868abf1a62409c6cb8de907263e847328d871f3e39a46868abf1a622c846798bb917e61a3c3488f8b17d625ac5ba8cd3142a2b146958a7d20a23c4c6688bbb0aae3a7458a8e311cf60a7463f5027a1763a8c6b18f1718963632789cf9f1bd20e4c66990ed149e33646b190bb1f4239946c38e69157e34c45908cf317e61a3c7c5896b158a07f45e18f1b1e262e7c6b94b219fe625aa55fca151a560a2410e8e7a9cd339a45278d8712d63e7c55f8bc31f163e847328de90726334c5238a2b144e2fcc5f78bf119e630d47ff8c39164214e46c3896b158a098c5108a1d1a1a1a3c6bc8c1d002234d2590cb211aba3342734ca4f1b0e25ac7cf8abf17862eec7c58d9717d628546958e690d2234348138e9d06361a3c73d8bb91c06381429c90ab0e923ffc76c8e489cd3293c6c3896b1f3e2afc5e18f8b1f4239946f4839319a62c846688c8d1cd22a5c7ff85d320a642ac2ab8ace97872dd46f4839319a633648208f171d4629f46b18b9519552c866c38b2112d52afe7cf8f8b1f4239946f4839319a62b141318a471456289c5108a1d157e2f0c73f829d0eb203d46e78fff187230d45768f1d181a3f7c2e98cf319a2058469a4e7f9f3e3e2c55f8bc31b2e28546958e0509ee2d9c73f8f9f1f162afc5e18e05031233ac0038ecb09ee365c6c3896b1f4237a41c98cd31be638e42ab8b2119a138e65dc8e389be73e7c7c58abf178633dc6868d871f4237cc60e8f8b1c0a13dc74a8a711bd20e4c7d08e6519e63bdc42f818919d6001c7658d8712d6293c662896b1cca37a41c98cd300ca3b1c732839319a60a9c1ef8cd102c2373a763cec7163a2c6c71b8fd500ca387a7eacff3149a373c5d981611faa38646684cc59ffe33146f4815d14b229748208e1b1e2e373c3e38ea2998b331458f8aef1fe6414c7ea8bb2998b37a471b8a4d10863c946e790410f8e33126f9cde9072639946f98cf29cff39fc813c3b7204d2c868278ac49c7323b47ef90c71ffe210c1ef80651c6e2c7c71c4bc39b0e3e847328de90726291c5158a2717862fcc5f78bf119e630d47ff8c390eb201946f98c1d1af2001c7658b21180e2c7452d8ef29be725ac56282631442) (ReplayFast.packedGroup 6 0x289c58c8bef17da30dc09f858321323d6428f8ecf178e3caa58cc3bb027e30d458c8c389aff28246c94b159bd20e4c6698b15216235fc5458a0b141e28148768ca89417361c807896b16da28bc5058a431afe2a2c6178b71137631bc5c08de90726334c66c8ac5128a1adc77a8cb51e2e3a8c79e8b391ac639946558cf313d23d8e57e89ad1c76431a505cd7f151630bc58a90b11b0e403c4b58b6d18de2e046f4839319a6336456289450252282c7618ef5196a3c5c8568c451d4642946558d631e7b3cf47a250a5951630bc6c3900f12d62dc44dd8b811bd20e4c6698ac5128a1adc6958a1515fa26b471d8f451b262ce45938cd09deb35fc5458c2f1b0e31bc5c08de90726334c66c8577158a251464990ed135a3d126bfcb152162361c807896b16e22e046f4839319a62b140948d7f184a2cdc77a90a51e3631dc68c8e6519a233cc5f98d7f166e2c548588d87201e25ac5b68c6f170237a41c98cd319b215dc5178ac502521adc7618ce51e36290c78b90ad192631147518c8b17d627a46c98ad516ba3ffc0a88f63216535fe58a90b11b0e403c4b58b6d18de2e046f4839319a633642bb8ac5128a35fc5f9909116de3a8c7328f17196a324c4f489ad1c062f8c5f38fd7221643b26bfcd87201e25ac5b88de9072633cc7328d7e962b361c807896b16e237a41c98b151bee30dc6c3900f12d62db46378b811bd20e4c6698cd90aee28bc562894517e642445b78ea31cca3c5c65a8c93135a27a47018be3148643b4503910a962b33cc7328b1493d3361c5c08ac50c6237a45118a1f183a223c6e7819913d236a258acdf7186e361c8078d7f12d542465f481191c0537de5238a2b144e1b2c3a2900aa01f403c50a8f471cca37dc85890911b0e37a41c98d2b16da2dc47308cf317d204645f98b151b0e2db47308de9072626ec5c08c6f19a633642bb8fc7196a324c4d690911a1a3f2c5a28da5145e32fc6f4839319a62b1409486b71512416c57c4b158d1e380c58a86cb1cf52be681b8a2c9b4b28bc6c64df7a12231bc6c38b8116e637a41c98cd319b215dc5178ac50252403c5b68b711cc22fa47a38e6519e604645f98fc7196a324c4d68df72122361c8078b6d1cc237a41c98b71145e32fc7a38e6519e604646d2903717762fcc5f48c6f17022dcc6698cd9135a2be4701868f09ee3f2c6208e9d1d2628b46638aa715be358a6fbcaf9158e380c761868f09ee33446fb8e9519ee315463a8fff0b06116c84d4fc79e2e3f1c8564af99b0e2e045628945185e2a2c62b8a0f1e89403e6378de90726334c66c85771b0e271c4ed8ffd196a324c5c08a2f158a18c45118a1f001a36a470582991b19293e6f4839319a633642bb8d41145e32fc74b8a7718f9276e5178cbf1e32398c4ed50919b0e2e045178ac50252309461b8b37216242445634c6f9b0e2e045178ac5025231bc5278ac7201e309461b90912161403e8078af918de28bc65f8d87139a271c78c8e631bd20e4c7a38e6519e62dc472f8ffd19a633642bb8a4f158e2e045628945185e2a2c62b8a071e7a40b2807d00f212e2f747018d7917e242f2848ca0b1e81276e4e68e5e9e7b276c79e4a4f98de425c5ee8d871702285456289451a562cdc52786911a1a424455f8c2f151634c462b827f1e8a283c58990b0949f2cdc6378a4f1b0e271c5178cbf1e32398c6f4839319a633642bb903715f238ac637900f17ba361c5c089c7145e32fc78c8e631bd20e4c5628945139a3d1c7328cf316e2397c8308ffd1516363476a8c569c57364c63e8d411c552c4e36587451d4138ae53b8e319b662d4257cd00f212e2f746c38b73142a34ac5f98af91c062c54718826b107a39ec14e8cbb162638aa637ca4f212e2f746c38b730c7631bc59b887f02ba38946878f2498df361c4b58b71149e18ec84b8bdd17022dcc6f48393158a04a46378e6519e63f4c5b48a091e8230948668e2696d318ec5b98a2f19ca42b45b48e269fa737a41c98d8712d62dc46378e6519e6293c84b8bdd145e3f4c6f483931b0e25ac5b88e6519e62fcc8078a4f212e2f745c08cd3158a04a47688d87149e18ec84b8bdd16e62b1409490db184a43347134ed1a18e2a2c7688e0319a230dc76190b09fa7339478b90ad188a3f4c6c950c79bd20e4c66990ed1dc632d46c990ad1fa71b0c53288ed213931be527909717ba285456288db128a34ac68c8f7918ee43f465a90ad18de361c4b589bb201e2e04562894502521adc8678a0916723d045458c251afd31be6c986c314ca2d7484e87b502a2307c6be90c51f522cf46988ea12162166487b8c6f1671403e527909717ba361c5b980071992389c6c3900f0d1e343427b8007149e425c5ee8de90726334c5178cbf158a1adc31d8f471f9631047328cf316e23f4c8638dd517a627fc79f4bd397a6001c6c38de90726403c527863b1e8e39946798b711fa601046e78bff1dee217c84b8b8119a62b142e389450252287c5108a0b1e9626f41f08ce119a2308421380731aee2ecc6948c5712ea2a2c7144bd3a162001c6c38de90726403c527863b1e8e39946798b711fa601046e78bff1dee217c84b8b81158a171c0948a1f144226f46708c21084e01cc5d98d290d661ebc7144dd5958e40dc5168d8d20d63754668895117a5431e6c38b81145e2b140948c25186e2cdc8588ac71416))) (q (q (ReplayFast.packedGroup 6 0x34647328c451e2e291c6c38fb5173a28bc65f8f191bd20e4c6698ac50666251450f8a1d087e38346f78c25183a179403e881b19a23a946798f3d140e33946358951024e09bc6bacc9f07fe385a849ca2f21262c346ba8a011b1935d65238d871f6a2e7456289451aea28ac5138a4713c209fc5d9901b148e361c7da8b9d21262c348338f7512d633ec5b5842f18621c4c65a8c6f148e361c7da8de90726334c66c8577145e2b1409490d10566332464f903719ca41047a58b730dca33444d6877f05c2324c5ed8e1093c3291c6c38fb5173a2b144a28f45148e361c7da8b9d158a251479d8a471b0e3ed421f8bb3185e424c5868cb512d631bc6f4839319a633642bb89e1038a20ac6498aeb0f2626cc7c78fc493673dd45ed8a471b0e3ed45ce8ac5128a35dc21f8bb3185e424c5b58e65161a26cc4ed8c6f145e37a41c98cd30b8e04a450f8a2119ca41047a589bd16e630943728ce1199633446e782b30efe01046648e269aeb42c40738f3ca0cf28bc5628129184a3e3c7a58ce4a1a32bac6654f75a12628bc65f8f75161a423c6c64fc59f8a332a849ca471b0e3ed45ce8ba518de28bc5628b751f9a2db48498a07141e280450690b11b2643446378a2f20ce28bc6a686c30c5a28bc5dd8d8d215a35d452a89b4a0cf36347e350d19d46363478b5093948e361c7da8b9d158a25148498ba5148e361c7da8b9d158a2dd47e68b71137637a41c989450d6e43448338be516c6290451f906715d643445dd8ba5148e361c7da8b9d158a2dd47e689bb128a1adc4ea8f3d219e10fc6c98bb314ce0b447cb86891b622fac5424b639e8e3cf48678e65087e364c6798bb30f4a2dec5b18d5ea12742c40738f3c9f1f08dc1838ffea0cf2bac8688bbb174a291c6c38fb5173a2b145ba8fcd16da2dcc5178cbf1e322d2480c8beb14d223b483b8f4ea1a32e945238d871f6a2e745628b751f9a2db44dd89450d6e34ac57590d1174a291c6c38fb5173a2b145ba8fcd137637a41c98cd3145e251409486b7196a339463b89bf1a3233448338f8f148e361c7da8b9d158a04a47a08c25128a15f48495067a19e364a868cf171f8e42b47518f3d219e10fc6c98bb305a21b0c39890d0a1273cf461790929f1f291c6c38fb5173a2b140948ba516ea3f347a08c2516da26ec4a286b71cc23cf48678c2f1b260b848494c6f98de3e3c6379067148e361c7da8b9d13f628bc65f8f191cc637a41c98cd319b215dc56285c7128a287c5108c451a823c5c8208ce5138e31f479e8d7714ee30bc21f80e7176642c45528d8d0f26423c53c8ed51d4a275c6d990a91a7e307417781e316e2338c7854f8fa0ce291c6c38fb5173a27ec5178ac5128a04a47c78ba5148e361c7da8b9d158a2dd47e689bb13f6251435b8f3d219e039c6c98aa521613e3e4b58b0d158e3d2c04d90b1154a363476a8d92a0cf291c6c38fb5173a27ec5628945153e42c40738f3c98df27ec6f4839319a6336450a8ac50d6e34ac59c90ed1ac63b8c65a8b0d18de32ac8338a471b0e3ed46378cab196a2c344fd8de90726334c56281290d6e3f1c8568f8f148e361c7da8ac502522a947b490b09f1f364c4df901119a22ecc65490d5217618ec7de50679e362a746548d9321aa271485d8fc70c76419c879873719a23e3c5d9500f9fd23342637ccb5161a2dd44fd8a15148e361c7da8ac50d6e3ad45cb8c6f148e361c7da8b9713ee26b483390fd1a0a27e2637cfcd13762bf44d68e3b20ce364c87e8aa51d0a42c2833cac50d6e2a7c54e90b11952419c6c94d879bd20e4c6698cd91b0e2dcc637900f12d62db45b88b1509ee30dc58c8a9115262a2c7328cf317e63a745f18be91ec92a2e58c8c3718de2b140948d19167231dc6558a9b1e3637246544b19986e2c540038d2f1b0e403c4b58b6d18de37a41c98cd319b22b140948b19151637dc5448ea317d2374c8768d63155e3c6a6fbcd87201e25ac5b68a2f1bee2c5458c8a8b000e34bc5f48dd317d230dc5f68d87201e25ac5b889bb18de2e046f4839319a6336456286b71672358c7328b8919563d8c6794df79d46363478b4a8b986e2fb46c3900f12d62db46378b811bd20e4c6698cd9158a04a45458df721da358c77190b1196a3c6c85d8cab215a3b0c8524c3797da361c5c08ac5128a30dc8078a4118de2c540038b770d1e34346c38b7315222a4c54a8b5d17ce2cdc5ea8bf317e240645058ffe952b2a546c3900f12d626ec5c08a2f158a251435b8a4317da2c5477b84f71b0e403c5208a3f17022dcc562894513aa3cf474c874b1e55290e8588aa51b1a3c5c62290cf1b2530de61b8c2f1e7930de5f68b151dee13dc6c3900f148228fc5c08b73158a251461b90b113aa3cf474c874b14d23caa505c87f0f863c925aecbed162a001c6648d87201e25ac5b689bb18de2e046f4839319a633642bb8ac5128a04a435b905d151242b46228ea31e7a433c4158be91b263cec5ae869505762eca795cbb30e623d4a58ccb150d1e34348078be7166e323261bcc37162a1a3c64b8b1897db2c543478c9713f62fb44fd8b15000e34bc5f18a8b1ba52fb65f68a0f216230dc6fb8b1897db2c5427b8d87201e25ac5b88b6d18de2dcc6f4839319a6336459c90ed1ac6399465a90bb19e642b45f48bf302322fac8638e9d14122eec78d4b1995d639546658a471456) (ReplayFast.packedGroup 6 0x361c7da8ac503fa415a807c96b201e2dbc8158b6d20323a8c78b89c11eea37a41c98cd3142a28bc56286b71d6a29a46c68a031b0227648798bb3182a056466890b1070e429c839502b92d6403c5b78a471b0e3ed46f4839319a633642bb8a2f20562e845d18b971d463c5c65a8ce519263dd454d8e6512d637a41c98cd3158a3e648278cf319a2326c6508690a05725ac4e08ac51d022dd47e689f10d6e265c4ec4b6f93822dd45fe8a471b0e3ed456281fd0d6e34645b7902b17463f3475589f121cb38ec4ef8e4aa01f3dd44b589c1142a291c6c38fb5158a04a435b8eb5201e2e847428a091e8242c46128aa3214e36740078c9721a230544ec500f958a25ac7cc8bb51eea2f844e08de907261adc534900f153621fc7db90e519e6399468c8e8d0e6234c46c089f8a01f3dd45f0896b145e37a41c98cd3158a1adc87e8d4d1a32280c879900f1cc9439654d8a69176a2f8453988ed19423f8c3c3868521c93dd66f4839319a633647ba8d63148e3b8c8768cb5161a29445b690bb167239945b88cf31e2e2d1462b8b7318de361c7da8ac5025234145d981e301ae335c4dd887f02763c6c8638cd0937731bc6f4839319a63dd477190ed196a3c5c5288b73161a2db462b8b4519b2358c85d8b391cca2dc46798d051766078c06b8cd713762e0456286b715fa37a41c98cd31eea3b8c8768cb51e2e29445868b45167239945b88cf31942054257ed0df1f1a32ac5f28afd135a3c6c5048e3aa18f28244df4cd79b26335c3618a6514a63d7c0a88d1a9a0b37a41c98cd319b23dd46b18a471dc643b465a8b0d14a22db485d8b391cca2dc46798c571b0e3ed456281290d6e34146f4839319a633647ba8d631dc643b465a8b0d14a22db485d8b391cca2dc46798f17168a315c5c08c6f158a1adc8638f751bd20e4c6698ee321da32d45868a5118ae33646b18b6d217621fc5f28b7318de18ec0ae8b471a1a1ed46de50c799562bf44d68ff31b263ebc4768a5519ad341678d9011195234246828cd1195621545ed90c69fe7228c5b249e180da38d2528cde90726334c66c8f751ac6291c6c38fb514a22e8c85d90ed196a3c5c5a28b8d176a2e5c6558c570c762e8478d887f02ba31bc8318d0d0f6a36f2528cac514a230946f4839319a63dd477190ed196a2c345ba8fcd13e22ce409489e11e82334478d89f782ca00b47ff4a519bd20e4c6698f751672294466889e19bd20e4c6698f7521da32d47718b0d209e2b12528cde90726334c66c8f751ac6294485d89e1216243b465a8ee3161a2dd45628fcd167239944fb88550efe33cc7f98d3093ef3dd46f4839319a643b465a89f713e23b8c5868ac50d6e3a046068b27182a10344ec8d92964f3dd462b813b1bd20e4c6698a4721da32d478b8b4519b2358c6378d871f6a2b1470b80b719ee333c8688b27142a34ac47a888b1cf52c9e6988a49174a2e144fb8bb519a6098c35b896b201227e48128fe7157a34ac7838b270d8633446858d8f19e62a845f088ed19423f940a890ee94a327848588de90726334c50a8a471eea43b465a8ee3161a2dd45628fcd1e2e2d1462b89f7167239946378d871f6a07f4695909319a2294456281fd194635ca528cf1b182e43fc5d98d73181a24fc60e828714a233cc15f80b719ee2ee406b8ccf1d5e434458788f51d41424e5238d871f6a2b140fe83bd1ae527866f4839319a6291c7ba90ed158a33646b18b391b0e3ed41998a1f143a27846f4839319a6291c7ba90ed196a3c5c5a28c571dc62c3459c8e651b0e3ed4562833302521adc50f8a1d212637c460e8d491bd20e4c6698a471eea43b465a8f17168a361c7da8a1f158a0ccc50e8c57212637c470687ad176630bc6054d4999a23b0c21d8c8b1a91278685d8b6b19a2278478d8ca31be20c0c6f749e19b0e3ad450a8e84994737a41c98cd31eea33646b18ca317b22e546554ca39eea315c2538de91672399450a8a471b0e3ed41c9828719e601f45d98c6f1a5632348828c9f04d620f41ff8ca296d7291c6c38fb5158a0ccc50f8a1d077a24546f84d499e3633cc5f290c6a1273dd459c8de90726334c50a8a4721da31bc6c38fb5158a0ccc6958a1f143a026c18189151e3637bc668887f17ca307488287b51f193dd65238d871f6a2b144a28b9d1eea424c6228f17145e35245008d8c9a93424c6228f17148e361c7da8b9d145e2b140948d49184a3e3c7a08ce49a93424c5178cbf1e3235248498c451e2e291c6c38fb5173a31bc5178ac5066604a450f8a1d16d631bc84989e11766402468c8c451e2e291c6c38fb5173a28bc6f4839319a62b141998a1f143a406c637909313c22ecc8048d19148e361c7da8b9d1bd20e4c562894518221dfc49f90411c262dcc8048d191cca311478b8cb5148e361c7da8b9d1bd20e4c6698cd90aee2b142e38945143e288479e8d77135a275c617822f19c6324c8688dcf17b601044e982b29c273d1461790d10aa2213c5278cff12d604ec7098b71054e31ec7ff501b99a21b9425c8ce51bde2f94617901b0f2643425b5ce0d16d630bc4f08bb317ca406c3c990d096d73d046724d499a923a927bad0b101ce283c79e4d49988a3c5c5178ac5128a35246c6501b8566154464f8c8d149d41068498c451e2e291c6c38fb5173a2e946378ac51f9a41045ba8c6b12d6293c34849e1a012)) (q (ReplayFast.packedGroup 6 0x3dd474290b1214e2a8c6ce899b16be2f847328a471b0e3ed46f48393158a098c1708d451fb5424e6688e4319ca3e3c81b4e619cc22e8c5b689ef215a32d48498cd1081a2e5406e9056972b2ecc5ca8f751d0a42c45518bdf1f1e18fc7068f22972b2b1c7a08b95184a324c8688bd71e2a0aca721ca471b0e3ed45d08ac50666287c50e86e50bca37c2742ce851c86291c6c38fb5145e2b140948f6919ca42b2742cf751d0a2a845918bb31c86291c6c38fb5145e2b140948a6514563da456382d1149528ae7428a6516462ecc5158f75154226840d08c5d1ba62f243988f5e96a70b445a94a2b9eea291c5158a27077e402a742ce43203228545238d871f6a28bc75a8d93188a3c5c6728ba11d09390e7ba8a9b17be2c8c5d98a471456289c7218dab1eea2a6c0078d7d20121e945bd500993362d7c0078f7515362f7c80c8a15148e361c7da8de90726334c56282631a56288450e8d931a8240244b5887f220a34646af8e6519a2345c679843b16e234d2721cf7515362f7c5918bb3203228545238d871f6a28bc65f8f191bd20e4c6698d2b1c862c8c5d98a471b0e3ed46f4839319a60b445b58a671eea2a6c5ef8aa7042636848388f830f863ffa5b5ce6117462dac6148f7515362f7c4fb863f1f723ac2614ccd11e8d390e6c990091d4a34645d18b6b19a227dc6a09105191a003c72183309b57417c6ad900b896a402a706c3311a1a003c721cf7515362f7c50a8d2b20be356c25a8ec89a83350480c8a2f197e29dc5164d419bd20e4c6698cd90aee40646c98d41145e32fc78c8e631c852c8e80c8f75142a291c6c38fb5145e32fc78c8de90726334c56287f71a5627d459185991c1a36ac5238d8713ea38346148f1b18ee346473290e5145e37a41c98cd3158e1b0c4b58f7517c216647da8ac50fee098c6a68a1913e640945028d2919e6379432e8c25122a353c6684dab9cc23a9485d8ea31b26346478b8ce51b1a28646d58a051fa23342614cf7521ca2a845f085991b0e291c4fa8c2318522b143fb87a5200a43943d28f751542361c52389f51f6a37a41c98cd3158a0ccc50f8c771a322c1c5978c25122a40dc6688c65002a3ac2802cca914ce2864502900517763dd45538d870d223434632800f0572417c6ad8ddf1622311a802d0051bc9439680c8a2f1b26311478b8d8d2032364c8048d191cca311478b8f7517c216646c38a4713ea3ed45178de90726334c56287f704c6281450c89f31bca34a461289150136334467284c512a243946a7869119e6293c812896a960f3dd454d8e6517c2291c6c38fb51bd20e4c66985e5103633445838cf29c1b291c6c38fb5158a0ccc50f8a1d1742026c7064b23948e361c7da8ac50666287c50e8ba31645441e4e19106a03340645c08b73148e28bc80789cb20b6276c7fe8cb518ee34647ba8b6f17c2361c7da8de90726334c56283330252287c50e8d8d20563eac6688ac713ee254454d8c6b1a1a1ed40078e1120be30746178deea03328bc4e5905b13b63ff456286b7203236344cb89c31ac927be56289ef13e23f3280cca47145e272c82d89db1ffa32d463b8d191cca361c7da8de907262b1413181291442287480c8a15148e28bc80789cb20b6276c7fe8cb518ee34647328f7516de2f846c38fb51bd20e4c6698cd90aee34ac60e90c7148e28bc4e5905b13b63ff45b78d871f6a2b140948f1112a233945d08fab1b193c4650a8a2f1396416c4ed8ffd16de3dd46c38ac502523ad47888bff0f6a343464b90e519ca3a145048f4b216230945518a8e97ff3c4460e8a47145e272c82d89db1ffa32d463b8d191cca3dd45b78be11b0e3ed46f4839319a633642bb8ac50c62288c50f8d451a3633cc5ff84cf1b9e01046498e0b13163632863ccd10bca12e4012843b1766373c6798bb7218e2b1c54d9073172e324c0208e2705e6332462e905f1ab639f2839ca47145e272c82d89db1ffa32d47ba8b6f17c2361c7da8de90726334c66c8577158a0ccc3188a23143e28747068c2f1b3a266c5af8e2717fe01046498e0b1316363280ccd3519e640644e5905b13b63ff465a8c771a323dd45b78be11bd20e4c6698a9b20562c1c668501999ca2e847d58d8c960f27dc4a88b0718d540ae51789cb20b6276c7fe8ac50d6e41ac6c650c7948e361c7da8ac50252431a7d5ca031f5543967ba8a9b13ee366a788cc1d148e28bc80789cb20b6276c7fe8cb518ee34647328f7516de2f846c38fb51bd20e4c6698cd90aee2e845cb8ac719262a6c4fb8d9b1a1a1ed46a28d1b19e601042678dce991323b47a749b9937232247bc8f10a0b7403c7e38a2f20b6280c6c64a8f9eea3ad450a90a7024e434282dc9c116de403c7ba8de907262b1435b89d91e8e3054732905b0e6e2ecc7cc90f302b233cc7d98a8f2161416e8078a2f158a1adc7e3905b1b192dbe8078a471b0e3ed456281fd0d6e39845d18b6f16ea27045b68fcd13e214648724b6fa01e398451789cb13b63ff456286b71b1a270c50185470a3238ea7adcffd196a291c6c38fb517463dd46f4839319a633642bb8a2f158a18c45118a1f17ae2f7c6498ce50fba3d6a807d00f12d628bc65f8f19158a1adc4ea8e711d062dbc8078e831cca42b44b58f75145e37a41c98cd3158a1adc5f08d8d1fd2280c8798cd096df2d2484a90489cfb12d473e5057948e) (ReplayFast.packedGroup 6 0x372281cd039160a29ea51dceb90cce381a63cce6118f13aa63618ea894f72af46788a7b187233d285acabd216a411c81c807d1e0942d655e90b515853cee7308f3b1e862e748688f050602149c7c24ccda1622af48178ba1158634c415d8b249e8f25ac7a34a339e0a434655e8b2521a22af45928a33199a330a868cd2315fe337a77fcbbb20ed3a2e55e8aa3214e41ba5c2c9dd17c22ed45348a730d8643dc5508ced99da30ec75f8da11c823efe2c18a531f7d3afe34480151d7e2d7c86f8f30a1af29b456289c516ea27346c990d714123a044ec8b850a3a3bfc74549e197f227825d9cabd164a2fdc5fc8cc3196633365828cde983337a41c98cd319b215dc6928d8c9c6b3f1c5368e6519f62f844768bb914d23d446888edd191232840a88e57029632ec71a83bb21e2364c03681e3183a1a1460c8de91e1e0e4c6e787371146109c6668dff21e630bc4fd8dd2942329b4508815913b1305e562896b002230348288e6519a633cc6688bf3209132265348bb9191141265628f17188a42b45dc88ed1fde3abc8248d929d8b3b145624bcd97d63d845758bcc9b3f2dc46cf4cb197e219a465849ef99ea2c0e5818c389d2f29dc53a8e9695931fdc5624fc791b62b126d4c263158939864a28ac498b318c456250b182522b12742c1fd158929b635b8ac494d729ac5368e24a0330aec713503d9e2e27746228a4b1b2541be1db8a691ba641bc81e8684a0df2bc453483b720dd3dd65f185871ba53ed65d1807d01ba37ea6c3ca571c2934865068d20a08b2dc44e09044a02340446c94a4797c23e347d14eb597c23aca6e1ca111432370a530ca691ea12ebe5d78a6b1c212ebe6be8baf14bf297c5308e409d5b33642bb905c986b2bfc5828c3918692e2e66c85769ecf3a8c6228cfb0c5a43c2581cafb160630f2809cac50fee404a811caeb0c5a332a810ca15204142d650a90b4a08f28548234a45942a2912661d0231985420650a908093eb27d466150a3942a428a836ca1520d930f650a8c3c9a47348c6614c35986a330a77fca151dfd284e50a8a129d73285475c4cf5942a33d2518ca1514613e167c28cc2964b28545924f37973a28347a24df58bb637d43d58dfe979b29a474d507b8a4a41ea5a7c1e321893e1e6618f87169e2ca46564d97958a1adc4b58f17188a365c7514e7597762a6c73a4e3d8afa2a847584cdd99ba38f45e64f09891a35aa75ecac51f3233cc6f483929987285433b8cc29b7f36fc7c88ac11d412cc65988f9919e637a41c94b31942a2cc24d5cb9f16da2dd44d789ab174a3af48478f091e6e24247b38ead1715285650a8eb5158a291c0fe81291b0e3ed47ba90191d0a42c455190a718b239845d08da91e2e3f1c5648c4512d63a8c6c98b6d14ca27bc60b8f41176630943898a3b21a1288609d90de9b5331646d4800f1f9625ac3428a15148e32d463b8d191cca3ad47ba8e852162429c5518d871f6a37a41c98ac504c6288450e8a69194233cc812801116e2396c5d98d35183e1e4c60e90749b5332d46f4839319a633642bb8a15148e3dd46d48bd71926361c7da8e6117423ad474290b1214e2a8c5178ac50c62288c50f8f331812370445c8d8c9b533ad450a8f751d0a42c48538aa31ba5398675a8a151eea3a1485890a7154628bc7308ce517be36a474290b11f1e3dd45ef8c59154634346468fca9b53003c6e94e619d6a28547ba8e852162429c55190191bd20e4c6698cd90aee2b143188a23143e3c5c6228d931cc22b247518da918b23f1c78b9019188a364c5328f751d0a42c45518d7d0c5a292a6d4c00f1d66417c7998bd71e36302464984ed1b512b2662c8f7520323c5c6228d931f8e3ad450a8e852162429c5f08bac9cc331647ba90191e2e31146c98fc71d6a285474290b1214e291c6c38fb5171a2e8c5d68ea298b33a148588a471b0e3ed46f4839319a633642bb8c591f1e39845d08ac89cc340647308d931ffe31646128d41148228fc75a8a151eea3a1485890a71546291c6c38fb5145e32fc6f4839319a62b141998a1f143a37c48568cb518ee346466889d5077a39cc84f8fa49cc328bc65f8c7c98b340645178cbf18b2350475a8a151eea3a1485890a7154639846a08eb5142a3dd474290b1214e2a8c2238a670c5a39146db90d09cc339c464b862d21a1316663e8d929fff35047ba8e8521622a8c206857d1ffe0acc62c8da09a83272c6a08e6113b6390c50a8a2f139639844ed8ffd1a823ad47ba8e852162429c55187131b3a0acc8688f5b1eea3a148588aa31d6a285485382b321a23ff45238d871f6a28bc5d0906713fe36327adcf8f19c9390e6988e431b3a0aca721ca151ffa32d463b8d191d6a3dd474290b1214e2a8c6f4839319a628bc7ff8cd11c8633947c7862d21a13ffe75a8a151eea3a1485890a71546103486886e90fa23ffa6ceca15145e32fc4e58e6113b63ad47ba8e852162429c5518d2f1ba636747ad8fa49cc3350450a8a47145e3ad47ba8e852162429c5518d871f6a37a41c98cd319b215dc5628129137239844dc8d411d6a28547ba8e852162429c5518a2f1bd20e4c6698d9d001e1a146868c4121263ad450a8f751d0a42c48538aa31b3a1a14620800f192e26e46a08a471b0e3ed46f4839319a628bc56281290e2631a48688cd11f1e2b1c6848d8ca12734c48498eb5142a)))) (q (q (q (ReplayFast.packedGroup 6 0x28845528efc94432e645038f3d185e302c65489dd0d8629945da8beb1d6200547c18b5f1442324c0e28c791e1d3bf67548fe19e0a348481c49aba07233c47828b25210630f287ccf1719b215dc6928ea321f23c6c876908f1a9943e67d18cd921f229944ee896b1e2e3a8c5b68b9f1ae630744d58d6313f227fc7f0857d091a271475e8efd11da2ee471983fe9fc327744b5905119a126ae5b68a071fc226aa87ccf171d4631144ee896b1b26365c87c8f6f1ef1378678b8c451b2627744b58ea30a322b944cb8b649bc7378c57d8de09cab2e845ce8f789edb2f7c5518aeb1eda426472a869115b63c82718ca2d14ee29d471850e994ce43a2647cbf1191d322e4ee8c8b12d52c765b68ba3077a35ca81ecf17188a364c533903c9a872dc46a14f358aee349465f4ca5973232926a1c3f91a8542661f28aeb199639542c1892d21323a827b6cc971ed93b266ad8f751d912b9e551830715ce43643488d0d193e3f1c00782b31e6a395458e8ae91d413f1e0a3807f1d412b2639b8ff4a02308dc7904d2183721f2c4f74fb59e32423c7524ec59d8a34d2742ce851f6939867308d20a08b41145624a6d94da40426e1cac91b8537d67e38df49bbb3f1c6ee4f379cc23cda6d4ce651b52337275ecebd1cc9362e6d48d8a9e7b398479e4faba1623eaa86eca6d21b942be73090aea20f29b4883507b9b5241ea835ca6d20d53d068588f40a05f42c48174ff394da3fca68ecac91a393f267308fc89b9f373c7324f0794da3c1a59dce611675312e7308c4aa0432af48104a1b94362b12812cda920493da68588f68992b2af464a5047957a411a884cabd22113b0e8588ec2a14f2af48534dd99bb22b127b7cf6f15893cbe55e8f2e93e72b244f94d09a16234227f3cfe71589441655e91049d6f29b475b4ed59cc23b5251bca6d146d3b5e5368ed6a12b29b484a50f394da43ca82cca6d20b1435686a8ac495cb310c5624fe99cca3fa45624a799cc229e265bca6d196d407e858901e9dfb3bf456249bfa16226fa522cabd1489413e8278ac4a0a3414456249c994da2722840cabd2101428e55e90a2a0db2af4836501d9cc240727faca6d1fe9420e8418ac4a09b3a1482649ed93da2b940908267136130f655e8c3c9acb29b46b24dc9a1623722740ce8115893e667cc8ac49f373e6c5624cf399e639926ddce611b7533a67308ce89cf72af473d4ec9957a3b22750cabd1d4139e655e8e789aab2af46aa4e9f957a3a7a778cabd1de12b3655e8acc9a5334a47324cd199a234d267acabd19e935ce7428d72964b2af45924d8194da36024ecca6d13b136e65648db89a8736a46a14e4b9d0a392a7a6d0b11e993d167308f449e8739847a14e3b94da38ea524d0b11e8134ce6d48d329bff3f1c6ff4dfb9d0a37ea6fccfc71bf1379e5648de69bcb2b246f24b6594da2d926e5ca6d1b95285655e8a1514921eea645ca6d191540fe7b0903e947b2b246f28a3d195d3b663348ed89ef3358c87e49b9957a16943348acc969729b45a54e659cca34d669a89b91ef2346483a8d9314ce42ec36190f7167233b487b8b391a6a27fc5cc882b18f234c469a8d1921763a0c7bc90751b2626e4168873121e22f6c53d8caa99db43f45dd8a9d19da1a244d080151ed62d7c6328d7b0f86057452c8cab206a2e447118b5314393aa655e8a450e9633c250eca1d1f2133b64dc8f7920ea364c85d86c314ce292c72085831106294c7418beb176a3d7c7a7815120ee2f1c6de50f793723de483a8d9321761b0c5338aa117c23e047418bb521ee33b27c0cabd15421b0c53384471f023aa47208a810f721a247e08ae1169942ee68c90bb1d0634d45bc8ac51e8e271487f8ac521623a145648f471a3234d44dc8f7920ea364c5f58ba721fa37246558bd7173e2e94550905116da27145ba89af132e0a047438f7920ea364c5508beb14ce34644dc8d35140a27fc87e8bbb04262f7c8388a55136a390481c8f8319653a1e743904b205e34ac5618a131ae60d9c7ae8e8f183a1b6c7458c23147636246984b79a11e2ce25d3cabd1542299c5dd821317be41c43e18a551c821a244d08f831c4635525d2d0b11d0a3d1c5b68f7920ea364c68c8d35174a2e9c5bc8b7d16722a848218c591ef241d46c98a671a3226e469a821317be41c4601815d195613b47045043a1fa37246558d7317ae34ac7458ac298472a8461182d1208625745174e8b957a30f4745906f20da42d283ad0751a32318487e8bbb144629a45f589b9176a3ecc73089b91a32318487e887f14462ed453488a302b232145f2887f176a2eec7db8a9b13a22a6c5f28bb514d229cc3988fe31ebe33543c38f3093a33c1481c8bcd13a1321659c8d211956057486f87b502a234347af8c850e622a7c72d4fb39f662ce454d8a1f1ec23d7c0238e9a943f2f9443f89d09f6729b469a8f47138a43724e8c1510d2236f452c89d098c329b45628abd1e8e3de45fe8f99144629a469a8a03138a41d45da90f31e0e35444ec8d31167230546f48ac30e620e4c8368fb318c1288e68c8c77196a42b2517cac9157a30bc6f38cf1207241b47825075958a34d47a38d1921aa42ea5a9cabd0d860b445dd8a9d17ca2d4c6b5868913421f0c74d8aef1aa934d668c89f89cb740e47824a1d940220ac63c5035978a40d24f7cabd186a27bc66f4a7ba162) (ReplayFast.packedGroup 6 0x334c4ee8ec512d528467d78aa113ba292c4b5840d1d8a334c6f48392970b27744b58f17188a2e146c989c114212e167d78de90726334c4ee896b1e2e42b45c290ad14ce27747d78aa715423c5c6f4839312d638f44d081a11f06328462e8cf31ebe3c3c81289f517c63dd46ad8b311cc927d6237859913ea286c6ee8d2301ca3ea47514b8599a241445c28ea29ebf068462e89a114ce2a8455387311ebe2f245e78eb31c463fd26dfcbe31a723dd46ad8dbe9feb12d41df8ea09f5f3ebc6698de9072529863988a609c232ed45f486191c213ebe85689dd12d63c5c7d78ea320a233447fa90bf1e0a21946058cd9188a29a46cb8beb13ba129c54e8acb221226826cbcd931b2e27e285fcc0b13ba25ac78b8faf1d46414466884a716da273c7fa8cad19b215dc6228fa301ba2fac53490bf13ba25ac74289f8a17f364c24690bf17922f2c5c68bd91bf60e4c60e897d01ca373c679876504de23b470a8cf71d5d37ee6fd84ed1956324c6b1908f195127e66ec8d6313f13ebe4e78ff5195a0e4c6058bbb19b215dc78b8c4513ba25ac43f8faf1816277443f8be5139e3fd465683931e2e31144b58b7b1b262d3c60589dd10fe2f9472e8fa2969f33448228cf3169e42b27d7cf051f463ebc6c98e850e6e32a48768a0d1cc22d2c65b8a3719262fec4f28cd11a5218ec0ae8f4302023aa47378a9f17993fd66058f1713ba3fd464589dd12d6413c4ee896b19b23c5c62290d5181627742538ff510ca2ff454e903d1e121f0c5944f0994ce2a747848bc5192943566c990d51bb2358c4fc504fa0a23342645cea317ca21fc6458e5d1f45322e66889dd12d63c5c6228b7b1b26322c82790ad20722dcc5f58a690e622a7c5758eff1e9d2dee4ee887f17ca2eec1688a9d14ce2dec6b586891342005452c8f6b16be40d47118b52a2132a742538bbb1c464422742c9dd12d627144518ac89feb34c46058fa313ba25ac4e28cd90aee3c5c6228ff518163e8c5348beb19b215dc78b89dd12d63ebc7518b6d20a2334485f8bd917ce434474284ed192632ac6548a211ac53fd66c9873711463fd465490ed1bb23e6c7518bb51b8627bc60e83011be942fe2468a9d04262eec85f8a5714aa3c9c3488331193e3d8471183ff1d362bbc3218d151aa942fe2468a9d04262eec50b90bf134206847c187c31c462b327d7ca9d042629a45f28bb51f5e296452a8f7e992b2eec4d08e231929370e4ee887f17ca3984649863b02ba38943da8d0d1e4e3c9454f8c25207234846e14a219e2e423c7514c0b9e2e31146058d93144227744b590f919b243cc6688f6f21fa3c5c6228c0b1b2628847b78107169643e44ee896b21e6334409d89c91e6e27046008fa319b2273c76a90dd17062e345c08e55182a06b472e8f8d1b521ed467b8daca1fb358c87e8dc919562f6c7f48de907253dbe4ee8f17188a302c6c9896b19b23dbc6b189f89e6f3c5c6228c0b1b26288479b90f91e2e31146058d93144230944df89dd21ae3c6c66c857721da39846498bdb1f4604ec6668f17188a302c6c990f91f4627741ac85a51a5a3e4453687371e3643b45068ea91b022d2a666ce5d199a3c1454c90d09e6f43cc66850d793ba25ac78b8c4521ad28865068a0914412a6672a8f17188a364c54c842f1e6e33a401489ee999b3c5c6228c0b1b2629b439b8f1b21da283479d89e5169536064f28f42937f33646058c25137e39547d190f91e2e31146c98a0313ba25ac4e08ed71b0227646b18c1521fa33345618d31215242045924f8d9e2e31146058d9313ba25ac4e08fa321f204ec72e8f8d0c3243447838f04937f3c5c6228d9314063b5454ccd63149243f25decbbd15de2a62605cc0b21f23e8c4ee89bf178e2fa487589dd1f4643e44df8be914ca2ed44b58de90726350c7d48d8b1ebd350e60590f9137e2fa44ee8fa3178e350c6f483930d8629945da89a11b4227ec7238d2921e240e487150eb99a243ac6f48392a1d72bdc6a186c314ca25ac679801121d612346a186c314ca2ed47b08fa91ebe43ec398843105ca27ec4d590131a52040414a8e470d12005462f8ec119fe393c7268c3315a62c6c79c50eb934205448758eb11c8e294c4fd8d291f7a346c8098c1d207233c4782846f1b3d404e417901313e60c0c4fa8a329c8f197414a8e46a1c732cc6958ab91a6d43c60e3901313e60c0c5928ac29b4329945f58da121d2220c83b8f4e9a871b0c6a149bf981643e47d189bf21f23e8c4ee86c3176a43c47d190f914ca277436190e31bd20e4c67989dd12d62dc47f350f199a2123430c90f11c220b946c349bf937e33446998de9072534ce60089dd12d63c5c6998f67076e362a699c9bf13ba25ac69986c314ca2ed457883b71f5243c484e8e3302a2139423882d11b7a378c4a68f5917ee3802699cd8b21e20b4432e89ab1a5227cc4fa8d309a872cf45528bcd134141ee50290129b17307c39888ed19e6362c5b890d11a4641ec78249bf93ba2ed44b5848d15ee43c460f83b705ca26fc60e8de9072633cc5b880111a8634cc5d58d22937f12343618e111b0f1ed46be8cf71b0e43aa605c9dd21f21b0c7d18cd90aee34944b58c0b19a227e46a68d631732281c79e8f99137e37a45618393164a29146798be9169e34c2510d0ed1e35302e7d185771a4a27e46a68d631732281c79e8c2f1816)) (q (ReplayFast.packedGroup 6 0x2f8c5538c8f185531166228c2a970b334c5c24faf99a63eba5c5ccd3171631f2718c9cb1c613ab678b8cd31d5937a66f48ad91589417682e8f1696af334c5ab4b5b96b63c5a771ccd31dc543b666990ed19693f0e4e58fc299e737a46794db3939636ca72fccd319b133966728f169a5337a46944cd199a633424e6c9cd1396397a649cc93196936366c68f16a0f7334c66c85771a4a3c5c6f486dd14323634502907b1b7237946948ac31426197467a8a3118720d4c6988c2b195a212c62e804710be394276cccd319b215dc69290c39e2e363450190f2a0b3146471dcf17139627346c68a031386389471d9059218531ce5dd863f14ce12346398f230d220cc464f903f1db2388c75d83ff18663a7c794c83f1e5129ae6698f1719b215dc6928ce4960b33c45128d369f233e447828ac119bd2bfe57f8b05198535365948cb2988b003c6228684951b334c66c85771a9a2a32647caef191d340e4128bbb17c62a9c635861912a21a446868d011a061ed40078a6b1a72298c5708af1187a2bbc570895117ca3a7c0b28d74987b1a446358165104a3e446778c3d21062c926a6cd25197d27764ee8d4d1c6e27546bf8cd317c639cc77b8e7119b215dc660896b1c7a2fba6bfcb2515852fbe6f48cd3184a3cb46c989ff1f3233cc5f98e030aae43cc6684e3d99a6299c5508aa71afa3dc471e8b6d1dde33441f08bfc9e5b334c78b8cd90aee3cb2512ccf5160a289461c509197e642426bcce031af22fbc5f88ea10a723bc271bd0ad21462b0a6a6c9dd184a353454d8bdf191a343452390ad21462b0a5c6c4a702021314619503f8c8640fa4eeccd31e2e33642bb89dd171a38dc6928d8c971b334c78b8cd90aee3cb46f48cd312d627745208a3f19b215dc5c689dd13fe35fc617904714da41b26bfccd319b215dc6bf8d25197d2e3674c8b8d02a23e648178cf317022e7c6928fe7197e33447d2813b1a8938de669896b19b215dc4ff8d6f19a238dc669896b13fe35bc668857d1542321c4d081a118ba360c617904714da36fc8564d839e2e30146c185931b4538de7388d7d1c7935be7f38b811e813cb66928d8c9aff334c78b896b180a33642bb8d7f171a33446d185931e5a164c856836f1a56266c6b78685001e3b64778875900ca38da6bfcfe7170231f46bf8f40971b2e3481750ad964a2b0a4eecf1719a633642bb8d4d13ba30bc8238d251b1a2814536906c93bb2a6c82f800f0d0a343486c8d2b1e5e2c94561506d958641b46984a47801e417a6edcbbb15de26046ed8c8d187740fc3484d4d99a63c5c66c85771a4a3392573cbdf15cd334e6698de99bd20e4a742ca6705a2292a723ca671c8d2d9e5b380149e333c6473189cb1c62270c4518ac8995b2a9c5338c2b20ee003a751cfdd0d0a374a4ecc9cb1e32398c4ec4a6f9d2e298c5378e9893b338c40ac89c313b131de63b8cb494db28642cc8de4a09b3c6473189cb139a397c06e904c951b3c645464fa382de3d326ddc7cb1b752ff681c8cb295af3c8c56b8f269ce728fc5208e72970b2e2c78c4faf99b215dc6928cbf1e3138967318e251a4a15dc6f4839319a63362712ccbf1e312e2e5c58cbe94b733046c94a6b94d639b47398a5b176a38926bac8830c8635d2780c8250a562c946784d0392a231ac6818f009aeb35d47914c459c463bc265accb51e2f273c78b8c451f5e2e145fe8fa31b2629b47518aa3153640e46568e85072635346698b8a9d473ebc7518bfd1e2e31147d18d930e6e30ec5238c3b1d463ebc5f089dd17fa3c5c6228fa31b2642b45da8737149a389c60e88a31fe6279c6ff4a47948e30744518dff13ce2d925c5cb8b1a4937fe7d78ea317fa3c5c6228fa31b2642b45348bb50e6e37fc6fc8c2f183e27f261dcfaf1d462f844ee896b17fa42b45c2815105e631746e99047194237a41c9902519e53e8e7d18c3b13ba3a8c3618faf15422f845da8a651c823efc5254c3b93ba3a8c3618faf15422f840d08c5d205230ec7c08fa3176a3afa7c0cfaf1d463e044ee4bfd9d462e147d78bfd14223c1481c8bad03423f1c62e8eb4975b2ff45088b851e0a40e44ee8faf15422db2508c9dd1d463ebc5f08a11175a3e8a5fecbfd1bd20e4a5feccd31d463c5c6228d931f462ed47d789dd12d62ff4668904521e633cc4fd8d3517f229a44768f0f142227f269ace351a692ff675189dd1f4625ac57b8f9919e53a8e7518fa296db299c3168a4a9f8f26847d7895d1f8e2b047c84a11970a3b147d74ea39e2e3a8c6228a1113ba25ac78b8ea316da2ff428c8ae5212a37844ef8f9920a2392c5d18c0d13ba25ac84a8faf1f0e34d456289dd12d6310c60b8de9072530361c98cd319a227746068faf1766305c69a4bb399e62ecc8248d349423364c5088b1d1fde2e147d79039214e337c5608b289fdf3fbc4ee896b16da2e8c6b94b1d93ba25ac5088b1d13823acc2068cd119a637a41c94eb394ca3ebc55089dd149626840d08c5d1d662f1c5e649c193ba25ac5d18b6d170a40e47f78d729d8b25748368cf09fdf273c656839319a627744b58b1d19a23ebc143807d19e63c1406b8fee942329947d78aa1170a27748238a11170a3ebc5328aa113ba25ac5e38be31f0e2c941c98cf119a63b147d78aa1179a2682762ca4b081a3b12508ceb3001e35f45258a11207212344e78cad0726) (ReplayFast.packedGroup 6 0x40e42958f23193e0acc8114ff99d46397c2bb8d2519823fe472f85771a4a2a6c0169059151a31ac686800f20bd3fe665990390a5641647fc8a8c9d47397c2bb8d25197e2a6c5ef8ea3154e32b45028a6f165232ca502ca0513b129be0b28eba995b28145ef8a9b17762bbc65689d895db2bb45fa8a6e9aa33a7c4d04d3795722ca266fcc2f1bca337c6178de515722b9c69b4de59432281436e89151bc928a60a3807f1cf5277609f8e5899bf32cc81c90a719bd414e5ef9105148d32966528c2f20a627745cc8a071e7927764ee90ec994b285c8568e251cbe414c4ee8c771ac632947128e5f0aee349465f905313ba28a463b8d63180a423c5468be91aa235bc8478a8d05c230445f48b99091a2dcc6128a3b1b762fc46a78a1296e72e648174d6f99a23ab46b78fe7184a2dcc5b88a7904fe33cc698811917e6424400384f7199240640208e94994b32944e64a299cbe15dc6928d8d215a28a450d86c320a628fc503896b180a2fa48328ead184a3e6431d8bb719e5286e5c29053143638946198b48943742b48298a3f1452334450d8b99147640ba50dc57d1732397c2bb8dbb14262b0c0dc8a1b19ea29ec4f98cf31872324c6948bf30aae03d45ee8e4716ce2cfa514ca291e592fc65cc8ec31a4233445f88cb29453397c2bb8d25197e414c4b58a3f1aa335445164a13942628a45184d4f9a9e286c6794a3f93ba43b2829c9dd20a628fc535901d1cbe31dc6b18c2f1a02397c63b8d63142e2f9c54e8c2f1402423c54687a518ca366c56b80871bb238c2680cb2515fe340450b501d9cbe277463b8d6320a630bc6608a17085e4072680ce5f0aee2a747e4908f19262a345ec87a518ca2b5c6774c659a1a319468087b5002a297a51fd053185e277472f8577147e29046f18fb51a4a43b463e8a9d042636347e48c9317b2057479386911a1a319474c82b9002a111c73b8c6c98fb27747da90ed15fe397c2bb8d25164a25ac5208a3f185e36345008fc918fa324c0ae90170d22275474c501790fe2f948318f25153e309480b8cf119a2286436e8de49f6b30bc72f857717ce43b46928fb5153a084c6c68fc9192605747208f269f6b43b44b58c2f1cbe15dc6928b85197e36347da887f173628045f38dd913aa39c25cdcb9b2102408481c8f0517163adc6c94b9b99e21ebc7c88b8b1d6e364a718ccf1144a34da6ecca19184a20946f286dd19a13ed67da8d931bb22d226f1ce5f0aee34946724c6d98da378a829c9dd1cbe414c63b8a6b1ac638c45cd8e5f13ba31dc6b18ac3144a40dc6128825116206f46688d3719ea283c50c86dd1bca28f471d5037942e397c5f38a9d13ba31dc6b1908f151a1e9481b8d0d18ca34043da801514bd2e6e5928aff173630946c29017173d2e6e5928a6b153a2e6c6788ce9193e0acc8114ce994d640dc546908f142d2e6e54e8b9b151a2f943d290371a1a319468087b5002a297a5cdca0f1736204467490c31e89297e52f8f891cd938ee0dc8b029c63414c7184cc19cbe15dc6608d929c6327747128e5f18ee358c2bb8d25197e38c42178e3a94b7397c2bb89c314b5399e718823113864372829d053215a399c1098a9d17ce2b0c5128e41191a2b5c4c08a149ccf397c2bb8d2519c939061098a9d14ce290451f869118ca3a6400a84471c81414e82990ac98fb2e144ee90ed18fa364c6ec8b48976f424408c8bb71cce001a738ce5f0aee349465f8e71145a10bc6869085166a324a61ac7cb1869414e8298e73159a3342739ce73116226046a64e7392d6397c2bb89d51ce633048018ef71b263114848904519e52b365f389d51ce239cc6868cb11aba2b345128ac29d7b27cc6944b9f99e2334450c86dd141e28f46f290c383723e12622d051169131f672f85771a4a32fc63e50539cbe15dc6928ce4986b06e461a4bf195de2fc45f486190cd2414a4eeca29215a38dc71289dd142e2f8c6228aa721862a845cf8c251d7a3ad45d7800f191e334464b8cb307c2381a75ece25142e2e7c6128be315422a34619901f19a2273475e8bf30aae380c0038d2f1ba5430e72f8577218638944ee8a17188a30444f58e5f0aee28246928cbf1c61430e6688d25197e430c5164b9f95422e7c6b78a8d175e3342829c5d320a527ae71289ff13d6397c2bb8d25197e38c44e18a491e9a3e8c5be8b81139a3a0475c8281132e3a2401e8dca942f397c2bb8d251b1930ce828901f1399381e81190389413282472f85771a4a32fc4ec8e071d72199a7d1c9ff1f4535be4ff8d6f1f4627325d7cbe31d6a0b8430c800f13362d7c5d74b9f973e40ba622cc4521593aee5338bbb0c7e123456b86910662327c632903f1d760ffc00a8c331e52285a622c9dd14d631148518ac2988b2f8c54d8bbb154e397c2bb8ea3198231146128ac51b26272c6248cd11dd22a32622ce5f0aee2f8c54d8cc1177631144128981037a33446598ed9207241ec6c94c459cbe15dc5f18a9b19822eec6228cd319b215dc5f18a9b1d4633045538d03151a31cc6c98d2520b131166688ed91b2641ec6228ab915823db45fe4ee994ce3a8c72f85771a56349465f904d1a6230ac65682d1001e1a1462e804715e235f4774885f1ca241e47504ac59cbe15dc54d8d2520b2430c5468d0319a1272e4128c72989340dc6248eb4a09b4144479904c988b299c5f18aa7188a))) (q (q (ReplayFast.packedGroup 6 0x2a743d290e91e9d273e65f8a7514ee3b346728ee1142e423c5468a6114d620ac4e78a011f961a3c5a88b571c4a270c2178ed5020e43746688f43220e3cec5c18b81173a05644cb81ad1e0230bc8488da899cb397c2bb8ce5197e3b3475282131cbe15dc6928d8d177627cc81c8fc91d9a32fc5f58bbb13e633c45128ea504262a745818efd164a339c7428be71bb635427e4cfc9192605746738c4b1e0933966928ce493e732fc7668bbb1cbe15dc6928d8d1d4a084c54e8a6913e63b3465f8213153a29a40738c351dfa06e43e582d119ce3a147c28fbb1aa127ce7e489f3192634a45ec815d052a19746264d518f8635425ddccbf1d4a2a745dd8a69179a18b44d08a4a9d4b25ac72f85771a4a36348768ecd1d4a397c2bb8d251b1a2f9443f8a9f21a63b3465f8b031dfa2c9415d90c4a1a73f2464990d31d9a397c2bb8fc91926057443f8be5144a28044158fe1215e1ed40a88b251a1a3cbc7924ea592d6397c2bb8d251b1a43b47668e5f0aee34946c68be510fe2a7c6788ea51d9a32fc77e80e703721f2c86282bb1f093a967e48c931d4a434e65f8bb521a6298254fccbf10fe2f945da8bbb153e2f340a8869120c629646de4e259d9a38947338e5f1e692d5e53a8b571b6615dc8018e6294c332fc5da8a609dfb3bf47664fe1997e3b344158a01176a397c2bb8fe11722437c6494fe19d9a3cf463c8fe09d4b3b347c88cf10e96312a876cecd1cbe15dc80190ed1d4a3b5c6c950eda11e3b3665f8ecd21da3f2c74b8cfb001e26844e28bb514d23d3c1db8a17183e2a8475a90e9205238dc1708cc31a12334260fcc1f1f5e398a60fca77197e29d48768fcb138a2ed45348f4f0e62307c6448c0116a23b345a189c3139a32fc8768fcb19123e6467949cd939e27340b7906b1f5635948438b831702228c4cb8da8938b27147d78e62938b271450b90ed1d9a273480f8a8c938b32fc8768fcb1f32322467950ed9d9a43b465f8a6912d627145da8be11cae32fc4e28af719e62f8409d8e5d12d6409465f8a690c32384484e87b505e6160c1728cf71c2e34ac4dc50259a6240948564e5799a23e6467988ed194232247a881511dba344472b8119029632ec4f08cb3183234248684c1998323c5a4e2ccbf17d625ac4e28a691cbe15dc801905112d62f8c7968c2d19bd3cb67968f9919e632fc5f5826f11da2ee453490ad17423da481790e3184a2a8c575812719960acc64b8ecf17a23aba828ccd120a23f9c7cc8de91d4a2e046798ec311da27fc5508ca119123d4c4d08f71177a2db45fe49ff9e5a364c4ff90f297c732fc4b58be31c6e3e646798bb911da2fcc13785571d5e38b407e8ef719622b546958ef099bf337c8714c2d9ed242b271bcc2d1c6d3b3665f8beb14ea29dc7668e5f0aee39b44f690ed15362f7c5778cd116521f0c80890d9143242b448a8de51a3a19945095011a1c632fc5dd8bcd0d224042594cbeb15de33445ef8a9b16522bfc6ed8cb293db34946c64e6d9cbe15dc6928ce49d9b3f2c7668e6d1dc2003c5358cfb17be2a6c4f68a6915c239d45608af11ab639ea67dccbf1dc633ea86ccac117be2a6c45890d9066234340078ec895df32fc5f58bdf15362eec5348aef1aba1a447b0903f1d36220c7074aef95de2ca46594aff96522bfc6958cb315ce3fe45824aff95fe2c946774ae1997e2fac5348a9b177a39d45708e7895df32fc5f58a6917762a6c577802d21b21a447b08e9a94eb29d465f4beb97d632fa53bca77197f32fc55c8a07194a2e845618b031e792ae655c8f2d197e32946028e5f0aee34248768cd115462bac0938ac3214e285466582b320ba34bc5eb8dd2942b34ac37487d11429438e81c90e295732ae465f8ca51ed22c1255cccbf194a2ae46598f69207132fe59d8cbe960700a40b18b0296772cec72f85771a4a363259dcca514022e7479e8ca5167600a45818ac295a72b4c74f4b03960633d265fcc77197d337e8538ac2997f397c2bb8d251b1931de72f8c7721da329472f85771a4a339465f8cdf1a5630bc5ef8a9b17762a9c6528c2d220a28a46178a9b15ce00b42e990d90d22327c7fa8ab707fe26ac5c68ebc945332cc514903913e634a42628a151c1e35743218c3a99bf33446958cde997f2f7c54d8bbb1cbe15dc6928cbf12d62e145538ca5185a291c6868c971dda43647e18a9b1a56414a7e1ccd120a23f0c50190f29f873f0c56b8eef15762b8c5708a8713ba41da777cf71154e3bc47778a67145931de63b8a6b1ac63a8c5768cb3198241645538bdf153618fc594816515ae1a447ee8ebaa0b3334482c9039214e2b0a660caed1cbe15dc6928cbf1d4633046f38ec51e323c3a576ce5f0aee349465f8ea3154e2f7c54d8bbb15da26840a886911a6e2eec54d8bdf1d462bb43488c2f194a37946f38cd11e06330269bcec51a6e3c1452d8f0319a2413454687a514be27b45338bbc94b73a8c6608a5b1bce3b1469b8f0511462b22781c02d1e052bb655d8aa7194a3f747fa8aed1d4228d469890831425379e5018c2f194a28640ac8de7071a41b48418a129d472f7c54d8bbb1d4633447918cc118ba3ba45464c5d97be2a6c75a87a5001e266c62e8d7d16be297a791ca0321e541666528ff99bca19942cf8a129d472f7c54d8ea31ff218fc82c863f15362f7c0168f231a1a003c61550599966) (ReplayFast.packedGroup 3 0x3b746888c3e9f233e4472f85771a4a36327c8ccbf1d9a29a47c88c2f15d628945228b03164a43b4552862d149632fc5f58a69134206847c18ccf21323a7a876c96b144a43b45da8d309f232e645038f3d1d992bae65f8beb185e2bac5348f91154a18b45b689a103423e0c66790231cb22b8c5694f91997e30bc4b590ed1f22281c5cc8ecd105631e27c8cf912142078c7cc8cf2976b32fc5da8be905763bdc68f8c049def2e645038ce50f6a05441798ef71af230947a04c05997e30145da90df1d59281e6728a071d992e666728b991d9930166028ce59d9a32fc6728e971342285c5358fcb14d2423c5468bb5139e)) (q (ReplayFast.packedGroup 2 0x33966728a791d993b867708b3ca11f423c7664a778d2a3b3265fccbf0aa13b8665f89a094eb2b0c53a8a771dc12d465618a7716a132fe5618e97197d2b0e5cc8ecd140e3cf47668ac316062c947c88efd185e28944b58ce51d9a32fc3988a6919b63e646128cf317723224650869d17e63d447ef8ef109ee) (q (ReplayFast.packedGroup 1 0x15dc5528d25197e3b846128b5b1d992b0e5618a8c96a32d5c5a84a7594ea2982690cd211d9932fe65f902297333b345cc8a071e793b565cc8ed51d99) (ReplayFast.packedGroup 0 0xa17173230bc8478ce51daa2b0c53b8b5114ea3c1472f8d212072)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2000040040050000000000000450000020040400000490000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000040040050000000000000450000020040400000490000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have b14 : plus l z d 14 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 14 = true ↔ _s 13 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 13 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j13.mp) (eq.mp a))
  have b15 : plus l z d 15 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 15 = true ↔ _s 14 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 14 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j14.mpr trivial)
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
    exact Bool.eq_false_iff.mpr (fun a => (j6.mp) (eq.mp a))
  have b80 : plus l z d 80 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 80 = true ↔ _s 15 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 15 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j11.mp) (eq.mp a))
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
  exact peel_all [8,28,31,34,58,66,77,100,102,106,160,162,174,186,205] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b14,b15,b17,b29,b33,b38,b50,b51,b53,b80,b81,b87,b93,b102]) rfl
