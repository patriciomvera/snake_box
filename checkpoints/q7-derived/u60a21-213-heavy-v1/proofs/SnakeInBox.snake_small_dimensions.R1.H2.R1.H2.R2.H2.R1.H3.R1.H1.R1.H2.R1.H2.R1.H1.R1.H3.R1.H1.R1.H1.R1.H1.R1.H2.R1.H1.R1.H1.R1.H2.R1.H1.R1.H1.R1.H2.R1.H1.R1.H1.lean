import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 4522453)) (leaf 129208120270947)) (.fork (leaf 7194383321030331514884) (leaf 4440451))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 437468783299)) (leaf 4456943)) (.fork (leaf 140204578824383) (leaf 65428391780451)))) (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 133606435217507)) (leaf 130304007577645)) (.fork (leaf 1079557465668652625655670014100) (leaf 1228113899115955198964373520496))) (.fork (.fork (leaf 70925010280529) (leaf 141304224751809)) (.fork (leaf 123709622493385) (leaf 138004750229731))))) (.fork (.fork (.fork (.fork (.fork (leaf 70927023824959) (leaf 67627817787491)) (leaf 69823350956063)) (.fork (leaf 457201197817) (leaf 4522487))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 109410601984131)) (leaf 4227357)) (.fork (leaf 4276533) (leaf 1138976170883411369896697168012)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 4268551)) (leaf 53942691)) (.fork (leaf 4374813) (leaf 5014111))) (.fork (.fork (leaf 138003407790235) (leaf 742796666782183246296282071052)) (.fork (leaf 68726792233005) (leaf 1049828770395719859609753681960))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 747768376060085868192602603558) (leaf 4538849)) (leaf 98416693764227)) (.fork (leaf 53205321) (leaf 110512261177481))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 1188490447982663666200514658400)) (leaf 69827243728959)) (.fork (leaf 48856629288) (leaf 460154348287)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 5021876)) (leaf 4342043)) (.fork (leaf 58022805) (leaf 4440549))) (.fork (.fork (leaf 4342099) (leaf 136905641074869)) (.fork (leaf 72019286728707) (leaf 441898509007))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 70927023808609)) (leaf 106114751766673)) (.fork (leaf 990414902064898750246514917392) (leaf 134702322065461))) (.fork (.fork (leaf 122606218076303) (leaf 72018749874179)) (.fork (leaf 4424149) (leaf 95118829920301)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 47380054034)) (leaf 4456953)) (.fork (leaf 52212482138) (leaf 38521659407))) (.fork (.fork (leaf 69827243728991) (leaf 460288582399)) (.fork (leaf 29140078370853) (leaf 112705378295821))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 97318390276241)) (leaf 98)) (.fork (leaf 4243837) (leaf 132505178579089))) (.fork (.fork (.fork (leaf 4506029) (leaf 1129071441495734758279226654792)) (leaf 56138415)) (.fork (leaf 112711552868493) (leaf 53328528793617)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 4342101)) (leaf 110512261111943)) (.fork (leaf 141304358969569) (leaf 4456929))) (.fork (.fork (leaf 4571523) (leaf 54335955)) (.fork (leaf 4309265) (leaf 140204578824415))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 673482905652448238364382052364)) (leaf 69827243532351)) (.fork (leaf 575) (leaf 871577492225609515379708264480))) (.fork (.fork (.fork (leaf 51809779796) (leaf 140204577906811)) (leaf 46440415236)) (.fork (leaf 136905372803273) (leaf 56695539)))) (.fork (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 53332555702301)) (leaf 52231030431771)) (.fork (leaf 123709085556881) (leaf 4473271))) (.fork (.fork (leaf 136901614280873) (leaf 53002939)) (.fork (leaf 99517413531813) (leaf 50064736314))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(monoC true 9 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 4260199)) (leaf 57088803)) (.fork (leaf 673482905652448238364382035976) (leaf 138004481728683))) (.fork (.fork (.fork (leaf 4292893) (leaf 136904835899561)) (leaf 53582199)) (.fork (leaf 4555177) (leaf 945862961526514563876414799934)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 812149115899509319876720754696)) (leaf 58383297)) (.fork (leaf 128106594902153) (leaf 57252663))) (.fork (.fork (leaf 95111044505613) (leaf 1109271653573446052925511303232)) (.fork (leaf 767577834835439090877182820374) (leaf 466060649233))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 139104664461493)) (leaf 4260161)) (.fork (leaf 4555179) (leaf 4424081))) (.fork (.fork (leaf 4587983) (leaf 41877512257)) (.fork (leaf 123710025162959) (leaf 53385567)))) (.fork (.fork (.fork (.fork (leaf 123709890928797) (leaf 4571559)) (leaf 4325755)) (.fork (leaf 76425118900227) (leaf 54893079))) (.fork (.fork (leaf 67626206978075) (leaf 55777923)) (.fork (leaf 99509627953173) (leaf 45099130993))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 1 (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 140202833862863)) (leaf 137997233119347)) (.fork (leaf 732911281978543932467369525284) (leaf 47245819920))) (.fork (.fork (.fork (leaf 54139323) (leaf 4276569)) (leaf 1163737994057491022557568221270)) (.fork (leaf 16079734143533146123) (leaf 134702322327605)))) (.fork (.fork (.fork (.fork (leaf 112706183602189) (leaf 1247920940039705221737177874552)) (leaf 51944013910)) (.fork (leaf 53330676293663) (leaf 817101480593356630685620125706))) (.fork (.fork (leaf 25841275035655) (leaf 4243739)) (.fork (leaf 4391241) (leaf 931005867666333557035696324664))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 4292891)) (leaf 58006419)) (.fork (leaf 55528894341157) (leaf 747768376060085868192602603534))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 49259331630)) (leaf 87421577486363)) (.fork (leaf 4432411) (leaf 4407683)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 53762445)) (leaf 1030033819615609697566438064160)) (.fork (leaf 4325697) (leaf 476665144109))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 14844413698051)) (.fork (leaf 5014110) (leaf 139105067032699))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (missingC h 22 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 4325753)) (leaf 139103322218701)) (.fork (leaf 123709622509781) (leaf 1228113899115955196763739390064))) (.fork (.fork (.fork (leaf 470893077275) (leaf 931005867666333557036501762104)) (leaf 25839664226311)) (.fork (leaf 4497955) (leaf 1143923699357457876775989264462)))) (.fork (.fork (.fork (.fork (leaf 53332555800657) (leaf 88521357615247)) (leaf 1188499817268446144018875940960)) (.fork (leaf 127007083520135) (leaf 53188935))) (.fork (.fork (leaf 122) (leaf 99513654550581)) (.fork (leaf 55401045) (leaf 4473305))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 4571575)) (leaf 4325661)) (.fork (leaf 1247920940039705221736103870584) (leaf 466194883345))) (.fork (.fork (leaf 16079800114231795843) (leaf 56630151028807)) (.fork (leaf 100615985488007) (leaf 56629748359175)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 737863646672391243276268879882)) (leaf 1054795642494563965795006758954)) (.fork (leaf 68727597867061) (leaf 4407707))) (.fork (.fork (leaf 31339772813353) (leaf 475322802985)) (.fork (leaf 123705863938193) (leaf 66526963769429))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 51, 3] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 4243741)) (leaf 124808194449539)) (.fork (leaf 42334217707533) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 56515293)) (leaf 473980461859)) (.fork (leaf 1223161534422098876556561989742) (leaf 4342021)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 65427854876743)) (leaf 822024830477183337389646970892)) (.fork (leaf 45636067449) (leaf 4260217))) (.fork (.fork (leaf 48453926946) (leaf 55827081)) (.fork (leaf 54532587) (leaf 132506789388489))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 53331750395921)) (leaf 114912455172233)) (.fork (leaf 464852542219) (leaf 442032743119))) (.fork (.fork (leaf 42334217805837) (leaf 732911280207620468745741565960)) (.fork (leaf 56628003266567) (leaf 4309289)))) (.fork (.fork (.fork (.fork (leaf 4440491) (leaf 140203907735783)) (leaf 42336097181701)) (.fork (leaf 4588027) (leaf 4538829))) (.fork (.fork (leaf 4424109) (leaf 141304358969537)) (.fork (leaf 457066963705) (leaf 40266702889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(monoC true 17 8 (by decide))⟩,⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 3, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 6 (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1030024147065341137164166103072) (leaf 625)) (leaf 70926620958785)) (.fork (leaf 44535388905489) (leaf 70922862583841))) (.fork (.fork (.fork (leaf 4227393) (leaf 53975463)) (leaf 106114751766697)) (.fork (leaf 55530505150469) (leaf 455858856691)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 141302345474265)) (leaf 136905372803301)) (.fork (leaf 4588017) (leaf 950815326183454880137596502112))) (.fork (.fork (leaf 4506083) (leaf 4309291)) (.fork (leaf 114912724033613) (leaf 990405230067978467210733617168))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 4522395)) (leaf 114912724066449)) (.fork (leaf 70926889607261) (leaf 4522489))) (.fork (.fork (leaf 140204578889951) (leaf 121510062301261)) (.fork (leaf 68727329169461) (leaf 141303956250849)))) (.fork (.fork (.fork (.fork (leaf 4489629) (leaf 1158785629363652716749034913876)) (leaf 452368769771)) (.fork (leaf 132505178595533) (leaf 4506027))) (.fork (.fork (leaf 130307497500845) (leaf 69827109511255)) (.fork (leaf 4587977) (leaf 57990033))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 96, 16] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 128] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 55630449)) (leaf 4210987)) (.fork (leaf 4489697) (leaf 4473289))) (.fork (.fork (.fork (leaf 673) (leaf 66528305913909)) (leaf 53332287332425)) (.fork (leaf 70927023611969) (leaf 116008879808643)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 55040553)) (leaf 1158785629363639204299945443412)) (.fork (leaf 139103322218653) (leaf 136904298930389))) (.fork (.fork (leaf 94018647187587) (leaf 119311441764553)) (.fork (leaf 51129237069845) (leaf 140200686117023))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 851768033450251791294591041560)) (leaf 443509318355)) (.fork (leaf 4571529) (leaf 66526963769431))) (.fork (.fork (.fork (leaf 58384681) (leaf 56924943)) (leaf 69826438291503)) (.fork (leaf 91818818592899) (leaf 123708011454623)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 4555261)) (leaf 53332689952847)) (.fork (leaf 120406926319643) (leaf 1242968575345848894931856703606))) (.fork (.fork (leaf 4407791) (leaf 61029808365607)) (.fork (leaf 139100905971885) (leaf 4407723))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 60, 12, 108] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(monoC true 23 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 4227369)) (leaf 134702322458677)) (.fork (leaf 21441483431939) (leaf 66528306044981))) (.fork (.fork (.fork (leaf 4506097) (leaf 54499815)) (leaf 118209782210711)) (.fork (leaf 55073325) (leaf 679)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 53025075)) (leaf 461765157637)) (.fork (leaf 4489725) (leaf 24740957921293))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 68725718491165)) (.fork (leaf 940910596906454227163330347068) (leaf 57809787))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 136904835915945)) (leaf 136904298930377)) (.fork (leaf 137997233119323) (leaf 91818415939715))) (.fork (.fork (leaf 141304224686273) (leaf 4268551)) (.fork (leaf 52883652708) (leaf 1158785629216065251710269030484)))) (.fork (.fork (.fork (.fork (leaf 57731273482311) (leaf 125909316690019)) (leaf 58384743)) (.fork (leaf 437334549187) (leaf 4505987))) (.fork (.fork (leaf 55614063) (leaf 681)) (.fork (leaf 66528440279095) (leaf 57072417))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 91, 107] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(endC h 50 true (by decide))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 4374835)) (leaf 140204578857083)) (.fork (leaf 4473317) (leaf 103915459813421))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 132507057823917)) (leaf 671)) (.fork (leaf 56628540153895) (leaf 4538781)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 97318389293101)) (leaf 53330676293649)) (.fork (leaf 4407767) (leaf 732911281978507899821858521096))) (.fork (.fork (leaf 4538779) (leaf 141304358985919)) (.fork (leaf 792339658304644129070137081888) (leaf 85214097530899))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325721) (leaf 985462537371051437238592258062)) (leaf 639)) (.fork (leaf 34636696870935) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 4588005) (leaf 4555257)) (leaf 4522465)) (.fork (leaf 665) (leaf 127008962797667)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 18144022454287)) (leaf 56892171)) (.fork (leaf 58384693) (leaf 440556167885))) (.fork (.fork (leaf 44964896879) (leaf 467805692693)) (.fork (leaf 54494462076) (leaf 85222151577731))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(endC h 25 true (by decide)),(incC true 6 13 4 (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 454113813233)) (leaf 66526426865737)) (.fork (leaf 444985893593) (leaf 4227345))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 657)) (leaf 4456945)) (.fork (leaf 4243835) (leaf 66527500738633)))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 4366867)) (leaf 140204578889919)) (.fork (leaf 123709890896077) (leaf 26941055115281))) (.fork (.fork (leaf 4571585) (leaf 48185458718)) (.fork (leaf 434515632827) (leaf 881482221023039860632889884708))))) (.fork (.fork (.fork (.fork (.fork (leaf 4391253) (leaf 4563499)) (leaf 448073278175)) (.fork (leaf 95115071037453) (leaf 95110776053773))) (.fork (.fork (leaf 476933612333) (leaf 110510650499207)) (.fork (leaf 437603017411) (leaf 53332555735117)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 141304224768237)) (leaf 4555235)) (.fork (leaf 4260169) (leaf 4211027))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 66524279119913)) (.fork (leaf 4497955) (leaf 443375084243))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(incC true 11 22 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309349) (leaf 438945358537)) (leaf 1247920940039705215139034103928)) (.fork (leaf 1252872095844639916863203786938) (leaf 133606032564323))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 99517815234611)) (leaf 85218258313243)) (.fork (leaf 136901614297269) (leaf 123709890863261)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 58384737)) (leaf 629)) (.fork (leaf 4571549) (leaf 463107498759))) (.fork (.fork (leaf 123708011454609) (leaf 56351433)) (.fork (leaf 86322065793051) (leaf 127004935774343))))) (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 53332287299657)) (leaf 4440573)) (.fork (leaf 136905641205941) (leaf 55990941))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 4456849)) (leaf 14844816416771)) (.fork (leaf 85214231748619) (leaf 4424137)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 69827109511223)) (leaf 99513654485013)) (.fork (leaf 448207512287) (leaf 54628696190))) (.fork (.fork (leaf 70926889525313) (leaf 5021748)) (.fork (leaf 70926621122649) (leaf 124807791796355))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(monoC true 20 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(incC true 11 22 6 (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 4440571)) (leaf 35736342749201)) (.fork (leaf 812149115309177476872504115208) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 70926889590881)) (leaf 123710025162911)) (.fork (leaf 58384761) (leaf 4571565)))) (.fork (.fork (.fork (.fork (leaf 4473225) (leaf 4473303)) (leaf 114912858317001)) (.fork (leaf 25840603750407) (leaf 4334095))) (.fork (.fork (leaf 841863304062557166928214507540) (leaf 4489627)) (.fork (leaf 4522421) (leaf 51132727140421))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 85221748859011)) (leaf 45631544647683)) (.fork (leaf 58384725) (leaf 4243813))) (.fork (.fork (leaf 673482905652448230117843501064) (leaf 55433817)) (.fork (leaf 635) (leaf 4260151)))) (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 137997098901595)) (leaf 139105067163771)) (.fork (leaf 141303956250817) (leaf 47782756376))) (.fork (.fork (leaf 53565813) (leaf 4235779)) (.fork (leaf 4407731) (leaf 136904835670185))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(monoC true 15 6 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 127008827564131)) (leaf 44535388905541)) (.fork (leaf 767577834835412069279418597398) (leaf 42414448713))) (.fork (.fork (.fork (leaf 42817151055) (leaf 140200551833759)) (leaf 34637770743823)) (.fork (leaf 56908557) (leaf 26941189365801)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 23641312026627)) (leaf 752720740753933180650568089616)) (.fork (leaf 443643552467) (leaf 4243757))) (.fork (.fork (leaf 129207851573347) (leaf 85221614641283)) (.fork (leaf 4227449) (leaf 43891023967))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 53332287348821)) (leaf 4530727)) (.fork (leaf 48051224604) (leaf 57826173))) (.fork (.fork (leaf 435992208065) (leaf 4301323)) (.fork (leaf 473846227747) (leaf 137997233135739)))) (.fork (.fork (.fork (.fork (leaf 95115071037477) (leaf 464584073995)) (leaf 55056939)) (.fork (leaf 70927023825015) (leaf 123708011454621))) (.fork (.fork (leaf 139105067245789) (leaf 4456919)) (.fork (leaf 4505993) (leaf 139103322218709))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 7] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 24 [23, 20, 32, 8, 56, 88] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩,⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 53221707)) (leaf 4260193)) (.fork (leaf 141304358985951) (leaf 54483429))) (.fork (.fork (.fork (leaf 54696447) (leaf 103916265447477)) (leaf 4358451)) (.fork (leaf 101716973494325) (leaf 42951385169)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 443777786579)) (leaf 101717107974313)) (.fork (leaf 99509359501333) (leaf 812149115899473287231209766920))) (.fork (.fork (leaf 134702591025205) (leaf 172)) (.fork (leaf 141304358772929) (leaf 95110776053797))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 1109271653573455062323789299776)) (leaf 4407719)) (.fork (leaf 61029808365639) (leaf 58384765))) (.fork (.fork (leaf 128108608430249) (leaf 39033669476355)) (.fork (leaf 57449295) (leaf 4374811)))) (.fork (.fork (.fork (.fork (leaf 4276485) (leaf 135805726941411)) (leaf 123709890928845)) (.fork (leaf 58399683) (leaf 140204578791547))) (.fork (.fork (leaf 56548065) (leaf 68725987057741)) (.fork (leaf 464718308107) (leaf 4489645))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 53286355050)) (leaf 54876693)) (.fork (leaf 792339658304644129070137147440) (leaf 18144022454295))) (.fork (.fork (.fork (leaf 460020114175) (leaf 112713163448397)) (leaf 4424093)) (.fork (leaf 747768376060085868192602570766) (leaf 50467438656)))) (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 990414902064898750246649167888)) (leaf 4522491)) (.fork (leaf 53332689936415) (leaf 470624609051))) (.fork (.fork (leaf 43756789853) (leaf 35737416605713)) (.fork (leaf 80823433846787) (leaf 673482904471784551806394269704))))) (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 105014032031887)) (leaf 87420906365063)) (.fork (leaf 647) (leaf 478410187567))) (.fork (.fork (.fork (leaf 4358521) (leaf 112705378295877)) (leaf 1129071441495734758279361364040)) (.fork (leaf 138003407855771) (leaf 4555249)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 4211031)) (leaf 56628003282983)) (.fork (leaf 4456905) (leaf 54319569))) (.fork (.fork (leaf 112706183635021) (leaf 125907840344261)) (.fork (leaf 812149115899509316028228730888) (leaf 26))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1163737994057486516208356474966) (leaf 447939044063)) (leaf 55253571)) (.fork (leaf 53330676293661) (leaf 53401953))) (.fork (.fork (.fork (leaf 53598585) (leaf 4407695)) (leaf 57731273269289)) (.fork (leaf 46734143692805) (leaf 4292961)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 121510330736797)) (leaf 138004616012003)) (.fork (leaf 4235779) (leaf 55417431))) (.fork (.fork (leaf 4424185) (leaf 4522419)) (.fork (leaf 138004481663099) (leaf 1030033819615609698665949691936))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 15971647750865510403)) (leaf 53332555767885)) (.fork (leaf 4292907) (leaf 4587993))) (.fork (.fork (leaf 57285435) (leaf 4407803)) (.fork (leaf 66527500755017) (leaf 4555259)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 4374849)) (leaf 1049843277800734667185996464168)) (.fork (leaf 95117218521101) (leaf 99513654517813))) (.fork (.fork (leaf 66527500754985) (leaf 4342113)) (.fork (leaf 4506061) (leaf 4440477))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(incC true 11 22 4 (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 25 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 67626072694811)) (leaf 4227413)) (.fork (leaf 51407077454) (leaf 58384695))) (.fork (.fork (.fork (leaf 4538837) (leaf 4309321)) (leaf 871577492225609516479488393296)) (.fork (leaf 53959077) (leaf 112706183602245)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 138005018534011)) (leaf 436126442177)) (.fork (leaf 35737416622125) (leaf 4505999))) (.fork (.fork (leaf 52228882915343) (leaf 476799378221)) (.fork (leaf 80814775779332) (leaf 70927023743041))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 140200686117047)) (leaf 43432789811215)) (.fork (leaf 4530727) (leaf 44025258081))) (.fork (.fork (.fork (leaf 56630687899719) (leaf 841863304062557166928214392852)) (leaf 792339655980340863884071403552)) (.fork (leaf 871577492225609516479488393248) (leaf 4292929)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 4465183)) (leaf 4571547)) (.fork (leaf 137997098901619) (leaf 43354087511))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 88521357615255)) (.fork (leaf 58186665) (leaf 4588003))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 4555237)) (leaf 4309253)) (.fork (leaf 70927023349823) (leaf 56498907))) (.fork (.fork (.fork (leaf 4243787) (leaf 871577492225609516479219892256)) (leaf 4260129)) (.fork (leaf 140204713140347) (leaf 118210990497927)))) (.fork (.fork (.fork (.fork (leaf 66528440279127) (leaf 106115557138605)) (leaf 66526426882133)) (.fork (leaf 439213826761) (leaf 141304224751857))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 57731139264581)) (.fork (leaf 139103053652125) (leaf 1109252612881106658073752371264))))) (.fork (.fork (.fork (.fork (.fork (leaf 95119232770093) (leaf 577)) (leaf 4588001)) (.fork (leaf 140204578660475) (leaf 451160662759))) (.fork (.fork (leaf 100616656707719) (leaf 1178595087991454503742496538716)) (.fork (leaf 970605443289509498214958530568) (leaf 67627683438643)))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 58384705)) (leaf 4596271)) (.fork (leaf 18143888236565) (leaf 132506252353681))) (.fork (.fork (leaf 107211712913411) (leaf 43085619283)) (.fork (leaf 1168690358493065901385463300184) (leaf 35738356146207))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100, 124, 76, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 970595771292620742025836265480)) (leaf 48934106603603)) (.fork (leaf 4276601) (leaf 4358465))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 141303419248833)) (leaf 70926889394241)) (.fork (leaf 132506789388457) (leaf 69825498701903)))) (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 1049843277800703140339202981928)) (leaf 454248047345)) (.fork (leaf 112707257344069) (leaf 139104127590573))) (.fork (.fork (leaf 139104664330421) (leaf 812149115899509319876720771140)) (.fork (leaf 132507057627309) (leaf 53331750363153))))) (.fork (.fork (.fork (.fork (.fork (leaf 713101823203087120943374598160) (leaf 16084304263614980227)) (leaf 4555181)) (.fork (leaf 4587981) (leaf 136904835899593))) (.fork (.fork (.fork (leaf 4325757) (leaf 55531042086981)) (leaf 463241732871)) (.fork (leaf 747768374289135386171611070478) (leaf 4342045)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 4440525)) (leaf 103915996995637)) (.fork (leaf 129207986053219) (leaf 141304358985967))) (.fork (.fork (leaf 747749031476021552104815771662) (leaf 69825498701855)) (.fork (leaf 54303183) (leaf 119311441764563))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 54, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 72019286745091)) (leaf 52822711)) (.fork (leaf 4210971) (leaf 757673105447744466510940487698))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 7129)) (leaf 1084509830362490931463398277174)) (.fork (leaf 4424105) (leaf 4571553)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 141304358904033)) (leaf 445254361817)) (.fork (leaf 53823291506) (leaf 53328528777233))) (.fork (.fork (leaf 4571561) (leaf 4538755)) (.fork (leaf 24740152582149) (leaf 78624276406403))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 649)) (leaf 120407194820635)) (.fork (leaf 1049843277800734667185862017064) (leaf 4456897))) (.fork (.fork (leaf 56367819) (leaf 4506085)) (.fork (leaf 455456154355) (leaf 135805324288227)))) (.fork (.fork (.fork (.fork (leaf 99516876496949) (leaf 132506252353737)) (leaf 841863303177095435342177665044)) (.fork (leaf 1228113899115946189564484649072) (leaf 683387635040034771392100712452))) (.fork (.fork (leaf 140202833862871) (leaf 4522493)) (.fork (leaf 57645927) (leaf 1163730740281207899548793618518))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 20 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 87421577420827)) (leaf 57731273482279)) (.fork (leaf 4571573) (leaf 70927023825007))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 4260113)) (leaf 4440493)) (.fork (leaf 88521223397517) (leaf 141304358969585)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 117110136348821)) (leaf 141304224555201)) (.fork (leaf 69823216672815) (leaf 58384657))) (.fork (.fork (leaf 55530505183301) (leaf 43488321625)) (.fork (leaf 732911281978543928618877485064) (leaf 55974555))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 58219437)) (leaf 439079592649)) (.fork (leaf 99515801968661) (leaf 56627600613383))) (.fork (.fork (leaf 42145980485) (leaf 132505178595473)) (.fork (leaf 141302345244833) (leaf 132506252353741)))) (.fork (.fork (.fork (.fork (leaf 53332555800661) (leaf 120406926254107)) (leaf 990414901474535384244131266576)) (.fork (leaf 1158785629363652716749034520660) (leaf 139104933028021))) (.fork (.fork (leaf 846815668756404478286534066198) (leaf 26941189365777)) (.fork (leaf 645) (leaf 4374837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 3, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 767577834835439091427274276902)) (leaf 56171187)) (.fork (leaf 58203051) (leaf 1188499817268455153417690808416))) (.fork (.fork (.fork (leaf 4563499) (leaf 473711993635)) (leaf 67626341195803)) (.fork (leaf 4506001) (leaf 43433863553039)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 113810124972175)) (leaf 55958169)) (.fork (leaf 132503030833297) (leaf 120406925860891))) (.fork (.fork (leaf 4538769) (leaf 1247920940039705221737177612408)) (.fork (leaf 122606352326811) (leaf 451026428647))))) (.fork (.fork (.fork (.fork (.fork (leaf 65427854876711) (leaf 56875785)) (leaf 4391289)) (.fork (leaf 117111747322053) (leaf 4456873))) (.fork (.fork (leaf 70927023808577) (leaf 57269049)) (.fork (leaf 1228113899115955198964373258352) (leaf 136904298930391)))) (.fork (.fork (.fork (.fork (leaf 467537224469) (leaf 70927023824991)) (leaf 599)) (.fork (leaf 931005867408065628105368862776) (leaf 4243797))) (.fork (.fork (leaf 120407060602907) (leaf 138005152948451)) (.fork (leaf 1015176725534081272640691126410) (leaf 76424849481731))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(monoC true 30 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(monoC true 25 8 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 66524279136309)) (leaf 132505178546321)) (.fork (leaf 54663675) (leaf 56711925))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 1228113899115955198962762645616)) (leaf 4210991)) (.fork (leaf 85214097530891) (leaf 452637237995)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 137996964618331)) (leaf 4358525)) (.fork (leaf 53008689) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 53926305) (leaf 4260225)) (.fork (leaf 1129071441495703231432567619656) (leaf 1188499817268455151218130681952))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 141304224686305)) (leaf 4538785)) (.fork (leaf 53795217) (leaf 140204578693311))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 4489665)) (leaf 139104127393965)) (.fork (leaf 37934560485379) (leaf 132504104607917)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 643)) (leaf 134705544077493)) (.fork (leaf 464449839883) (leaf 125906229502117))) (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 452771472107)) (.fork (leaf 124801482793059) (leaf 841863304062557166928214507588))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(monoC true 11 3 (by decide)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 123709085556937)) (leaf 53332690001951)) (.fork (leaf 141304224751841) (leaf 4243789))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 732911281978543932467369508872)) (leaf 455590388467)) (.fork (leaf 935920755438411884356153589818) (leaf 54155709)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 112707257475149)) (leaf 124802288115811)) (.fork (leaf 4211071) (leaf 767577834835439091427274178582))) (.fork (.fork (leaf 58384741) (leaf 38655893521)) (.fork (leaf 56631493189671) (leaf 762606125262424593148619816980))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 457335431929)) (leaf 955748349207967563039883952259)) (.fork (leaf 4243795) (leaf 121506840682651))) (.fork (.fork (leaf 4325659) (leaf 4211047)) (.fork (leaf 131407143526567) (leaf 4391293)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 54843921)) (leaf 250)) (.fork (leaf 121509793800269) (leaf 140203907735759))) (.fork (.fork (leaf 17043571204103) (leaf 123709890961617)) (.fork (leaf 138005018599603) (leaf 4243717))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 49 true (by decide)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 107212249784323)) (leaf 70926889607285)) (.fork (leaf 453979579121) (leaf 141304224768245))) (.fork (.fork (.fork (leaf 455724622579) (leaf 87421711769627)) (leaf 4456865)) (.fork (leaf 101716972740661) (leaf 467671458581)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 125908377215173)) (leaf 67627683438675)) (.fork (leaf 56187573) (leaf 132506252353743))) (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 15976151900248694787)) (.fork (leaf 4424161) (leaf 16084238292916330507))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 445120127705)) (leaf 140202833862815)) (.fork (leaf 4440475) (leaf 112711552966797))) (.fork (.fork (.fork (leaf 55450203) (leaf 4473257)) (leaf 54680061)) (.fork (leaf 35738356211759) (leaf 54712833)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 4506057)) (leaf 1109271653573455062324326301760)) (.fork (leaf 130303739076653) (leaf 29140078338053))) (.fork (.fork (leaf 44535523156041) (leaf 66526963769417)) (.fork (leaf 136905372803303) (leaf 134702859460661))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩,⟨(incC true 15 31 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56628540203047) (leaf 42334217674757)) (leaf 123710025179351)) (.fork (leaf 4489679) (leaf 133))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 33538661785629)) (leaf 470758843163)) (.fork (leaf 4555201) (leaf 48934106505287)))) (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 46173003905)) (leaf 85214231765019)) (.fork (leaf 69827109511271) (leaf 4587991))) (.fork (.fork (leaf 49796268086) (leaf 55024167)) (.fork (leaf 35736342732817) (leaf 133605898084451))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 34636696870927)) (leaf 4276521)) (.fork (leaf 4522451) (leaf 139105066262651))) (.fork (.fork (leaf 48934106603593) (leaf 435857973953)) (.fork (leaf 121509793341517) (leaf 70926620958809)))) (.fork (.fork (.fork (.fork (leaf 4506095) (leaf 34637770743847)) (leaf 4571537)) (.fork (leaf 1188499817268455153417153937504) (leaf 226))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 53746059)) (.fork (leaf 52229017165851) (leaf 140204444672215))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel)),(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 70, 38] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 4489713)) (leaf 58384717)) (.fork (leaf 4292909) (leaf 4374825))) (.fork (.fork (.fork (leaf 4522401) (leaf 51129505521691)) (leaf 132506789159081)) (.fork (leaf 655) (leaf 432904823479)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 72018481422339)) (leaf 4210999)) (.fork (leaf 57105189) (leaf 792339658304644129070137147424))) (.fork (.fork (leaf 99513654485029) (leaf 106115691372703)) (.fork (leaf 56531679) (leaf 478275953455))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 461630923525)) (leaf 4587989)) (.fork (leaf 57662313) (leaf 106115288703145))) (.fork (.fork (.fork (leaf 4276583) (leaf 95115071037483)) (leaf 125909315919971)) (.fork (leaf 48933703852101) (leaf 4309323)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 57629541)) (leaf 4596271)) (.fork (leaf 4358441) (leaf 55810695))) (.fork (.fork (leaf 136905372803241) (leaf 139103053717709)) (.fork (leaf 53331750395977) (leaf 65427989127267))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 58, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 4358445)) (leaf 4522397)) (.fork (leaf 461496689413) (leaf 128107668906121))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 85218258296859)) (leaf 970605442699177659059233914888)) (.fork (leaf 130) (leaf 4465183)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 86322064891931)) (leaf 931005867666333555936184696888)) (.fork (leaf 641) (leaf 87421577519247))) (.fork (.fork (leaf 139105067229307) (leaf 4276501)) (.fork (leaf 615) (leaf 88521223397525))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 30239724216359)) (leaf 46843117578)) (.fork (leaf 44) (leaf 1193447346517305449837751713954))) (.fork (.fork (leaf 54352341) (leaf 24740957888517)) (.fork (leaf 35737953558581) (leaf 4440541)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 836910939368709853920291733522)) (leaf 95115071070253)) (.fork (leaf 4292913) (leaf 133606166782051))) (.fork (.fork (leaf 57465681) (leaf 57731139051561)) (.fork (leaf 68725718556749) (leaf 56154801))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [108, 116, 68] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 23 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 26 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 46574649350)) (leaf 134705812644067)) (.fork (leaf 92918464454791) (leaf 4325687))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 1105924)) (leaf 4473301)) (.fork (leaf 4424129) (leaf 85218258280459)))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 4440501)) (leaf 123709622509769)) (.fork (leaf 136905775308983) (leaf 886434585716887172541300916262))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 440690401997)) (.fork (leaf 1044890913106887354177939357734) (leaf 95118293082253))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 140204578889967)) (leaf 123705863954577)) (.fork (leaf 127008828317795) (leaf 134702322573365))) (.fork (.fork (leaf 114912723574861) (leaf 58384669)) (.fork (leaf 1059748007188411278803332268172) (leaf 72019286777859)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 29139004465157)) (leaf 4391251)) (.fork (leaf 4391271) (leaf 51132995575837))) (.fork (.fork (leaf 4440533) (leaf 698225385127853240133640929290)) (.fork (leaf 53778831) (leaf 52642485))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(incC true 6 13 5 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(endC h 13 true (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 4 (by decide)),(incC true 0 1 1 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 130306155323469)) (leaf 45501833335)) (.fork (leaf 4391295) (leaf 931005867666333557036501631032))) (.fork (.fork (.fork (leaf 4260137) (leaf 138003542139035)) (leaf 136903762026697)) (.fork (leaf 593) (leaf 66524816023605)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 58039191)) (leaf 653)) (.fork (leaf 4432411) (leaf 56335047))) (.fork (.fork (leaf 40132468775) (leaf 4571563)) (.fork (leaf 35737416605737) (leaf 4473337))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 46734412161093)) (leaf 58384685)) (.fork (leaf 50601672770) (leaf 70925010083873))) (.fork (.fork (leaf 106115288719541) (leaf 851768033450220264447797690392)) (.fork (leaf 4243763) (leaf 4227401)))) (.fork (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 633)) (leaf 112707257376845)) (.fork (leaf 53332287348809) (leaf 124808731320451))) (.fork (.fork (leaf 4374801) (leaf 99513654485043)) (.fork (leaf 46732801122309) (leaf 1257824460501553204927940493436))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2d6655a857b16a92d5e12186d315422a943f54b558e2e2d4e4f2836496a32c544958a13141e08ec0ba864316392d3e4648b4d8a6224025a5c83d07692d2659c8313015e1b5432c85310b6a2404531822116892d1e43985a704c12d164528b4512b2256c40f846f010e10aa5a2cb130fbe03d43878087103e257c2374b2d962a24ac11d81750c862c8a5a1cb3f16722d0c26088c90a621e840578b25120208840438b2d08de261c52e825c965b17dc26088c90a6202bc3d08b2c96872ce459f87a1098202bc4c589911683097452c85b4967f17dc59cc1ed167b1dc411088a516762cf44ad895f16712cf659e82870d521dc4172822111c2021c51a846e967b03d421587df1626256440f8a2f146211bc47085d105ca1aa259dc95d12c22ce648f8b13103e2cde38787de966b0a841ae83ea96670f7c5328a5f127200d42cf8b318b6a261c12e4b2f876a11ba596c5b5164a298c480846f0442021a595c22300c92c9e4508b2696531734593c6c107912c965928987131e097452d88e0964b16d452c8a6104ba26244704b2395ce2bb4590c3d514161b3258fca0d14222c761ea8ae50d992c6e58d8abd10052c6e1558a0d10062ba41ea4b19917e2c5e42d8b1592560bf2589c6370aa12c4632384e6961f0c042734b0d8f22139a585c4b509cd2c260bc84e6960f217c2734b058b2a139a581c23d09cd2c0636584e695ff07742734afd807e139a57dc8f509cd2be630b84e695ef08342734af589ce0e8c0d44af389ce224c0d44af189ce09cc0d44aef89ce1bf40d44aed89ce10540d44aeb89ce1f240d44ae989ce13b40d44ae789ce06bc0d44ae589ce0ccc0d44ae389ce0f9c37b4ae189ce02d437b4adf89ce17ec37b4add8a8e16f256dc1f90b792b6634585bc95af0e2c2de4ad580ba16f2569c9150b792b4637b863109cd2b3e37b878109cd2b3637b84a309cd2b2e1b386f6959323f437b4ac78ed61bda562c41f0ded2b0e33786f695831bdc3db8410957f1bdc0ce8410957b1bdc440841095771bdc12f841095731bdc3778410956f1bdc2008410956b1bdc472841095671bdc306841095631bdc1658410955f1bdc3aa8410955b139c0e080d69557139c1a180d69553139c00d80d6954f139c49f80d6954b1bdc37f832e95471bdc20c832e95431bdc071832e953f1bdc3e6832e953b22cc2de4a9b857616f254cc7470b792a5e23085bc952b04ac2de4a93902216f2548c5390b792a3e1af85bc951b16f401e826e951716f430a826e951316f416b826e950f16f43b0826e950b16f4240826e950716f40a3826e950316f4039826e94ff058406b4a7d9086035a53dc6af01ad29e61dd80d694ef022c06b4a759152035a539c5d301ad29c633380d694df0c6c06b4a6d8f5e035a535c3fb01ad29a606b88db0f85299e06b82c50f85299606b846b0f85298e06b881b0f85298606b85490f85297e06b81fb0f85297606b838d0f85296e06b805f0f85296606b89170f85295e06b8705065d295606b8421065d294e06b80e7065d294606b87d5065d293e32b85bc949b0c442de4a4b8f3e16f2524c32f030a035a523c32f10da035a522c32f0b3a035a521c0f3065d29061a2832e947f25041974a3d8cca0cba51dc7ab065d28e61978817000128de19781f3000128d61978383000128ce1978059000128c6197862d000128be19782f1000128b622881a8945714840d44a2983c206a2513c0410351289647d81a89447186c0d44a2185ba06a250fc2790351287620b81a8943706a44a884e6943306a433b84e6942f0c9c0d44a158352221c2734a13835209942734a11835210242734a0f835223b42734a0d83520b4c2734a0b83521d742734a0983521dcc2084a078352125c2084a05835221042084a03878209ba500c09304dd27fe1d3841093fb01ec20849fb913210424fcc5c5082127de13e841093eb1c0420849f3883610424f8c0e5082127be3e7841093db16cc20849eb8822207437b49e98822153c37b49e78822129c37b49e588220f1c37b49e3835204b43e149e18352204c3e149df835214ec3e149dd835207c43e149db926e09ba4ecc58304dd275e35a826e93ab0efc13749d38bb609ba4e8c29304dd273e38e826e939b09bc03b85bc939709bc44a85bc9393170413749c784de09d42de49c584de03742de49c384de13bc2de49c184de06c42de49bf84de253c2de49bd84de19d42de49bb84de1ef42de49b984de03342de49b787c209ba4dac4d10f8526ce0c987c2936321dc3e149af84aa1f0a4d6c3f70f8526ae06087c2935323543e149a78c061f0a4d2c3850f85268e48787c293430bcc3e1499f8f861aec06b499d8f86024406b499b8f8622bc06b49998bbe1f0a4cbc7c30e3e035a4cac7c30202035a4c9c7c30a1a035a4c8c7c3069a035a4c7c7c3004e035a4c6c7c3125e035a4c5c7c3060e035a4c4c7c30f2a035a4c3c7c3096e035a4c2c7c308da00024c1c7c3026a00024c0c7c30a9a00024bfc26f05c616f24bec15904dd25ee41b826e92f315bc1374977843209ba4bac6a504dd25ce1d5826e92e3000404087c292df000444e87c292db00042e487c292d715f40004969844a00024b3c3470001259600087fb065d258e000875f065d2586000882b065d257e0008561065d257600083a1065d256e0008071065d2566000888f065d) (q (ReplayFast.packedGroup 6 0x30043288a2503a5335e155880319ab0d746564cd395d62bcc57a83d50556200c2c98683089224ec4674c99871e3262668c6831005333e3cd83d8994f329c3504ccd894a1c82665c6cd0f1e1b22502ca05140e0012664c0c3198f04ec1984cc597ea31f2661c3290c0932ce5088aeb15e22bd41ea86cd1966200a58fc4b107a6164c3c78b1e9983112458ec3d30b261e3c58e4cbf84a617aa62fcba918bd2fbe5f7868899630ca44564c15982a0aac5738c6b0a6e32c41ea4cbd853a196263fcaf318fe0aaa65dc4a5087532e63978690996f19346464cb584a6235a659cc110a6e32c62c983eb08921972657c6830d6132b61f585369887310c4424cab979e1ffa654c7ff05d61134653c72f0a6932961a4829499470a7409e8ca180d2164264fc13d193b01a442b4b2997ce2ca2593c8dd12312ca61d886a7165204bc5934c9b97f2076a596c94516330a3c58dc1631636093c01d8b19165a0a82644c0a70f3632243f74c998b1a045c21d8c978c9a1b3a64ac3df06260a74641cc830b21324e326838f1923163421d4c8f96aa1ec40214c8d848201f258bc35d162e0292645c8750e8532262c6884f087605443268c87048209ec03e4c8791f22ef430c4c858de21d5a641c0690fa204f438384dd08053206201813d00d131fe5758af507aa2cd64018b15166a14da63eca57154a2aac57081b298f703ec43d4c79910a31de36180cb0aae249263ac71709a92c6e0f7812916360faa639c1d9151d317e03f891118be1a82638c5b711ce081c637c63d07962cfa636c91f103d31ae55e880298d3303c22286c3124a155c065888501d21a8c0f285270ada108c383832509ba1bc42018757027a0e64034816f0b2222f414e80350cb20f7c46481230a622c9441e8b2f11c224041108c3b04fd319e0a8807d109e0f64632c7ef0f35318e26781aa98c3249c4f9855898bf1cbc1614c5d97da13642b486bc98b70ca44074c5988ba049261eca4d1879315e5d381a498ab1f440db87070f7531366268959103e10ac5a184450d8624942ab80cb110a03a43e84c5394320e92628cba9156a0c7c33582bf11a61d2428d8b9d148a29245474a3d89c628f41354c4f82da26a41184c4d96261f7c07a8b43088a1b0c49285570196221407487d0989730744704c498d861f4449280e90aae22140654c47945e11ba622c5310daa0972621c0e90fa1308e61189569883049c05b8a6a987f30dc4074b3b90ea1b62597c963165e2cea592c3130c460dd429888c90daa19645924c3d8c22067a61dca33146e2d1261cca4d15ba10a41688740986f0ca44ab4c358e5e232a619c12508ba1552618c1c70fc6234c34884a8985f21d419b4c2d899e13da615c6110e8130a639781de984f077c39784e0984b1a4441088d310ea1f8c19b81c7176616c2611c32900252d2651c8a3711c2258c4c78b3b08de2d241da8b25107a19646108622969f261c4c485b511c219645a74c21919214c260fcb39098211140cc4c1d9202088259fc1990fea061c59f4b558af62d5258dc803157a2ba45778b1b18221b345058a1118352c6e32e84490476164c150835d1635306e1ea82ab162a3066150835c982f30443664c1584760a841ae83eb06fa14dc467880312762ba4609c4490b260f52608c92b0c852c5658a8174962f2c5c0504c0f8f422cfa59cc0af16712cf64068b3c981b027445b4c0b8bca0a62604c725087d301e08287f0980b14540ea4c0386aa00c2600c9350ca52ffe187879c97fb12fc0c14bfb90d6166a5fcc2430da52fde1ed80aa97eb231c2f94bf3855e1cf25f8c45502392fbe1b6804697db23fc30e4beb891a056a5f4c8390ae12f9e1d7808497cb03bc3ec4be389f606fa5f0c33f002d2f7e43985a697bb09443704bdb898e2c9a5ecc18b164d2f5e4388b2697ab16845934bd3849a2c9a5e8c6db164d2f3e59383c50b792f3659380990b792a7654e8b26979707445934bc9805a2c9a5e3c64f164d2f161868b26978712f45934bc182fe2c9a5dfc281164d2ef6593870916512eee593842516512ee659380eb16512ede59387d716512ed659381bd16512ece593833d16512ec6593801516512ebe593893d16512eb6593865f16512eae59384cb16512ea659386c70b792e9e59383d10b792e9644d8b26974718dc4054ba18c6e14ba5cfc63706e52e7631b8467065d2e6e1bc8b289733013c5944b97920a2ca25cac62516512e4e1748b2897232ca4019826e93b7276c5944b8f965219541374b8d8bea2ca25c5c73f16512e2608f8b28970f201c5944b8583d22ca25c1c36f16512e06593866116512dfe593831716512df63d38b2896f72ca42668b2696f32ca40c78b2696ef2ca42d48b2696eb2ca43718b2696e72c9c1f88b2896e32ca405e8b2696df2ca42ff8b2696db2ca415e8b2696d72ca44868b2696d32ca4124826e96cf2ca436b826e936f26dc5944b659652096c5934b6387fe2ca25b0c0c716512d7e46f8b2896bb18dc0e44b53918e17cc0684b4b8e7209fa58ccb19162a24ac01d851905420aac11d81750c862c7a5a4c313147228dc5198b490daa238429889631676188c5a5846e96b72afc401860709aa2d64560853707d62d6c58a892b16322b0455a823b02ea2d4432182e1163e0ff4155831d0a32093c094816316a52d6e150835d13ce0aaa5a9c5d516a5) (ReplayFast.packedGroup 6 0x194119855296832cbc2988b41053a0662678cac1157633c2589ca9b0c2229345a34c419536251c2d68a39146e2a741768c41162931e663c86a30fa20794293856d16262ccc383822102461374592840319460662599c7d116661c1c69e87269adb0ca4368495989121fbc34686be98db19c44a683490e5e1f1428d8a8f149226e4274495f949213a266aca990f32301c56d89e917ae059466a4c478ba20a1c2158c4712be256c6364c47988e2562689c6f10eae0e646894d6780560a5c590c16b19af07f4596cb2d018a0c7466b82a1164210c46b3857a98e331c43e84d6b863a0ff263cc7d118f2307a6b4c633012e2d2e2888d2f897617c466fccdf075234ba5acc15712cb25945ac8d431695359e6a182e092cb32cc5ac4cdf808a1a8c1b58cde989b31343518527147209fa626c1991462313266fcb4d04fd2c7e32e8b1f08912c4e61d827e983b307466f8b12983b28dc13f4b13833228bc6264b37966e2c4a6a2cd651a8a14c26b2cd65183a25944ad8d629acb258c67188e09ac7247c5a24ce399c6358c06b884b065d358e6b187c30f2e035a6b1c00110c60cba671cce31ac600042cb832e9ac71f0c18480d699c7035c0b4832e96932f9c14d883a992b273c5f289b710de2e142ac4d0b981609a2597cc3b044228e451b8623120220f459788e0968728cc4ac8b43088a066258acbe90b6131a652f8c6905c22afc4018b150542342c26a88dd12321afc3f7879b014e07942b68c3b04421f4438384dd080604f40cc8069192a164414e8b491202116c3764c2b95462a7c6154c118e2221640174c6994b2283c1ea8b4d0d4601142f884bb0a22025c3198a130fa21b346348c1110f6164c2248ce298d3297c52e8a5b0ea20b1c48c82e10d7e264c0cc87ef0b6a1e6c0538c6899af279c66b4c2397ca2e9c5ef8c230f7135862e383249abf271c4e1814500de2d9c6308b7316b9350e50a8a13141e350a6aecbe71075303e60686b896732ce412e4ca7971e041c4e8820299ab050466a8ca705d527be60584af13de18fa598c199088a13044648b3d0dd9307e0cc8a6514be111460f8c0f1661356e6058b7b16e624a263ecbf50f9631f26accc8b0375355e4cd81f49aab2f840254d53920215da6a8c2c3147d353e460869d139135362ae84769a971d4448c4d498d7e1fba6a3c9b704112c5e58b82aa98cb029c35f8c6498572b5c6154d45931626445a081090d8624942ab80cb110a03a43e84b3b951e1d0459d844a96b315ec218831d018a07f40b582970056166440287390d9e09fc3268b59087613542c68607071d256607a842b0fbe207c4ac8b129a873054591cd11182d2c7e58f8b229a831ab41c84d3f8a4e085a58ec9250d852d4622489dd13c2283c5098b51163a17a413680a5172e06b269ec4dd190332042c84a3f97da244451f854296830c4c46486d50cb22d02630cbe5136e318269dcbe5136e078c5c6820899ab2ea42e1807e9a17342c66a8b589a732a745f487b29a6f2a8c54f8add0b9e1d0260cca1516a230641554d3583ca15b25a6ca33189a06625a7ca9d17d2049c43e4b2594d2299c5328a5f06262c945a7883d04ba2cbc36a8b4d11c134ce0368b750f112c865788aeb162b08ec58a8c11164134c65ef81190e221e0a63cc0e918f134be63887d09a5b117419d4c2398461f02595c9db17d227445c58439165534ae2068bb5111134a65f48b8f135a26d42a94d27811a2b5c5ef8a3714660c7c00582bf04a6248c19d81251106241c5ee86e710a934965d387c118462d1a65cccb903bd2f8e5f1839e9a472f7c4e9852902d9348641a87029a3f08ec2f44d1d82fa1e344454d1b953a16c409b87b29a332a7c55081f69a2f2f3c2148add0ffd345654e83bd0f0a065a689c16f1179324e19487be96970b8459681fd02d60a5c0158599100a2d2c3678b5b192534465728aed15de2cd61ea8b350555343e4ad8bee9a1b0e4435682c898b7316c3df4d0b9582279c1554d09880611d2683cc59001534162228c0f0b69335e4f28cd698d731ac5058c1499cf05f46734cb395ea200c579853719660faa64fc403193e0c82659caf11966282c50686cd0556304463fc35d04760a82659ccb318fd340e5cd89529a0311241e985930f1e2c82671c9e713ca338a67fc6bf020533f61518009142d33ee3f284d499a32a7c550868698d72c8c1f5837d0a6e233c635880319a20aaa67ccbf712a533de26781b499eb122c3814cf396b2135264ccc9904fd33c660486c499df16343908212995b32b44014ced8fa21c1c26e4ceb814a0f5458a85e899d3019c1ad892099cf0aa402d4ca98a3e0ca40584cd192762bbc5aac4490d9a1e3c1e94b23896208ec150865d06ba112415583d30b261e3c5914cd788622c6c2bd836515622acc66b4cd3982a15ec218831d0c0e0ff426a82e10fca334c3584a0597ee2812638c4f918e131be4118c6e96332c6400e4b3f846a2cfa596cb2d04b12c6e58d85d4939b30542bd8431139a13543348b5519a2010c55988cf055624ec2248593152a0f543ad830b108e2f3c2148bd719512c762588b1c9997332c3fc4ce5919e24ec1554cd18fca2d543588ab119a1338e55a8abf15820d9440182ab01f624ec35888cf0d05338613f8cdf8a4e1a8a66ecadf15c20b6a66dc3290a3d336622e8002991b19342328c8c944b))) (q (ReplayFast.packedGroup 6 0x249a76ec9b717ca156276dcb8f17d2080a76ccb8f17d2154a76bcbe9153a135a76acbe9153a21f2523cc05159e0c625eecbdd148e2152769cba717ca1f0262bcbe518ad3b465d38be5111528f65f28ba714793b3e5f28ba704d530f65f28ba709c52f7e54d8bdf18792fd65fa898511dd3b36031846f103e188c6fc4b53930a2d4a687c9e31a1d35ee4f4813b106635ea765c9e908ba15ac6bd4ec993d20ca410a8d7a9a1327a439786a11af532764f481551af52d663e881b716b2171c3394d618fa22d646b04dfb92920c846fd8c9c967f25241908d09167d32864a48dfb19412c764a48d09163931be4a480cb18dd32161908c85073212aa763c321167e032c2ab4cbd833232f42da4d059a0a0662689cd1303313b160cc829d06253b0e0cc844509813b0612e86ed0b3e116a59ec25d0dda1b5459e4ebf84ba167c0914c7f98fe0aaa58dc36500861c5c3d84d6b86ca0b8458d8d6a98e30d940218b1b0cd131d663a836498f731ec1b24b1985c2010c58c83fc99af0b842188d6a964f2c9c1704d699ad20b1c1704ccd82a2084c66b8ccc9a5f05441098d2f109e040a5a5cb4b045e054265dc15119ae32ea590cb210bc2084a67fc21319fe34ba6b3c27f00fa359c43381169a7f09fc3818d3f18e1325e13f8c97022d3af601a85b49997332c1ea4d1f9a3e0292596cb2d0a96122275dc68d0911333e03e8ccf19bd32be657880299eb010c218866892cb259467a4b5d8d5a10cc5ae4eb98d5a1d3a75bc6ad00a13ad635689129d671ab43ac4dad8aba053c6d64b7d8aba0d045be4eb18aba03f45ae4eaf8aba082a756c55d12112bde09d876315ed2b0e09d84f515852a3e09d844b151d3aae09d89549d5311740dc8ac29d4f11740888a8e973b11743728b9c9d4b117407b4ea388ba1a4a750c45d07b93a7e22e83e2977f0ca40418bbe9d3b0ca405f8b9c9d370ca43d44e99865202b274bc0c90fb62df24ccc0c90efa26626abc0c90582355a74ac0c911c53a4e064860e9d2303240ff49c9916a20bc4e44c53916a121c6294e8f916a050a746c8b50c153a2e45a82ce9d1313cc10d8bbe9d0f13cc3968a8e94d713cc2698a6a9d0b13cc0c88b9c9d0713cc4784e8189e61caa73fc4f3048939f627988689cf70d242b18af69cf30d243748a6a9cef0d240e24e758692037a739c34908f935f62f682a71af939c62f685671b5939be2f6822b133139b62f688c29cd717b437a4e698bda123a733c5ed0a0d285e2b28335142d39962b2801916f9398e2b28589133139862b2821118a5397e2b288191aad39762b287e716b9396e2b286fa9cb315941334e578aca189a72ac5650265394e37682470565394637683df08b5393e37688c91679354e470860906ea0572623c8e10c12354c6234e4d8e5e20b457b4e4b8e5e00445614e498e5e227c5df4e478e5e146c5474e458e5e095c5354e438e5e18045ce4e418e5e1dba71fc23f1af938f63b38c529c77052c6294e398cfa314a71bc0e1142d38d62788a169c670b7c6d64e31906236b2717c4e51b5938b616a8b7c9c57083c4e44e2988fe2722713c1311aad38962348d569c471d2c6ab4e218a82355a70fc55f1aad387642489989c37059c4cc4e198942266270bc71916b938560378b5c9c270b6457b4e1189062bda707c7d3158538361d68bbe9c171ff45474e09832a29aa703c87914d538162d58b9c9c071e944674e018f36029a6ffc423064937f61ef81229bf71bc41664b3f924a2cfa59bc493166d37e641e8b37876a2cda681cbdf0e9a181415f83f50dd2004c26d845f07d229aa608cc01182131760eb8c5c964b2e5c5924c4f97be313a674cc0119d12fde5fb8d029bef2fdc0024df597f60fca6f9cc07120d37c660386809bdf301c3144ded980e0dea6f5cc0100cd37a660082f697e32fc43944de797be136a6f2cbdf1105378e5ef87b89bc32d943754ddf939612726eecbfb0afd376e5fd88449bb32f9c08d4dd797be1e0a6eacbe10991374e5f080389ba32fe40114dcf97ce14aa6e6cc0b095d372e5fb84849b932f340e34dc797ee1d926e2cbf70291370e600863a9b8330043c34dbf980212a26decc01124136ee5fc85089b732fe407f4db797da0e1a6dacbed03ed36ce5f6805a9b632fb42a14daf981624a26d6c9eb0d3d36ae5f3821c9b53302c2dd4da79816034a6d2cbe10f45368e60089329b4330040e94d9f9802144a6cecc0106a5366e5fb81ac9b33302c17d4d97981618fa6cacbed0129364e5f683c29b232fb44584d8f97da08b26c6cc010ca1362e600802e9b132f7c1184d8797da162a6c2cbed0d79360e4f487b49b032f7c4284d7f97be05b26beca1b0e6135ee5d4807e9af32fb43434d77980e014a6bacbdf033d2cce5c78b32962b2a7458a4ca797d2329a5a7ca97169d35ce4eb8c609aaf276c6ab4b5197ee2d426a3cbe51a8d33465f68cd09a332fb468c4d1b97d2346a66ecbf719b9321e5fb8c869a57302c6954b5d96ce2d72629cb9118a534ce6058d329ae32fdc3e38b7b09d535be4e784c31a75334e4f38cd299c7338c1c94d3d97ee27744f0832316c613aa651cc0705d5345e59d8bbb1a2d2cee5e78abf146e2a8c54f8add18720b44526842904962cec27989b90b7e13a265fc151109e1fba68bca1915462a7c61c8d17197e0f8a592cbf710fe10d44a94b3397d2) (q (ReplayFast.packedGroup 6 0x3f2e285830513ce2c8c63f4fc9927235846894fc794be2afc58f8cad19da33cc2b68b2718cb31940f24d199f5e31ec59789931e5628d478f8ebd0d3637f47e089d912ee36227dfcc811d893f165978ced19023b147284db994be2d6c1c78c9114b22f345fd8b2f157e2a9454f8cad1ac22c7c689869b11e624e46dc81e51c0235247288e531d8a3af47e08c811f1227647e28e9f1f853f164008555190e32fc7e28cb7086a05dc75d8ad70eb63f0c7df824b171232145d38a951d0d3f165508a9f1466209c7e2824b016239fc6618d189f8b276452f8b5b071e2a8c54f874115ba25dc6348d811362114c7708cef181a20246f54fc395462a7c56b875b0e813f0651c8c3b14662cde6a9895d12c2258c59b4fbf8aaa2c7c479865d16663b8c6068deb03d631a460b8add1a3e2f4477c4fbd801e3d627ddc8271f6136e62b68db89f7332fc2828cb69f6f297c5978b271a9238040f2856d1ca22a267628ced190136e65978ced19023b147284b0394da29c436e80b71606350c52f8b2f1ca23b146408ced0ada07947008d49164e3ed44f38b2f1ca23b146408ced0ada07947008d49157e32b452f8b5b071e32445fd8ac1154a2a7c6dc8cbf190e20047d98cb705fe175c75d8a89162d3ed655a8f549f6705047d84db995822afc6568b2f1ca23b146408ced0ada07947008d4914be2d6c1c78c9117f6141442e87e9196e3aec58b81411f62023c33c8db917a231a43fb85d906a234aa6dccbc91b721fdc634858106a2369a7d8ccb51d422a8454f8a331a3334645d1cdb105622e8a581ca5f16b60e3c6488a59165e33cc79a8e51164e3b146a48f4f9902380469a8cec96972d6c1c78b4d169632fc7a78b2695132f545444f1193a604646c04a8986c232940898eab19b6113c5e68a39179236e414f87f718d2160477e8a891e2136e65e48db91a162c0c2c08c68963715ec7d78ab516353ebe5a68d4b1ad235247a74e879d0e3eb64dc8ad109e616fc4af4fab954a2a7c5ec8dca9f53136470a4f119d122dac7884fa79e0625346f14c7b957e2ad463d4fa593ca31d27d1cadb00f23b2a6dccaa5154236e27d0ca6314c2390a7cfcf2b127226544c9898d1e363af45318a6114b2358c7608c4a9f3b279c688857a9f37350c2bd4f9985ce0ee46f54f97923e018c6718e849f2b17f42858e389f272f2c61e4f9194ba296c5ce4f1b9ca23c6c59e4f8f95663e0a7c6c98d132632f459c4f8b86ae3b6a7c4c96519d92c165808b0d1bd12c465888b051bd13e1e5328e7a98b7369c62d8ca29f0b3b0c7274f838c0e27946b58c75196615ea7c0c2b7182d3dfe10f8e51188d3df66678d490c0e2c9c1c78c79192232da7bdc9731286313a7bcccbd16713dde27e882704f636d464387331989319e7618d0514b22ce266fccdf001e13646334f419d8a3d027a9cb9b1ea53dd665f8cce9ee7172c6ce4f7183123b727b7cec518893db675e8c449ecf3b147b34f6b979628f27b4cd051d86261c59c4f67967a3d7c7274f659bfa24e475e89871d7d3d8e4ae89611ec3247c7664f5f930e32f26b4cd4b1ad235247008c789ebb23cc50185fd092a38e45ba8ee29eb716946294f5992f62d8c70a4d01896234027abcc131422305a7aac9e518e13d4e6fb8bf708162fd27a8cc4318ed2c6e4f28b1a9e9f380479e4c7b995e31ea7a6c8f309623a546098d1f004a2e4c71e4f4b93ca31d263dc9e518f5285664b8b2f1e5624e44c68ec114b23cd278fcf1f142a284c5078e0319ca2b9c5768cca9e933b144c9898d1e813d1e7288ec114b23af27a2cbdb00f213f46e24f4393ba277c6d0867f1b3d3d067278b3d14b232f279fc9931a0a263452c8ec316713cf60f28ce10ada3cee6418f229e5f3cbc60d4f39931a2ce479589931d7a31145978c97197a3cde2b68c829e6b3cac4c98ebd1c9e394465e8b2f1e53320464b8f289e6730dc0098a4d168d3cc65098a0f1a3e33ac797cae5182d28d64b28ced1902264c4c68c211e433c8465e4c47988e28d4304862302b928d65188a3516893cb675e8b3c9e5735846894f298ada33b2793cc831d893c965e38ed29e47264c4c68b409e433b1452c8c449e3f284c50784b119813c7678e8995132626347628cbd14c6298452c8d63188a312a78ec995131a308459c8f1b94ba296c6258d629863266c5e68c3098bf27a45f68c5e984b2fa454e8c249a4b2a4c5f28d249bf3018c237881f11c20dd46fc4b3780c611bc40f860900922cda6c1cb8f17d20d5c2a94ce789222fb46734b6996d21ab40068d829e3326e435685b911d132ae50c813b118a32aa78bcad108ba1be44af4f1596d6032440a862a9e272dac45a853d0c5537264cd84f3051a3722788cae306920fb405c4f0f96d617b402b862a9e1b26e42f6840511d13c2e5b485650cda360a784cb6b0aca0dfc3154f0794321cbc2268caa9e0b2b4439780d912bd3c0e4cd872f0fc63722780cb69034e360a77fc9b904c623a277eca19054a32aa77dca19014632aa77cca190bd632aa77bcae30b4602e277ac99b0a063722779c99b0e2a3722778c99b01f23722777c99b085e372268ecba717ca124468e4d1597d21d1468a4eed936e2f941cd4eeb936e2f9434a4ee9936e2f944934bef93c62fba773cbfd154e15ca772cb8f17d21a3a771cb8f17d20192770cb8f17d20e5276fc9b717ca) (ReplayFast.packedGroup 6 0x3cd2800cb271a9238040f2856d200233b46404fe39fc632a66548c869f932cbc7e48a5914be3fac597900707d2402c0f2856d19da32047628e509f933f247bd80b71f1232047628e50a017350c6b08e011a922c9c7da900103022afc6568b1f11e63fd45978e511d7a3f1c6505001965e3b147284fc99f92394a7bdcb2f1fd6401c7e08f7b1ede40048058cf31ef62fec7008d491fb225948028859163540060f2856d19da3202802ce011a92181c1c78c9117e61d141ad8f39164e2a9c5548deb0aaa3ec411c8f7ca0172cbc7bd8f6f1902350c6598ced1f1215b40f28e011a922c9c80488591f6940265ad838f19222fcc5fd8a39146e1d147038fb1047232da7bdcf7b165e40246a18a5f1c0235245938b2f10b23ed436e8f8919023b14728500983ca15b46768c811d8a39427bdcb4d1ef633cc52f8b2f1c0235245938a350dba216458d4f7b83ca348436e885916352e8e1258ba30161401e4f39007165e3dec7b78c8120122b047d78c7b19ca2cbc7bd8f6f19023fc46228fc1201640145fd8feb20023f02805cff512da3af2804c1e50ada33b2803cff51272394a800ca7514f238046798607071e32445f98aa115462a7c51982390216400465b500595823ebc63d8ce5165e3dec7b78c811fe231147e08a1519662cbc7b78c8119da15b40f28b5b071e3fac5fd900394ea29e47008c9117e62a845518a9f146608e40858cb7200333bc7fecbf102e208dc5d1ce7f19862e8c6da4a159f823fd44b68ebc9ef73dec7008d4914be2d6c1c78c91142a33cc55f8cad163e380452f8b5b071e32445388a591f8227647fa8feb17e62fec5978aa5153e394475e8239196e3ec44008c871ffa32fa50acb271e4632046768a150ad93dee0f2856d19da32047628e51165d25b6479869b13b225dc6eb89b112da3b647bd8fff96e638527fec69b12ee375c4b68f7b1eb13fee5978ec51ca13fe65608faf18f6279c6728b2f1f822764793869b1fe232047628e509fef350c6598b26960727644bb8d889feb35846894ff3994225dc7884feb9fd63fcc5608faf18f6279c6728c811fe23fd47e08d610d362c0c79389d319412c0e5818d611a2624e47608b2e92db25b451c8a33131e079c6fc4ff59ac2344c49c8e529fe33ebc63d8abf163e3c7c6568ced19e615b40f28e011a922c9c5758af11a013fae5978ec51ca13c9e4ba8d889fe7279c6b08d1316062cbc7f38c811fe63c9c6a18cb316063f9c6408ced0ada07947008d49164e35846898b2f1fd63c9c6a18cb3157e32b45818ac11fe2306c63f8d11182e3f9c6408ced0ada07947008d49164e3f2c5ad838f19222c7c44688f317f62b746528cbf0a0a036c3f48cb71b162c5c23c8a2d17a23b84772835116fe272c3598c5a9fe73e240938fb8994b29347008d4916b60e3c6488bfb14722a9451b8a9f0b9e321c400844f06c23a7c5358ca51a6e29cc53c847916ae32dc17f8eba9fe33c9c5818fef1fe232047f34ff19ac2344c5978f89024e3ee27f6cd611a262cbc7c481271f713fbe55f8cad1966350c5fd8fef1386272c4ea861115ae35846898b1f165e2b047f38c81190a33b42b681e51c0235245938fed1f2a3faa7f7cabf195a35846898b2f1fde3fc46b08d1312722c7c4798b2f0a163b8c5b98db91d813fc67da845f1f713fbe6598d43165e2c9c6a48e0103ca15b46768c811d8a39427f6cc7f1416305c5c08b93162e1c6c5e581cf18b53fae7da8fe988be3ee27f3cb2f1d8a39427f2c3ef173638e27f1ca4d1f9d3f865018e389c6b2a9454f800b0cd63a9c6148bb91776371a7dbc8f31fa23edc75e8c451c6a3b8477289c11fbf2dcc70f4fdd9dc627546768c9e9e4f33cc303838f19223c9c0f28e011a923f745328a15164d3f765818d611a263ee45974f278ada3c9c5974fdb9fa6306a79dcb2f1fae30827eccfd914ca3cec5934fd9965e30846768c811faf32f44c38f6e9fab33ac68f8fd39416305a7dcc9391d8239447d9c9871d7936e64be88d11c3d38d67e8888d11e625f44688e1f1b162dec5b98a2d1dc6305c4e18f9518253f1e4e887f31dc13ede7e8888d11e6362c2e589b5182e3b847728c1313862dd471c4fd18a160c1468ccc1718253c9e7938e509607297c52c8a7114de2c0c68c83e91fa232047c48fb71902358452f8b5b071e2afc6a18cad19da15b40f28e011a922c9c7da89e71f8e27546428e35016230aa7dbccf31f6e2d6c1c78c911c02352479a8b269f6f07942b68cec9a332c0c52c8d19160629bc5388a5f1f6e36e46798b271a9238040f2856d1f893ede5818a7114b22fec5528a9f1b4a043c28b8c29190e3edc7da8a5f16b60e3c6488bfb165e39447628c8119da15b40f28e011f663ee271ace0119222fec5608aa5153e330c66d8c87197e14143f48cb71c6a2c5a7e3ca5f1a8633b42b681e51c0235245938fb51f8e35846898a59165e394475e8fcd16e13f465978ec51ca13f3e5518a9f15ae1d026dbcaa1153e36dc22c8db09c6b2a8454f86210fda36da78cc1451a9a38a43a98ee2999333247674fc79f5e31ec78f8fc69c5312c4285830519812dc67e5888d11e626444c98b8f1dc63b845b88441136a362c04488a70bfa38a478c89e71c693f2e55f8cf3195a2b047e54fcd9f8e23cc4e88a5f15822afc3f98ced1dc215b40f28e011a922c9c6798fb5195a)))) (q (q (ReplayFast.packedGroup 6 0x39427eccfd91f8a26347ef8a65164e352470081e50ada33b46408ec51ca22cba622cb610dbe387a7eccfc5165e3fd44cd8fb89f8b2cbc7e28a591fea24e47604ff788c633e27e2cfdf1f7e3f047fa8b2f1f8a3fdc7ef8fbf1f823fd47d78c7b165e2b047ec89e719ca3fc46228ff5165e323475e8e50988b31144b68ebc9fb32cbc6408ec51ca13fde51a8fb910b22cbc36e8b1b1fee352470081e50ada33b46408ec51ca1323652f8c8c9f8b3f1470081e50ada33b45978c811d8a394250accdb1f553f167ef8fbf1f823f1450a8feb1fea3ebc63d8b2f158235247ec89e7190233947f8869b111a2fc45938a5f188a35847f98ebc97e3277c4ee8da0942b28547fa8b2f1fee2c6c36e8fb8942b352470081e50ada2cbc6768c811d8a39427e2cfdf146a3f7c7df8fc112ee3f7c7df8fc113b23ebc63d8ac11f8a32044f38ce51fe21a6c6c44fc59fbe2cbc7918f6f14be2c9c6a48e0103ca15b47e24fd9965e3c8c7b78a5f164d28d65a68b2f12ca348451a81e51c0235245938a5f1fb1402e7fb900b19d93efe7fa89391bfa3afc7628a5f14b2320475e8c8d932637fa7efcfdf191a266c7fa8b2f1f7e3f0442c8fb5142a1d147dc4a15942a2cbc7c48c811d8a39427dfcff51272394a7efcc8d1fbe2afc6798cad163e1a6c6b08b2f1ca23c9c76289d319413f7e7fa89391ca63f02664c1411991334667b8ed6991b32347da8cd110b23fd449c8e531f8133467fa89391ca63f046798abf195a2c7c34d8d6112ee33446c489d3194133465978ec51ca133262878cc919a12c0e4bd8fa8991b28547fa8b2f191a3ee450a8b2f0dba3e246408ec51ca132365978a590e8a3dbc53acf89190128566798cb316b60e3c55f8cad163e22347f58aa115462fa450a8a5914f229d46468fb51f962c0c4688d8d1b3a3f7c5f984c51f823efc2b681e51c0233bc5f881711d023752581cc8d1f6a285452c8ff512723afc7e0885919e62afc6568b1f0d362c0a646ca1519e62afc6568b1f11e62b044f38c7f1fea24e46468f351d8a3204676856d03ca394c7fc8fc113b23fb458b8cf319662d6c1c78c912005323650a8a5919e632cc5ad838f19222afc6568b1f11e61a6c56089e718fe3fd449c8b2f1ede3afc6408fc119da27642b68fed03ca2c5c5819003a00608e46464a159fea28544c38ebd1e69285650a8fb51f962afc6798cad163e23cc6b08feb1fea3fec42c8fc11bfa3b1475e8fc719413fee7da8fcb157e33cc6568b1f111a2b044f38c7f1fea36346d18ffb1f8237f475e85cb182e17f46884ffb9f962afc6798cad163e23cc4f38ac118fe27647708a2d182e3d746884a1599e62afc6568b1f1fea24e45978a151ff63204676856d03ca3fbc7e48a6f14e233cc55f8cad163e23cc56089e718fe27647f68ba3162d3f267e48fc09fdf2afc6798cad163e1a6c7fa89391ca63fba50acc451d7e28525d1cbf319662d6c1c78c91047232dc2328ba31f9d3fb65c58b331dc6305c0128d109f933fd449c8e529fdf3f044ec89771b113fae7f58fef1f92266c7f38fed19013fae4f38fc9131a3fac6528c6514e632047a78c81130e26247fa8a3918763af46fe8d53201207942b68cec94e72cbc7628e509e9f29946ffcb2719da402e6a4900b0ad940267008d491fee216458d4c65994a3fbc7e4899b131a3fd45a68b2f1f7229943a28b2718ca3482805ce0103c932967e4898713123fac5f98bfb1fea24e45608a39157e2a9454f8c3b19e632cc6568b5b163e0e3c6488ca519e632cc7f78fc91336261c7f58ff5201632046768f890ada1d140f28ebd201237fa805cfef1f92266c4c48b4d147230ec7628f3b1bfa1d146a98d2120160792652cfb5109a02a46528c8119da15b40f28e01196e35247a78a7314f23ec4400808f16ae3aec322885d162e32fc7298bd51aa6371c4ba8b651c3d3d3e7fa8a3918763af46fe88591aa532967f58fc9131228e461d8ec51bfa21646a94dff9bfa3f027f7c9e71fde07942b68dff1f923fac6528f4f163606045608faf18f633947f38c811fe223cc6dc8b731dc627446504fef9f9226347f78feb194a3d3c58d8607071e3dec5608faf18f633945f98bfb1c0235245938aa715d62bc46808db9154a2a7c5b08fe3197d3d3e7f78ff71a923d3c7f34ca59ef63f244cd8fe89fdf3dec7e4899b15822afc6798cb3195a3fbc58f8c1b1fce3204676856d03ca3fa47da8db91c022d6c1c7899b16c2329465f4fe99fea3fa45974f7b9f9226347bd90051fd6322463c8b27133607942b68fbf201a3df44c48c3b1472354c5f98bfb021633fc7fe8f3b19da32027fecaa115462a7c5198a7914ea3ff2806cfc913123fac51c8c3b0472354a7dfcdfd19da3efa644c607071e2b047d78c7b19ca261c4c4898d17f63fd451c8c3b1c0235245938a65154e2aa45758af11d7a34046fe8d530472322458d818101523f7a644c97517e62a940e18fdf1c3e30345b08deb19723222802cf7b1fee352470081e50ada33b46408ec51e693f7e47989d912ea3f7c7714f7b9ef63f244c38ff512723cd475e900b1ca63f027bdc1e50ada33b46408ec51e69402e6798cb316b60e3c7f58bfb2005401e5fe84fd1c3e2d8465f4ba395422a7c5198ba29e6b39445974fc99f922cbc7fa89391d81400661a86909f933f246798a5914be40045ad838f1922) (q (ReplayFast.packedGroup 6 0x3b147284b419682292c5e6900514e633cc56089e7157e32b458f8a6f16e22a6c58b8ea318362bf457d8c2b04963a1c5dc8dc896832d046408f891f9a35846504b718d661c6c6344b4194e63b146fe8fc110b22d0c4cd8b4114b22cbc6108cbd16e23e2458e5005a00a35846508d369a4f002c74f8a9714b229346038d26a00f3bec7e4cbd9197d2dc65398abf19e632b458f89d916e134de5978ec51ca128a644688d11646362a7f1c5cf1df940165398abf19e632b458f8cb316b60e3c56089e714de40147e58fe3188a28a45f98d3719e632cc7e490069a6f2c5c7518c1b15aa293469b8cbf1c0207942b68ced1e4d28a67f18a73157e33cc6568b1f1b722dcc5bd88d11f96401454d832d111a32cc5ad838f1582279c63f8a6f145233cc7e59005153632cc537900717922c54620800b1d3234b462c8c7894532c5c7518d111836305c5e78ad510c228946c58bfb0bae1c2c5148daf180636dc67b8cff162a2ec45268e869b6f2a6c1fc82b91b6e328c8068cce9a6f2f6469b85cf1d3e3be267fcf891e4d40362ad8cee99132b54551cbd11e0d401e5978f8919023b147284fe39fc6401a7e4ca9b17922c54620800b1d3234b462c8c79953628cc56b86111626328c1a881cf173d3f8e6798abf14e6301c8028a9b1582279c6568b1f14de292c7f18c7917e63f245258a5915362f2458a800b1d3e2a8a7e4cb171d46306c1d98fc9185531e67f19005149633cc55f8a73153632b458f89e714de2b0463c8fe3200a292c52c8c07153629bc5e48b1500163a7c6934c79962e3a8c60d8ad518f22ff46448fef1df619ac5da8b1498f329cc56089e7157e33cc6568c7f163e3a8c6888c1710c229644468ff5165e362c2e58ebd1ca1349e3088aa39856349c5514c8997fa17f47818c1b177a2b547834fe39f963e246408ec51fc53c9e6408ec51ca22cba7f1ce51165d3f2e5398ac113ce2afc6798cad18fe2c7c4e88fcb1fc63c9c0838b75182e34442fe8fe0a00b29cc6798abf195a2c7c34d900512ee274c42c8d88a00b3fd47e089391ca53c9e5398abf19e632b458f88f313a23f2c77150079fea24e47608b2e9a2f1cec6c04aa3876631a27f1ca73157e33cc6568b1f11e63f2c7704ea38bfa280c4968ea29f9b29645398c01157e33cc6568b1f11e62b044f38c7f1a863fd47e689d11f963af47708dfd020e3f0460b8f5d1a212d065398abf19e632b458f869b1d8a37f47e08b4112ee21647884a73957e33cc6568ac113ce3ed45ee8a729d472e4c71c4f7b985a11ca539ca731ac23dec6508ec494e729cc7da8ea313362afc6798cad163e32cc5ad838f1582279c63f8a6f165e25f47f18a9b1546345c60d8a0b182e115c80090071c0207942b68ced19023b147285001949a1d6c61590011bd13f8e55f8cf3195a2c7c7518c4519662d6c1c78b2f1fc63a8c7da8cf319662d6c1c78c91157e32b458f869b1fea24e41c08f7b1d8a3204676856d03ca32dc7298f269fc732fc70081e50ada33b46408ec51ca13c9e7e082391e4d3dee7288b2e94e733cc7da8ea30eb629cc70081e50ada33b46408ec51ca22cba539cabf195a2c7c622897d19662d6c1c78a6f154a2a7c8038a73197d2f765ee8c7ea013380469acd3519d929ce6df8cb9190d2c6e58d8c5498cb36fc65588209ff3208456a8bd1195531164be8c449e4f3f044e98f271f813a8e7fc8ea297bb211c4558fda98732f8c61e4ea3965e3fd449c8ec0994b33bc6528cbe95472b5c52686f3153633cc6598ac114722afc51b8aa3153e28cc7038e091a5a3a7c62c8ea31bca30e46f98bdd0dce2bda7e4cfef04953fce54d8a4b179a1c3456b8ff31f9230aa652ccb703ae21fc6c84ba3961237027fccff914962f347da8a6f15462a7c54d86f30e1a2b5c7f987411f932ee4743824a984b30946df4ff99fea24e45978ec11fb23fd449c8ff91ca63f027fdcffb18fd3fbe67b8dc917662c527fdc3bd09363f6a801cfbb0aaa36fa7fcc97714b22afc6798cad163e1a6c6b08ff5165e32847288fe91d79375639d8cee9fe7293c3868fc31fd73a7c77749b5978e2c5258dcc95193d3fa64e98bf18232375a7f3ccf716293f665978ec51ca125b675d85f91a6529be537896d13363f647f38c8117e228d45608faf18f6279c6728fe920162c6c4da8ff111e635846dc8b731dc6274465049b5931a33b42b681e51c0235245938aeb136925b64b68cf3157e32b458f888d1582279c63f8a6f13363f647f58fe719022fc47c48fcb11a23674591c8f31b722dec5b98ee31dca270c5168f9516452fc67fa8b2f024e3ee24b6ca6f13363f647f48fb49fbf2e4c6e64a6f9fea2cbc53789391d812856046816505da3f524dacaf11fa13f167628e5094df29bc7e28b2f1d8a39427e2cb2f1fea29646408c8d1d7a3942746c1391d1a178c6d18d8d0b9617f467e4a6f9fea24e45978ec11fb20fa47da80b714b229bc67989e71fd63fd45978fc51f123f2c4da8ebd1ca13f165978c811d8a39424dac775157e32b458f888d1b3a23cc5608c7f1ee626d460b8ee509fe34445ba8f9494df3f647fa8939165e29bc05b8ec094df3fd449c8b2f1d822afc6798cad163e22346598b5b071e279c7ec8feb158229c45368a6f07d23ed47e28ced1f1215b47e581e51b1a38042fe84631856306c65f8a1501613f165978c811d8a) (ReplayFast.packedGroup 6 0x280c7f250138962409468f8ae5202541e668f8b97182640941f78a2a97372e6c5155077949a117c1688de4a0eb365420e8d9294df292c5498a6e9f172e0c7c550739206391a838c71b1a0141be5c58b331dc6009467e503993b225ec5af83b72071375e4ec842d1bad40e681c8e149b072e0c6c1506d98863b1a835c3ef1ea5417674382b8a07f181c1c7903f1922325c82e8e011a9229948358b269eef3ddc65f506b8ada33b4640898d133a3d02834cadd179e29345d38a9318da35d2833cbd71a11419642c84951b11418e3ad8ca29bc7087c5498ba708862b5c6f14cc5998a371a6f1ca4d153a049c6368de2a0c32ebc51e505f93fe361282ecce120b6310c63b505b9d86393a82ac97b20a940464e89010a06f3f545c58ee3166640da725c93110ca392a82cc9cf17121fcc76c505798aa31da6d9c3f90aea101c2878db3029a35e282ac2391b11345e4e9810b1a2d3dee7b18d62a09725ec26c904b192936f66de8f7b2099414e7b18b449c6f38dc2fe8a2aa0a32ef4781504f986e004c8264c6d929a406c636504d949a2d1a814c173178640a2825ce5d027d40fe81f8607071e32444c98c970ada33b46408cbd1c9d40fe81f8607071e324464b8e011a922c9c52f856d19da32047b350499d0e3272673c3050a1633f26d9c3f91b66339c0148e0e9b0321646c04d1d99b2347451e80291d5131be6218c6ea08f25ec0078b631cb93ff64e9810b1ff941162168bf0a087274c3f9842d1db141065c489d30fe610b476c8d0d17e140fe6708f50a07b37146e58585198940ee670901ea0731a6c4be8e1f0f5a36224d8c9770472313a6ebcdd713623b627abca0d1ead40de0128d1898d710b47884c15982a28346354c7d929a30a43388e751b9631f46e25035978e28f2619c779186637aa6a3cb851a8d40ce29a8ca2a06306242918eea9ebb284c5078f5c9a8f21bc6a3502f885a0edc7bc502d8e221aac7314f478986148c7754d079a0e3b5a6c1c3571e8e360a815c34f1c29332e64b856c9ec73d8c4b18c4a9d23380c7c68a6314c23a42701ca5d14b63a467b18b449b431e2c6c48da11d22026a790cf2118412fc64e9897317e13c965e38f249b6b2fec6da4c15963e12c41be8cad182a380c5748aef1422332a5dfc931147a318c64e4c6b896231aa537c70d07d229ba792cbbf1e4940a67698bbf856230f2537cb471a4a29bc4a64ef1977e3bc27bbc3811eed409e0a28ede9a73002c69c50259826009468f502388f22d1a6bdcadb0b8635ea810cce11ea33d447274c49930e3384624501996c64062793cad71e4d407e6108f519ea23b0a624cc491a0940761918e14a0372b445668e469bf3247c6fc50198646397280bcad705f2328a80acd4d00c1404e0bd8b54a0232e0c6c14c8d88523bea7eccdc1056a370a7e1cb1f04da19745028cf917ee2e5c6758ae7162d403e7618b389e8f19fc76d4f639ec6312a6a2cce11a8a311c6108c4318ee3b0a623cf63188d3cfe6248f3e9e573cac49c8993131a3d1a7fad00f1fe93d660078f589feb3fd45978fc31fea2cbc7ec8c81191a3ee27e1cebd1ca1403e8028ff5165e403c7e19011201d3f0e7da87111d7a3942808cff5165e404456089e7157e33cc6568bdd1fea2cbc7e18fb8a0234044802842d14ea3f62808cebd1ca13f0e54c900517c23f0a807cff51272394c7e04ffd8e7635fa806c7351e0328047804cff9d4e3c5e4dc8f169b6f3b7c6018ca29bff297c4cb8dfe98f317f45c9892d1cc13ece4e785231a8d3efe6fe8fbf1f663b144c68f4f19013a6654c8b151a3605946804c4196be13645ae8e249e4f05042878ca29b47175c4308da29f97297c7e54d37877a126c6804fcd931a3d3a683cd0719452ee64cb8f4e9f87293c3868fef04963f0a7d9cff51bfa3ecc7df4afb8572328a5b8caa7155237a27d5cc3f19453fb64be89d11dc63b845ba8b73020e355c7108cfd1457280c71e4f35962635666ac8ca2932b26547a75005a00a3cd46408a2b131a3d3c7f68ff51f722cba79acec51e6928ae7f68ff512723b045974f5b8b4a25f45ba8b731eb6388a791ca651e4530ce6198ca296471b7c5b08e5e988b22ac4238d009e473c8c6ff4f5d9156211c68c4fcb932a37fa660c4b1039a1e4c6604f9594063e527becc8d19793fb68028a591fea2cbc7f68c81191a3af47284feb974a228c5278feb18552d36303838f19222d3465b8f3d1ef928a65018f4c9fdb2cbc7628e509e5f31fc182850b1e5d3ebe4ea8b89166529ce63f8165011a3f6a537cbb31e05401655f8cf3195a2b044f3900514de29cc7d78c7b19ca2c7c0b28a1516833a8c60d4c6982ca02346344a6f94de2d045398d61165e3fb45f98775079e28a47e584ff1eba29348028c0d14e62afc6798cad163e0cb444688f319662d6c1c78ac113ce31fc5508a9f1b7231145918b7b16ca2dcc6ce8e391dca2fec6888c1b182e2bf43598a2b18562c5c6d780b11806330c66d8db11f563dd27aecca11edd28a65978f8919023b147284fed99e6279c5978b41157e32b458f8ac118fe29cc8028c0d1fda28a47b78d611f9632827f6cb2f1f1232047628e5094df29cc7fa893914de21647298fc094df2d048028c0d14e62afc6798cad163e23cc56089e718fe3fd449c8a6f19023e245148ebf1f8227647f68f5d162e1acc60d4a6f965e))) (q (ReplayFast.packedGroup 6 0x297c7b350839ac2420c6428a6514be3d9a7b2c9d9206d420e63d8af313ce33945788aeb21063d946b18cb3207e3b3457a8339028a3e045b88c61171215ec63a8bd317d6307c63b8aab154e425456d84b905da3b2c83f88011a15358e6898a6914ce299452f8d631f723d8a841cfd51ac2426c84189d7139e311c650908c9a17321c65d4b71a136275c4ea8c4705da29d48464af592f63e0484d8ecd1ffe311c8468c8115ea3b345b98e1495eb2bd44ea82ed1f112bd6766814518c13ffe0a28fff1ae5351e4e78d46989725ec7d48b7b1e013e067c08c4b2136311c4b9903f1d9a2bd45798aab154e299452f8f67190233b42b68c971ace2dc44b98cb31d9a15ec6018d0b16fe2dcc70a8beb13da426463a4d0b93ae3b340a28c6096e32dc45bf8b731c2a2fac84a8cbb17aa321c0898eab1b4e342c3258ac2a1332f4c5699085a10a369a625d09b188e25cc766852316e22dcc7d44f819a26299452f8fb8a11f2f4c5698c5a9ecb31ec57989e719ca2bc45758f651faa423c6898b7314ca297c7c08c8119da15b47dc8c9721363b345348a6712c2312c6238d6312e6385484a8cbb0a7e13646b34f8194ca297c7b350959eb23b325b8cecd028a311c4eb8edea11f344c84d8a6514be423c5b88d611d9a051464289d718c1423e7dc8c4696e3299452f8f669ecb358484d8f6514d2299c5b88d6114ca297c8478b8d190a3d9a847cd61211e31ec6598bfb212a33b42b68af3207e279c6728ecd065a05142bd81e31f02426467a90931d9a25ec64b8b7b172e3ea465d83811acd424e6cc89fd1dd9423e642908e96e3247c6b18f63166e423464289d721072e34766814518c1423e5328a5f1ecd3e06766832d15e22bac7c05095a1363b340a28c1f1902327c8468b8d1ae6311a84dd09b1902299452f8f669f0327bc6998b931f013d2e2bd830b1e9542463798ca2986727fc776499f831a2c5284dca6714d2426c5a28f631a26299452f8fb8a13733b42b68c9721362fec76680d5123e267c5f984070ab6359c59084d90ad2363a4cfcced0ada325c648838f133e3e0c81f8cb319da15b464b8c91071e15ec6198cf52122425456b891f1d9a2f4c84780791eb232ea847d083211d424663d8ad7123e32441c7909b17f62bcc4f38ce51d9a0cb41368af115d63f547fb90991d4632ec6098c1721222f6c03c908f056e02c46998c031d9142464cf8f82a12b267c84a4c339866247c676856d192e426c848868519763d64766509198f6293454d909b17f62bcc4f38ce51d9a0cb44798af115d63f548488a3b1a5a15545b88c0d12163e245c58ca7182e304c5c989ee986735845328a5f19423d9a84ac4b91f0542465f0818d21223e2284dc6111ac232cc81f857b13ca31d484d9095186632845328a5f1ecd30ce63d8af115d62bcc659903f13ce339454d857b13ca31d46198fd51d9a05146b79093121631ec766814515e22bac5798cb3207e279c6728a9b0af6279463a8c331faa35bc5568ca9183e29a45338fb71902327c846896118962d1410f8dbd17c23db26decaa9154e36f27dbcecd065a33b47c4856d1716325c6b38cbb086a2e5c4f7509395a62a6c5548aa71bd6155462c8ca30616424a619cad315522a9c25c8c32955b40fc659857b13ca31d43cc8ad3155a2a9c5348a67149a170c3a0824b01623a146618a3e9edb31ec57989e719ca299452f90911f1232047b3509598f6344c81f8cb30af6279463a8ad3153632a457989e719ca3b345788aeb14d2299c5328a5f19ea425460584b917a63db46548fb7212e32ea7dbcc970ada33b46408a6514be3d9a7b6ce43168a381429a8f631946423450a8c8119da3e242b68f6d192e32ec2318fb7079e35ec6b3509598f632cc6548ecd04da40fc2bd8cf515e22bac57989e719ca3f544f28c7521363a8c6098c17056e425448f8ff71976325c2b68ced1902299452f8f669fef2d8c0078ff6a12b358454d8ca91d9a0cb45348a671c862d1433d8f63211a3204676856d192e32ec3f48b9713de34cc5bf8b8d18060d8c64290951acd426e63d8ad315362bcc659903f13ce33942bd8af115d62aa45538a6914ce303484d8ca9212e32ec64b856d19da32045328a5f1ecd426e72186910a6a37ac6518cf509723f5484ccecd15e22bac4308ea31a31425e48f8f591d993fde5cb87e91fed42563108ece958f327c5498a3c9477379451d8b469a17342c5638da6995327946544f0183363c02654ccb3207e15ec63a86111951424e6b08a6514be32147b34ca995562a9c03c8adb1952423a7c0cf811825424676688f315e22bac4e89036a11f2ab45538a4d0e8142366108a6514be3f5a766cc7b15e62bc45758d0113ce33924b1cbd30d0a3e8c33c8da6988f35946234f3f984241fc63b8ec29e7b335c656857a995f2acc4f28c7099f72a445e38f030cd6346a63dc37d0af627946a58c7b207e33ec5588c7499f7352c63d903f195e33ea7b2ca651a26297c7b24d699272344e6b08d129a97352c6a48e011ad23cf479f496192c2257448f89631d99422e60e8c4d1ef542267378634a10f3b2477e50859a121382841cec901613a9e5d48adb1d4d3ca64c589911e523c8283fcc43192e3482665cccb20fd42066908c42a0ff32f46768c80a0fb25f45af8fa8a0f7115c7ec4ff9981a404c7fc8dbe9edb0a241118f6c9fcb) (q (ReplayFast.packedGroup 6 0x39447608ec5044629d27ddcb8b1db529965328a59165e262c7604f4f90fe075c6c34a65965e264475e8e509a8736dc6408d4319e629947fa8fcd14b23b045974d4394ca3fd46a18f4f14ca3eec68d8fb49e9f3d3c6408db69f77279c55f8cad15822f747dd8b4d13ce3c8c60a832d157e32b45ad838f15822d0c676856d03ca38046a4900317f611941c0849f162e32fc75d8b8d172e02cc6cc5003969a29948014fbb990a36da801cff5200a2f845608abf104e400c7dd84290aaa41ec7084b439e462d0c5a08b1c964f40145f08ac1157e11cc6e08dbf08ae10a47094b4d9e462d345ad838f19222d0c65b81e50ada33b464f8b4116393c8e5a68b5b071e32447918b271c0207942b68ced190236da791ccb703ca15b46768c811b6d2c9e6a18a651582352459389e71e463dbc6768f1f1f6a3a8475f8c8512ca078c7ab4f239a86352459389e718062afc6568a65158236dc64281e3162e3c8c7fa900517c22b045508abf153e23ac2328db11f621d342aa86410cf23704695852d08ae39ec6788bd1178a369a791cd1b1f693c7e4f38abf195a2b045ee4f6f93ce2afc6568a65158232047508bdd1f693afe7fa8a59200a28e461d8a33092a088c75f8b36969b40145328ff514b22cbc5a68c811ede268478f8f231f7e3f044eb823912ee148c5cf8f1f1e4629947df8fc11fea29645978b4d19023dbc29189db1c82275c11c8977136e40c4412813f1a9a3a4c03083891afe348c4b58f0d1b0a0a2c6a75031968640c458e4b9f973e136470b8e5d1d160bd482f8eea969b3c7c7918a651f7e3f044eb823912ee2fb47fa8ac113ce2d345dc899519ca2dcc7f885231f521a6c0a28eeb040225a46bf4f1f99e630545328a39187628cc78f8a651b6e328434d8ff514b22cbc4bb82391a462bf47604f1f9ca62cda6dbcb2f1d8a39425d8cc85139e328257ed00513423ea44c4898b04012d066798c15028a3cf2750cff514b240145978ec51ede37f47504d1b9fea29648028b2f1d82394c750c6ab1f8129963088b2f14ca3cac5938d491c0207942b68ea0a04f2cbc7628e50969b2d3456089e719ca148c8138ff094cb2afc6798cad182a279c532900517c22b0468d8bdd1fb63ed458b8a4d1626253461a8c2b15fa2d0268dcd1b176229946798c15028a2bdc6018db695ef40145f08f3595362b5c79a4bb1965e32147628e509a37346c5328bb09a3725946768c811d8a39445974fdb98fe1c6c3598fda97632a7454d900517c22b0455f8a4d15ae2c4c63681bb176230bc58a8d1b02ca2bda5d1c80f18b2324c2aa8ba31a55352e5e88ad518b53cf64e784c31dd52e7e7208b9f0401426e84d8f3c991f323c6a54fb995b63e0a58cd09b13260a2458c4d139a263ee27cdd09b0c0e2c647cd8cf49ad7426c6b54c7b9e3e31ea729cd691ca529ae84d8a6a9c0f426c7034e79a13639e275ecd131d7932166b08c8495ef426c57b4e11a1363842709d09b1c2539ee84d8e7a9c9b426c7264e09a136382275fcd691d7d391684d8e4499af426c66b4ec19ad23b026fdcd611bf532866b08ca099cb339463d4b27a1362c9a681d09b1a052d6e84d8b5a973f2cbc4c4898f1e413906597898b13223c827d4c97b1f5136de5c489d51dbd28de0b28d009eaf31ec50a8ce494e729cc0b2808d1ead3a865978a891ca129966b08a65165e32147628e5094cb29947508d61157e29946798a9b182a051465689e7200a2f845978ac114e628dc58a8b7f178239446db8b591d8a32546504ea199e62cbc60a81451ca23b146408f89171227546304a37a1362afc5328cf3195a2b044f38a73153a2b5c5268a9b200a2f8451c8abb146e28cc005866b063e30bc6938d2d1d3e31647508ea51c82208473c8de51856328c6f98b9f14fe22ec3178cff148e37045408ae51c6a3b9a6dbd00517c22a6c58a8bb1153a2b5c5268b43163a3a1c4e782b91b6d29967918b2f14ca3b147284f239ac22cbc6108b43193e32147918f7d1e7529966b08c81194231ec84d8ac113ce33945328ff1028a40145f089cf1dba062479c8d69165e29647e68ec09e733ce46ff8fcb1fd608047ac8b4a9e73426c5ad838f19223ce45938d491c0207942b68cec94cb344c6b48a9b200a2f845978b7f171a2e2451a8a15162a349c7dc8fcd1d81426e689909b165e299452f8fb8a137426c2b68ced1902299452f8f669967170c684509b9a26426c6598c4714ca297c7dc4fa397b63e8a841c56906c636525dfcbcb17a62efa659cd13207e32cc2bd908319ea299452f8d630d561c4475e8b3c9ac732cc81f857b210633d46b18ecd0d3625dc42c8d889ecb2b5c6f64d639ac2358c4e98ca0a107358c6409083196640fc7b28af5139627647c48f4b15ae1d6c5e38ca314d2203a57acc7b1eca2bd46b18c8121062bcc4f38ce51d9a23cc5788aeb206e420c54a8f6515ea2f1c534880f14ce3c9c6b350379f1240dc5e58a69040a3cb45548aa711d611946f54f2d94ce359a831cad720c5299e11c8ecd0d3625dc6c44a69996640fc8418f4b152a29a45338c37147a3a727b2cc7b15ea358c6408af313ce339476688f315e22bac48587791eca3e2257acd1317c2358c6408aa9154e299452f875b15ae2bd46898cb3207e420c7a58a9514ca297c62c8ca312163cb257ac5551bd2242c796cf89085a0edc7964d6394ca) (ReplayFast.packedGroup 6 0x18e47a88e5119c2380465b846511d62e8c6518df11536301437383031baa311a4d4d03f19ca2acc55e8fa5995a3e9255dcae515ce2d546725047941628444f2903f13aa2e246a687531666051458f882518f6329c7fa838f19ce2b0459d84b1182a2ba45738cad19ca33d468f8d27028a32445f0813f1ea233847008cb708ca23ac7fc87dd208e32fa560c95d12b62e244ea89b71d260e2475980551a9a1d4c0a28c7b027e20945c78ac112ba256c0a28c7b1d6604fc55d897b1d260e242918d4d0ea62e244ea87f31db6136482c8289135220940a284c3200a34a44128e6713ee0c0a694cd93134e34a475980551cda39ac733813f203239745a98ddb193627d40e588251cd604fc80c8b5312ba25bc7868d4d0ea63b6474983891d6601547338c7b12ce2d7c7378d291352269c55f88251cda399c0a98c9b13ea0c0a55fcddb1b2627dc1814abb9c362d7c4bc84d91cb92b0677f897b09b2411c7158e5d140613fc5af852319fa36446c28e6f1666110439b82891db6376c802cc7b004a05ec67e4d43941e3a8c58f909a93c727744f18498940f283c5098d189e1f2fec3f48a3f04f632ea77bcad502ca282654c8ca2a07b200413b903c93bf277c4ee8d9e9e632c5c798909a9d231b7c5b08cf8956f37ec64f8b3b1f112ae681f8ab9156e2abc63a8d6b183232b27a9c7990b863b2a835cc9518a93a364c98e8c984b1b744cd8c24941b2834507906a940b28145078f52a0cb27644bb9064a01b2e540cd900c9b0727446c14df999c637e24cbc9971d213c565048f1496d72dac77b4f0593723c12784ca091e113c4e5048f129307260c7874bf593c2281c5fa4b53940e27845a94cad995a15ea618cc0118612e8e1488ba29a971acc6a5508f8972423a7d3ca4b1f4d308e5498c229e6b184479a4a6f85a229ba811ca4d204531064bd8c409a63274c698499f952e267a7a3c9cf1e8d3ff64bb8ffc9a2f25dc68b4f27952a3c9a7adca031eb53ece2618fb29f1727447c54b9b87de2e6a625c5ef189529ce539865c936b2a444da4f2595223c92591c97d164532263598c889e373c6c52cca5912c13d866b28f609c0735947014b35960e34aa780c5ef1e01387e3558e1e9faf3f5c6104f8f93ce335c7c1857b1f1e2ac459a4c15a07e12c460a8c130af633945598c749feb12c463d8cd29b6f34148078ced193d34164c38ced193e341281fcd27207d2d361ac8e7096772e2c0bd8ca69d830a241118ec11ca129667288989131e3b067608a591d79349e6938b3b179e2f345d78b4d15ae36dc7fa8a4d1a862a4c8028be115822aec55f8a3314ea2d0c5898b4d16762f3453a8b43179e2b5c6db8ff5149a350c5498ac1157e18847c38ff51a8640145f08b4d16762f3453a8b43179e2cbc56b8db715262b0455f88bb14f629f453f8bab146a39344558dc10aaa081462c8cb119462d5c6a48f8919023b147284a35969a2cec5e68a75168629fc8028be11fea22ec53d8a7d17562b5c6db8d4315262b0455d8abf0bba1a44280853516ae37044558a471aee352451a89e719e62f746564f87a0ee19c44a681bb185a3e1c61a8c8b11563f3c6518b2717fa13f46018bfb204e32044f390091a6a33945328ff096272c4c6648d250ce2253400981bb185a39cc7c38c351d36322c5f188ab08ae2bdc7e78df3164e073c27e8b071bea14945504bab969a2cec5e68a7516862f3c7fa8a4d15822afc5d588ab1172384474f8c2a97572fec7fa8d430c422d3459d8bcd14ea2d0c5d58bcf175e2a4c8028be115822aec55f8a3320022ff427e8b5b057214d44078e7d18c63a0c7268e9b204e32044f38ce51fe2402469a8a65180630f45f18dd9021a027c6fa4b5b969a2cec5e68a7516863fd48028be120022b5c6db8d431526328c6018b4d16762f3453a8b4309fa2fec7fa8d430c422d6c1c78c911582409c64089e719ca3fc406a8ced0ada07946528e0094cb09b406a8a651eb221fc6b88d93130a1da41004d3596b60e3c6488cb71a6940265ad838f197e40226a4cd43039e3fd43108b3b179a2cbc8138c811a923f347604aa195422a9435b86631ba12cee5a68ad71b6e3fd45268d4315262e9c8028be115822a8455f8aa51a4e296453a8b4316763a1c6368e1304961adc33182b9168e379445584571f9e188453d8df319462c9c27e8b07039e37466e88df496872ad45a14d279fea40145f08b2f1a4e3f148138c811fe62ad41448ebd1ca13f165a68f8919023f12693cd13165d2d365a68d431fea2a4c8028be11a4e31a44da4b4d969a350c5e38a9d15ae36dc7fa8a4d15262e9c8028be11a722a7456b8ff5149a350c5498ba718d934e669c8de49b6f18447facff5190236da7facff51a362ad655a8c8e9feb2b5c6a18a951fea2e9c8028be115761d6c51c8f89153a242c4da800b185e31647528cff104237cc1bb8de9160a04845234a39a00a28e461d8a331d760edc7298b369d773fd452c8ec1165d35265ad838f1922279c6798ced0ada079465b8abf195a2b0458b8363171638046a48ce51fe20cb475d801f12da3f7c688496d9582279c6728ff1065a2d6c1c78c91157e33cc6568ced18fe2c5c2b68c1703ca05ec7008cb71a920d8c4b64fdf804a3f7a647cc8f1f6a402a5a1cc81204d34e667f8a7d1a713c8e7f78efa969b344c5974fc59f8a2cba53acb2f200a))))) (q (q (q (ReplayFast.packedGroup 6 0x325c2b68ced1cd6386c6408961151a2c8c656882519ce33d46068a1b1a023b140308e51167a34bc7b1cc4707d227da697cad519023b147278b3d1a5e3b0c1428f11193e2a8c5f98a95206539ae81f8d27028a12c458f89e713523fd46a687531676347c5468b231436340456a9047195a209463d8ce719ea30345e889d115ce426c1c78c91192e15b46768c811d8a2b04745899b1cd6349c81f8989028a12c458f89e713523fd46a687531676347c5468b23208e32b44128c7b19ce33d484d838f1922325c2b68ced19023b145608be1076e30544e28a6314c239447c28c471ec6327c54986f3168a3dfc8274e6b96662dfc5b98e6b12ea388c5fe8aa31df214d42708ff91b522b247548e511ece3b2c7bd8beb1c2d39ae693814516462c7c63d904721360e3c6488c970ada33b464089c514c629844b1cc811d8a39447278c471ec63b0c54d86f3168a327c7d5cfab1479413e8278a3c951b05142588b1f13ce26a47fa8d4d0ea62cec68f810713a2329c7c58ee116fe2a3481f89d11fea041c6a687531dc22f840a28b1f13ce26a450d8d0109622cec68f9047158232b44c78987051210b48378cf4951b2c8c693903f028a2c7c4f389a91fea286c6809047195a386c1118cf5044e0edc4c48be117a231ec84d838f1922325c2b68ced19023b1456089c514c629847288f85188e3d8c63b8c9f15262d1462a8f7f147a110c0b9867b19b230dc611867900262a346d3904d0bce3c1a4e2c99b1ecd3c666d4867919b22b1e6408ec51ca2393c59e8c471d862b1c701506f9a4e089c58f8c7b208e426c1c78c91192e15b46768b2313ed3fd66938145163e279c63d904721360e3c6488c970ada33b46408ac1135235343a9882516aa33f47fa906f1e32287c7c5871b1646271481f81451646411c58f8cad134602ec4b18cf4938b258470d8fc717c210b44fb4f199a4e3c6470d8145163e279c63d904721360e3c6488c970ada33b46408961158241bc4d48b550e362c8c4e28be1085a27da4e2d03f1a4e05148378b23163e279c4d48b550e3635343a98c7b104a33f47fa89d11e32386c3f989c51582411c84d838f1922325c2b68ced182a32047628cad027e396c8088fc71db2339c5b98cf51ca2393c78d8b3d20423b0c7018e0118ee327c62a8a95147a043466c86791b5234ac5ea8bfb08ca337c7354e3d9842311a4fbcc811d8a39447278b3d188e3b0c7018c9f1efe3cd2735ccf9197d34be6408ec512f63c6a78cd03f20de3fd44e88145163e279c63d882519fa26a45aa8ac1208e32b46a687531d663c6481f8145163e411c6568d2f1a4e40fc0a28b1f13ce26a48238cad044633d45aa906f05220edc4d08ac118f6426c1c78c91192e15b46768c15104a33f409f8e5b1cd62f4c25c8ad313ee2b4c25c8bd30a6a34245f58a051c7927de4fb86791d962fac5028e3c93ef349c569906f09722f4c0a28b1f13ce26a45aa8291158231ec823909b071e324464b856d19da30546408ec51b5239447c28b07188e327c5498dec9a5f279463a4f19a0222c8c4b18cf51c523c645ba8b731c76271c7134b23a07e411c58f8cad0972279463a49639a4e40fc1488145163e31ec823909b071e324464b856d19da30546408ec5195a3534030813f12c640fc0a28b1f208e32b456989e518e9258e4f28c7512f219e462c8ff90dce1d6c4b18b23194634bc54d8d171a53394462349799a4e2f4c1488b1f18f6411c84d838f1922325c2b68da91c9e043482bd0571d85375654a8a3c9ff31d6c6f849c596ea287476d4e3d9a4e12e44b18cbf1c0233847a8506f9fea27440a28b1f13ce31ec4128cfd135235343a984b11d2604fc5c790131a3e3e2c5c58b9320de260c76d89ab1c3626844d18e65138a38f270dcd27028a2c7c63d904721360e3c6488c970ada33b46409025104a25847374ff59a4e051458f8c7b208e426c1c78c91192e15b46768e4f163a3b0a60acbcb200b393c64f8ec292c3263c4b050259a4e2c7c63d904721360e3c6488f291ac92b066938ac1204a3dec48f8e03028a2c7c8238c7b21360e3c6488c970ada33b46408f669ef7298c5308f7aa04b349c0a28b1f208e31ec84d838f1922325c2b68ced19023b147285047963e279c4d48ae915de34024b0cf2112c12b064ea89b713ce35345c7895b158240fc8238145163e26a45aa8aef195a40948028cf495833bfc4bd8e2b05162b044ae895b13aa26dc0a28b1f1a9a31ec759813f104a2e3c77f897b1c56280c5008c1519fa3fd45748ae7071e32b46728c911c3640fc6938b8913aa35343a98b3317c2051422082891db633d4809875b08523fe42328cb72041386e70d8b5f1cb940964ae895b171227540a28c7b1d663c6414482231c3540164f2903f1a4e051458f89a9188a31ec8238b5515de426c1c78c91192e15b46768c811d8a2aec2588c13195a2b044ae895b171227544db8d4d0ea63acc09f8b8f18ea4014693903f028a411c55d84b1163e26a46098b5515de32b463a8ad30986311463d909b071e324464b856d19da32047628ac112ba256c4ea8d4d0ea63acc09f8a1f204a12e46ea90591c362d7c4bc8e5ea00b3b8c76d8f8b0fe63c2470d8f8516be0edc63b8e651ea2394462a8b9319c2311c68f8cb715361bcc5e28465211d37566938145163e31ec577909b071e32444128e6717c2) (q (ReplayFast.packedGroup 6 0x33f2593cb951e161a646e64a21978e2a5456a830b17ae28f433d8f0705ce3422597cf7b071e324483f8f3f165d420e26c897b17ae2b547bd838f208e2c7c656902521062b54510508399ea0f3c8418bef09322ff47d18ef89f9f13644bd89e7157637345bd8e5c9d2730747008b1f13ce3dec1c78a9515aa2aec8238cad05ea1a646e68b97172a32fc63a82b7061634cc606886119ea28865ab853519462fcc34b908319dd38c63b483591c6137366e68a211b31322e6658cf319162c7c4f38abb1ef60e3c8238cad1e1631d415b8bd71a663664606886116f62e5c67a8e93197e3804845897b09b23972645c13f1ef60e3c6488c970ada33b476f8c9f1d86393a749c9e71576151456a8f7b071e324464b856d19da1f7477d8c35123e3e5c68281890ed23a4c7a34c3592f6136472e4cf39ef60e3c6488c970ada33b44148eb31f66327c7618e4ea1232d8c5924ccb999635247864ccb963e279c4d49047195a175c67a8c45003e10d456a8abb1ef60e3c6488c970ada33b46408ec5152a393c78d8e511ea23b0c6708c771c0232fc4ac87dd16ae19ac348853519962f8453e907f16760b242388d411e16415463a8c4706164242665cb1f1d8631dc4f389a9208e32b42eb8cf5188a2fec7bd838f192226d46e18dbf20fe14b43798b3b1996311c1648d411361412e7bd838f1922325c2b68ced18ee327c83f8c551fea351a786cbed1ef60e3c6488c971c9e3d447618f0d1a41352658f89e71352411c65685d719ea311421a8ad515763dec1c78c91192e15b46768a991a922eac8258e4f0c3e3b0c7598d47193d352653e8f7b071e2c543358b57197e38046708f5096af2f643ee8f0694fb3dec1c78c91192e15b46768c8114f9412e7bd838f1922325c2b68ced19022eac7278f1b119a3b0c64f904b10de2db45a44a359ef60e3c6488c970ada33b46408a7f1e352eae7bd838f1922325c2b68bc120ad29fe58f89e7135231147bd838f1922325c2b68ced19023a644cf8be10dba1d1482a8a8c9a6f34dc58f8f7b071e324464b856d19da32048238cad086a32fc5ec87dd1e1631d456c8f070cd626d453ec6dd0e8a3d9a785cb9503363c2a53dcb9506723c2a794cf7b071e32445e48bcb195f41fc7634b4389c22d0c8238b1f19663e925a1d047163e2d0a81fccaf207d349e6938f289e7f349c79f507f9a4e41fa665cd271995392e6938e4a9b67349c6d94d1d9a4e3472624cd27189135166938d44a043349c8104f979a4e3e5a7c8cd271f2131c6638903e9d3b349c74e4cf599ea40fa64bcd27192d383e6938e0e9d53349c7544e059a4e381263acc75207d2e766938b9c9acf349c6b34e439a4e390a670cd2719c134fe6938d3e939b273481f4b2f98ee3bfc7364cd399a62d4a7c3cadd1e0d34de58f89e71a6e26a2589c9fb1a653e9e5d280f11f4d25be291896e9687192c7d24e33a08e2c7c3cc8fa499fb1d4c757813913ce31ec5c58d331b9a2e4c15b8cfc9e1b349c7bd838f1922325c2b68ced193e3c344b74e939d2638ca53ac8971a1128ce6938f7b071e324464b856d1706415e82b8e4ea0cf2b742e19066957f39946d788cd130541c658f89e720e226a2786cd271ef60e3c6488c970ada33b463b8c9f1886148c65b8ce092df3fd45c48ede9547089c5514c9b98ee3da677f8f689c932ea47244cb395b62f4c6594a55a08e2c7c4988fa49c9319ac6288a5114aa39226edcadb17b632725a9cd271ef60e3c6488c970ada33b46408ec51ece394477f4e859a4e3a12736cec31ed23084701503b876e2ce2829c30b1f493dc64e88ff51ee131361448fc6983b349c60e8c4d2076414a742ca5d14b63a12502cd2714c6298474250718d6641c24bacb1f13ce26a40468a36a0df1aac3888c66a09f29346368a3a98df1e646938f7b071e324464b856d19da320478d8d271ef60e3c64884d9196e33846374f5f96462f4c7654f7ba08e3dea6dccb5f044636e27bdcb1f18f6426a807ca9d0dba3bba753cec31c9d3bbe6938aed15de1c345278eef1d523c5c7534ed58e8a1e1476a4d05993e3b0c6108d051c06403a78dcec51ca2393c78d8f7b1ebd386e59e8cd39ca2380a64cc989131e2ce25decd27050a2ef46df85751f2215527c6cd27190a2ba47c68db7213632642b64fa18aaa1a446968fa0977b292c1428c311b7e2ef42aa86911e0e34b45428b469bcf063422f83e91cd631dc50c8f8919023e346f38c9119a60e3a672c9e719c9379e693907e9f43349c7d085750886379c541904c9cd7117c1f48f689eab3d5481f4ce7983227946b54a8d9fae311a60cc65d141e284c60c8ae715da3462641cc831fad422e6938ce1203e422a7d2cfa5207d28465088a1b1a9b2c7c68089a8958325744ad8a130512088c70c4d05993e34147618a6314c230848294b399e42380c59c8cbd1dff298c5309052957b28445058ae9157a306a7bcc91f1e423dec7018f789c573bfc7154c659b5e34cc5c08bfb18c93fd66938145163e31ec823909b071e324464b856d19da3fd47278b1d1d853fd6693903f028a2c7c4f389a91fea286c6808c7b208e426c1c78c91192e15b46768c81158232b46a687530962209459d8d1f151a339c67a8e6b12c2386c8278be1085a41ba827d03f1a4e051458f8ac10962279c4d48ff51a9a1d4c59d8d1f18f6411c84d838f1922) (ReplayFast.packedGroup 6 0x332c56e89e71ef60e3c6488c970ada33b44d48c450eb610a47c385351b5a3ba45c58c8b167d3ba65088ccb15ba2c7c8238cad06c636dc34c8f0b18ea279c4d48c450eb62f5c2148f870a6a36b477e8c6f10523ad47598ee916ee284456e8b1f208e32b41b18db70d323c2c63a89e7135231143ad8bd708523e1c29a8dad1ef60e3c6488c970ada33b45b98b8d186a2de25bbcc331ef60e3c6488c970ada33b459f4c8b93aa3182619cc331b252de648f8d049b6f2c7c8238cad13ce26a46db83630bae218415b8d329b6f33d46228db716f22c7c5088add06c6279c4d4904708523ba46e68b7f191629f474c866b1e0e2f5c7d24c8b86c62de46e68b8d1b6e28447bd838f19222cbc83f8c8b1d8d3ba650884290eb62b747bd838f1922325c5fd84351dd229f46908f509dd33dec1c78b1f13ce26a46df84730d2233dc5ab8f07197e2ed47008e991a7d36de5bc8b1f06c6302c4f389a920262e2c15b8dae96f32c7c5088add06c6279c7bd838f1922325c2b69047195a26a45ba8b81172a31d415b8b7917f6175c1e68cf5188a1d6c2148cab1f0e3194410853514fa37ac6d68a791c3a3fd46db8a7d1ef60e3c6488c970ada33b46408ec507d2394478689d9188d36de6db89d51dd12de65ca82b7208e2c7c6568c7517022dec5bc8b7716ea301c5088ccb15ba0d8c60589e71ef60e3c6488c970ada33b44d48d33181a404c511886119ea10a477d8efd1f0e14d46378e711cda13fc11c87e1204a30d409f82f51b2627fc7588eed1c560bbc6ef4e6d923e281458e8e6c9ce31d6c7388c3505ea3642738cf7b071e324464b856d19da247c7cb8b2f140a1da477b8e6d1b0e0c2c64f877f0cb639c270ecf7b071e324464b8d211ea136b61858a95194531be5f58c6f1d91332e5088ccb1b5a270c50882b706c63dec1c78c91192e15b46768e1d163e279c4d49047195a175c67a8c4514222b547e482b718ea3dec1c78c91192e15b46768c811c9e3c6c76190831d2631dc510847b20fe3a5459d4e1d9c3a35245938f7b071e3244414847b1d663a546b78b3b195d2c9e749891f1a0a2cbc7fa8ee89b5b284415b854506c62c7c7bd838f1922325c2b68ced19023b146fe9047195a40946d68a111f920adc8238b1f195a31d47bd838f1922325c4f389a9123e2c9c74985d708f633d474a8c45167633cc5108fce99e738746794dad993230747008dad1bf238c45a68825027235bc59d8d05165e28dc2eb8d3719e9332e5938a3786c6284456a8fc90a8a0adc8128b1f1ef60e3c6488c970ada33b46408c991d8a37f46d68df9169a04e459d8b2f104a35bc6828975179e411c6568c7517ae2f1c54a8e49136a0e74699886114fa33d26d6ca1115aa0adc1b18f7b071e324464b856d19da25ec26c90831d2636b46828a3716e6279c55d8363164e3dec1c78c91192e15b46768c8119323b146fe9025073a20a42a282b7169a37e44bd84d916b93f3e6908f509f932c7c82389e91f49420e60e8e011ef60e3c21a8fc921053a4e5089047163e32b44f28c7517ae2b647499083163e279c4d49047195a3a4c2eb8cf51422279463a8c07188a282c1b18f7b071e324464b84b11f9e28847a88d2113a22e2c4e68cca9f9f3a4c50883631c3a3f3c4e78d491e193f3e7bd838f1922325c2b68ced193e3b0c7274e1d9ef60e3c6488c970ada33b45c68c9f1d86393a841d047163e32b42eb8cf5086a3dec1c78c1d1c0232fc3ee89e71922325c2b68ced190226a46228ef91df63e445028f669d2728448238b1f195a279463a8ad917ae13644bd8bcf06c63dec1c78c91192e15b46768cfd1b5a34cc606886119ea2c9c5978d0515322f1c7248a7d136928de58f89e715760d8c67e8b27165e2f1c54c8ae5135228dc7bd838f1922325c2b68ced1902326456a8bcf208e32b48128c7b1d263c2c63a8bd71c9226d45f090831d5e1c8c53e8cf5079e28946d188d10b963872841cb1f13ce2aec1b18cfd164e2cbc57289a9146e411c6568e931e1631d45eb8bcf15322f1c56a8e49136a0adc699886114fa33d25a6c76916992c9e4f38abb06c62c9c84183630d323c2c7e75083991637345ca8fce99172c7c8238b7f191627a47d24c8b952a2b541b18b1f13ce2aec8238cad18ea0adc5eb830b1a66322c51e88610cf633d42148f069e1728047854fcf964e0d8c8238b1f195a31d44f38abb19fa3dec1c78c91192e322c5108d211ea12c9e4f38f7b071e324464b856d19da2aec1b1891f12f613646d68c9f1d86393a6d6c9cf171a3b7c09f8eb31cba20a45bd8dcc9917247c26c8b1f13ce2aec15b9047195a26a46068c451a6633d441483cf1d6a3642665cb1f13ce2aec8238cad1352332c6458dad123e136415b8b27181a31146998cf510520f3c75a8d90964f2c7c4f38abb19fa411c6568b2718ea28847bd838f1922325c6908f509b5b2c7c6458a9519962b544f38abb179e3dec1c78c91192e15b46768c811d8a37f48238cad204a32647498f0b18ea151415b8bd71b5a411c58f8cad1996322c7498f0b18ea2f5c18589e71576395c72a8e5b183a380454a8ad515ca2f3c7bd838f13523f3c414847b1d6a350474a8b3b165e2f1c51b8e49210629fc65f8ff719e936b66fc876906b236b4738875300c20e7459d8d33165e21845e38cf51c9228d267ecc0b163e279c4d48b3b2026))) (q (ReplayFast.packedGroup 6 0x14740e18d7f1aa93c367bd838f19223c3282bcf7b071e324464b856d178a415a78ccf7b071e32442328f0d9e1a32dc8104d4b963e279c4d48d4b19462e8c6804f639ec6411c58f8cad1e3238dc67a8eb5123611c44e889e71ef60e3c6488c970ada33b464089a91e823d443f99043136233847dd8a33196e34bc2328b431a0204346954f63a08e2c7c6568f191c6e33d47bd838f1922325c2b68ced19023ad44b08ec5167a39447b14b2987d2311a71bcb1f13ce3dec1c78c91192e15b46768c811d6a258423889d11352409463d8e29189a3b8c770899916ea041c71b4f199d6a3c645f08f7b071e324464b856d19da32044b089f69f772c7c4f389a90962347c8098fba9e333dec1c78c91192e15b46768c81085a3d024d3cff5192a2c7c4f389a908e23e2c8099047195a279463a8bd3006e360c5c1901106ae3ad4299876d1ef60e3c6488c970ada33b464089a720863d024d3cf7b071e324464b856d19da30546aa89a71e3230245944eb588e23fd458f89e71ef60e3c6488c970ada33b46409047195a26a475a8c0d202638a467a8b231c4240441db8fa515a6325460a89c514c629844b14e21963e279c4d48eb52026411c6568e2919ea30344e88f7b071e324464b856d19da388458f89e713523ad48098cc11c52302c2c3847113a23fd45c48c0f17ca2c7c4f389a92026411c6568e2919ea0edc7118be51f42329a711cd0116462fa47bd838f1922325c2b68ced19023b147868f511f0a39446708c77188e32dc62a8a9b0de611945e28d4a981f2ccc76c8c0f1406169476e89b712fa26244e88b8f1ef60e3c6488c970ada33b46408ec51bfa40940c488f71bf227245af8e229c4338841db8c151d7234047d28f7b071e324464b856d19da305459189a112f1388658f89e71352404c5919047195a38a467a8c0d1336246c7bd838f1922325c2b68ced1c422dfc7138fa517a62b4c4d08da716a63d442328a2f146233844b19055196d388658f89e71352404c6608e291816161c2388b8f1666303c2d28a1d13ce25f47108f7b071e324464b856d19da320478d49a195a62c8c33c8c5913423dec1c78c91192e15b46768a95193e3b0c72749a18eb6328a713cf7b071e324464b856d19da320478d4e2196ce2d7c7108e2713062df2653c99b1ef60e3c6488c970ada33b46408f669d6b266c2388b1f13ce3dec1c78c91192e15b46768c81208e32b44d484b11f163fb467a8f5b1d6a329c55d8b5518263d9c75a89a1134626244e88b8f163e279c7bd838f1922325c2b68ced190226a42588a551a3e2e4c5158f151d2e2d9c78d4a559342268c7bd838f1922325c2b68f8518ee310c62a8ce11f422f1452a8e01021a0a445018f7b071e324464b856d19da32046e78da91a562e045ea846518a632fc78d8cb70342224475b4fa18522115c1db8be117d23dec1c78c91192e15b46768c811d8a3e1463b8c4319c23c347288cb7188e11940678fa11b813ad64d089a313362c7c4f389a909622dd45bf8b8b1712347c75a84b1163e279c4d48b8b1a3e2e245bf83b71d713ad66808c131406314c0d088911f0a0a447bd838f1922325c2b68ced190231dc64f8c4318aa2954670810d1d6a373c7b34eb59c023dec1c78c91192e15b46768c811b5234ac5ea8465197e3c6c75b8cb69b9f24745308a630cf2001c5ce8e7d02e6373a75bc3231419373e1b48dce9d73089c7bd838f1922325c2b68ced19022c8c56a89c514c629844b14f5b93a22c7c4f389a909623b8c7708f5b020e2aec6094fed93ce31ec46882231fd936de58f83630962279c4d48db71576304c50184d91d723adc75a897b1a1e3a3c1b184d91d6a2c4c4fd8d849627411c58f8cad09b22c4c67a89e7135236dc5aa8f7b1dd2007c4ac81eb09622aec6098a1f0b4a2ff41b18a0317262da463a8adb17f6350475a897b12ba0e3c8128c7b1e1631745ae8cef16e6356c1ce847b1cde3a546eb8e1c9e17411c58f8cad06c612c44f389a91b6e2aec6098a03172613645b48c751dd210d47bd838f197e2f6c03c8a1f0b4a2ff45898cf512ba409463d8f0b171636bc1ce8e6f133a31bc54d8f7b071e324464b856d19da320476282d1149a386c7bd838f1922325c2b68ced19023d9c1f48ba518fa28ea637cf7b071e324464b856d19da32047628e51188d3c2e8238b1f195a13645898cf513ce26a46db8b551ef63ba400f895903d60d8c2588abb1826280c5c98b6918ea2b6c5fd8eb51b0a2c7c4f389a91b6e2ff45aa8f7b071e15a470e8cee9d1f38046708f509a1f126468785691b0938763738b1f13ce26a4622875b1bd6155462c8e1d153237ca774c36309b23ad46c84b1389622c7c4f389a91b6e2aec6098b9314060d8c49685d7079e17f473082f50d322c4c6c34db786c62c7c8238cad1b6e20a475a8ee919ea175c1e78e8f1e1625d4597891f09b23642785d047163e32b47748cf5079e175c50883631b6e1a647858c7510523ad46658c6f09b23642637cbd715ba3dec1c78c91192e15b46768c811d8a37f4812891f211632647008df90ed2361c43f8c6f1fc632fa6d1c3b91d913a3e8238b1f195a3ba467a83cf1b6e3abc391847b1d2a3a3c7bd838f1922325c2b68ced1902368c144822315823de26d1cb8b10c2368c5168ee49dd328448238b1f195a0d8c6db86991e1631d45eb88291d66) (q (ReplayFast.packedGroup 6 0x337c72e4f85a08e2c7c6568cf51afe27444b089e71ef60e3c6488c970ada33b44d4902518f6398c4ce8f85181a404c59189631c4e40944b08d7f18f6398c8208f7b071e324464b856d19da25dc60a8b2319023b1470d90211c9e38047618c9f152a28f466c8679158e369c3428f4d203232fa4b1c9631e9a25bc59489f692c72c7c4f389a9202630342588963133a2c7c4f389a920262c8c6068f7b071e324464b856d19da32047628a191a023d9c7288c471f8e2ecc54d86f307d2292c5d18c31009a328a4b1cc1312c626744e88be91ef60e3c6488c970ada33b46408ec517ca3d9c7288b291e1a311c4758bbc9f0b40944b08d7f18f6398c3f99047163e32b467a89d113ce3dec1c78c91192e15b467689a9096237c48388b231f0a25ec6869079208210b477082c91a8231ac5f98c151e9a40846978e011a02304c7af8a031ec541e681289611afe31ec731899d16523dec6868f4d164641c44e88be9071e324464b856d19da320476290791796386c7868e51188e15d479a50799ef60e3c6488c970ada33b46408ec51f8e39446234ac79cb2396c7bd838f163e279c4d484b117aa2f4465f8c13141b003c5b18a0c96533dec1c78c91192e15b46768c811d8a3d9c7288b289e9b0e3c6488465196e40827e3d071163e411c54d86f3211e3e92686d02512c235fc63d8e6313a225bc6868fc71e9a2c8c8388b1f13ce3dec1c78c91192e15b467689a909623a5460a89631826280c5cd8f63197e1a146d3867919b22b1a7a6ce0120413f1e81289611afe31ec7318d0d13a225bc59190711ef60e3c6488c970ada33b47e38be113ed258e6698a31145e3dec1c78c91192e15b46768c15164641c456a89629a1b1fcc4e88977047210b46358d0d1dc13e167bd838f1922325c2b68ced19023c6a7afcb2320e2411c58f8da70cf23aac62c88211bde2c347d28ad31f323d7a67ecf7b071e324464b856d19da320478d49619ef60e3c6488c970ada33b4640898912c137c62588b1f13ce26a468f8df119fa2c7c8238cad19ea12c458f89e71352280c6099047195a280463a8bd708523e126f8cfbb05923a542588b1f13ce26a468f9047195a33d46bf8c7b1be23d3450887f30272399c74a8b1f208e32b467a907917ae151415b8e3f17fe26cc4f95079963e411c7d24f4d9576285c7a690791726401c4d381c31b6d269e8108f7b071e32447008cb7197e0e044758e331fea411c58f8cad13ca35bc63a89a715a62f6c44b8d50a00f1fcc4c38ff51ef60e3c6488c970ada33b46408ec51bfa409448f908b1bf20ab480387531d5e04e47338b8b1afe27445c783631b5e27d44fe83e503963c244dd8e65130215742d78de0a00f32dc8038987163e279c4d48c451ef60e3c6488c970ada33b46408ec51e4e0ae47428b3ca00f35bc6824df19f7612c458f89e71352347c8238cad19ea35fc72c8e5b17d2409463d8e63133637c45088ccb200e2a147fa8d6e950b2a145c08bd715fe31d4730897d16be0ce472e4e61923e39844a58e9116c23d6a542ca1108523e126f8cb1f13ce26a463d8abb142e16947a64d519a1235426f7cdef150a37c24d3c987163e279c4d48c451ef60e3c6488c970ada33b46408ec51a0a3c9c15c8e85167933f67fa8d6e93e715145088b1f13ce26a462289d10eb610a47c383030d2227cc6f58bfb19f93d6e2598bf51bed2e5656a8b1f13ce26a46228dad17293e1656a8b1f13ce26a46228f070a6a3e147ad8b95963e411c7d24f859ef60e3c6488c970ada33b464f8f84a00f2c7c5088ad51996279c4d48c451fea3dec1c78c91208e32b45fe86df200e2e045ca8f071df231d429a8d6f1eb63b1c6218ce11c0232dc65f8e33134d401e58f89e7135231145088ad517fa1b7c5f4899b199639845178a31200e247c5b389a51346041c3a98eaf0592350474a8139171635fc5c78f7b071e32445be8abf1306300c4668d9717f6370c58f904717ae3e926e1cf070d2214d47fc8c051c7e2ffc6e18deb08be23ac34b8cb7199e33bc68b8d44934f225c7654f5b8eb636b2803c99b1ef60e3c6248a6b200e3802730cad5163e279c4d48c451ef60e3c6488c1d1c0232dc65f8e3311d60e045ab8bd90a2e1a4429a8efb1b7e328c5028a9b1ba53eee2588b1f13ce26a468f8b8b1afe27448128c7b1f762cec77187f3142e398c5018b93134639827e3cd7f204a31ec7e38f5b1cc5334e7bd838f1922325c2b68ced19023b146694f639ef60e3c58f89e7135212c45c08bd517a232fc60983ef1cc13ad658f89e713520a441138d009aff35fc8388b23163e279c7bd838f1922325c2b68ced19023ad44b089d11fea2e3c4d4902518f612c47b189b71712269c08387f315763de470c8c1312f6280c4e488f71db9269e7b18b8917ca269c75a847113a22fa458f89e7208e32b44d48ed91f763b6c5f08e2919ea35cc8218f1920ae1d6c56b8f7b071e324464b856d19da32047628d4b153639446234d73a08e2c7c65689e7135238a467a8be117123fd47bd838f1922325c2b68ced19023c84633896f18ee310c62a8ce1178a32dc475846515ae352c54d8d73188d35fe58f89e71ef60e3c6488c970ada33b46408eb512c214cc48d847113a22e3c4d4902518f612c468f90131f762e2c59d8ee30fe62aec7bc89991c32304c5b3897b14062e4c51589c90bfa) (ReplayFast.packedGroup 6 0x3d42802cd9913f6364a63cca0318f141265d4815f07724122665c15f19452aee7f689e71ef60e3c6488abb199640140f18d3f196e39dc8278b1f13ce2aec6658f7b071e324480281e31a7e32dc73b89c71236300c7f69047195a3e344df8f3f12ea288279fcf3f188e41bc67a88eb172a419c29a49bf93ce2aec6658f7b071e324480281e31a7e32dc73b8fed1d8e335483f504f99aa2cba7c6c9e71576332c7bd838f192240140f18d3f196e300c7f685751f1a2c7c4f38abb19963dec1c78c91200a078c69f8cb7080e2a6c48f897b1cee2ea470089c7087a300c56a8bcf1fda25848238cad204a31ec258904f137e2f846f38cbf19ea2d8c43087e908c63fdc7b9841300ea355c7374f8d9d8e3e3483f4e77963e411c7d24f8d963e2a642038ef7057230b48268127016e3e324e3d00503c6300c58f89e71576332c56a8fed1ef60e3c6489047195a396c4e38cf51cee34fc7008cb71b662c7c4f38abb19963dec1c78c91200a078c69f8cb7208e33547d24db3965e41fc48f8ec71fee2a5451e8cbf0cf62f6453a8fa49cef2c7c4f38abb208e40140f18ccb1ef60e3c6488e77178e3b1c6218ce1196e33547d24e779fda3dec1c78c9120fe31dc7618e4e937f124454a8ad515ce2b9482389bf18ae0cac6318e77057236cc6bb82a9022a291a4dfca4120d1271e80281e31fda3dec1c78c91138e26fc7bd838f1922325c2b68ced178e327c7618e4e937f41fc63b8ec31c9d271e58f89e71352311480281e318062aec6658ad51ef60e3c6488d3f196e23ac7d58ef7057233dc53e50059ef60e3c6488fed200a325c6908f50a00b2c7c4ba89e71576401450082b70a8a411c6568c75138e270c4df8ccb1ef60e3c6488cd5051632dc670908b183a310c5108ec71ade130c412813f1d66399c4148021144e356c72e5005963e279c55d8ccb1ef60e3c6489047200a3c0c8458cb719aa3e92781cf03208e2c7c6568a7b18ea401466a89e71576332c7bd838f192232dc6708c4318ee3b0c7274ec99d92203a802cfed1ef60e3c6488c971a423d42781cfed1ef60e3c6488c97027e3c0c8028d211ea13c0e58f89e71576411c6568f0319ea246c09f8ccb1ade345a802cf7b071e324464b856d19da2eac5e38d472009345e7f68f7b071e324464b8d3f196e345c4ba8d211ea1345e7bd838f1922325c2b68ced19023b147288e331a7e380456a8fed1ef60e3c6488d17163e3dec1c78c91192e15b467690471c9e334c7618c9f14423e9268bd07f1f5631dc68b506f9fda2cbc48f897b1ef60e3c648907f18ee274c42c906f1b11345e203806b188e33bc8378d169a7f2c7c7f6904719c2307469f897520d93c0e58f8fed13ce26a48238c451e06338460e8d3f20da04fc4e78b8d1dbd41b68368a211f493c0e09f89e71576332c7f68f7b071e324464b8cb71e06408c6a38bab1a423d42781cb1f13ce2aec6658f7b071e324465b88eb1c6626a46228ad51e063eac77b82b919ee29f2811cbb5163e23ac4f389a9188a2b547f68f7b071e32448118f7b071e324464b856d19da2f1c64f8ec31c9d408e83f8ec7172a14d42148f069f573fb47bd838f19222cbc83f8ec7152a3eaa781c13f1add29f658f89e7135229f474c4a4b952e15d45d28a4b016e3c0c4a69022935b36344d68d9e98032a5c58a4fed9fda30048098d7f12c23dec1c78c91192e15b46768c81204a31ec4be8e9501361d4c75681391cce30047dd8c0b163e279c4d490131c5235fc72b8e5513a2411c656902518f61fcc1448b5520260a243f9899d013630047dd907116462c7c4f389a91c523dec1c78c91192e15b46768c8114223dcc2e58ad517f6362c6088bf30a8a38fc6048d2b0cf2138462c8c8919462a6c1d98a8c96ab2d5450b8a03173628ac5c08b9918ea3674213828313662fbc4de8ad31f76404c5f983cf10b23dd48388b231ef60e3c6488c970ada33b46408ec50a6a328c54d8e51188d26f66c689bd19fa13646ee49bd893226f41a589f90c9136766008fbb20e22c8c58f89e71352404c7148d8b1b3a2fcc1e78bfb1eea14d42708b351bdd25f6731897d0446397c5af8f1a9fdb2c7c4f389a9202638a46bf8961204a31ec6268fed1cc53dd65698fbb16463dec1c78d09196601e47ba4c019f7641c45918b1f13ce26a48098e29180235fc5f489611ef60e3c6488c970ada33b4640902518f612c45fe85fd0eea23446098a171cc62b545e88cab1912041c2e5899d189a0a2474684470a6a138409c82c917f6369c6958d41176633f4604897b1afa31ac6028ded15062a6c6d28ef315193eee58f89e71352404c7148d7f12c2409463d84b11a3e3eec74a8df11cc61fcc51485fd142e172c7134a29a0262c7c4f389a91c5212c468f89611f761fcc74a8d7f1452172c713c545056e38fa514cb1f13ce26a463d8abb1452285a6f8d0131afe3dec1c78c91192e15b46768c8112fa23441118e5f16be3c6a809c961163e279c4d490131be2389c6bf9047163e32b467a8f8519be3fd47bd838f1922325c2b68ced158e305464a9056958f38045638b5f16463ad44be8f7b071e324464b856d19da32047628da709c2258c72f83b71f8e39446234df199c23d42809d0131be1258e58f89e7135212c45fe85a51912304a66fcf7b071e324464b856d19da320478d868508ca25f47bd838f16be)))) (q (q (ReplayFast.packedGroup 6 0x3b1c6e683ef153a2b4c4558ab313ce1dec5fd8ce516a22ac484d8b17172e127c5fc8f7b065a42445b98b63123e3c6c6408ced0ada359c1b18d9918120f945ac8bc110a63b5c4a38e4918a235b45d68a531bb137367bd832d1566279c6728b511562426c58b8b971a0a373450f8f8919023d4478d8d2116c6359c1918fc29b9b3f947bd4e91997632441c78ab313ce2fec6728b511562426c58b8b9718fe335c7bd832d11e63e3c7ce8ad9182e2f7474889cb15322a54214875b1e0e1a446f48be11b9a3dec4798b8d1c9e2adc7614dcd9b9a2ccc8404e9195b22f5c5cb8bfb156633945a88ab121363dec196826d2066300c1858dcd16fe2dcc5c68b8b1c9e32147618ec51e36327c0078f891f863a445fe8b3d1df61b747f350919c9e3b0c52c8ab313ce33945a88ab121362c5c5cb8f7b04da3f0c6cd909117ea06844db8f7b04da2c924dbcd670ada33b464f8b8d136d38b66b78c84936f0cb44db81e31c5a36641f28f12a1232b4c455830b178e1d6c0078dad123e0ae46318cf71cfe3b3c4cf8ba09a0b2e2c01289ee9d8f2e5c7bd832d028a272c54c8a9507de3f9401290811d8e2e3469d89fd1b313b1e4b28f891ef609b47638d051886247c69090911acd42060f183631d8e359c840503395b21d6c783903295672acc7cfc9e519cd2d465a88b631f3d34665d28b3c9e0f2f5c2148f069cd727946734e3d9d8639ac71e4d6b844e0a447e9cce71566339455889e7140e426c7c78fd318fd339e4f38ce71ad626a47d28a0f14262ba45778d189e53192c67389e713523e945748aef13ca281c6b550119a3e23cc8084d1f9a3e3ca258fc3b91945347e68f8bc9163e2a647d58c5920e22c8c4f389a9208e001c67b8ed71dee3d9468050479a3e2f2458f8a991f5631648388b23208e279c4d48a7d1a02280c6d48bd31f4929f668f8bc914fa3a947d54a7d95323eac62c8d1f20e22c8c56b8ca29f573eac4e78b1f1a3e41c459189e71ef60e3c6488c970ada33b46409047195a26a4005867914fa3fb47bd838f1922325c74c867900162c7c68f90711646279c4d48a9d15322f2476b8ef71a022c3c5858da915ae057c5dd905d1bd93a666908f5094fb3ca454e8a99179229f476b8e9919ea2f8453b8b3118ee3bdc6808b0f1616214c6f78da915ae0ae45dd8e8712fe293c5268a8d20d6216480a8d889e533fb47bd838f1922325c6908f509f573dec1c78c91192e15b46768c811d8a3eac7288d1f1e523bdc597867b0af23222794cd1f1fda3ca458f90711646279c4d48d0115762fec2588b1f13ce26a4609814112c23dec1c78c91192e15b46768c81208e32b48128c7b1ea233847008cb70eb6184417c8cf5188e33bc2fe897713a63ff448d902d1b420a0c8448c411e352aee55d8679000e336462c8cf7165e2a647b28ed69f57347c8388b231f56336462c8b2f15322b5c6514fab9a3e3fb4794907116463eac58f89e71352002c56a8d011a3e3fb4794907116463dec1c78c91192e15b46768a991dae2c3c5988def193e0ae46318a3d19a53eae56b8faa95ab347c7f68f2920e22c8c56a8ef71f553a9654c8d1f15aa41c45918c591d4a37b45e88ae50af20be46448a4709c22b246d44f65961e3d92597cd1f1fda3ca45918f7b071e3244597907f1baa3b1a77bcb1f208e3e9468f8bd115aa2c8c77b853519120b9c6844ef79a3e2f4456a8a99153a2c8c8248ef694072c7c68f90711646411c5838fa515a637b255dcb1f1a3e41c459190471b4e2f4c7d24d1f9a3e33847a84d1f99a6247c2588b1f13ce26a468f8abb18262e4c5018f7b071e32448238cad1c7639647bd838f1922325c2b68ced188a327c7618e4e9c7733d42fe892d1c763a2c5f98db7028232da745ce5919a62c7c4f389a90962347c55d8d011fda3dec1c78c91192e15b46768e4f1d8631dc64f907f152a3a2c7e78975147a3364631800b05723b5c5878dee9cb3396409f84b1163e279c4d48d6f1a3d311658f89e7135231146698fed208e2a547458fcf147a318c15c8fa515a61d6c6d64fcf9ef60e3c6488c97178e3f3a745d047163e414a72cccd3123e12c458f89e71352347c55d8c131fda3dec1c78c91192e15b46768e591d16393c7a88ec319c2348464f8e01197e2a545e38a7b061628f46318eb294f7411c58f8fa49d6701e46ed4e8b89622c7c4f389a91a3e2aec6098cd3123e39647bd838f1d163acc5da84b1163e279c4d48d1f1576304c5018cd3123e078c53d9047195a31d463c8cf51ef60e3c6488bab153238cc7348cb719c23d425d5cfed1ef60e3c6488c971a423d42745ccbf1c0233847a84e699d6612c458f89e71352347c669891f1ade20947348e8b09862e344bd8961204a31ec26c8bab1c2e0f945b68b5f1aba36ac4d78e629c672b4c58f89e71352311471988eb14ea40ca759c4b1163e279c4d48d1f1576304c669891f03c635bc7598829104a411c6568b67172225ec5c68be51cb231e467a8c45172634044b08f7b071e409463d9021197e34fc4ce8e630b4a2d7c7128e6517c2260c5f383e51b322fec82584571a2a30bc4108fd8a097412c82d4d3f9ef60e3c6488c970ada33b46408d3f1ecd408670090209cb3396472d8a0c9a7f411c58f8cad0962279c4d48d1f1576304c4f58c7919ea34045d28d3f1532403a69fcfed1ef60e3c6488c971a42) (q (ReplayFast.packedGroup 6 0x311c6708eff193e34c46908127152e2c7483e8d6f1e7a32dc60184790aea2b5c50a904c9a632e244ea8c6098932b8c6248d311336259c559838f1922325c2b68ced19023b1478d8e511ea23d9c6238eff1a42298c5308a4d1526110c10f8a8b207e0b4483b8d030ce2253473a8c291c022b8c559838f19222b9c5768d4d20fa3d647bb8cb69a6333847a84c4995c6259c6248a9115c6266c4b38ab3071e324464b856d19da32047628ae715da353478d8e511ece41f46238cb708f234c2624cce11892407c6f18d4495c7259c559838f1922325c2b68ced19023b145738aed1a9a2b8c56f8fa718ee2c746218ce11c023c6c7288b3d1eb2311c5e68a4f197e34644518ae1193e2e9c778896715660e3c6488c970ada33b46408ec51ca2311c7d38b1d18ee310c6708e0115ce2bb46a68f1b1eb232fc5708c9f1526386c52c8f7f1a322cf47a088f30fe6274476c8967188e2a4c4518a4f15660e3c6488c970ada2b7c23c827b18fa40f451d8cd917c20fa46a98d1f0d362f0c0b9902909222a4c79289cb1da2311c83f8029085a04646c08f549db332dc5818b7313563b647e88a4114dd3bc6778907e95c32acc1c78c91192e15b46768c811d8a2cf44518d19149e3d046708ae715da35344798adf15c23a2465b8a4b04f634846e59059089e2f846e44d3195ae2e9c54e8127149a18846368b469f4f3b0c7274ef1816e2f1c7784a6f94de40fa76ccae715da35344798edb1db23f445f08fa7207d3ef632d85231dd9292e4b38ab3071e324464b856d19da32047628e511c362cf462388a31495259e559838f1922325c2b68ced1c9e3b0c58e8e4f1d863d44559838f1922325c2b68ced19023c6c5738aed1a9a1a6c4b38f41208a34847de8bc717822c6a7decfbd15660e3c6488c970ada33b46408ec512ce2cf47a08f1b12e62b9c5768d4d0d3634c481f80f11ea23fa45f089d3189e34646708adf15c233745438dc899bb113c6e58cdd029a08e465b496792ce2acc1c78c91192e15b46768c811e3625cc5738aed1a9a2d7c70a496793a63d446708e0115660e3c6488c970ada33b46408f1b12e6393c7de8ae715da353434d8ae117d6259c4a18c9b1ffa2c0c6c48f41197a33bc65b86ab076e12b481f8d2109fa0e040908c87197233a264dcab3071e324464b856d19da320478d8beb12e63ef47628ae715da353434d8adf15c2261c7f48b3d1a322f844518a4f1b92113c6e54fbd9f7a38046708f509f7b2acc1c78c91192e15b46768c811e362acc1c78fbd197d40765b1897320393ef65738aed1f7a3532545cae715da36e46a64e8995ce2bb46a681451e8d2a1e5718adf150e2a2c744501fa03e310c7018c9a94d70d8c19680d510fe2e5c21a9004a0772e2c4ec8fd9135640ea817ce85140a2a348178fd89ab3325c2b68b1a98272ba45778c17182533d667a8c71156232b27c3c2e71f0d41366ac904c9be7347c4798c7f162e2cec60b4aa39f3633945518f8e9837325c2b64ae595ca2bb460d4fdb9976325a5a8cad70c22328a7ccc8211f3126a65a889a8940f281c4d449e793ce3f6a7abc9e71ead3d767ae89a89e5f279c7974fd59faa26a27e8cfd11351285650a89a897bb279c5ee4c1b93ce306a675cceb1351304e60989a898ff279c63f4b1793ce2c5a748cbd115ba10a477c4fd9971627647714eef8b4a3f865c98fe09c5f1da41ac8e2e92ef293c7234e0b974e2a4470549a993ce19744d44d4d93ce35326c0c9771b013da603c8d089aa7404462a49ab9dc626ac76d4b459aa62d12613ced714ee2c52600c0b7180137166d38c271b8930867618c211c063da276ecbcd149a2b5c6368bde939f347c0a289cf1db92c6e63b8d1f028a33b458d4f31978a04346d44a4594c629845ce4a49949229147234ce593ca339c55889e715663cc46724f379532283a7f7c98d13263af459e4a0f8f32328a6e3cc91071e27946738dc7141e2f5c56c849b050a3bec54c86dd149e3fba507cdc70dba283c54e89eb13ca32441c78fd31f1e2a6479b8ba51ddd3cde648838f1e6e32ea6e3ca0f19220e3c6e38cbb1fb2126c648838f13ca339c56c8bd715ca2a745d489eb1d2210a47838efb0d22140429a8a991d0e057c6748371148e37ca7eccf371f1d38b67168ca09e6f264c4c68c0b156633945a884351ace3cdc7a04e07945e28c47034dc799220e3c4f28ce717523a445ed8dc71d2232441c783bd1fb1371e7e98ad909361f7477d8efd19b601e47a28dc717662a6467b8a9d1d0e2c54522874514d5283e648838f13ca339c55889e71d222acc5078a1921363f4c7fd8a5113ca28647e981eb1566279c6738ab1141e426c7fd8a9917f210d46b3856d19da32043ad8c251ece3b543a28c2e97f32fe44f28a191fa607ac1f78ec71566339c5588f7b15322b4c4f38a0f21363fec5c98b9118162a74196909116c6247c78d8c8119da15b46b383631b3230241f28b591782214c76b894718a232c452b8a531b75294665d8fd983d627947ec8ce69b8f295c5288dc69fb32a645698a9d17521d6c27e8c2519d215542398691072e33fc67b8c29148a3b547a28a511cf130be61788211fb130963868a4f18493b1e4f28ce7153228647e98b9118162dcc8484e9199220e3c5598ce517f61dec21b8229093e32ec5a889e519ce279c558909b162e3a445c88a191fa6) (ReplayFast.packedGroup 6 0x148c7758eed13962dfc8478bfb20e93ffe4bd8e4f1ca23b0c6238fff193d40fe342846517f62f4c3ad8ad70ef22c2c80f8679000e13840d18eab207e31647658e811e0e39ec41089cb15362a6454a8ff917d61b9c58682e71bd22f84522891f1c023d6448f4e019c0232ec64b8cb70ada15a482a81d71b0e33b471e8523193d29165228f911ba52fde1f78bf6961712e452c4bf18d661c6c7e94c4da03e264c84d8f2f18993bd677a89e914b13bd656b8ef519ce2ae45d48bd309722fc454e8a9916ca36a2644c3d715ae328c6f6857911b232247264da99b5241cc6844da997922a6456b866b0a0214d42708ed7202e37b46d48b0b148d2e7625c8cb30a6a2e725f8cf9b17e23e6c48f8e1f10b225cc7888c811e812fc68328f889deb3e6c42c891f19ca35bc7cd89731e22387c77a8c0d0eee21844968bf11a06325c66b89e113ba30645108d6719f62b7465d4ef5923e25cc7cd8f111c3e33947ec8ef51f1232047a04add992a407c56b814104f62b7454a8e751f4e203a56ecc851e8133ee5b18b971b35288651084d9123d28861b18d9094eb2f6c53a4ef5923e3f6477a89731e22387c6b78a21190a3d0264ac79914b12d9680f8a7302ca0234503909a9443407c52c8dd795320c2c56990350cf633646318dd700160ae476b8ded161e28847264ef59c3e25cc7888ef5178e2f045b28f4116b232546424ef59f1232047a04bf18ada33b4640891f1c3e3d025b2cc811c3e3d0270ac30b14b1375e0b2808d1c993c463888f109f3f00a47cf4b5f99ce2efc6724f7f923e12446b3856d19da3204762895d1efd3d4648f84911ace15b46768c811ea22d7c2488d670ada33b46eb891f12f62d9470a4dd79c9e2c747614b5f9a4225ec48f8ec512ba38545b98b5f1efe375c7a04b65978e2a4448f84911ace15b465b8c91071e33b46408ec5203e25745b28b6316be32ec7bf8b3d17e23d0452788a317c21c4477a8cfb1f3639ec24d8adc973b2b5c0a08f291945338e48f806319c62e7268fcce5189200945724df39d8a394281dcf891f162d62698d0511a613ef68288fbca03b40747bd4a6b94d63dea4b3c967207540be4b3902e989331246f94c33a0a22acc61949ad9a9a26b2576d0511c5926ae4b389aa9c5f38bc7bd502ba0563dea645d05119153f867f08f7a9ddf3bbc7bd5005942a2acc8024f8b92ce3e2a780cf011ef53cf68288f3c956f259c55b4b3b92ce2cea626c967189936e66dc8f7a93cf31244f34fe59fca3dea7fbcaed1fed312e6258f7aa01b40347bd4f5798923d5a7ffcfff1ef5375e4b38d1f1bad40e681c8f7a94e731245394e4b9892392a6c1c9671b0532568288c949e8f41447a34fa99f523dea68ecc491a39419668f9064a08b347c82249b19a3e26c282acd1f20a93cbe6248f2e9f6741447d94b0396063dea7d7c9671f5d3f764b38fdc9f2b3e547bd4f119a3e3c42751cea31ef52f766248bdc937326e4568813b04e2257a70ace151ef53d667ac8f7a9c0333347004cbf997e3802599c967166538466248e109cf7312473d4e4d98923932707cc491c1d3aa66248ea89adf41446b74d5f9abe3dea791cf23169132de65b8ce098ff312463f4f439a9a3d0a71cce391ef52c5e6248b1698c3414463049ef942a27ba595c967165534ee8288d3a97ef2bb45fb4a259a9a28926fbcaed1bed287e8288eec9dc7259c7714ee192ce3b8276fd0511dbd3b6e4b38eda95cf2b9c24c4d33942a34ca6cfcd4d1b3d366e5768d9a9ae32bb46b84d99942a36626cacab31b29364e5598d929b232acc6c84d8f9566363a6c6cd4d1b19361e5598d869b0b2acc6c24d3d95da325c6b38cbb1a7a2d8c1918f8f143e2fda56ccad914b1265e57c899694b327946734ef198923dec6058df315ca00947774b4797c22d1a839cf0520e52b860148d79147a0b0c5da8d089f4f30dc6618d79892235e267ccaed16ea2dcc67c4adf8c9632ca830d0391ef538067008ce098db004c61b8ba715ae414c8308c6c99c333847a84d039892304c6818cac9bc731245398ca29ceb36b47d24ceb98922c5c6758c49162e286473a8fd499d733ac5748cac9a8b2ea456b8bcf17ae351454a830b1df63a1c4818377210d35168288ca11e8e321277dcbd7193a0b9c77d4af9931a264c7904a138f32284c80f909b18922f747cd89e719ca31fc60c8c0d15a6407c6a18f8f15ca2be460b8c9d056e2e4c2e18d66972728542eb83631a65341650a8b931a0935e662b8a431af1317e54a830b15b62e9c15c853518c63b3c5d78bb51d0e240c6844daf942a34cc6d78bfb1702317a633cb1d18cd407e5588ae29c3f3dec4b988d116be387a7ecc967092a3f627bbc9e51fa52f666248b1717b22f6c7ea8c751ceb2bbc6564977979a3c1456b8976a0fb41f47bd4d03951631fa81fc67918b2418a545cae5182d278e57389e29843247c6108ced193d28561968f7a9a9b22347bd4aed84da3dea573c40f1ef52ace06a8f7a92cf23cc7bd4f238c263dea828c1451ef5347e34d8f7a936b26d453b8ed69ef73dec1c78c91192e15b46768d1f1c9e2c747614add8766293c58a8add20a219aa56ecadd149e0ecc7914bf19a3e1a6c5f88f4095c72794673499f9216267a624cc4915c6266c4b38ab3071e324464b856d19da32047628ae715da35340a28e4f1e3639447a88f671d86))) (q (q (ReplayFast.packedGroup 6 0x2ecc5fd8d8d135a088c6508f4097672f546d38d2b17661fdc6624ecb8a6a01e46844f8393c6392c5858fb92136261c6448f611f123cbc7cd8f0714323ddc7c18bd3161a14d464980791a112c367258bd31616357c7dc8c891ff22c3458390631f6634ac33c8eab1f323b2a649c98719da15b464b8cbb1c9628647c18bd31eee32247b08f891616357c64882b9101e324c7988b5917062fb45fd81771a561fdc5964bed930e33b42b68a1919122fb469e8f971f7a321478d4f079f36278c7258f8f17a2335c6818b0b1abe3ee44c38c891ec23e247c1875b1e0e10a4819869109c2272c7d98dbf1b4e2f845bf8b329c97335c4c38c891ec23e246728e4b19ca40344c38c891ec23e245c58e6b1abe335c676856d192e32445e08cbb17263e6c5ab8a191dde3f846828fd317fa2fec00f8b2d03d61d6c6f58aed0d223b146148d1896af335c6728b931f3639ac4c38ced0ada325c6448f611f122e2c5e08cbb17b60d8c6af8fb91a063e3c15b8b570fba34cc3488efd19162fec3ad8deb19b632146328a791e8a29b47b34c65942a3192725c17b1c952e4e80f8d431725357e66b909b203e30344f38bdd19ca3e6c6a18b939a060adc5c949e3974232244bd84d913c6357c6428f489743261c6448f611f123c746988c84991329644c38ced0ada325c5f689e9191233945d08bf3079e3e6c7c98e1515a636b415c8c6319ee39fc4cf8f89171629ac5578cba974332246728363130e33b42b68c971c2a2a545d08a9d16ca298c80b8d951b220ae43b484d91f2d2e866448ce513d238544c38ced0ada325c7c48b8b14d632ec5d083630bae10e46ca89fb1a652e867cd8f93155d267e54a8bc7133e40d45d08ece9f27211c4558fd2955f2a54764cad317b601e476490629913261c6448f8912622f4c5e589e9155e2a545f88fa91f263dac58f8c5b1d0628145fd8be3207e3e6c1e78f4321363cbc4f88713135a363475e82231c3527c66c889f11b1d3ea65e98c63163d261e4c38c811e35261e52c8ea7130e3ea464f8a951c2a32044f48bd317e22c7c6318f6b1c9d3ea663b84d91912312c7d48ce716e634c42918bd318c2259450f8c3313962fc418a8bfb18aa2f1462d49879d4e33944c38c811322393a4c3cc9f1ade2c72727cec51c36394472789871dfe32f24c8cea7190226446c98f9b1cd63b147a4909b1ca24134623907d1e8226c44e98b1ca09b41341f4845f1ecd364e26c8ce506c6175c1e78d909323320478d498b931626447bc4d959b2a10746c94e499b062d625e0cb97086a27ba68ccd191e8937665848dd89c1328bc5188e089837306c7624b7b93a22c72770c1071dc1306e60d8c809907320c6234c5b96162b5c62d8da7077213846848a5898ef31dc7534c1b983633b25a2ccbb196d38e652686111475368e56d8da2a09b087c5498bdd0de62b4c70a904c9b0f0f3c6c34b999fee32ea500ca01173217f471c4ec395b62b2e2e18ae09c9700946814a8f97522b6c547509ba03e426a644cf611c2a2d945f6901f191236a452c4c89978e2a6456b8c8915ae2f1c5d38a99153a0ae429a8c631cfe3a1c7258ecf149a2e82644cc891bda19ec5658c3c9ec33d8467283631d862d1464f8ced0ada325c5318c8516f63c7466b8dfb143a2d645e089e51ec233941b18ec3168a327c676856d192e298c6738b6515322a747248ac517ae334480b4e49968a3b0c6fd89e506c6327c676856d192e298c6738ad3203e32145bd8f1d213631fc48f8b6515322a747248ed710a63f4c60b82b70a8a34cc71788611f2e32347cd4a1d970e0f9401b8d331b3228745b78f231a0533467e982b910a6334280bcad31752405c6518b210772057c2b48ddb15663d3a6edce871bb632ea7b0c9e51ec12dee5bd8b7316052dee5bd89e914b12dee7618b45193e33b42b68c971ec233945318b7a9ec3339c55c8b65161636a27c3cf871a1136a65e98ad317522a6454e8da8a00b2ea454e853520e634225bdc4d906c62c0c5bd900494c732445f68a62968b2d9454c8bed168a33b42b68c9719223d846258ce70a4613645818b73143e30cc18a89ff17f62d646c28bc117e60f3c8478f9b19ca371c00f8b2c9ec33d845c68ce516162dd45b28a99153a2b5c7808ce715722ea45e98da89ec3247c5a28b651532148c7de8f6119c6002c76f8a1f13ae0c545ac8bc1162a3b5c5d88a771d8a32647eb8dfd18022a3258fcad305722c7c64e4b459d86148c79e8b1c94c7007c2eb8b2d1b8e3e6a546ca8d14c629845a24a8d951a297452d8b449c97392c81a4ec39d86393a6c3c3630bae3a8c6c38d0313f621846994fb3a07e11947d9903f1ef632046508c8516b2130c5c289ce9ef72a6c342846517f61de47628f7b1d8a2a6c3428bfb17a62b5c585901f1d962fac7a4909b1a8a2b945fb8cbb192e15b47ff4d4595362f4c5858ad71d962fac342846513d21d6c3bc8fd31a8a3d6465d4f7b9d223dec65d800f17ee3d247c74f7b992e32dc2b684d91ffd3ece78d8c81194232146768b59170a3ecc610cd670ad93ffe6768ffe97ef2d8c5fb503fa07e1a1423289e917a61d6c56b877916163cc47e990331d222a6c54c8a951d962fac6a28cbb1eb2338c78d8c81194232147b88f88a03b40746944f7197123dc26a2cc97196e15b46a28ced1d8a3ffc6718c211ef61da406a81450cb6) (ReplayFast.packedGroup 6 0x2ebc51e8ecf0c42359c2b68ced1902393a76bca9316ca318c15c8e1516a136b66d38bd314b12bee52686111d0e2bea5ebcbd713d229625ebca9116ca2a745d38ce715b62f5c0058c5919fe057c6d64bd79522339c5b28a9d17ae2d945e38a911dae2c5453b8ba714e2339c56d8ab91fa6214c587830b18712f5e5eb8adb174e0c2c58f8f871d0e14d46654c399bda0ae462c8c631d06381c61c4a7199ce2b6c5b28a9d14b6293c7438cff0572002c76b8b1514e229b477c8fd310a62c3c5b58e0d158a37b25b1c9dd13c22d8c0078df69c9339247c44ef997ae3be2842cbd315b6170c23290849f53339c5b28fa919ce2b4c77f8b651d660c2c6734eb3952a3acc21c8ec91f353ace54a8b8b16ca3b8c5f08eb31d9230b47cd8e391fb23b046234fa999ca24c454a8fa91ed52b4e673830b152a339c56989e31732318c7b58ce515962a5448f8b6513c6003c7fb8f511f36317c8314acb997632dc0a08aca9dff31dc6738c4313c63bfc5bd8c7715a62d946d685350572272c7bc830b0b862e7453a906715c234246728e85140a2ed4767862119063fbc7c78fe5004a3e246408e4e990732ec64b907f0ada27646414b7b9ace34844e88ea713c6359c2b68ced16393bfe67389cb15a60c2c77f8b7b0a6a203c5d48fad02be2d7c6d14b7b98ee3a9c5b28c4313c63c9c6b3856d1a4233b45bd4eff99ce3bee15c8ad306162d9477d875b163e3acc7938f9b17a6339477f8ea31f1d3de6569830b175219ec63182b91b5a3c1458f815f16bf2edc7234b99923e339c5698b65057236b418589e30eb63acc79383b91f3632dc5cc8b5e92bb310c63b4989931232441c789e3184225724c4c95d192e15b24aec98f19da32024c7c98f12ba26247bc495b92b615b46938c91071e278c6b3495b92b633b46404d279a4e35924adc95b13152d966068b651eba3e6c4f389e113ba2be45f889e915c52be66728af913ce3d747cd8b65181a278c60c8ced1f1215b45c58fd91ace414481d89d11dc62f847a48aed0282264c4c68a951c3640a47bf8f331e56311a57cceff15f227a452c4af999ce2be465d8b970fd2366c5b989ee95f331dc7538ad3192a264c4c68c9720fe15b45c58fd919da05042e18c81132e2be46238a9b0aea293469d8c67193e27447d38ee300262d1a69dcb8b13aa078c69d89fd1b5d3bfe4ee89e113c632dc6b38cbb0ada1fa467d8ced19023c7270dcf2b1c363bfc75e50519942278c60c8ced0ada359c64a8c971eba3e6c6068b651f123f644f38af9188e2a6c5268a5915ae2ea45ed8eb320a22f3c7435051a0a2353456b87990b86342429a81411af6030c648838f13d2407c6068fd311562c0438d8f9b1aee339454d8a951a8638b47c7898d13262ce47908f0f188e21644ef4c199d4e2c7475389e719022be44cb8c191eba278c77a8c471ade327c7bf8a071c2a2e9c54d89e7132e2f3c56c8611149a41a467f8a410886315c70389770cf5281e5038b011c2a2a6c80f8ad70c2229346bb8c6d05722f7c6318a4118ad279e7538cd7203e426c4f38ce51eba3e6c6a18d0316ca30345ee8c9917162adc753909b203e279c6728f5d1f36350c5728c9918922c74676856d181a3f645b28cd71a062f747c789e31ace050464a8a12956f2adc4ea8faf1356088c7a04c99a136279c6728cd7203e3d747cd8d431a063e3c52c8c771d4e2d947c48bdd163a35bc64f8a9513c6310c6908d670282325456c90670b8619ec5708e4e9427278c6b38ec51bfa2b645e78ba7152a29648338a130b8619ec7438ae1149a32625eecc8119422cec7c44c9999322a327aecf5d17ba426a4f1c9e3079e3e6c6448f5d1abd32266448ba1161633947258aed1e912e865d0898719da15b464b89e303ae2c841e78f9b17e637bc56b853517423da47354def9bde1b9c52c89e915a62f6c03c84fd210e3f4a7b4cbdb1ed12e864f183cf1f36261c676856d192e32ec5d08d5f1c9635c450d8f77141631647484a0b930e33b42b68c9719762e846b88a0b1816286c7bb8fb3130e33b42b68c9719762f845d08e4b1616357c7dc89e3079e3e6c5f98c891ec23e2450d8faf1eee32146df8ec51536407478d4dbf994631647484fb39c962c2c6af8fb913c60f3c7cd8bf31912328c52c84291f6636fa6b8c98719da15b464b8cbb1742426c63f8d711c962c2c6af8fb919ae278c0eb8b21079e3e6c6818c1719261b9c7fc4d719d4e261c676856d192e32ec5d08e4b1616357c7dc8cd713c60f3c7cd8bf319123d847c48fe51f1e35c46818e9117c231647d78ca31bf6272c7704d71930e33b42b68c9719763f944f183cf1f362fcc6448fb91abe392c7c78b0b181610a47488dbf18b2328c7d98a589743278c20e89e113ba2e846b8897b16c640aa605ce4b18163e3c7dc89e3079e3e6c34884291545278e4c38c891ec23e24676856d192e278c66b8f831e62340c7838cf913c6392c7988f8f17a22c2c6af8fb90b9e3be47d18a5899f332ec43f850508c633e46b88a251b3e26b44c28223145a03b476d8bf51386270426f8ae712e22662798cf8313c6392c5858d5f130e32247b08ced0ada325c50c8fe51eee32ec7988a5913c6392c4c38ced0ada325c7c18fe519762f5450c8f7716163ee47658b0c9e633e6c50085fd19ce3cc47d186789e632f547c48f31207601e47d182771002)) (q (ReplayFast.packedGroup 6 0x32047628e509837325c2b68ced1639375e6eb8e4e9923324460d4c77992241fc63b49e393c632fa64bcc91192d327e64f8ea6996f324465b4c5598aa31da58ecb1d1d4d3f566488ea7192e15b46768c9e95d32ba45778fd49c9f324464b856d1c9e33b46404dd7992228bc518891f1bae300c52c8f571c0e32447538a591eae2f9464b856d15be049c54b800b169e163c6768d5916392b7e6eb8a591eae2b7c6488c970ada33b46408ec5162e33ac48f8f5713ca148c63a8cb715b62a640a08cd51e6e3f5415c8e1f19ee3b5467a4e079c0e39e462c8f1717522f247048eab1b4e247a5d4cceb1752312c5048cb69753300c54e8c7517522b6c54c8ca302be31ca6d3c9e31922300c7ac8cbf17aa369c29f8523196d2a5e54b8d2d1c71332e6488ea7192e15b46654abd98fe2bbc55e8c1695bf32445e48c0313d6148c65b8adf1532309a70fcb3d1ca2387c6234adf801619ac56f8a9918b23aa45678acd1bd929666eb8c0314b22a445e38a3d19b23d5c4da4dd799223a9c64b856d19963cf46eb4ccb99da2c726ebcdd714b126d60058e07178e2a444da4dd79eae2794631cbc715222a746318ceb18ea2ac46eb4c63974e2b5c0e78a3d0cf6318c7828e470572332a52ccc911d4e325c2b68ced193d3e7e5e38dd6992332444f1c38f1d4e278c7cf8a591ace15b46768efb193d296664a8a589df73a9c77d8ce51ade2c7264acea7192a050456b8efb16ca339478d8ea713d2050456b8efb16ca33947cf8b7f17162e1c5c68c9f1f122d6454c8cd519a23cda78dcf1b1ade078c6308a1f1396196c50782b90a6a3e5c7b48f591976325c2b68ced16393c6e75385c31e3632540a08ad716ca3e7c64f8c8519da15b464b8a9b1f3e32142e18f1b192a05044078cc3147e393a54dcca31e6e2a6c7c48dfb1bfa247c51f82c3165a3bec6728b9716c6426c66b8c491a3e3f947ce4dfd9d8a37f44c78efb19ca265c546909b1a3e259a78dcea7192a050456b8efb16ca33947cf8a591e363e6c5fd8b8b171a327c7c48a9919aa3cdc8028dfb17b63a9c6b78ea3193e32147c78ced1e3a15b47fb8fda97f73a9c78d8f9b14b22fec64a814115ae3bec5b28ce51f3e27bc52c85c3192a050456b8efb16ca33940f18d991702342429a8ca313963b7a6cccefb19ca078c5fd8d9913fa287a4f7cc9f190a33b42b68c9713de3a9c7cf8c9f190a3c6c7cd8a590b8632540a08ad71df62d946728b811a1214d479b8f891bf631345958f4093df27bc21c892d18863e244f089dd1e3a3cdc67d8535165b3da465d4f1b9d4e3bec6728f9f1e363a9c1c0849f14b227a42e18ba917f632540a08ad71df62d946728f9f192232ec5968b97135202cc84d8d0713de36640f18c9f190a310c50c80251fa63e2454c8de3057214d467b8d09176a3b545388f669e37325c2b68ced193e35bc58e4c4399ae3bec6728f8f1a0633540bd8f889a0f3a9c56b8efb16ca33947cf8b7f17162e1c5c68c9f190a393c7c48b591532378c68382b918b2163c67b8e07162b1b7458a4efb94b231dc4f18efb18863c6c6908d6716ca2e7454d8ea71df63c6c7c48b1d19023b147948e4f1dea34a278dcf1b19ce2ae45b28b0b1b513c6e4f48a5894132b5c0a08a089e533ca44f48a589e5331dc4f18f291ace3bec6218d2116ca3c6c6738bc90eb62a648474f299d4e3bec7cf8f291ad627a452c4d6b99ce35ac8428bc9178a3e244b28b1b16393c6e4f184651ace15b46768c811e36278c7ac8b449a0f2b5c54c875b1a0d3bee7538f9f13c63bec797901f08ca2d144ad89891ace15b46768c81193e3b146fe8f70a03f31dc79789d1203e3bec3ad8b0b15ae2d944f18a5917a63a447538ad71f3e278c7a98d670ada33b464f8b8918c13a462aa86791d2236b46958e11178a2c245838dc11ff22f8429a90111966308462a4f719ee23d646fc4f2f9a623cba5a2c68508ca2d12797cea71f3e37ea77dcefb1f3e32145c489d518c13bee7cd8efb1e5e3d2484d4efb9c9e3e6c77d8ea71f362d947cf89e31326313458c8cd71f5e340c7ca8a0116ea339c7718fdd13962f5a77dc91f1b723d025ebcb9d18413ebe7538f9f1f5e37ea663ccc71c113e7e63b89e31f3e359c5eb8c431a423bec7788a951c2a2d9476b90630a6a2e9c4bb82b918c6278c7cf8d670ada33b46408f6b140a3d9a778cef11f5227a452c4ef198ee2f5c62189e31f3e359c6908ce5171627442b68ced1902265c84d8d1f1de226ac59c4efb9d4e278c7cf8d670ada33b458e4f9f9f3e3bec5b28ed7104e3e7c5eb8ba7203e3b0c56b8a9520c60ae429a8c591cfa3a047418a051d0a15544f28ab919ce170c6849033176a2edc5d68e4d187a2bec7438a4917c6374c1bb8e431bd22c445298dd89d872a5476b88271d86296276bcc771d4e3e6c5eb8ba71886278c5b28e151dae2b5c54a8d79152a385476b8b6517ae2e9c4f18ced1f1215b46b38f27057214d463189771d9e32847249029140a41946898c469af3320458e8efb1af231dc7628dfd131e2a544f18d831d9e359c2b68c55178628f48328a8c9af334846b38f27028214d44078cc31c9e28f46bc8baf20e53bee54a8ad716ca318c15c8ca31df62962767cecf16ca3c9c15c8a9517ae407c6568f2f13ca339c7d48b9d205e3392767cf4919ad3b5e76b8a9316ca2e9c4f18ad715f6) (ReplayFast.packedGroup 5 0x2e247278c611c9e275452e4b899c9e2e2452e4e4f9c9e325c2b68c1b19da327a60dcc1b14ba325c2b68ced163a320410f8a93174e293c76e89770c2229044a6867b14763b4c5f08bc320223152640c91f192e15b46768c81163a266c52e8c970ada2a247288f41208a311a52ece4f14ba31dc65b8bc9123e306c4f28ccb1eb23cf46b789e318062f646758ba5114609ec63a8fa3207932de65b8f4719952f2648f8c1b1792332c7ac8f3d13c63d5c6018dc49eaf35bc7ab4dc591462e9413d853f17aa371252ecc1b14ba296c4f58c9712ba3e9465b8c7718362f3452789eb13ca3f545d38a9118c62f1c55e8f9f1c1e2b5c7434fd5992e15b46768c9e92bb25747ea8e851c0a3a7469089b918362f345278a91151e382c5668e0e978f306c5e38a91174e247c26c89e512ee19ec3359035061631d46c38a73162a33d27d2cc1b179a325c2b689eb19da31dc64f8a91174e293c7d28abd15b6383c56b8e869f4b306c5e68a4f174e2a447d2901b0cf6143c81a4fa59f3e3e9256dcc1b179a293c5d38a9115b600a481a867b1e0a391a631cf5718c5266e4cd8c1a94b7296c60d4bcd979a306a52eca5d1837306c8308d6f13ca41f459d8c9118352cee64b856d19da327a648ce4f1922418459d8a4d13a230340128a8b1826340c63a905318bd274610f8a9313a241845c58c970ada3e2c7718c5517c22f0c0b98c231da6110c6634c919c9e325c2b6891f19da32446408df2a0fb279483e4a73921629cc67a4a8b951631fa83ecc1b1c9e31dc48f9061192e15b46768c9f20fa32b45488d1d159e2b340a0850f1aee30fc81a4d1d978e2a4468e8e10995b32dc26c8cad15622af463a8d87121633d283ecc9120fa26d466c8a91206a300c65a8ba7153a418464b856d1bae12440148f2520522b3463a8a4318aa33fc50e815f120636d283eccb720fa247a656cf9f195938460b2808d1c2132b663a8a731959375e5e38d1d136941868308c971bae25746988d20a0c3393c8308c0d1bae325c2b68a2f146227a46768c771d8a2a4c10f8b1d1f1631545e181731da619ec61b8e450026110c5ef4ec59d8a247a6f9cdf3188e40e459e49e9992e15b46768c9ea0c341847274cf599ea27a47aa5061a0c2375c64b856d162e2ba44f28a93179631dc6489077039e28f2574cc970ada33b464f4b17962e33b45748c9f16a227a47d24b5199d631d41858c5f843e2a4c62f8b50a0ef247c10f8a93149a28c4517867b186e3914009844320ee35d441f83b9167a2efc6dc8c70a0c3247c762cc911bae31dc7628c4720c22cf283ed07d16793b1664b856d19da))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2000000002000040040040100000000000480000020040400000401000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000002000040040040100000000000480000020040400000401000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have b12 : plus l z d 12 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 12 = true ↔ _s 11 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 11 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j13.mp) (eq.mp a))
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
  have b76 : plus l z d 76 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 76 = true ↔ _s 11 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 11 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j12.mp) (eq.mp a))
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
  have b120 : plus l z d 120 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 120 = true ↔ _s 55 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 55 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j11.mpr trivial)
  exact peel_all [8,24,34,58,66,77,103,106,152,162,174,186,205,241] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b12,b17,b29,b33,b38,b51,b53,b76,b81,b87,b93,b102,b120]) rfl
