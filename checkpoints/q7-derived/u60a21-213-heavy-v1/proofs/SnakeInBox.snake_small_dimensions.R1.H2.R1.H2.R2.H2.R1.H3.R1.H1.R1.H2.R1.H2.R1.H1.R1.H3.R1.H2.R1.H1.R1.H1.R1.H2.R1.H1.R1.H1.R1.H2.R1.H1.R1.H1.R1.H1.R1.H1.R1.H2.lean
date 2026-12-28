import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 673482905652448238364382052364)) (leaf 4309253)) (.fork (leaf 4571573) (leaf 54483429))) (.fork (.fork (leaf 140204444672183) (leaf 123710025162911)) (.fork (leaf 30238247673863) (leaf 53614971)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 4440525)) (leaf 985462536780692576485103419406)) (.fork (leaf 45636067449) (leaf 5014111))) (.fork (.fork (leaf 129207851573347) (leaf 742796666782183246296282071052)) (.fork (leaf 24740152582149) (leaf 139105067032699))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 97318389293101)) (leaf 45631544647683)) (.fork (leaf 575) (leaf 4571551))) (.fork (.fork (leaf 42145980485) (leaf 141304224751809)) (.fork (leaf 1059748007188411278803332268172) (leaf 931005867666333557035696324664)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 1188490447982663666200514658400)) (leaf 1153833264669796396540917596242)) (.fork (leaf 1158785629363652716749034520660) (leaf 124808731320451))) (.fork (.fork (leaf 69827243728991) (leaf 66524279119913)) (.fork (leaf 29140078370853) (leaf 970595771292620742025836265480))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(monoC true 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 99509359386645)) (leaf 43432789811215)) (.fork (leaf 444985893593) (leaf 39192829977))) (.fork (.fork (leaf 67626072629275) (leaf 54680061)) (.fork (leaf 4506001) (leaf 100615985504407)))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 1158785629363652716749034913876)) (leaf 4596271)) (.fork (leaf 69827109511271) (leaf 123708011454621))) (.fork (.fork (leaf 55220799) (leaf 66526963769417)) (.fork (leaf 96217938911367) (leaf 4243717))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 106115557138605)) (leaf 629)) (.fork (leaf 117111747322053) (leaf 4440549))) (.fork (.fork (leaf 140204578889951) (leaf 43488321625)) (.fork (leaf 80823433846787) (leaf 57809787)))) (.fork (.fork (.fork (.fork (leaf 99516876496949) (leaf 473711993635)) (leaf 85218258313243)) (.fork (leaf 1188499817268455153417153937504) (leaf 85218258280459))) (.fork (.fork (leaf 120407060602907) (leaf 100615582834823)) (.fork (leaf 1247920940039705215139034103928) (leaf 4358445))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(monoC true 11 4 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 14 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 15971647750865510403)) (leaf 443509318355)) (.fork (leaf 812149115309177476872504115208) (leaf 106115288703145))) (.fork (.fork (leaf 455724622579) (leaf 1129071441495734758279361364040)) (.fork (leaf 58384761) (leaf 4292929)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 47380054034)) (leaf 4210959)) (.fork (leaf 127007083520135) (leaf 54628696190))) (.fork (.fork (leaf 4571561) (leaf 4424117)) (.fork (leaf 141304358772929) (leaf 55237185))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 112707257475149)) (leaf 130304007577645)) (.fork (leaf 1247920940039705221736103870584) (leaf 4342033))) (.fork (.fork (leaf 16079800114231795843) (leaf 96218610196615)) (.fork (leaf 123710025162959) (leaf 16084238292916330507)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 53332287348761)) (leaf 91819355463811)) (.fork (leaf 57416523) (leaf 432904823479))) (.fork (.fork (leaf 4227361) (leaf 56711925)) (.fork (leaf 52229017165851) (leaf 4211019))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 6 (by decide)),(incC true 1 2 2 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 55040553)) (leaf 123705863954577)) (.fork (leaf 647) (leaf 4424081))) (.fork (.fork (leaf 4260137) (leaf 55433817)) (.fork (leaf 4432411) (leaf 4489647)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 57432909)) (leaf 990414901474535384244131266576)) (.fork (leaf 4325697) (leaf 114909770817673))) (.fork (.fork (leaf 56122029) (leaf 124805778268291)) (.fork (leaf 141304358985975) (leaf 76424849481731))))) (.fork (.fork (.fork (.fork (.fork (leaf 65427854876711) (leaf 4555261)) (leaf 123709622509769)) (.fork (leaf 112707257344069) (leaf 12645390409731))) (.fork (.fork (leaf 94018647187587) (leaf 1109271653573446052925511303232)) (.fork (leaf 54532587) (leaf 1109252612881106658073752371264)))) (.fork (.fork (.fork (.fork (leaf 4276485) (leaf 4407779)) (leaf 473980461859)) (.fork (leaf 53959077) (leaf 4465183))) (.fork (.fork (leaf 58384665) (leaf 80823165411331)) (.fork (leaf 134702322458677) (leaf 53221707))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(monoC true 13 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(monoC true 15 6 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 19 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 54, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 11 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 53331750395921)) (leaf 56171187)) (.fork (leaf 1064685864255900868649226977326) (leaf 140204578693311))) (.fork (.fork (leaf 4538837) (leaf 470758843163)) (.fork (leaf 55073325) (leaf 123709622395033)))) (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 4465183)) (leaf 58383297)) (.fork (leaf 58022805) (leaf 476665144109))) (.fork (.fork (leaf 4424185) (leaf 130307497681093)) (.fork (leaf 434515632827) (leaf 65427989127267))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 5021876)) (leaf 4276521)) (.fork (leaf 99515801968661) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 57285435) (leaf 4506089)) (.fork (leaf 100615985488007) (leaf 478275953455)))) (.fork (.fork (.fork (.fork (leaf 125909316427875) (leaf 931005867666333557036501762104)) (leaf 4571537)) (.fork (leaf 437334549187) (leaf 452637237995))) (.fork (.fork (leaf 17043571204103) (leaf 4555265)) (.fork (leaf 57645927) (leaf 67626072694811))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(incC true 26 52 9 (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(monoC true 29 10 (by decide)),(incC true 30 61 9 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 98] (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 25 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 56875785)) (leaf 140202833862815)) (.fork (leaf 141304358985951) (leaf 466194883345))) (.fork (.fork (leaf 141304358510783) (leaf 4407803)) (.fork (leaf 138003407855771) (leaf 713101823203226734181090525200)))) (.fork (.fork (.fork (.fork (leaf 53332286906393) (leaf 110512261243017)) (leaf 30238650343447)) (.fork (leaf 4432411) (leaf 99513654517813))) (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 1010224360840251973481186525208)) (.fork (leaf 99517413531813) (leaf 56154801))))) (.fork (.fork (.fork (.fork (.fork (leaf 95119232770093) (leaf 140204310323383)) (leaf 67627683438675)) (.fork (leaf 53332689936415) (leaf 84122371432583))) (.fork (.fork (leaf 55941783) (leaf 472369652513)) (.fork (leaf 4309265) (leaf 140203773255855)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 112705378295877)) (leaf 871577492225609516479488393296)) (.fork (leaf 140204578824383) (leaf 96216999387271))) (.fork (.fork (leaf 7194383321030331514884) (leaf 713101823203226734181224775696)) (.fork (leaf 124808194449539) (leaf 454113813233))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8, 32, 48, 80] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 18 4 (by decide)),(incC true 27 55 10 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 8, 32, 48, 80] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 85221748859011)) (leaf 4555181)) (.fork (leaf 673482905652448238364382035976) (leaf 112711552966797))) (.fork (.fork (leaf 53598585) (leaf 125909315919971)) (.fork (leaf 95111849844781) (leaf 72019286777859)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 137997098901595)) (leaf 134705544077493)) (.fork (leaf 641) (leaf 29140078338053))) (.fork (.fork (leaf 4391269) (leaf 4473223)) (.fork (leaf 1010224360840251973481320841240) (leaf 35736342749209))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 86322064891931)) (leaf 51944013910)) (.fork (leaf 140204578660475) (leaf 4505999))) (.fork (.fork (leaf 106115691307167) (leaf 15976151900248694787)) (.fork (leaf 57449295) (leaf 95118293082253)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 106115288703129)) (leaf 467402990357)) (.fork (leaf 76425118900227) (leaf 467671458581))) (.fork (.fork (leaf 123709622493337) (leaf 114909770817679)) (.fork (leaf 54876693) (leaf 4227369))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 4 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(incC true 24 49 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 104] (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 1049843277800703140339202981928)) (leaf 955748349207967563039883952259)) (.fork (leaf 136905641205941) (leaf 58384765))) (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 35736342700049)) (.fork (leaf 871577492225609516479488393248) (leaf 673482904471784551806394269704)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 87421711769627)) (leaf 250)) (.fork (leaf 137997098901619) (leaf 226))) (.fork (.fork (leaf 35738356211743) (leaf 693292364427729395758477246472)) (.fork (leaf 668530540958600925356459376646) (leaf 53286355050))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 66524279119897)) (leaf 673482905652376172523805573128)) (.fork (leaf 66526426865689) (leaf 120406925860891))) (.fork (.fork (leaf 52228882915343) (leaf 4309291)) (.fork (leaf 940910596906454227163330347068) (leaf 4473337)))) (.fork (.fork (.fork (.fork (leaf 460020114175) (leaf 4555257)) (leaf 57731273269289)) (.fork (leaf 101716972740661) (leaf 455858856691))) (.fork (.fork (leaf 51407077454) (leaf 4227345)) (.fork (leaf 52822711) (leaf 16084304263614980227))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 1 2 1 (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 4260159)) (leaf 123710025179351)) (.fork (leaf 92918464454791) (leaf 931005867666333557036501631032))) (.fork (.fork (leaf 475054334761) (leaf 53582199)) (.fork (leaf 48856629288) (leaf 123708011454623)))) (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 57629541)) (leaf 114912858317001)) (.fork (leaf 136905775308983) (leaf 1242968575345848894931856703606))) (.fork (.fork (leaf 450892194535) (leaf 18144022437911)) (.fork (leaf 615) (leaf 4358523))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 117110136348821)) (leaf 46843117578)) (.fork (leaf 34636696870935) (leaf 97318524526737))) (.fork (.fork (leaf 435992208065) (leaf 119311441764553)) (.fork (leaf 66527500755017) (leaf 4456951)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 54499815)) (leaf 4596271)) (.fork (leaf 631) (leaf 128108474425541))) (.fork (.fork (leaf 118208171532423) (leaf 106113677893785)) (.fork (leaf 66528440279095) (leaf 123705863954585))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 1 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 29 59 8 (by decide +kernel)),(monoC true 5 3 (by decide))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(monoC true 10 4 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 34636696870927)) (leaf 639)) (.fork (leaf 100617059377319) (leaf 91818415939715))) (.fork (.fork (leaf 107213323526147) (leaf 4301323)) (.fork (leaf 101716973494325) (leaf 92919001391241)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 455321920243)) (leaf 131407143362735)) (.fork (leaf 57613155) (leaf 4440499))) (.fork (.fork (leaf 40132468775) (leaf 698225385127853240133640929290)) (.fork (leaf 4407759) (leaf 1163730740281207899548793618518))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 46173003905)) (leaf 436126442177)) (.fork (leaf 99516339658901) (leaf 4555189))) (.fork (.fork (leaf 1124119076801887445821395845190) (leaf 136905641074869)) (.fork (leaf 86322065793051) (leaf 762606125262424593148619816980)))) (.fork (.fork (.fork (.fork (leaf 123709890928797) (leaf 585)) (leaf 56138415)) (.fork (leaf 58399683) (leaf 4292961))) (.fork (.fork (leaf 4374801) (leaf 110512261177481)) (.fork (leaf 98) (leaf 43435608825863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(incC true 16 32 4 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(monoC true 31 11 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 44535522664463)) (leaf 58006419)) (.fork (leaf 1010214688548219814063071363096) (leaf 44025258081))) (.fork (.fork (leaf 42817151055) (leaf 87421577486363)) (.fork (leaf 4555177) (leaf 4309289)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 54843921)) (leaf 653)) (.fork (leaf 1005271995260933923337441165334) (leaf 4473271))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 5021748)) (.fork (leaf 68726792233005) (leaf 109411541508227))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 1064700371882249584611597336622)) (leaf 1158785629363639204299945443412)) (.fork (leaf 58384725) (leaf 792339658304644129070137147424))) (.fork (.fork (leaf 56367819) (leaf 141304358985919)) (.fork (leaf 437603017411) (leaf 4260111)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 85218258296859)) (leaf 112707257376845)) (.fork (leaf 4227417) (leaf 112706183602245))) (.fork (.fork (leaf 57465681) (leaf 47245819920)) (.fork (leaf 464718308107) (leaf 46574649350))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(monoC true 12 3 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 26 9 (by decide)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 8 (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 137996964618331)) (leaf 53332555767885)) (.fork (leaf 55528894341157) (leaf 139105066262651))) (.fork (.fork (leaf 97318390046765) (leaf 110510650499207)) (.fork (leaf 101715094462601) (leaf 138004750229731)))) (.fork (.fork (.fork (.fork (leaf 66528440279127) (leaf 89619258433539)) (leaf 4456953)) (.fork (leaf 4358441) (leaf 4211027))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 4522493)) (.fork (leaf 4407703) (leaf 1257824460501553204927940493436))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 119311441272983)) (leaf 138004616012003)) (.fork (leaf 57105189) (leaf 26941055115281))) (.fork (.fork (leaf 139104664330421) (leaf 54431396159491)) (.fork (leaf 72019286728707) (leaf 990405230067978467210733617168)))) (.fork (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 140204577906811)) (leaf 4440493)) (.fork (leaf 99517816021045) (leaf 118210990497927))) (.fork (.fork (leaf 130303739125805) (leaf 138004481728683)) (.fork (leaf 139103322218701) (leaf 130306155323469))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 105015105904783)) (leaf 69823350956063)) (.fork (leaf 141304224751841) (leaf 136904835899593))) (.fork (.fork (leaf 113812943986823) (leaf 67626341195803)) (.fork (leaf 4497955) (leaf 56695539)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 4506057)) (leaf 85214231765019)) (.fork (leaf 4489725) (leaf 141304358985967))) (.fork (.fork (leaf 58384741) (leaf 452771472107)) (.fork (leaf 1064700371365736244199323451438) (leaf 4588003))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 4505991)) (leaf 58384685)) (.fork (leaf 990414902064898750246514917392) (leaf 139104127590573))) (.fork (.fork (leaf 119311441764505) (leaf 673482905652448238364382052360)) (.fork (leaf 635) (leaf 140204578824415)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 7129)) (leaf 599)) (.fork (leaf 68727597867061) (leaf 123709890863261))) (.fork (.fork (leaf 970605443289473469417939566600) (leaf 4440451)) (.fork (leaf 68725718556749) (leaf 119311307448473))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 49 true (by decide)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 84, 100, 4] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 46734412161093)) (leaf 439079592649)) (.fork (leaf 4473239) (leaf 4243813))) (.fork (.fork (leaf 4563499) (leaf 4268551)) (.fork (leaf 57039645) (leaf 53332555735117)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 66528305913909)) (leaf 42336097181701)) (.fork (leaf 464449839883) (leaf 17044242358287))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 681)) (.fork (leaf 4301323) (leaf 140204444672215))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 58039191)) (leaf 4456879)) (.fork (leaf 53008689) (leaf 4334095))) (.fork (.fork (leaf 70925010280529) (leaf 4538755)) (.fork (leaf 792339658304644129070137081888) (leaf 466060649233)))) (.fork (.fork (.fork (.fork (leaf 4489629) (leaf 47832447000599)) (leaf 54122937)) (.fork (leaf 16079734143533146123) (leaf 475188568873))) (.fork (.fork (leaf 4489697) (leaf 470356140827)) (.fork (leaf 98416693764227) (leaf 625))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 5 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(monoC true 8 3 (by decide))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(incC true 26 52 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 4571571)) (leaf 4587989)) (.fork (leaf 70927023349823) (leaf 57826173))) (.fork (.fork (leaf 106113677910161) (leaf 792339655980340863884071403552)) (.fork (leaf 55530505150469) (leaf 1158785629216065251710269030484)))) (.fork (.fork (.fork (.fork (leaf 787387293610796814962434359326) (leaf 58384705)) (leaf 861672762837928402911926845468)) (.fork (leaf 128106594902153) (leaf 827006209981051255601953849358))) (.fork (.fork (leaf 4506083) (leaf 467805692693)) (.fork (leaf 124801482793059) (leaf 4440477))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 1010224360840251973481320742936)) (leaf 87421443301511)) (.fork (leaf 4522451) (leaf 95119232573485))) (.fork (.fork (leaf 100616656707719) (leaf 4522391)) (.fork (leaf 1267728283084202655529647472768) (leaf 30239321546759)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 657)) (leaf 53332287332425)) (.fork (leaf 4538777) (leaf 48933972287513))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 141304224768245)) (.fork (leaf 137997233119347) (leaf 72019286745091))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 72018481422339)) (leaf 120407194820635)) (.fork (leaf 57662313) (leaf 70925010083873))) (.fork (.fork (leaf 4588005) (leaf 57269049)) (.fork (leaf 141302345244833) (leaf 124801482776643)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 4260113)) (leaf 139105067163771)) (.fork (leaf 130303739076653) (leaf 4473299))) (.fork (.fork (leaf 4424109) (leaf 55777923)) (.fork (leaf 4505993) (leaf 55630449))))) (.fork (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 4456841)) (leaf 124802288115811)) (.fork (leaf 4407767) (leaf 1010224359954776731096469012504))) (.fork (.fork (leaf 48453926946) (leaf 172)) (.fork (leaf 4424165) (leaf 26)))) (.fork (.fork (.fork (leaf 54139323) (leaf 1084509830362490931463398277174)) (.fork (leaf 88521223397517) (leaf 42951385169))) (.fork (.fork (leaf 453979579121) (leaf 133)) (.fork (leaf 4522397) (leaf 4424089))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(monoC true 25 8 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 33, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 2163392811492445440261135065858036871672676356)) (leaf 66526426865737)) (.fork (leaf 623) (leaf 114912858316945))) (.fork (.fork (leaf 4522401) (leaf 970605442699177659059233914888)) (.fork (leaf 4424129) (leaf 1138976170883411369896697168012)))) (.fork (.fork (.fork (.fork (leaf 112706183602189) (leaf 123705863938201)) (leaf 445254361817)) (.fork (leaf 443643552467) (leaf 54319569))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 4538835)) (.fork (leaf 4522421) (leaf 119311441764563))))) (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 4587987)) (leaf 4407743)) (.fork (leaf 4530727) (leaf 470624609051))) (.fork (.fork (leaf 110511187370119) (leaf 35737416605713)) (.fork (leaf 4424149) (leaf 53331750363153)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 4407695)) (leaf 4325755)) (.fork (leaf 52212482138) (leaf 50467438656))) (.fork (.fork (leaf 135805190037703) (leaf 53746059)) (.fork (leaf 4506061) (leaf 438945358537))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119307817394327) (leaf 4563499)) (leaf 1084509830362490931464203714614)) (.fork (leaf 44535388905489) (leaf 134702322065461))) (.fork (.fork (leaf 136903762026649) (leaf 732911280207620468745741565960)) (.fork (leaf 55204413) (leaf 42280214599)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 118207768879239)) (leaf 52231030431771)) (.fork (leaf 88521223381137) (leaf 472235418401))) (.fork (.fork (leaf 134702591025205) (leaf 141304358969537)) (.fork (leaf 54303183) (leaf 66526963769429))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 4366867)) (leaf 110512261111943)) (.fork (leaf 50601672770) (leaf 55417431))) (.fork (.fork (leaf 70927023808577) (leaf 85221614641283)) (.fork (leaf 1129071441495703231432567619656) (leaf 39058595863)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 103916265447477)) (leaf 119309428007063)) (.fork (leaf 100617059360903) (leaf 460154348287))) (.fork (.fork (leaf 56548065) (leaf 42414448713)) (.fork (leaf 58384717) (leaf 114912724066501))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 108] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(monoC true 14 3 (by decide)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 92, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩,⟨(endC h 37 true (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292957) (leaf 136904835915945)) (leaf 1143928535060736335292688089166)) (.fork (leaf 4473321) (leaf 871577492225609515379708264480))) (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 139104127393965)) (.fork (leaf 130) (leaf 54712833)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 125909316690019)) (leaf 101717107974313)) (.fork (leaf 53823291506) (leaf 55810695))) (.fork (.fork (leaf 95111044505613) (leaf 69825498701855)) (.fork (leaf 35737416605737) (leaf 40266702889))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 57219891)) (leaf 4522491)) (.fork (leaf 1049843277800734667185862017064) (leaf 734096635537178628))) (.fork (.fork (leaf 4456857) (leaf 476799378221)) (.fork (leaf 970605443289509498214958530568) (leaf 55974555)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 70926889590881)) (leaf 18144022437905)) (.fork (leaf 4506031) (leaf 53328528793617))) (.fork (.fork (leaf 88521357598865) (leaf 46732801155093)) (.fork (leaf 4587977) (leaf 127008827564131))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(monoC true 25 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72022508068867) (leaf 4358443)) (leaf 106114751766673)) (.fork (leaf 53795217) (leaf 451160662759))) (.fork (.fork (leaf 58384681) (leaf 41877512257)) (.fork (leaf 85214231748619) (leaf 70926620958809)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 99517815234611)) (leaf 55056939)) (.fork (leaf 129207986053219) (leaf 54893079))) (.fork (.fork (leaf 136901614280873) (leaf 475322802985)) (.fork (leaf 54494462076) (leaf 4489645))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 693292363247137775041065943048)) (leaf 4342043)) (.fork (leaf 4571549) (leaf 1064700371882249584611865968686))) (.fork (.fork (leaf 53926305) (leaf 48185458718)) (.fork (leaf 732911281978543928618877485064) (leaf 881482221023039860632889884708)))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 4456849)) (leaf 74225826193411)) (.fork (leaf 473577759523) (leaf 693292364427837482149534138376))) (.fork (.fork (leaf 72022507954179) (leaf 4276553)) (.fork (leaf 53332690001951) (leaf 53328528744465))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [9, 33, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 5 (by decide)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨(endC h 19 true (by decide)),(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 2 (by decide)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 58219437)) (leaf 45501833335)) (.fork (leaf 851768033450251791294590943256) (leaf 4407751))) (.fork (.fork (leaf 693292364427837485998026162184) (leaf 106114751766697)) (.fork (leaf 935920755438411884356153589818) (leaf 4407683)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 18144022454287)) (leaf 4399639)) (.fork (leaf 4235779) (leaf 96218744414351))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 117110136316053)) (.fork (leaf 114912724033613) (leaf 50064736314))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 121510330736797)) (leaf 114912724066449)) (.fork (leaf 127008828317795) (leaf 817101480593356630685620125706))) (.fork (.fork (leaf 4407727) (leaf 56351433)) (.fork (leaf 455456154355) (leaf 48934106603545)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 127005338427527)) (leaf 452368769771)) (.fork (leaf 121509793800269) (leaf 134702322327605))) (.fork (.fork (leaf 31339772813353) (leaf 136903761928345)) (.fork (leaf 4407731) (leaf 1267728283084220674327277469824))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(monoC true 20 7 (by decide))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 1109271653573455062323789299776)) (leaf 114912455172233)) (.fork (leaf 4276505) (leaf 4456897))) (.fork (.fork (leaf 4227393) (leaf 4309293)) (.fork (leaf 1223161534459014884902752075886) (leaf 67627683438643)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 437468783299)) (leaf 1109271653573455062324326301760)) (.fork (leaf 4456905) (leaf 4505987))) (.fork (.fork (leaf 57056031) (leaf 4342113)) (.fork (leaf 58186665) (leaf 443375084243))))) (.fork (.fork (.fork (.fork (.fork (leaf 4391253) (leaf 124806046703747)) (leaf 822024830477183337389646970892)) (.fork (leaf 139103322218653) (leaf 53188935))) (.fork (.fork (leaf 106115288719541) (leaf 38655893521)) (.fork (leaf 80814775779332) (leaf 88521223397525)))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 56924943)) (leaf 671)) (.fork (leaf 70927023611969) (leaf 54155709))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 130305886822477)) (.fork (leaf 57731273482279) (leaf 42334217674757))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(incC true 8 16 3 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 139104664461493)) (leaf 4440573)) (.fork (leaf 106115691372719) (leaf 442032743119))) (.fork (.fork (leaf 4325665) (leaf 46440415236)) (.fork (leaf 4555201) (leaf 4555259)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 836910939368709853920291733522)) (leaf 473443525411)) (.fork (leaf 31339638497305) (leaf 66528440148023))) (.fork (.fork (leaf 49796268086) (leaf 53002939)) (.fork (leaf 139100905971885) (leaf 112705378295821))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 812149115899509319876720754696)) (leaf 47833655336967)) (.fork (leaf 95115071037453) (leaf 58384657))) (.fork (.fork (leaf 54352341) (leaf 136904835915977)) (.fork (leaf 106114751783085) (leaf 441898509007)))) (.fork (.fork (.fork (.fork (leaf 57731273482311) (leaf 871577492225609516479219892256)) (leaf 4227333)) (.fork (leaf 4260169) (leaf 4342021))) (.fork (.fork (leaf 107211712913411) (leaf 72022508003331)) (.fork (leaf 4210987) (leaf 123709085556937))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 3 (by decide)) (by decide +kernel)),(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(incC true 28 56 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩,⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 33, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 58384737)) (leaf 136904835801289)) (.fork (leaf 106113677861009) (leaf 437737251523))) (.fork (.fork (leaf 51809779796) (leaf 121510062301261)) (.fork (leaf 665) (leaf 140200686117023)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 56515293)) (leaf 841863303177095435342177665044)) (.fork (leaf 58384693) (leaf 140204578791547))) (.fork (.fork (leaf 44535523156041) (leaf 57731139051561)) (.fork (leaf 645) (leaf 118209782145159))))) (.fork (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 140202699514015)) (leaf 140200686117039)) (.fork (leaf 141304358969569) (leaf 812149115899473287231209766920))) (.fork (.fork (leaf 17044108140551) (leaf 1247920940039705221737177612408)) (.fork (leaf 56631493189671) (leaf 1049828770395719859609753681960)))) (.fork (.fork (.fork (.fork (leaf 4227425) (leaf 4473257)) (leaf 455590388467)) (.fork (leaf 83022322917507) (leaf 1084492905179650891422031331382))) (.fork (.fork (leaf 47834058006599) (leaf 140200551833775)) (.fork (leaf 35736342749201) (leaf 53332287299657))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(incC true 4 8 5 (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 445120127705)) (leaf 70926620958785)) (.fork (leaf 53205321) (leaf 478410187567))) (.fork (.fork (leaf 4506029) (leaf 106113677910169)) (.fork (leaf 46734143692805) (leaf 57596769)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 99509896421429)) (leaf 931005867666333555936184696888)) (.fork (leaf 124805644050563) (leaf 125906229502117))) (.fork (.fork (leaf 4374827) (leaf 125907840344261)) (.fork (leaf 139103053652125) (leaf 124807791796355))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 4440501)) (leaf 4588001)) (.fork (leaf 464852542219) (leaf 89619526868995))) (.fork (.fork (leaf 53330676293657) (leaf 4243739)) (.fork (leaf 52883652708) (leaf 127004935774343)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 732911281978543932467369508872)) (leaf 4555235)) (.fork (leaf 110511187435657) (leaf 116008879808643))) (.fork (.fork (leaf 55614063) (leaf 68725987057741)) (.fork (leaf 123705863938193) (leaf 97318390276241))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 2 (by decide)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(monoC true 27 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 112706183602251)) (leaf 35737953542169)) (.fork (leaf 58203051) (leaf 121506840682651))) (.fork (.fork (leaf 56679153) (leaf 72018749874179)) (.fork (leaf 593) (leaf 53385567)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 633)) (leaf 56892171)) (.fork (leaf 136904298930329) (leaf 38521659407))) (.fork (.fork (leaf 4407791) (leaf 1208304440598833875863278518376)) (.fork (leaf 53331750395977) (leaf 136904835670185))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 443777786579)) (leaf 53330676293649)) (.fork (leaf 1079557465668652625655670014100) (leaf 41743278143))) (.fork (.fork (leaf 128108608430249) (leaf 123705863905425)) (.fork (leaf 56531679) (leaf 78624276406403)))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 109410601984131)) (leaf 136901614280857)) (.fork (leaf 53332287348809) (leaf 679))) (.fork (.fork (leaf 1104319288916514748262704726078) (leaf 53401953)) (.fork (leaf 4440531) (leaf 4555237))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 22 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 649)) (leaf 107211175518211)) (.fork (leaf 461496689413) (leaf 35738221977645))) (.fork (.fork (leaf 35737953542185) (leaf 463241732871)) (.fork (leaf 140204713140347) (leaf 137997233135739)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 737863646672391243276268879882)) (leaf 53942691)) (.fork (leaf 55761537) (leaf 43354087511))) (.fork (.fork (leaf 4571585) (leaf 139103053717709)) (.fork (leaf 812149115899509316028228730888) (leaf 52642485))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 53332287234073)) (leaf 4358525)) (.fork (leaf 44) (leaf 4456929))) (.fork (.fork (leaf 673482905652448230117843501064) (leaf 4325657)) (.fork (leaf 68727329169461) (leaf 101717107974297)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 136904835899561)) (leaf 4424093)) (.fork (leaf 123709622509721) (leaf 4538781))) (.fork (.fork (leaf 67626206978075) (leaf 4358465)) (.fork (leaf 46732801122309) (leaf 4538849))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 33, 65, 97] (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(incC true 21 42 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(monoC true 17 4 (by decide)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 1247920940039705221737177874552)) (leaf 136904298930377)) (.fork (leaf 4587981) (leaf 4456873))) (.fork (.fork (leaf 4489723) (leaf 435857973953)) (.fork (leaf 101716973658265) (leaf 4522393)))) (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 1129071441495734758279226654792)) (leaf 1049843277800734667185996464168)) (.fork (leaf 123709085556881) (leaf 58384719))) (.fork (.fork (leaf 44964896879) (leaf 4235779)) (.fork (leaf 457066963705) (leaf 4522453))))) (.fork (.fork (.fork (.fork (.fork (leaf 55384659) (leaf 643)) (leaf 4473241)) (.fork (leaf 4374789) (leaf 4587991))) (.fork (.fork (leaf 4571523) (leaf 55024167)) (.fork (leaf 138004481663099) (leaf 451026428647)))) (.fork (.fork (.fork (.fork (leaf 85218258280467) (leaf 841863304062557166928214392852)) (leaf 4473301)) (.fork (leaf 583) (leaf 53689057392))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 56498907)) (.fork (leaf 965653078595662189055595044870) (leaf 67627817787491))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 15 3 (by decide)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 4342041)) (leaf 87420906365063)) (.fork (leaf 4210971) (leaf 55990941))) (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 89620063739907)) (.fork (leaf 4424105) (leaf 4456895)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 464584073995)) (leaf 55958169)) (.fork (leaf 693292364427837485998026178580) (leaf 4260121))) (.fork (.fork (leaf 122) (leaf 14844413698051)) (.fork (leaf 66526426767385) (leaf 85222151577731))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 53025075)) (leaf 72022507970563)) (.fork (leaf 137997233119323) (leaf 463107498759))) (.fork (.fork (leaf 4325659) (leaf 54335955)) (.fork (leaf 35737953558581) (leaf 85214097530899)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 105015105872015)) (leaf 123709890928845)) (.fork (leaf 4407711) (leaf 4407687))) (.fork (.fork (leaf 53565813) (leaf 4473289)) (.fork (leaf 99509627953173) (leaf 107212249784323))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(monoC true 9 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 990414902064898750246649167888)) (leaf 4530727)) (.fork (leaf 457201197817) (leaf 1193447346517305449837751713954))) (.fork (.fork (leaf 54696447) (leaf 56630151028807)) (.fork (leaf 48934106505241) (leaf 1025081454921766890906921844766)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 4292941)) (leaf 129207851311203)) (.fork (leaf 29138736029701) (leaf 47782756376))) (.fork (.fork (leaf 66526426882073) (leaf 96217938927759)) (.fork (leaf 105015105904807) (leaf 57990033))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 4268551)) (leaf 141304224555201)) (.fork (leaf 53330676293663) (leaf 57252663))) (.fork (.fork (leaf 43756789853) (leaf 56859399)) (.fork (leaf 4424161) (leaf 47830836387863)))) (.fork (.fork (.fork (.fork (leaf 467537224469) (leaf 4489665)) (leaf 53331750412365)) (.fork (leaf 112711552868493) (leaf 4571565))) (.fork (.fork (leaf 54663675) (leaf 4555183)) (.fork (leaf 55253571) (leaf 92919001325703))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩,⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(monoC true 23 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 14 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 577)) (leaf 693292364427837485998026178568)) (.fork (leaf 113811198697607) (leaf 134702322573365))) (.fork (.fork (leaf 470893077275) (leaf 4522465)) (.fork (leaf 4473315) (leaf 56629748359175)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 141304224768237)) (leaf 99513654485013)) (.fork (leaf 439213826761) (leaf 139104933028021))) (.fork (.fork (leaf 4538769) (leaf 1064700371882245078263190896686)) (.fork (leaf 5014110) (leaf 57072417))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456847) (leaf 56302275)) (leaf 454248047345)) (.fork (leaf 70926889607261) (leaf 4243757))) (.fork (.fork (leaf 476933612333) (leaf 55827081)) (.fork (leaf 123709622493385) (leaf 1030033819615609698665949691936)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 53975463)) (leaf 70926889394241)) (.fork (leaf 56482521) (leaf 136905775325399))) (.fork (.fork (leaf 130307497500845) (leaf 1158778375661147563935220793428)) (.fork (leaf 48934106603603) (leaf 4440571))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 51, 3] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)) (by decide +kernel)),(monoC true 20 4 (by decide))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 30 61 11 (by decide +kernel)),(monoC true 17 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 4 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 97318390292525)) (leaf 464315605771)) (.fork (leaf 4473267) (leaf 4391245))) (.fork (.fork (leaf 55450203) (leaf 1064700371882249584611865968782)) (.fork (leaf 473846227747) (leaf 123709085573325)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 1105924)) (leaf 95115071070253)) (.fork (leaf 4588027) (leaf 70926889607277))) (.fork (.fork (leaf 4440533) (leaf 43085619283)) (.fork (leaf 53778831) (leaf 140202833862863))))) (.fork (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 53762445)) (leaf 1188499817268446144018875940960)) (.fork (leaf 56187573) (leaf 56335047))) (.fork (.fork (leaf 55530505183301) (leaf 4325717)) (.fork (leaf 55401045) (leaf 841863304062557166928214507588)))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 31339772813337)) (.fork (leaf 56908557) (leaf 66524816023605))) (.fork (.fork (leaf 42334217707533) (leaf 131405532487823)) (.fork (leaf 57088803) (leaf 461630923525))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)) (by decide +kernel))⟩,(incC true 22 44 5 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 15 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(monoC true 20 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 8 (by decide)),(incC true 20 41 7 (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x29f256dca7b05f229f256cc76514f92b5e53e849f14f52b5653e882114f52b4e53e86a914f52b4653d83cf14f92b3e53e80bd14f52b3653e888714f52b2e53e88b314f52b2653e823504ad2b1e53e869904ad252e4a58a7c958b29f41248a7a95870f5c53e4ac18ba629f255fc2af14f92af62fe81ac957729ec53e85ad079e127c140869b0c092ae62de848f09ca19fc10b87a902761d4c3e683b700e52ade37c897104c52ad60078ab3861a11da536ca6d14d2233401884f105120a4c113815f0c0e29d2557ca8b092e1d6c43f8505115629e2558ca290f7217442538aad0a120f245588a69119a29b4511822702be2a7430382c314ea0f5414982ff09e208f408f8149155d2ac6144833f12de0a4a557c59d15452ab6511853d15492aae5128aa98cde03bc5514aa78a7a2894552c6d9154725b41a34aa192062424486890f0ca52a7653488cd1326263c113815f0c0e29ca54fc92f153e24b44ed89df153a15ca54fc9dd11212a7654a861b040e2a6e43f850511552a6649683bf005e2a4254bc81f0ad6093254ac84f152a23f447f87d5088a02041fc4a9594ce1e5c07486d101021f54482844495272a2c549849710fe14143ad8a791156081c04089df08892a4e545875b12562a464ed85729517170c0e78a8f8e4e081c4278a8d151e23fc4828a8a951f2a3c136866b0e4e0b241038891010226ac2224a8f81d20fe43cb8a6711fa1f544d189a5088a22442cd82c90cd52a364808907151722fc53387d515131b443cb4a8785120cfc1e44a8592062424329817c95070efc17880fd0d06231429080cb1062037c3c54a819206242445f8a670faa01643cb86d114ff0e242224a7b909229ea53ec59514f71a041cf4a7994f224a44ee889094f3276c2b94a778766262c3484a75931a2644539c3b314861a42538c293131a1ee452283b294df25bc1494a6d90da29ae4058a69919a0b92533c5fd0a35299630484b894c70ba425c4a618e9a12e252fc161097129762aa84b894b708a425c4a598d1a12e252bc3b10971295601b84b894a7227c25c4a518bba12e2527c1f70971293625c8377031d292e25c8259031d292625c86bb031d291e25c8781031d291625c84bd031d290e25c8317031d2906289857c947f077c2be4a3d8c9a15f251dc6b90bea12e251cc6b90e6a12e251bc6b908ea12e251ac1c30d7128ce01d86b89463162435c4a2f8d8a1ae2516c62f0d7128ae35c84af07c928a635c818107c9289e35c824b07c9289635c80c907c9288e35c889307c9288635c82b307c9287e25c832901a5287635c86c10625286e35c83e90625286635c80d90625285e35c878706252856430857c942710cc2be4a118f8e15f2507c50b0af92836322857c94170d6c2be4a09809215f2503c3410af928162be803504ad280e2be82bd04ad28062be845104ad27fe2be813504ad27f62be81f504ad27ee2be865d04ad27e62be806904ad27de2be883f04ad27d618980a30d7127ce189886b0d7127c618985b10d7127be18982870d7127b604280d293d7189c06949e985fa034a4f3c76b01a52796069843d0ef9278e06985150ef9278606981e10ef9277e06983650ef9277606980510ef9276e06988b90ef9276606986c70625275e06983ed0625275606980dd0625274e069878f0625274630c857c939f0bbc2be49cd8eb215f24e5c31302e2034a4e4c3131032034a4e3c3130ac6034a4e2c0e70625270e3ca83129383134418949bf802e0c4a4dec8e7062526ee312831293730bec18949b78ece0c4a4dac313024a00024d9c3130f9e00024d8c3130a1e00024d7c31303b600024d6c3130c8e00024d5c31306c200024d4c313009a00024d3c313116a00024d2c3130be200024d1c31305b200024d0c1c1031d267e12f818e933b1afc0c7499b831e23d425c4999831e18d425c49978616063a4cac18f106a12e24c9c18f049e12e24c8c18f07ba12e24c7c18f113212e24c6c18f057212e24c5c18f0e2e12e24c4c18f0e560f924c3c18f08d20f924c2c18f0fee0f924c1c39504ad2606047825692ff0dec1f2497d80e20f924bdc3eb07c925e606d83e492ef1e241f2497587ca1f4c35c497387ca146435c497187ca1cf435c496f87ca11f435c496d87ca0e7435c496b831e04843be4969831e1f243be4967831e14343be4965831e075c3be496387ca15d400049618a86095a4afc67504ad25761c9825692b7095c036857c92b3095c420857c92af160412b495584ae096c2be495384ae12fc2be495184ae064c2be494f84ae0c642be494d84ae03342be494b8782095a4a4c4a30ef9251e0bc877c928b20943be4943848a1df24a0c6ad0ef924fe1e8877c927b03043be493b91161df249cc77d0cf2034a49bc77d011a034a49ac77d10b2034a499c5a50ef924c63be86e101a524be3be80f701a524b63be84e101a524ae3be833301a524a63be801f01a5249e3be88d501a524963be874f01a5248e3be848d01a524863be84410001247e3f58256923b07fc12b491b8702095a48cc0010b1e1df248bc6710001245600084170625244e00087b10625244600084f30625243e00080330625243600085db0625242e000871906252426000844f0625241e00087dd0625241600085270625240e00081f3062524060008375062523fe0008067062523f6000883d0625) (ReplayFast.packedGroup 6 0x1a8a539c48914e5312662487ae953722144708292989b1e7c552866f14423132601ca2314520d1c3dc829301de238433788850c852ed60e3853107de0c24359871306e2120c5da8c030506198c28284fb04c62ea45458a9a98bb098c62dc4fb0cc5316618684f698af1cdc62ac42f0005314e14987b9067e30a2628ca47149a0ecc14987b90aa6190c627c41511c2221260cc3671831313632187b898971d4c1db4c498d22311e3a48688930f26144c38004988b030c621c12d062931065838a7b01260b044518c3f96c227625dacbb5171530f618685ce985b26445238a4b149a0ecc3488c2d0f7130ee24483ab0aa61d2453a4c39882a29ce1d585530e9229ca61bc2430b692f5e5868bd696b72d6c3254b8197020a4a61acb81052530ce35186f6976f0a0c30d4bfb97f60a4a606c60f18192f065c58bc1151e2edc3574c31900e0c12617c243111930b65bd85090aa60f2420a861c9857190c3374c29879214225d9cbb31061309e59a87b4976f2a345db8304951b2c2c5464bed94da15a45f64c25866209f2611c12f00c2201a610c88f1175307e4758c1d84ea29c60a48a7114da08f260dc42d0d5d3026057875318121ea260cc54b0222102460bc60f0d2530561df82f105063006600854e9827183c1b38c118a961022607caa50eda00e2606c22f00e5302e19f8a6b015530262a587ff081204ec3078c07045e09840394c07914229f42ef4c058d661c4a601c87f092e10444038c0180c21e2c09786c909660f625ffc3d9025e01825fec33102952fee5238a4d07662a1e3dc8a69150e14225dacbb5044127664ec8a1d143e06525fcc0ef10512fde4188bf58d06032c29088c497e7129c4474bf18db2129a538c1d5023e29c41e44bef837a281a5ebc075116e2f5c3304bed86b2142453886a297d728e41954be980ee0c8c5f3c57717cb22540f7860107462e2a5f1c8bf0fa92f865bc84110d06231429080cb1062037c33181c709f614c41f786c9061212cc35983d90e2604bc1b8806102b6153c4338283005e186c1df887f0232141453c87f114fe2244455820717522a541318903117d2f7e09d80730ffe0edc5eec7a90ea52f6e250819097b32b1c5a68ae512f7231c4bd852297af1bc41554bd5972e18aa5e9cb59095a14bc33d4bd19616062a5e7c21b179b1e2c0cd86c90eed2f165e288fd0faa0fe454984110d06231429080cb1062037c3c54bcb93320de25e4cb0d144a288c181862b0552222438584f515fa271c4e58a06978f12dc4dd82529277055c49d8218978b299c3cb80e91526104434188c50a42032c41880df0f152f0e5458890978321fc24b8411177f1a0c3c588c5177b037c290883101952eee47f88fd0f16037c41880cb0a422314341841115262abc1fc85370faa166c5dcc9a308892ede1108bb5918a148406588311767037c3c54b91972223ea5d8cb6304c21f345838138975f2afc48f8ac7095a2af25d6c31b025a1f5a546cb2d0ef529fe4858a7f151929e62f383550a0a21fc30d8a78975715443bd4ba9935226bc54a4ba79046067a5d2c9cf14820fd415b870297470c3447d4ba18de222025cfc1a90f3a222432b847e973b0cc41d24b9b90460c6a5ccc4a109912e5e37881be972b195c3eb888910461e7418d81a9162e15c25c9c5cf17230c340074b8f91f60c344774a9b936626bc448890b151a11141c48a790fe2186c5c685e6924b248c49285731122186c54d4b8d90fe1412545c8ab040d2e2e2768b8b0f5605cc5454b8b955e05f41038b89934e26b454a4aa58a7a2a92538c7b9148a29245388b7b0d22262c4c88b8694e3187420a82270aa60a2419f8a70970f0ecc1498a69170b0a2419f4b8396f61a425c0c22705120cfc1e483590a1222143dc88e1148a2dfe20a855307652df60e380af0ea61ea433f88bb111e129c29e8aad07fe0bfc1ea83670a9610243078693022225c41314b7b919a181a534ca6902bd29ae53580a496f31d6c5454a8f8f862a3a5bbc5fd10052dd604d886496e716b41404b718dce102a5b7c4eb036d2db619d802a96d7237430a4b69892a05ba5b3c8170ac12d96118869696c70eec0594b6190ee16fa5afc2990df92d76212811496b70d3401f4b59914e178a5abc2c50e452d56230814096a71fb42994b518406199a5a7c38500f52d360718792969713340d24b49864e00525a3c8e50c412d1617b87629687207c2b54b4184821a9a53dc49914f52cfe0ba8a7a967b206c53d4b3b8aca29ea59cc23914f52cde34f8a7a966b29ec1cd857c966729ec04b857c942b285453d4b3189ce29ea597c1b314f52cb619b8a7a9657009c53d4b2991b229ea593c61114f52c963ab8a7a9647124c53d4b2182d629ea58fc26714f529f653d86cb14f92c7653d83f114f92c6e53d80e114f92c6653d81a314f92c5e53d832514f92c5653d801114f92c4e53d88e314f92c4653d861f14f92c3e53d82f514f92c3653d86870af92c2e53d83a90af92c264228a7a960f162c53d4b0584ca29ea581c5fd0f812c062fe850295ff17f41a94afd8bfa10e41894afb86ae29f257cc04514f92bde4568a7c95eb0b3453e4af394fa00b412b4af194fa185c12b4aef90f229f2576c5c114f92bae14d8a7c95d31bfc53e4ae7884e29f2572c11714f92b8e27f8a7c95c3072c53e4adf869e29f256eca7b0c46)) (q (ReplayFast.packedGroup 6 0x333c1bf8cd50c861a8c37b4bed8f8a1c841cc4cef94122564672830515ca25ea5fbc9a702662fdc2988a0b1412256452587e90d861e2c36484b307b204bc0308cef136a2a84131866309f602bc3a987a90cfe22ec44784a7154e2fb437b4cef85862a7c07e8807060a2b944bd4ca5994a2a9a67bc119077e0bc407e8bf70a62282c504878b15061b243f484b30d860f640978061100e0c145728959026625ea652c96f194931465fb8531136a2a8413189a7135a2a544d88a0b141228344ac8a4b16ea09ec6288cf70baa1e2c67786c9023212cc54183d90cc604bc27d8061015e153c3a986eb0f522a6433f82c31176223c2538aa717da1bda628c9b51542098c4d389ad152a26c45558c51153a292c4cd8bbd154e25bc6334bbd894e0b0c6288bbd11761c4433f83ad0f5211243a980af136a2a8413184fb0cc6269c6718ce50d860c14572897a953b22ec2ea867f19de1ea408c8753015e13ec3318a82955725bc14989b51542098c4d38a4919fe29cc331841509f6238405788850ea62aac3d488290cfe30c638688ba99ef2fdc2988a0b141225645258133113a1e2c36484b307b204bc0308cf7134e2a7c67f80fd186229244da8aa104c6198c27d80af0ea61ea433f88bb0e1a20a45558885153a2b944bd4a9d8d861fa45518995153a25ec1498aed18f133de1618bbd094e2a9c5f686f6977b26d4550826319ee2ef25fbc9b51542098c5518111131e26543498ca50c1e2a9c6754bbd934e26b454a8207136226d45508263177a2244455850514961e2c5fb89b51542098c4d38cfc99ff2a7c3c58bf797ee03f267eca9f0586223c45d867f0f521d4c05784fb19c6198c3618ce519fa0c1253ac67f0f5129ae53585b3067e29d41494cfd95e22b9402d83fb1521302e605829299f717f40e64cf996662c144e886cd035133de331888f09f622ec5eec0af0cfe2f725deca4b125224bc53f878b05861fc444785e71176141433f8a910f5203f43a98683015e2ef2555caab0c861ee2539c98f132629ca67ac41f15a216e2662cb4d198933ce35186f699e324ac54880fd0d06231429080cb1062037c3c54cef808211940a28a7f19db0d544484aad8a7a0ffc17f80c503c6055413f80250abe1ef437c869304c6183c5568ceb8812129c2a585d106cd2df64478b7d094e1fa45538bc502f933a607483f90f2e1f5447e8a6699cf2e04552cca517052a8e4da8a2515422a8c13182ff02221a4c30784090a960d9c2e883d5094e0b0c5fd8aa4987730ec6304ce59716231429080cb1062037c3c54ce3838e1fa45e2817d136a333c1318ce189f607f266fc973169a2b1c463813110de1e843168abd15ae1dca5ffcbff0a9d26f65ac88b7137a1442548c87f0c362a425dec4fb118a198c5de497b969a252c4bd4b7996f22a4266eca1516a61dc266dca1b142e29042cb8702970b265454e8b85052533660e3853099af26a45e2817c99ab26d45508aab04c620a41a582ad0b7a17dc247809509c9334e50a8b53023a20aa668c06315a61d0253bca4b148e29a61138a6916f629da5fbc0df17ed333e5f3878a999b2ff43184ccb885e0c82664c9f313e2269c4ef89db0ce608242ff8b410901331e5c8877a998b1c945464cc387c22c6441b4cc1969a1c941518cba997b2d4c5788cbc997f1bcc2c2810a997b1e64573851c99772c2c3bd8b91152d32e66578b93152d2e9e18d8ba7152d32de3f486c2996b089c2d94cb382ce1d1c41c4cb1942a15c40948770995f285c50c81dc975b1f6c5d64cad966a0fd452087b499570aa44788a2c9953056c4334ca796a628543b8833d0955304e1868778956f0b0c60f81e302aa09fc012855f0f7a2adc3498ab1182532965218a49150f0ecc543829296b7240c47f8b5a99470da433682b099430cc41674c9f9416056463e4c9d88222de42b94c9b956623ba64cc0210b0e22da629c96d18a52eb65a98a1508de0fd45d64c9798ce262c5c04c4f82ce313a5fdca4d0f7214245fd83c898470f646118304992b0cc40584bfb94962fea649cb070f9a16a25fdcbfb13162634348829316f630b619f8227051131463868c5110512fee6168bfa99231f346044c8f95f623da645c9a3135e322a646c9a51366322e62e8bc4991310541d585530e9229da601c96f12da300a643c67f01f132160e387e903fa2f1427d89a904c5320e1458007132d32063cf84a698fb285463e4c7f947228ec29f4c7d96a6141c3b84c6798c20f241ac8509110a1ee4633829294eb089c5348b7b14e92f5e2c38bd6954728945388aa298f72d8c47b4c7991c216cc0554c7791c202e263ac4a1032d31ce22f86c298e32ab42534c199832098a5b8cb710d0931be2a586e303f130a661487b8975b11fc5d6857098db1e2c36484b298d702ac1d98a690b6529be1ac888511c229ba634c05d067a23025ebcb390c1a2f5a5f9c665163d313e148804e98a328ac55587b918a2262c4c68c61189e0f24161850917e531463868829155612244b78c5117020b0c5f9caa717e5313e5258a4d0d220a4c3dc87490c860eac6274c6791c22924632c4150d22318e3a483aa98c312241138289067e0a4a629c3ff14e214f41a38a2118a5261e5b1898697cf132c5f34be5830a2f9260ecc1d003129b65368568971708845c54c1f983e091a538ca710b39317e14986f7067e) (q (ReplayFast.packedGroup 6 0x28545344cd39426334a645c95f12f531f65948c7c995f2d646574cb196a632c25ecc95f17b12a365a68a8c980f2d8c6034cc396e6330a5e5cb4715552af65638abc95e72bcc5e54cd196e6334267acb4719e92de65b1877f15ae12ea662ca1119892fde5948c9e99db33b41b54cf796c625944b48307158612ea5ddca15165229a2646c94b15d6231a61bc13b0ffe1ea2656c9991436285c5d28cad186e0f0a677cb63105a100c47b49a396a6016c10e851c994b2c1c6524a9194fe14144da8a91050605f262dcb4f0df52fa65a7842297572c2c5a68205175529de186869498a7083413d8be099d311643d4864f0cfd2f8e07580f30215241657e83310e152ee62cd826d07f22ee448288ff17c52ee65dc8ce899531acc38983711951307e60f80c505fe314c1448a7707fe2fa429e4be797ce1e2a533c2ff07a92abe4b68aaf14420b440438a6709b20d1a557caaf0bda1ee2557c853155d2f162fb8a8b812a2ade2728ccf891e16f4489c91306fe333a556c13f153f2a7c5568ce7156d2fa667382c2953f2fec5564aaf865a299e2b78a67024e17dc04a84e5091e16f455789a712260dfc0d0883101961484462868301fa2a7a533c9e10586049c2fb809509ca123c2de803d0cc6299c5f4829702d206c442f843f05bd2fa64528be8955f05f4489837f034220c40658521118a1a0c2088aaf040e2a2c3c58be706960dfa489c03d0cc60d2c5334a85950a198c27d89b31226098a542ca85134a2f12542c9b102f9299e5338a85120622fc5e24a6799ae098a61dc61d18761052545cba904c6240c45f8a8b152926be4d78c5b14cd26be4d78a8b04c5299e53389a31789299e4d6817c95132a245334c5f950204641df82f105062a12540ca811227240c484890d06d52a2e481890900b133c66268cf10a0931366268a8b122623fc5bd4c4d921633b44484b7b917e2a5266bc9b519ad33b66768b7b01a61fe41894b7b96f61df43a880d296f70004408831299db33b45bd80010ab20c4a5bdc77d05da034a676c0d302a20c4a5d7c68f10de1e845d74a81921a243c6768a80950b24344878a8495532dcc1284a7f9752081c4d989af0bce22ac3f88a7f11212a4e4d48ce9152626d4208817c980709bc4b0836d129230d2534cb530ae12f864da8cd70cc600f42de848f09ca02542fb89e117c20b0c1568a290f7229a41448829180610545118aa90c862dec626869096f72dec2a983b3131a317a626ca290f72288c554864313220a4c19f86a30ded30d6369880900512f864ed89b5131e0ecc66b8663007a16f424784e5012a17dc4c9878b0d222f845bd88290aa610546014be193c2277c4ee870d055a22ec161867f125a05f43d485730ea602bc5f04ca596c6287450b812316761c72553c9cd13c2277c4ee8b0b1686306c55383af119e1dd431888f305522224385852909ea2bf45038a2914a6293a553cb4d161632ec3bd8cc70c6e203444484f50fea281a60dc6e90aa2331a629c96f18a5331e5a68b0b1686331c3ba4a798b1a0c224aac95512a604cc0328ac712f62b4455e4ce7932a264c4c78ce697832d1c10a4a7392e62b1c5698a7292ef2dcc24389770c092ed64d488bf1206098c27d8663168e269c0be8bb517821fbc1824ceb81fa33ac17883bf023229e43f889a7135a26c454a8a7f1122081c45585c5183533ae0be8411092e21fc54785c50d5d2a8e4da8aa104c62a8c088898f13261a4c6758aa7194a1a445bd896f186933ae675860e97cb037c5f249d996c21e0c4ec4aab8cfa2c5c42e4aad92e22ab2630c8ab0a6d319e4b78c6694e71dcc5688199157a122c13b4c679336319c5258a730586318455580af0ea61ea433f88bb111e129c62686a30ded3216437865f12ad3056292844894e72aac05787530f5219fc45d870d105206ac0438a490f72011c1498a73082a238405c86f695571e2c55581c70a621b2425983d9025e01842a7817d182a0a0c08c8a790fe232144868a80990b1e2c555817d17ce282c5048a0d149629246428bb519de1b0c1828415187629cc16187b9191a26a445f826309f6198c5dd80df0baa20c40658521118a1a0c2088cf717ee2de2646cbc50cc600f427d85bd04c6123c51184e5012a17dc15688291552190c35186f699df1e2c0e385310d9212cc1ec812f00c2153c525828319de282c3c58be7190a1b0c5048bb5060a2b946468c8b17c228344ac8911135222fc13188ff09f6198c5dd80df0baa20c448d80cb0a422314341841119ee2fdc2b983a119ca1f64224828b075a124402a873915060862677cbc5153e198c161803d09f616f4131848f09ca02542fb82ad180620a2541c815077133964ac897a97ef2b945788a0b12b22fdc45f891b15ca28344ac89450e7201541d6844912f52fde28e8711075a11244bd4cf787f62de2676cced0fe12aae5258a490f722aac4d68a0919ee2fdc3c580df1062032c29088c50d06339407e830514f22a0c3f88a7e9507269c4d68a95040e26c444888ab17ee2a0c2168a0b026633bc3618a4b19fe0b0c6288a490f722a844fa89f112b21e2c67180df015e20c45f2875301961ea4290867f118a22ec3418b7d01fa142453783c912f629ac56d8aed15c22bac055819b0d5e17ec08082a7084602c415487fd09ae06241288a7d17da24944418cf8955725bc5558c610586) (ReplayFast.packedGroup 6 0x2dda651c5391686258465e8ca30e7132ee5088b4d197529ce02c84450faa22441aa8a729c97016422287d50baa01045444cc194222cb46604c4f88c62d646274e49929a19b42bc8896984f26640968871184d391e4a680c7030e225a722c94d10c620cc44b4e43898a207468b4d35926a13141398d349c830cc41e58d169c7f25342db83db112d38f64cc86f10836309a71dc6f10d4a345a5f6c9350de21e7469a4ac9959206645f64e39959206345f64e3793320a346134e359332029c6134e33933216d46134e31926a135c69a4e2f926a1b5c69a4e2d926a03b469a4e2b926a0ff469a4aab83a62d1c334845d155532ce5858b4d08c632ca714c9d5168a0a52713c9d5168a043a712cb57143205924a5c94b169a0dca711c91916820ee2710c96516d2127270fcb51013938765788b530ca9386e5788b5300b538665788b5306d9385e4a58b4d118d38564a58b4d0a45384e5788b5303d5287e5788b530a392d865b08a1f098138465a98a150955383e5a98a15105538365a881e697d72dbc5f549c9968227242404e0b96162d343bd4bd1969a2f425e3cb4d16162f1a704cb4d1616094a490cb4d161612da4b1c96316c2248444d4e0780b211143ea85e714e52d6e4b58b5a950725cc09687e7150538164b986f10cc22a0a701c97306fa2a0a700c973027a2a0a556c78b03362ab42c6863297cb1e2c5f2819a94f31e2c5568a78980b0c14602837109052e2e1828b8b019614825dbc17d176e15ca64ecc9d02f932a6654817c9bff05f414182f0955f05f42088496988f0a4c1d980ab0d22311c557810509352abe3838aae98ef0a4c63b86f6985b30b41494dfd85260bcc1524a67868e00e436c876c94e30d1c1618a7114cd2f9e1a3803914e218a25f8cbf1068d2fe65fc834695170b0c22c8a8b111e014a60ec2c3007230741ea4ccf85860ffc5334c2198420b0a5e2cbc5055a0b0a55bcab7042e04ea643c1f9190e333a670c2630d8633845f34c1784c6305c0884dfb8ae603f430d4df9805e15ca6fbc3b30156154c3764c4998920eca631c0ab0d22318c3764cb5996a02aa60fcc1f0a2e11626fac64f08b1312e0398c4b122529b63dc86f714da1422615cc2b0f7137ce3dc8047010d37c601c83ff0c5131ce01c879f0ed92a7e54f8c7292af19b42958956957b19b42008abc9bdf19b438a4ded8a4a03c455e4deb8a4a17ca6f4c5250455293e096871b149d28b609684c714592fce0968bf2940f04b420c8a069bcf04b42e44de5825a23e26f1c12d0bdd3786217819d1459377e2178107140d2446217884d12212bf621786ab15f9377621785489bb710bc1694dd9885e19626ebc42f0779375621783c29ba70c3418f8a2c963f0c3403c8b1e9ba30c342cc89109b9f0c3405f8afc9b9b0c341094dcb861a1af26e4c30d0459371e06382771579371606381e4932f218c3c289969b87218c3f0895695e7218c22b8af29b83218c2eb4dbf90c60ad26dec4c504022c7a6ddc4c50dde281a69fc4c50c8234fa6dcc4c502ee2bf26dbc3310a52293a6dac331059e34fa6d9c3310d9e24426d8c331034d36be19880d49b5b0cc43054dab8662110a6d4c3310769369e19888c2926716dc10789329b4b16dc3e84da38b6e12426d0c5b70d69367e29685471265367629687a11579366e3578233053d366635783bf08592a3e357887f151d2ee644885d506aa0512630c8910baa31845dc4d978de21f7c5274d958de200345164d938de2211c58f4d918de213d45034d8f8de2173457e4d8d8de20f9a6c5c63915e5362606b89969b0f130c4cb4ad985762b626c2c44d12ad360e0a789329b0311cc4994d7f8db62af26bec4db157935ee0328abc9af304dc5274d77857e293a6bac453149d35ce3c68a2c9ae3164458f4d6f87062c7a6b6c7b3140d35ae03f89109ad315b457e4d678ec222126b2c8b10cdd358e0d588289ac31d4c0574d5f87de0c226aec7910965356e07e82f09ab30efc08c4b8b918a2e2a544c465151129ce3f88a8987122a2265ccb591971337e5398cde975b2dac5d64c8d969a323261acb6b186932665ac8c9897a706ec5e94cef95ee33ba5ebcb5912e628fc5eb4cbf968e32fa49dcb43127531a65b58c6899272d1c6494c8f96c6323a6abcb63000935565b5805c9aa72dac1704b5d96ba104a6a8cb4710e5353e5a184b09a9b2d0c4174d4b96861dd26a4cb6d0b4d351e5a485e89a8b2d243944d4396ce082a6a0cb4f022534fe49b872e9a7b2d0c39c4d3b969e13f269ccb470de534de5b184549a6b2ccc0d44d3396c61c72698cb63027134be5a383989a5b2d1c0494d2b96d611fa694cb6b11812d965b287a49a4f2d9407a4d2596b20d8a691cb59116d34865ac81dc9a3f2d640274d1d968e16a268dcb590a21244648883f69a332dcc4644d1793ea02ea68acb730af5344e5b980ce9a232d243af4d0f96d6236a686cb470215342e5a3828e9a132dac0da4d0796d613a2682cb6b0671340e5b986049a032d640484cfd96b20e5a63ccb5910b52ef65ac8210953b2dd41ae4a9996ea1f2a66acb6b0c2533e65b58028924b2d0c10c4bed92e61dca535cb43100129be5a1847896fb2d0c2a64ce39686055a628cb5d0d392a0e586807499cb2d643244ca19686060a4d1caf11345327e49b845d16520e840ac8507193e1cbc650830294d3)))) (q (q (ReplayFast.packedGroup 6 0x3a046148c6d18e214c40e38d6114ea30845238a4b19113c061e68afb1b153bfe7708c331d0d3bf64c18d8a9def2afc0f44aa59496291c6168ef19dca2e1a60acc6b196a3b964c58b829dd72e0c5bf4d2793c227ac6938eeb078e0a8c77d8bff1dca28a45364ee598e23b947708e871ac229d46108b8518653b960e3853118d93bae69389db1dd6349c4f08cd7136a3b946388c2114ea35840e38531196e3b9c5d48cd91ab13bee53f89b5145237fc5488d991df63954558836718222d9c66b8a2901e6215c0458c151df2258c6068c71038e30a465b8c3b15ce3bc444e883b154a387260acee11d0e335c5498a1d142e30545148a6c982b31c44b78c211bca258c54d8a75180e35843db81c7185e14c465b8c6d15ce305477b8b6d191a308c3d38cb51cd2122444e8e1a9df729b47474ef994523be45368c709df3395466b8a931432287450b8c211bca29d46038d610f6e071c6178531196e31b44ae8c23089617946904ef79432285c692842b1a3530560998c1518721c4470d4ef5923a24ea755c92b123a25845788eab125624a448e896115e225144a381c91c3207a409582b11b822b1c71f89570b563bd2755ca6b0bf2194445e8dc51b820264601ce1b18062b3c4288eaa9deb214467c4ef39dc23a1c7408eec9873122426f82eb18712a967788a2918e230a4206894919f2171c5524ef1945231c461484df05d62a964b78aa518593bbe4da88df14f232a2776c9e1145230ec6148c6d18e214c45eecc2117ba071a775cee11d0e29fc4968e651cce3a046fc865b1ab22ea44b0891d12493b9e7738ee9936a276c53f8b8d176e31b45ff4ee792c23b847438ee70cb630ec6194ee7923a24ea772ca2914d92ea64d98ba91352392e5dc8901120e242c7254a0380163a6a6decabf1db933666ff8c6d17fd349e4f389eb0d4217146938cd8984b30946034e3794463a5a581cc2f1bae286450b89a9195e346c14e8b029a4f28a45364cd993c22ac41b38c1113b629fc48a89b518e23a3c4b78cd91dc23a1c54d89e115620d9c60889db16ce335c48a89b5143a285c6038d27180239c46b088d1011629d47378c251be9349e5b38a17143a301c4f08a7f136a308453a8d61038e14c46368bff1bfe3664468808b151630946058ee118663a1a66ccde501e639c46cc8c211bfe29d45ff8d6119b231b26f2cab106ce335c48a8ab7186e3a2e7458c20984b2cec1a18c250212379462c841d166626cc5958d27050a1eb45f085411c6e280c6de4d279656349c5548a5b1dc715045f04e8f8a7a3b845118e8e9dc3335c48a8c31178a29d47454edf943a285c59f8d369dbb12b46bd4dbd9b7a39065658e409db72fb44798d4a9db32c2c59989cf0e4a0a8c5f68e2b1cbe23cc6ef868b1a953a1e5148a231d0d3b5e4b68bf09dab3544769cde90e213b4611289209a4f287450c8d269d9f2bac4a54ecd958234e2765cce70a793b262e384df1b153b1e6cc88831a693b1623d8e1095fb277c4ee8afc9c9f36647274ec3953e31b252eca5914c2354a532ca6514ba354a68bcacb061a08fc68b4ec19d822e245c689db1bf53b064ed8c9c9d7f17444b68a7117e22fec29e4da1840a1fbc6cc8c6092c7312c53a89e11841350e48d88e91275355e63d8d571a860f7c16a8da112c5350e63d8d5707be350a75ecab31c593aee26787db04c2348460386f5187d2f7e4ed8c9c9227244c00584ad17bd2ae655c89129d7328242a88b2d0fde382c62b8bc09d5f3abc5464eb7953630aa75aca75190e04346254eb38b263412758cae71a193abe6d9830e9d5b2b9470a4eab9c7e020c6424ea993e2269c43e86371c16248414e8b009d4f27445f64ea59306320a72dcb8d07f6396a751cb2f178d3a865068b2f17553a7e4808907117e381a5e2c9e117893a765d98b8a9d37247c5618d7a9d33027c6a64c898912322274bc96d17cd3a566ad8e9397662fd25c4c9a7189a2e2448089071c0d3a46512853d1d1f25b45334e8d945628947434cff9542269c6188bc514ea33fc745cd6118013a1e6158e869d132c144ed8e279782389c73b4e8792da2fe25b2c6f516c9359674089951326263c6b28c2b1bfa29145248c489d0b30ac5fc4e819ca6265454d4e839cca24bc4968e831d022e22741c92d1cf13a066cc8e7f93b637e273eca7b00de133c6984e7b92ca259c684863d1a0d39e654789db176d3976497892d1cba276c5c48c9c9803071c62e85311802395273bcb051a3939d653f8b891b2939ce6198c2d1cd739ac5c34e719cca24b46fc8a8f1b322edc53f8e6197fe305c7304e6f9326263c736ccb518d639ae5218b829cd3101c6058c32971326c45c44e67953e31b45ff892d171a39745fa8bb3196e2a8c4d5c9db176d318663089ab0baa179c0a249ab934a26ac54a4e6594f21bac6548bff1cc72a8c730c53118d9397e5828a1113a22a3466086370a762fb25c4cbc3171139765c6892d1cb7276c6fd4e59964e382a713c8751c4d395e2d083c519a139564968a9096ef24c44978ced0ca607a45bb4e539326263c2448c389ca3394449689db176d39464978b8d1c9f277c4ee8bc316f53936375892d1bf235644978c6117722e345c48bb698832d8c5a38c40973f24d45998b9e9513016422287d51122175411987010c762a22601cb5316d6300a5cacb53142a2e525bbc8bf00b2) (q (ReplayFast.packedGroup 6 0x32b411b8a7d1a69245e5c28c3b03e226d47938f1917fe37fc4ed8a7f171a2edc4e682b70d9a3d2460589e11e16286c50b8b05173e34d40ec82371bca2e943818af7170e256c00e89169e931b3415b89cd13c23c9c7858a7f14523d246cc8ae71e963cd45cf8d2b1bca2c5c53e8ac50fae2aa46868cad149e1eb43a58a8a9e972d9c7734f49960a0a9c5cf4f47945229b27a2c95d15ca268a7a1c9db136a29fc5c68b851e4e3c645ff8bb71876196c78e8ba912c23bd27a0c6cd13a22e7a79fcb1717d93cf610d8cdc9de330b42d185411de13b8e2d18ee29a0b10345c14949929234125eecbdd0e053cee2cb8ede9e732acc73b4f3794fe215c26e8f371b31336e59f8cdb0b2e37547194f37994a30da79acb09109634cc799cd3508392f565ea8a689e632e6c7174f2f8b8e260c4698f2e9a67287450b8b09167634ca797caf51b153cb64168c8e95532e7c6958a7d03da304c5544b1f9a2e2c7a795cb951a553ca658480e5173d3c9e6388a2914d93c167828c2c9e4b31d469a8b1714d13c8e5058a689e0b0e442378ef09da724741118924922f0f346c5492f9baa38aa779ce73141634ac707826b08f62f82739c39108de2f825aecb2714d12e865218b86960727847454ed1925624a47688cf5157e2c0a77bc92b125207c477c8f1503d13c665528d269dcf24ac4948ef903d22afc7584c259bfe3662785cf0b13c23b847438c2517fe30cc5c28d26984b30945af8ee7074e13bc7708e871e163c6415189e913d629fc4da8a191436285c72a8dff15223c7c4b18d991e36321c6198c3b03e23bdc506809f173a3282745c5d106ce335c48a8c8718de3a2a5cec63111e62e745d08b5d0e061da45208be0984b3b9c78589e1184a39cc5ff8ef310763c846108a751ac2071c2988c6c9ce73b84743896f1dce3c2c78c80b71cce0a8c6128f1705d6137c7394f1794fe26d46ff8d9915ce2a4472a8ee91292386c70e8d0f12a610344a180fb0b561b946418de90b8e3c5c5794ee9825637042d58d0f19aa164c2e38c829dcf3c641e38a2914da3a3a4a4ca7f136a37fc5488d9912922b9c70e4ef7925624a478c8c251526179467a8c2302f63bdc7684f0b945229b46384f1993b63c6277fc43518f53c6678c8f1d17523bfc7858f191e3a2ea477f8809123a3b9c7778e8f1dc23a1c4b78a9b1e0607c432d8961184a3c2453f89e111063c6c6fc8ee91b3214c40e38d6114ea308449789311a7a3ac467a89171ded3b9e4b0891d1e3a309453f89b514522ffc6ff8a911dce2ffc7898a909dcf30ec6148e8f110636647738ae7128a250450f8ed319e93b9e69e8ca300aa250c6f48cf49e17399c404891d184a29fc4da8a290d4217147478c291e1630ec53a81f11ac2071c2988c6d17fe37fc5488d99125224ac67a817b03d22afc4748d7a9e37278478d4eff9dfe35840e3853118da3c6478e8ba91dce309453f89b517fe37fc54885c51b323c3c61d8ee118663a1a77fcf191e3a2ea47738eff184a3b847438a751e3e25bc5ff8a9b1e0620ec7908c21154a3c12790c96712ca342277fceff1e161a847474eff94ea35840e385311dfe1a847474f0f8cb607c47874eff984a29fc4da8a29185230ec32d81f118da2ffc6ff8a910b8a3bfa773cf191cce3c6478e8ba9123a3c6478e8ba912c23b847438ee717fe25bc54d8f030cb62492773cf191e3a2ea472a89e1184229d46b081c70a623b9a78fce5513c23082733ccd714fe32dc73381c71ac229d44f08c209ddf3c2c7778c6c9e3b3c244da8d591bfe27844ed8bff1bf23c6e4968d269da32bac6864b8f9c222e3c7684f1998e228a45364f1795ae342a78acabf1aab247c76e4ef982f633d25eeca41170d3bfe6cc8f0f96fa250467a4b0382f607a2693cc2118da3bbe53a85311ac2071a612c9e119ae29fc6128c711dde309463889eb13c2349c58183c705463a3c3fd8f0f170a3bfa787cc2112c629d47864eef9dde3c3c05b8cb71cce2f72786c16d1ac2071c2988f0d187622746368bff1df13c367708c331d0d30965148a6c9df32d4c5b38a7f136a37fc6cc8ae701e63be470d4eef936a35646ff8bff16ce28a44f089db13d6279c7778a791d8632a435085c51bf2366c4968c6d0a62071c6b08a75184231c44b78e37185203cc468808b184a302a787cd2716062ea47878cd71e1a31c44f08a7f1ac229d46108e670d4220247474f0d838e32dc35088091d1d30964f08ab106ce287450b8a75186e30946fa4f0f945229b2581c96f160628a44f08f091ab2276c6fc892d136a37fc5ff8c6d0a62071c6b08a75184229b46384b0397523b847438a9b19ae245458189e11e1e31c45148a6c9607071c60085311606349c5148c71185231b461d8bff1e1a220c4048e3696072c0c5148c2918da30ec5ff8f1315212c0e6368bff136a37fc54889e1184227ac5d48d2716be2d9c53f8a1d142e088c40480ff1e26258c7478c870912220c6cc8b030f6e147c6038ab704f21d2c65a8a8b18a60d446aa4f13913a196c4b0891d1a7a251448c8a1f1a863c465688d7a9e1f3b847438d6114ea30845c28c329e1b227432d896114fe26d46ff8a911b3232f44a2891d1a793c2e6738bfb18413c264da8a7919513c1e6b08c2114e9246648c89b3135224a40e48a729e0b3b846198e8696fb2df44a88a6e9e073b847438a291876) (ReplayFast.packedGroup 6 0x26a415b86cd122a3cac7928b951aa636645b38237080a2e945f08a6514be383c31588ef17da372453b8b17158a2c3c7148d0d1a822b8c5564f1f9e4e29fc5c689b51caa37fc5db8f1f14ea35840e385311e4e27244f081f11e263c2c53f8a29195a00243158c75172e111c69589cd1e1628a45828bed0d9a29b47474d2b9b323c5c6148e8f056e39cc3668d2b1aa62d9c2028f42995b3c4c4e48a131e1628a46568f271e3627244e6893503e23c4c5098f0b14fe2a4c5148c351e2627245098f0b14522eec7828a6d1d1d30d66cc8c351e2627245098a151e4e3c2c5498bf5136a2c9c66e8a6919622f3c5538ee309521794605894319e930d66118ed116ce30d451482b714da3a3a61aca6d186a3a3a656cc291d1e39cc7078a6908f632b278bcccb1e4e3c6c4e489cd126a07c47898a131e162a4c5148f1719ae112c54b85e518463b445b38ddd14da3b8c6578e8e995b2c646568be0986b39cc657c6cd1e553d2e5b389c9139a27847938f0b071e1b747a54f1793c23c9c77b8b67071e1b746058d339a6637924e4cf2713923c5c78e880917513c5e4ed8f1694bb2ef40fd8a8a9e2f3b847438f171e4e3b847438a5d17fe3bb46194a5d9e2627247938f1d175229747718b7513a220ec7708e8714fe2e344da8dff176e32bc61a883b0cb63b847438b7d1866251c7868c0a986b335c61a8f270cb627842428e8b08422df261acc350b2630cc6168c0b17063cbc5d04f17987630ca68dcbed0c6d24667688c22986b3c2c61a8d0f16d22d9c6ee8e2a9e1b16846874a5d9e4e3b847438a5d17fe3bb46194a5d93a2278441d865b1e4e3c747898f0b14fe2e3454989b51bfe2edc78d8a5d1846282c5938a69001218ac6178caf17da2da4425853b1bca3c3432d882d16fa3a6c48c4f0d99ae3c3453f8a19142e1e9c68d8b670b963c3c6cc4f0d9bba2d9c684894716f92aa63158ac517d932be4f08f2714fe2c245828de51b3203cc78749fd89ba37924e4c9db145227245368e8e939327247898e7313f9377650c8a27142e288c6178ddd1a3632bc14e8d4892933c1461949c993b627247708e8712923c4c7708e8715523c146194949987630ca4e4ce8f145229b24fecb5f145229b44fe8e8e9bb32fb41554a5d92be3bd2548cf3117752aa632d8ee11d0e3c9c5548a9117fe3bb46194aa993c23c9c78e8ba913fa3c9c39f8aa893fb1b344e889351e263c2c50d8a171352282c7928b95046e1c0c6a989fd14822f8423d87bf14ba383c0048dd91bb627240444aa99d1610845be4f439e8633d2682ce451b852bee5738a1e9a4f27946934ad595aa370a693ce551a4d3aae50c8a171d553bb65c28f1897232e447054943871e335a7a1c76f15153c4e7898f431e4e399c4a1896f1dc23a1c7768ee11d0e2dd4619883b113a3c9c78e8809175227341d38cd70e5a2d7c4ed89e1170a2bec6828c211e322aa453a8bff1e1a2522776cc3b1865250e4b78ee11d0e250c7768f271cce3d0c7898ee11d0e2dd44ed8d051865250e61d8c329a0b22747938a7f171a26d45c28c2d18163c647978ae917fe2e1c70e8bb714863412764c9831d913bb67938e671e863c4c77689cd16d62dd47708e8718662e144a18afb1e322aa478b4eed9dda3c4e7a18f271cce28a44b78f1318a629b47474f1392de3c9c78e8a2917523c4c4b08c29173e3a3a629c9d116ea276c4f08f271e163b847438a7f171a2a4c5fa89b518a62e7c15b8c3312ba30ec5c28c0b03e222746108f1915d229d45ff8c231c3a35846ff8bb70372071c2988bcd164608946608cbb1b3217947738cd6973f2dd47708e8718a630cc61d8c0b113a2ba470d4f4392de3d0a72fc7251cbd245658280d113a227847938f0b122a286c50b86cd056e2fb47158b9f0cae37545b3870903b20b5c6a98ba519ae37945f0882d0f7e3a2c5de8e9b03f61f945bb8a8a9d571c246904f439dc23a1c7a18c329df73c6c5db4f1797fe3c5c53f89b51bfe36644f08f271df603cc4258de49e6b3cd46f24eed9e4e3c747338ba9101224747708e871536276c53f8b8d136a3bb44b0865b12493bb67408eed18722ffc7558bb699af17441b38c1119ae24546068c0112c53b9e1c78ee69e873c9c78e89e11cce3c2c50c8a1b142e3d0c5af89d11e8e2bec40484ef17523a2c04f8a0d173a35327a3c9d116be3c9c5c289db136a29fc5c68f1917fe2edc6ff8c3b03e23c2c50d8a171e263d1c7a48e8e9e872e147938f1917fe30ec7338f0b1436285c7a18917139a39ac4a18afb1e9a2c145548d35181608dc7978bdc9e873c9c5c289db136a29fc5c68f1917fe2edc6ff8c3b03e23c2c50d8a171e8627347a38e8f056e3d22789c9db136a29fc5c68b851e4e3c645ff8bb718763c747898ba89e9b2dac4f08f271cce3bec78b4afb987627841c3884b170e37944c18afa95532c1461d8f2713c23c2c50d8a171a6a08dc20e8703194a256c5208de5170e2bee57d8ec8928727344ed89b514fe2e345c28f271e322ffc5db8c3b10762784785860308963a2c4b1826919f2343c21a8b670b423d2e6f28f35181539ae61682eb09be39aa48bc9db136a29fc5c68b851e4e3c645ff8bb718763c747898ba89e931b347a48c0b122e36647a58ae9139a22740f889e11e4e3c2c4c1801d15ea362c70e83cd128637945848b9f16ce33d27a5cb87174a))) (q (ReplayFast.packedGroup 6 0xe446244b9d975227846104a3390ae258a6b5c6b10c0628cc6b54b91939e112c2f28b9119412c0657183011aa1375e4f889a718aa375c5808e5892432c9c4904ec791963b1a6b3cb931a412e0661d848906b230a45c08d67148a29244c88c489e8f235c5e38b7797b6380264bc489192d33065068cc09dcf1b341e38cba9243248472c4f3f9c16248614e892099772a5c65d8f3f11e535de5b386dd1e522ada714c44b1c51377e4e88b3313de28ac4f98b091096377c69a8a99196235da660c0b71b9138a659385e5197537264fa89f1134e086c5908f3d11de372453b8c5b97d2316c0568e289d770d7c75d4b9f840a2c9c60d4c5395d6322a5d0cae309523542745c9d11612212c5f64f0d8f3212a476a4dd188961bd46508dd1001d3b565738ed5143d32be68f86f51515250e0998e169e8708ec7a18d4a9247248c79a8bb317122fd46fd8b8c986b273c15b8567152d3d0e6658b2900123372695c9291d3132b62258a96946728cc5f54aad947e161c5414d4189c6270c68f4a5f9b362a0462e8d539d262e2474a8d989d273a4c5474eef9796270c690492f937234ba79ac923038e14c46368bff18be31744fe4dbb93de28ac4f98b29142a2c144e885c51bbe32c454c8d771a6a010c6dd4a9993a20e1c5208ef3940e38ba6efc9d113de27cc50a80090c56377c0218bec9223043410f891096072b0c5814aff94162ca410d85e119ba3c5e64d8bc09def17144e88b0514162ca450a8b0b0aa23c2431b8ba318aa29745f688ef070e32c46ba4df9838e14c46af8d591d2a31745508c5f195237e271dcacb1c753d2e086821f1b653a665d98bf51bf524565c68e939d262aba768ca0912331fbc2a88a8c9e131fbc5464d3398aa220c58289d10d9a38aa4fecbbf19393c665d98b8a9bd70c1c6bd4a5d947628dc6c84a73917e29ca68ecb0703b23472581c3071b3933ee7468a2b187630a44b78e9118722a6a500c2e318b53c7e0998d7b1c2e2d545b68d2293532b0c4d44ec7852236ca78dc163170526a61838d9d026225ea5d3ca1f0c7a384a785c669141a2cb460d4f1d941a2b6c5728bab18452ad674f8bc29557074c3348aab156a352a630ce9f18c12ea65df8e5c93932c144e88ddd16921b347398a909e270e1c5f64ee19dc23a1c78989c917fe25bc5d48f1d18e12ea67768c329e3b28a45364f139dc23a1c53f8b8d136a3c4c78e8ba91e163c4c7708e8714fe2e344da8ba71e263c745d48ddd07f6399c496891d169229fc4da8a1b142e26a44f08f1b13a21b347398bff1bfe36645948b051d8e2fb411b841d10fa054c3158f1f14d237944ac8a01141e1c0c5af87db0e7e335c67d8b03127620b473b805516ce0b5c6f58a5c974f2edc5ff896f1dda30ca785cf0b1bba28a43698a6d1d1d3c2e5db8bff12de3bb46194e9b80163a6a789cc71145229b24e4cddd14fe2e344da8dff176e35642698ba89bf337e478d8bfe9dc720b426e8c789c73260471c4f1f943a285c07281d9180d37764b789db1bb93c9e5948bf71936324a6eecee11d0e37747938f1f1dc60e9c66b89c9139a2d7c7898a131e163b847438a7f171a2a4c4da81f1174e30cc5c28f1917fe37fc5db8d9913fa00243158ccb172e2a5c6998f09123127f653f89c91e3e2d7c7938ee3074e335c5d389b51dc23a1c6198b851e322ffc6ff8d99171a2edc0f88f1314262a4c4fe89151da1377661d8c329da3302c611808b1da13b8e7718f271dc23a1c6ee8bff1dda30ca6eec9c91e3e2d7c7938ee11d0e29fc5c689b51bfe2edc6ee8f2716be27247708e8714fe28a40dd8b03186629b47478e991b323d2c77b4ddd99ae2e9c6cc8ddd001218ac5cb8f17186537767938cd71e3607c44e48f1314263c2c54989b51bba2d9c7688c23164e2bfc5344ddd9e26272450989fd1e4e335c7858a291bba147c7798a6d1d1d3b8e61d8ee118663a1a5d3c9cd1e26284c7858b0516520b1c5d38a971ce63b8c479819f17da2e6c6f38a98974f284c5dd82c7174d3a667898e73139a284c7858bbb0012332c74c4d3396ce34cc6ee4aff9426285459385e519ba32c45534a999962295454c4d3393c22d9c0798d3293fb3c4c7858b2b1dc629a266dcc791a0212b438f81e89e3f3b847438f1f187630ca79dc5bb19bd3c7e7938ee11d0e3c7c7768c329e3f27244e689e11e3e20ec0f88f1314263c9c7858a7f171a2a4c4da89a917fe37fc5db8f3b19b600243158ccb1bae353454b809f160609a47848c2313fa366457f8ed116ce03cc79a8ddc9e7b2c8479e49fd939a27847938f0b160a0b1c5f68cd716d2212c4fe8d089e133c9c7848a7e99b726d45ff8dff139a27840f88f1314263c9c53f8a93143a285c48a8c2319b63b8c4978d991dde3b4466b8b6701e637746f287b71096301a66dc9e11e263c9c7858a7f1776383c6cc847b1da22f840798a4119b63792497cf131e16286c50b8b05165232c45f08a5314aa24bc38149159e26284c50a8f271e1629fc4da8b2714d233746588aa71e131c942f28f089e7726d45ff8dff139227344f0883b1e26284c7938f0b14fe14ec301844b1606335c1348eef1b322c145948bed1a6a18ac20e8bbb19622dd45f08d0f1e7627f2784cd9919ae3bbe42b8ef69e3f27247938f1f17fe3bbc7478f131ce63c247938f1b1bf2273449a81f114263c2c53f8a1b142e) (q (ReplayFast.packedGroup 6 0x2af46e38da5115e004c2ab8ba117ca086c5ad821b164e282458589d11666358c2448c4f0c6e2f6c5d18a5d07a623bc6cb8e110a8225bc7b08aef196a31dc6f94b5b92c6088c5be8b41084225045ad8d5119ea11ac56988570dba38844cc898d19123d8c5e38b6d1592299c6ed8c7f18ee37ca533c009194e35d45108a669ec718dc5d18a5d1af13d862698cbf1aa22d9c4a08c9916be29ba76aca090aa2134c55f890318ba247c56389891dea34f46a1896309aa2d044a289411afe2af476a855719c22e846a88c4f17ca2b34187821b1b862ff47afc94d04113d766988f5b9a6e151461f4f5993fa3d5e4af8aeb157e247c2698f5715d619446df8c8a9eaf34f44a78941157a155c6a84f559206317448a4f5384e236727a7c1d308ba283402b83a1165a3c2c2a88bab13f60c3c5fe8db514c214fa4c4c91d044624ea76cc0ff084229aa673cce7149229b25dac2a3160a284c5fd8bdc992f2c9464b4bdd965232c25fdc9d1001218ac6658bed0a762a5a673c9db19ce2fec6108a751ac2071c2988c6d17fe317c62e8bb3135e2a145fa8aaf171a2ad45bd891f19e22e0444e865b193a2f744ac8a0d141628246308ce11e320fec572898497bb339c5fd8c2114ea35840e3853118da2ffc62f8c5d17662fd455789d117ba2c145998c9d135e2a145c68ab516f6247c5638a9519e22e0432d8bb513a22c146738bfb184229d46b089af150a2ad454a8b7b17023b6448f8b810266196c4a78d7b15a2322a76ccc610cd21ba41518edb10963a6c55b4bb59e322c2c2a88ef7176a338431b8ba315e229746cb8a41070e35b476c894d18c225846c284d51275261669e8945143d2b665b385cb18f62bdc60a4eb5854619a45828e2b17da332c0a98d4f1d3f26fc5e04f3990963ce264bc5e117812e065c0898d192d2f766738bfb184229d46b081c70a622a144d78bdd149231b45ff8c5f18ba2ecc5fa8aaf171a2a3c55a8b7b185230ec78a896313b63a7a6f1c9c110a93a7e0f88a751ac226bc5428aaf171a2ad45bd8abf152a31746788e9f193a27446f18f19141215442318eb518c21ba42258ca1172223cc0078adb164e2c8c61e8ce117ca32643cc84a916ce342a5eecce717f6308453a8d61038e14c46368bff18be31745d98bf5155e2a3c5ee89db19ce2fec6108a751ac226bc54281c70a6231b45ff8c5f18ba2ecc5fa8aaf171a2ad454a8b7b19e2327459989d115b23c544b18de31e322c2c504855108c63ad463086e9089632844798a5d14d92f766738bfb184229d46b089af150a071c2988c6d17fe317c62e8bb317ea2abc5c68ab516f60d645ee8a3b147228dc54d8985131226345c08f1512c6276c7a74f5191e62e5c3188daf13b334dc4ec8d309d6b118c78a81f10cb62afc48f84d31af62e845aa88e917ca3c3c5378b2316ce10847058c871d6a2f6c24283d31a41378e0f8865b13a229d46b089af150a2ad45bd8abf123e2a5462e8cf115d63a6c6bd8cbf156e2d9c4258b09129e318450686e90a6a112c6508edb001e02dc61e8ce112ba3c7a4a7c95f1a852b66644899917013d3e53a8d61135e2a145578b8d156a2a5462e8c9d166627447a789d10266196c53a8d61135e2a1455a8b7b157e247c5638a9518ba33c45758ad91d3635ec4a78af1156e350c70a8ce110962c246308b4b141602dc71786e91bc60e327a7cf19161628242a884631b2218dc236870f189e382c3398b231c192f7630e8c2896372c6c5f64f4d96662c144e88ef29e832c147a04c5b94f232a26d4cda9192a316a59ac9ef13e62cd4694ca411b213b3636e8ecc9e53133c5998b091d163ca47188a990cae36dc52d8d2899ef1b7467b4dd793e231544908dd698c726546318dfc988f2b0c62349178e6e34b2712cc23146b2cb450485511c16315439b8e769b672d9c53a836705ce13746fa8c3711462c1c6964b03960604c44bd4e7f93a21b3479c4e518aa2382a64dc45d17ee326c5e54f39960a3ce47164bc38ba20d9c6088e6513c2308255acab512162f0a732c92d1cca39445ff8c6d0a62305c5408e7f1ab136b66d68c951b6634ec51a8e249ba314d44e787bb1ba137de4b68bf898c712244c9898f18c6290c6fb4b9f941a2e7a500c9e1184224b46368bff13552d864ef89dd156a2a52627c551124132662318c99189e39d2798cabf19ba3cc43158c4716cb3a2c61b4d3f8e8624946848dc50131311e1838cf713c7371c0354f499ac229d41b38c11181a3d241b38c11181a358453a8b6713c637d460481af0c56383c1c8846f188d3d2669c88ed1bea11c44f1c1c50a02278a4d5c9ab1719278e4f187051e9234fc1b788430cee34a45b284cf16c131a64e886cd0d420d445f6865718d126a62378e349c9b2bac4ee8e8b1c9a30dc48d89a8975b0e845058cdd11de29dc0048ddb060618ac72e8bf51ac229d46188d6518e63d246fa8c091a722d144768bcd175a2804520846f07ea2c4471e4f49838a14046da4c0996ce2e5c6c68d6114ea0d9c6fa8c3f0e9630dc2678c08975b0e841a482e31b6a31fc2148d96961f27445058cdd11de29dc3158e5d17ea265450a8c311ac6359463986cd0fb62fb458d8b0f14ba37cc6fe8bad16ce11c469c8df5168a23b45008bcc9e63274453a8c3110ae1b746398c370d9a1a846538b091e612eb64e88993131e1b343508bad1e56) (ReplayFast.packedGroup 6 0x3a846f38b19153a38f279ccc9d17662fd2774ca3914762c2c2a88a5d08da0e325f9caf1123e2b1c47f8bf294672d7c2258a331dd1255e61d8c73186630aa6becae715e22afc5e2891f158e23fc4ae8def18ca3adc6c38bf39306137c5f94d87923e2b1c47f8c831b12361c6be8e4704e2255a5f9cc7f1c353ade75b8c729bdf25745738def1e893af65828cf70d9a3af2722cb271c892c0e5d1800f1a2f1ba46504c499442303a6fec15d16463cfa657c53515d6273455f8c21089632b4479800f1d1630f455b8a6702621a3c70b8cbf16da2d9c3a58cae9bdf0ac46f7897a9d273a4c4938dfd1ac229d46108a471912249c6108a4d178a358c4b78c771be537f679a8e92950712b47698bf99bda015257fc13112f533de0a18709179528164e089bf04113a4e7498d6114ea2f0c7498d6114ea2e7461885d106ce304447f8903123e305c2988a0118c2281449c8967125a259472e8e531aca31b45998b6117fe2edc67b8a8f160a274457f89d10a6231b472e892d17fe2edc5478b3317ea265453a8c311ac6050c4ad8c23161615445048a8d0c6e297463b8df295ff303457f822313a22c144ee8b3314ea30c46b289951326263c48f8d6312be3cec5d88bf9150624945108b0d1be637f46248387167a2fb47178d351c5a18ac20e8d17196e2b942338b0318e62fcc61b4aff98462c2c59687ef1dee15445048cb7151a258431b8c551ec61cdc1c38bed1692220c6398db31a7d28167498d6114ea3084523896f1912358453a8c21149a30c46b18c771be5316e62d88de97e7076473e4d179652282c79e8d1717e5256e0a189d1160a14c448f8a751862257c5d88a8312b628140a189d1160a2ca457f8bcd15c2314c79c4a05996e28145af880901fe13546398c6f0e121b340868bed0556348468f858716da337c5fc4a0595ca257c53a8c31123e2a0c4928c5308ce30dc6398f3316322632629ca670262322a5d8c95f123e23fc2fc8651117a38fc6df8bb11b3a2b446454bb19b7e247c56382711762370a5bbcc47186d2a0e5a48883124a2024639495b923e23a44ad8b4912493ce661b87cd1e71256e53a8c3100160c7461b8bf914f63cca67bcd6114ea30c42e883671822240c60b853118da35947298e5d132a264c4c7896b12ca24b449c891f173a2afc4e88cf713a22afc47f8d6114ea17441b38c111206305c2988a0116c22ccc5ce8c3112b62afc48f8d6114ea30c445e8a8314ce36744ac895f12c230dc5aa831d184632dc5fc8c4f14f628fc5bb495b92b62afc48f8a751862257c6d18b490fe631cc6298539140a32da629cabf1b3a04c4629495b984635fc5048b0b1ac6313c31b8a5d18ee37ca67bcc0d044612b46ce8ded157a22f4457857f08d633dc4a9895b130230dc6d18bf91612212c5a485390fe6288453d8d351c6232dc63989a91b6d35fe65b853912c2368e48f88fd1a7a249407f88e91c46368c6be4b7780422dda502ca7518622d54005831d186e2fe4584835f01ca288453d8d31083a042469a8a4f140a11bc6134a83957e247c6b08a751862358c6088651117a36fc5338d9d186e2d54256831d161230345fc8a2114f632146f98c231bfa0084624807d147a2a0c2c181091eb932466b08c37182232446064cbd89a62bc44b0893b1a7a13544a28c7f19793216575897a9d2726bc5428da5156a2dec47f8c611d2636944d78a85156a2dec4818c5d17522a544f08ab912c6321477b8f1912be35fc256891f0ca222f46df8d9d15a2322a6bfc989193a2ecc5fa4c85959233825d8cacd12f534160108d72926720245354cb398aa32cc5e380211bc1391666e800911de31546598bc70042374a64cca090aa23c245ed83d3061e18dc2428f4b00463262564cac912c22bc425682231752247c56388ff124a17e432888bd1b8236745688e451346370c4c1896f19053cee256891f13023cea55cc9af150a369455a8b7b120631744f08ba91842247c55c8b19165233844998b491a0924ce7998ab700162b0c6be8ba9120223fc68283fb12652ae64d78a851b4a2ad454a8b7b120631744f08ab919c22b246824f3393a22c144258f33176134164b08af11752247c56388ff1a0a2bc448f8ac711fe17e432888bd1b8238fc642898304e2367456889a312de265a682c9251a7a23a426a8c7f1eca287c5688d051afd3d964a289fc98ff04ac1588e3f12ad2ae60a18b59175230842e28ab914ce04c42e28143160a3bdc57f8f1917ca2b846454ab993a22ae2533c91f00162b0c6ce4ac987f632745d98bf4931b220c4c64d298c6e34a47b1498d8e1239fa710c3fb143d2ae655b8ab91e713d862e28b2913a212b40058963156e2ae40a18f389b4b245462e8df915013a4e47f890318ba3a4c7aa8c61120631746d28bb317e92d6e48f8ac711fe09c46a186511c8a370a7adc4ad157936964818c5d1eb226bc5428f55156a2a545d48bc51ac6278455f891f1202339c29e8c9d1e32134c59989d1161615445048da5161627445998c21157e247c45e80551b3a37a45aa84ad00162e844b18ab717ca118c4258b091646382c31b8d8d172e29746cb8b3f1eb9369676a895312c233845938da514122c2c4e88b33184224045aa88e9095a002c5be8963156e1084627884b1612321c31b8bdb174612146c68b9714ba0f4c6bc8c99167e3d6a6d2cd7d1bda))))) (q (q (q (ReplayFast.packedGroup 6 0x23fc5008b610cd2358448f82550ba20d9c6088c2112d225941518b05141a1ba46a58edb001e14ec165884b156630f461b800b15862de476e8b671dde30326fbcd871206357c5ce8c5d11fe17441b38c11182e14c45008b611d2637dc64989e10fde2c2c5998b0513a215445048f131519324e47f8a0116c217446498d61123e0f8c1b38c1112ca25ac72e8c6d18463a6c61b8f33181a088c256895508d5324e4f08c209e673a2c0a981431e662c646494df78a6228046fb89e1165a23fc5b087ef16162d245ce891f158e196c59989d10b8a32dc2a88a0915e225847058d29129a361426a89249bef2e746fb85310266397463685c518462f6465b4df793c230826c3cd5f0ba20d9c6088903182e14c45ce8c5d1d26361c5c98e930ba20d9c6088903182e357c5ce8c5d1b0e23fc2988a0116c2280c6fb82051422273c48189011ce22ccc78a8c0d0dd215442258ee9194223cc0078ba317a2059c0108e749bef27846104b9391fe28045b085d106ce2e4c4e78d61120630447388f15181a283429a8cad1d362d944794b9393c2308258dc44b1635280e47f853114022d845ce85d106ce30445018b49139e14c448f89031cba39c405b8c6d1e2a32dc6118c0d141a1ba429a844b19422e4c78f4a0393c230826c3c8ff0a6228045b08b9d0ba20d9c6308d870a62280447f8c6113c22d246b088ff0a6228045b08b9d1206196c2e88367182230844968e5d1ce231b459989e713a227ac55f8f151406303461b8da304c225644af8961184632dc5858df69b0f35fc4f08c209aff358429889030cb630444968e5d1ce231b455f8f151406303461b8e8b0c6e32ec61184631412154472c8d7e997704cc4af8c8497e7235c4098d9493d325944b48b670f9a2de461b4d5f94ea358448189af150a3d5455a8a950ba20d9c6088c170a62357c65488df13c227a452f8b0517e6273433482a3141a1ba46a58edb0c62003c665838717fa36ac5598c9719762c146c34cbb9c1a28e46ba4bf394ea35844818c5d0ba20d9c6088c170a62357c65488df13d2297c5828b33135e2a147aa8ab5152a278447f8e9318c227445f98cbb1752278448f81331ec23bdc78c895f1af62b444bd4cbb99c232ec78c8b0b141215447848f138c6e3c4c7b14cbb82662f625f9c90318ba274459989af150a3d5455a8a9513c2247c5638e93113a196c5a485c519c22bc44b08bf31e322c2c50485511e1234a44a68d8504e232ea5f5c223124932ee44e865b1a7a35ec7b28ad1143d2fce5728d3d1eca287a4f4ca751ac2240c62e8ba9178a26bc5428f55156a2a544f0891f11fe3a4c0f88ce7157e3c544b189e918c2273429a844b141a1ba4650863111e6003c5fe8dab1b622e8c5f980b71d163a6c55b4bf399c22b9c5f98a751ac2240c670844b1eaa317450689af150a2ad454a8535139a1ba4650800f187a2e8c4798b3316923c7c78c85511dd22f440b380211b292fce7458bf3156e3c642a88dfd17a232ec706816700421b3442a8c0f17d6051c0798f4b168a342a78fcae7157e07c44ae8eb116ce3c7a4f4cabf14ea35844d78a851eaa2ad454a890318ba247c32d8a03156e35ec4f48f5911d23a2c78c86371412313c670853912c224924f4cabf123e35ec5aa890318ba2c2459989af150a3d5455a8a9513c2196c5a489eb13d23d644748f19124a2c2c504896119c237de62786371ec636345cb8b3f13b13a4e7498bc314ea35844d78a851b4a293655a8b7a9d273a4c4b78a4d1ac229d46188df71ac637cc7298c76949b3a4c6b08a75184225bc5268c311ac637cc5238c8918ed2bfe6ce8afe97af2b9c55f8d631be624044ae8f391a1a35445b3808b168a318c7638bd71ce92ebe55a8a9497c7315c6d94b1b994234160078b9917462f440b38d049eb72afc48f8f5a9e732bac4078dbf12f537de6b28a211bed3c8655f891f16be112c60684ad10ae371c04c8f209d273a4c4d78a851b4a2ad454a8f39054619a44e789e1160a28343748edb1a960e1c318800f17fa36ac5598c971b0e38346db8a39947628e40444d8797fa2ca45e089c11b6e255e51d8a3907193ce62e883671822240c60b85311abe32a446f8a5f1d2626bc5428da5156a2a5462e89e119ce3ce44ab89cf0dd228345998ba918422f146c38b1b01d632745d98bf496372c6c4e78b9f1e322bac3748a0d157e2f8c55b8b091d16212c76d862b0a6a3cf44b18be5175e2e8258dcc9d17662fd26c3cd8718920adc3668d4d11e62c6c52e4d879b0e30ec6398c331855255e6708f391d2626bc5428da5156a2a544818c5d0dd2283459989cf13c22fcc78c82051dd2306c6a58b170c623b6c1c38db69afb1ba450689cf161608142a8820908da2ff46c886310fea32826f7c68f1d612fce4ae8bf297c72afc5f18a670d1d361e4e782b70d9a3534479819f17da2e6c58b8a6908de365a53eca7d17d92fce5758abf1752247c5d98bf5193a32bc4b184ad1b3a04c44bd4f399d2626bc5428da5156a2a544818c5d0dd2283459989cf17522f146738b49016e0f1c6708ae71e7231247748f1912ba2fcc4b78af1157e37bc6c34f3992063a4c62e80b719c20f1c4f58b491b4a2ea44d78a85156a2a544b78f39178a358c7498ae71afa3c646f982050dd228344e7895718ee32246328c391482103470e8a3319422c0c479819f1756) (q (ReplayFast.packedGroup 6 0x220c65b896117d6196c5d88e811846388c3f78b2d141215445f18d3e946b28d411189d1160a247c5c2892d1492257c5d88f3b19c623f45618c3710963a2c716862b18b237b465b8c9b17b207647424a3598461fbc5048551146a3c245b38637188e2d92742ce7d18663a126f6ca0b17b92f8e5f18f0895f72f0c74985d106ce30445258c211cca240c60b8531140224c4630892d173a2bec7498a4b178630842e88367182239944818c170a6231b472e8abf140224c46308b61173a31746b0891f12d625946188ce708f6282c6f6853118da282c23d89d1157e2d1c5ff8d61125a249c61883671822257c5d88aeb1e72368c5a487f31afe278c1c886cd1c1e18ac7268bed181a2c5c5874ded98462c9c6f68b27141611ec5c2896512ce292478b8e4519662d045a486a10012321c7628de314dd37b66068223095a36f46f68d65115e3cc42358b4912a62a0a57dccb712c23c9a6f1cb750cb63714740809919f2388a5e1c9db178531ce5a484311d62215c6394a5b823a282c02b83a10c62067c5fe8b9b19a6296c52c8de31b69316e5d98b8a9da7273476949fd837227f27accab3192d2f0e5e18e9314ea35844818c5d1eaa23fc7ac8c61139a26bc5428ab5152a2ea448f8c5b14922bec74d8ab71612212c3748a0d19de297c6de89630a6a3b5478c8caf8aa22c6a677c9cd0cd20a8c76d4afb97863a4c53a8d61120631747aa88ff1eb231844e689af150a2ad454a8c5b1492339c57d8e9314ea35845e18f5511fe3d646308903141a26bc5428ab5152a1ba44e68c5b19de2f0c53a8ed5189612b47498d611eaa23fc7ac8c61120626bc5428ab5152a3cd448f8abf1eb62bac6ce8557023604c416d8caf12ba25ea657caeb14ea35846708caf156e1b7465f8d0d1a8e0e9c27c8ee299df297c3348b0505462ed476d8ce1109625745728ab714ce04c44bd4afb9e322bec53a89cd1ac226bc5428f55156a2a544818c5d0dd2283410285511636312c5cf8ce109122ea45e28abf1eb6155c2bf8d5f1836352c58b8b2f11e62fb47458b690d9a2adc67786dd196a3adc7584afb94be3b4e1518f0a9d6f051c75b4d5f98762d241e38eb110ae30cc7114b9f939a02dc5cf4caf88f602dc50686e9139a2c244258e8b1db611b431589bb10aa29647074ed59d2629d46b08bc31eaa23fc7ac8c61120628344d78a85156a2a5437489cd18b6292429a844b194223cc007819f17322acc61e8ed51d2629d46b08bc31eaa23fc7ac8c611206317450689af150a2ad454a85350dd227342258ca11752247c5258abf15d632bc50685350dd227342258ca1033e2e6c0078c3d0c622ff447980b708f632c47458e0f162e2adc52c8bed14ce21541658131169627146af894a995f33844ae8bb317ea327465789e713d63b4c3cc8af10c6232540078a751ac23d544818c5d135e2a1455a8a95123e2b1c47f8a4916aa002c1388ab718fe3d4457d8b19162229ec5a881b91ba62f94465886917d13b4e6ce813112f53b5652f8b0505462ed45f68f3319c20b2c55b895d15ca299c0988e1716da33944e18291178235cc58c8aac990f20246434f5997863a4c53a8d611206317462d8f5914be3b5462589af150a3d5455a8a951da62b246704c879866388a769c223123e292c2e28ef714163c645ee895f0c563a2c55b8ac314ce22f44c488fd19c53d665e18a751daa312c2568d61135e2a147498f55156a2a544818c5d123e240447f8f35157e3d6c6ce88bd1eb23c6476985510aae088c5d4847b14162c9c6c18ba91496134c5d08a6f17ca2d042108941190e33d43b4832f10aa2a2c39880a10f7629dc69d4ed399c2258429c8ed29dab29d46b08f3518b63b5455c8a5e9dab29d46b08bc31206317476a8bb317e93b5664e8bc3157e29d46b089af150a3a4c7aa8ab5152a240c62e8ba9123e3d5c78c8ed514121544269847b189e2c9c78b830f17462d044df821f192a23bc6438e1114ae03fc69d8a6f17ca01546f48ba09dab3384578896116b62fe476a4f179412154423d8c4f164e0c3c5d18bfd11de215452c8e109d27276c7494f1f9c463a04099897a97af247c78f8bd698fb056463e8b291e2d2eb63288dbf12f5371e11184ad1b8e18fc2354cbb967a38127a9c91f158e23fc7a94f2795e2247c56388ff157e3c9c7a9c5f90ca222f471f8f531b852de61c58d3097b3388c740813317b1326e40484671249314e5728bb11ac229d4618891f126e30446d18b4908ce278c67b8c0d044623f46714cf788ba050c67b873702a630bc6c68b971d76314c61b4f27957e14e46d148fd895a247c6ce84f911f92fde5fb88ef15662ca4283845d123e050c7938c9b178230dc5b38ac500162de257fcabf13ca358453a8c211862247c49b85d106ce30445d88aeb1e72368c5a487f313c62bfc5758abf13ca358453a8c210ba20d9c6088903182e14c465d8bac95ff30342568afe975b1f6c5ac8a0b02b20e8472e8bf5132a264c4c789e5175a2cac5908f491799278e7118e81026625ea5bcc9e316f13ade6248eb69c4731246158c729d6f25bc75b48fd91fa0b6c3aa8bd31c452dee55f8d7a9507247c5414e939d262f0e5e18a751ac226bc5428b7b1b4a2ad25f5c91f17d539165078e449abf2db46724e938ba20d9c6088903182e14c447f8e931abe2e745008c5d1b0e37dc63089e1139e) (ReplayFast.packedGroup 6 0x1a8459a8d6f1d2235d456e880918663b145378b8716ea07246c085c715e534ce32d891d17122e347a98dfb17662fd2752cc3b18663a327a9c4d31937072469e4e9399ce3a4c6b08a7518422f14746896f154a30ca749c9db1d2532f66cc8bbf1ab53a4e6738e93135a269c54a89b1197a339c5508c5d1aba2ffc37588df14be27846738aa118ba2e245c68f2719c2326c63f8dfb17662fd264dc96117122e3448f8bc513e22e044b78bb317ea37ec72d8bb11d3a2cb45048c9b15e2247c56388ff0bf219447a98e3f1b822b446e189a31d49326e64d89891d22258c6998f3e98ff227432d896115e2247c5ad8f11130b25841fd898497632584578891f158e23fc5728bb1127634f426a894518fe287a793ca0b1b753a4e7498d6114ea27846104e9393b6339c4d689a7152a26c465e8ce715423a4c7938ce119ce2a8462e89e1168e2e245c689d114963a747ab8e98949728ac5938a0f1d522cd46eb8d75001232c2749c91f19ce2f147468e931496358453a89e11841292e4ed8ce7154226b44d38a951362292c50a8ce7154231744f08b49168e26b44d38a95136227bc4f88df91c9627446d18e9d164e283c79f8ea9166a0c3c7b18da717fa2eb2525cce11e4e32f2749c9631b7a30ec6194cbd9bf2392a793caf1157e247c56388ff12c23d4c65e8f26975b11ec6644da3957e257c5758f57175a368a673c5d106ce30446738e9314962f0c6188b9d184224c472e8e651206305c62e85311ac228046368bff16c22bec4968c61081e273c02b8a0d1aca3a0c2e8836718223a4c5258bc3184239944818b9d18ba247c5248c311ac637cc4ca8c770ba20d9c6088e9314962f0c6108e651aca240c60b8531140224c44968c61139e31b472e8b6115f6103c5ce8c5d1ac230c45248ce70a6a112c6a78e710c6223cc0078a5b184636bc5cb8c3d196e25745728a35186e3aec4f1814717ad31de6068dbd1ca631da741ce8308ba19a47a78aab1e86352c6118b67196e18c45fe8db5085221ec5308c6f10aa2d2c572895d1d5a3c7c6df84ef0b5639ea6b2c5d106ce30447498a4b178630847328903182e2e7457d8531140224c44968c61023a32dc6368bff03a63a0c2188b491cba28344e78b61081e31746188a4919ce359460685350896328431888f3001e30f45eb8caf18452f5e573895d17ae278a6b2cabf123e36f47ad8d650aae31ca643ca7b1a61353e4e7844b1a9d24b67498afb14962f0c61085d106ce30447328903182e14c46368e5d00ae24c45008bff16c20e845ce8c5d125a30c46738c8712d6321c7498afb14962f0c61085d106ce30447328903182e14c46368e5d00ae24c45008bff16c20e845ce8c5d1ac2247c4b2892d12d2282c7228c2312be2ec457f8e8308ba37b464f8bf7001229846068ddb0446215467189bb11fa2b1463e496b996e25847938e8308ba25ac22e896100ae0e846b0891f170a29246088bb118a6326c5628ac3186e3cec5728cf717b13cee6068f3b17b210a40ec8db506863a124b5cc230aa22824784830f17fa36d45308854990f3a4c57d8a4b178630842e88367182239944818c170a6231b45ff891f149230c46b18df3125a2e746738b49190e3a4c5258bc3184224c42e88367182239944818c170a6228046368bff16c22bec72e83a1173a317448f896b12ca17147418abf15fe308c78b89ed181a254c6e34c87996e25847938e830f8a321a57fce9314962f0c61085d106ce30447328903182e14c457d893114022d845ce8c5d19ce257c57f4e4595f63a4c5258bc3184224c42e88367182239944818c170a6228046368bff16c22e7462e8d61123e29246188d631be61cec7228b27141e30346588223001218ac4778c5515662f1c5b68bf31b3a3a0c22e87ef17822f2c5838b6716ed3676256891f157e36f46ce8c6305b60e3c63c4c87970a265464389250cb6394c63b49ed95f627b45a485d106ce30447498a4b178630847328903182e14c46368bff126228045b08b9d18ba247c5c2896512ce30c45248ce70b8a2c9c3828a0f1d062afc5418c0d196600246438e111bc62492738ca110dd215446828d4a95f72f0c2e8836718223a4c5258c211cca240c60b8531126228046368b61173a31746b08e5d15f61ba45068e7115f63a4c5258bc3184217441b38c111cca240c60b8b9d18ba2e4c2e8836718223a4c5258bc31842399455f8afb1206305c2988c6d1cba28344988a0116c21ba44e68b9d18ba247c5248c311ac637cc67380b7196e357c5ce85d106ce304405b8cb715ce14c41e389eb13ce2d2455f8b47141a24c45008b610dd227346b08c31169a257479c89e314063ac47908def0116215c61b8c63181a098459d85351ea232826afcc23040a154458d8c0d1b7a3d6c2ab8d5e97272d1c5258c210a6229246188d631be626545c98e5318ed39c67388669160a2ed47698cef196e308c425895d15ca30dc533813112f528d65338131190937be55f8a6701e637ba57dcbc30ba20d9c6088e93149630847328903182e14c44988a0118da2d845ce8c5d1ac2247c72e8c3119ce318457d8e71146a14c46368e5d123e2fd40a18abd123e29246b18df3170a26545a485c5110632dc4b08c87124a196c7298c76957b3ccc61b800b15863a6c55e8d650afe256c4f48e24946b303451a8e5d123e25944b38b490b8a))) (q (ReplayFast.packedGroup 6 0x29fc4da8929135524ae53f89b5125626aa4a4caa501a204cc6ee8b4909f2385c5728e67177618ac1d38ee31d16379276ec91f1db9272609989c9145229b24e4c4f91d1e27247338aa995ca257470b4b95945229b45ca4efb84de26aa5cace87172a381c1638c711a4e399c66b8ae512ba13e470b8133187630ca5cace8716ea381c1638b951df628a45364efb92de31c46938cd709f2299477d8aa906220a8466885a112923a3a77dce8712de29945ba8efb15da13e44b78e5516a62d1c5a18ddd02660c444a58d1915ea320c0e8897d19a224d42d08d449df730ec6194aa99d0e30ec6194d19862225f468c4a659d0e30cc7788c0a972b28a45368e8717fe25bc6388eed186530966128e739bba29fc4da80eb1355381e5148e0714da31c25dbcddd14fe26d43cc89aa9c0f28a46938a6d1d0e37745a48a7f171a26d450d8a171c0e37fc6cc8aeb139e276c5db893501d61e647478e670d9a39cc5098f25172a3cac11b8b6718662e9461d8be103e2299465f8aa91c1d349e53c8a7f171a2a4c4da8c23180a349c77d4e079d0e25bc5ff8eed1865242e4b0891b0cb62dec47489249c0b161c7024f47965e2ce47a34aa59d0e25bc5528c329c73086c7084f1182663c446454ad7923e3b7456b8e3892ff25fc4a54ba9957e35ea5e2cb2d1c113bfe561800b15ee1e8c77f4ca99a9a26dc54b4e3982fe38e2762ca0b1d8931866268c6099032e3454f8bf5155d30ae6678c290a792ad64d78a85152a25c455a8c5d122932c65078b2717da18ac6584e8786b214f44b68c311d0e339c6158a2117e130ae6188e8719ce30ac6404e6391be1bac5ff8e6314f232a2618cc3114ea35845e28c0192e230045d44907920e240445f890b1c0d29364d78a8514992436486892b1cc226aa54fca9f176631b465b8bff18be305a692cd250fc6347a6aecd5d12e23172673cce7154224e467f8e8d170a30ca550cce71542393c62e8d6114ea30845e2896f154a30cc7464f0193063c02727cce71c9e33cc5ce8a751ac227845e28aa113e236ec6708e5f1246257457289ef026625ea4f7ce8d187630ca72fc2a31cbd36ee5098dba9c9f276c7274ccd999a0822727ce4f17fe1bac46f89ef14be278478349ef93de07c46798e931422339c5e28b89171a2a844f08c2114ea358462e8cf11a563be45c48b8d1a5633c44f08c21139a07c450889f1016e2c9c71489631e2a194c6ef8ae319822f926efcddf19822adc5f283011d993be66708ef9145629b277ccef912de2b9c44e8a111d1a2e245c689f10bca112c7738e91028e27d46fd8bb317e93be64b18f150ca63be44e688571d220f1c15b8b6a9df33be46fd8bb317e93be63cc8ef893eb27d470e8e6b186527d64fa89f1134e2d440dc8be5164636a41878f3e93df339c5e28e8d187630ca5b5cb6b13c227bc51589f316ce1b747948ab69dcf27345088ee69d2733cc6738b89154227bc51589f113e63a4c4f28c2114ea358462e8cbd1d3a2bac52c813319a633844ae897a99a716bc50689cf142a056466982090fea2ff45f74a5999ce2f147468c3b1865334e2d78159023a284c50a89e51a9a18c4479819f17fa36445cd853f19a629645298d969d27248c74989631c9e2ffc37588df19e6339c55089e1184229d46b08c5d14be2bac6ab8b89171a34ac67889ad02663c543298cc117ca1d7427c8ece935b30ec5e28c331d19355e670895d1aae04cc4bd4d579aae2f12491cce715423a744f08f0718b93a4e6738bc51d26358453a8c2112de2a946198e8c9d27393c5ff86eb11be2f146738aa113c2317452f8c211d3a3a4c5758cf319ce2a8462e89cd17122e346958cf11246278474680b7142626b40f8844b13b2372455b8ac11d36194c4d88a2b14d926c64b78be506022c0469c80a91d221b3457583011a722d9c4a48f2a935b339c7468c3b18653a4e6708e9d12ba2bac749813312f53a4e5e28d579d1a30ec61949d99612212c6ef82611c5a2c646e58c5913b1261e4c38d5699e7339c67989db1d2533ce49c8cff1d1a2e146794c8592be3212749ce9319ce2e245c689ad134e2a5455089b113c2308453a8d6118ba37e46788d2b1c96194c48e8ca30cb63a5464d89e11e4d326e6708c9b17662fd274acca3113a196c67389ad134e2a544d88e4f17fe1bac46f89e1184229d46b08df91c9624745508c5d17122e3452f8e9519c22b9c4c28e98993725845c68dfb1cb6326a651cce7135a269c54a89b113c2308453a8d611bf2392c48e8e93154231746788b89171a34ac3298bc51d1a25bc5d98a9b17ea37ec0e48ca31a7a27847934d3d99c2258472d8d3d0bf2194445e8dc51b8202646018a991412319c74e8f4518c92a6644189d1160a1b345f6865708da017c59989ef13e62a647a68c890fea29946644c0392c22bc45c08e9119f6300a651cce7135a269c54a89b11c9e2ffc37588df13c2308453a8d611bf2392c7498aa118ba33c45c48b8d1a56194c5d98bf51bf607244b7891d14be3a54269817b19c22bc4573896119463d4c20685f90ca201546418e3f1bd2260c56a8d509c9f339c551853118d93a5650a891d1d26339c5e28e8d17122e3455089f513de28ac4f08935184229d46b08c5d19e234ac74a86531c9e27445058ea50cb634cc5158a6c9a6725bc699895312be3a746eb8b27149600247548b4913ce) (q (ReplayFast.packedGroup 6 0x240c6908c8916f60c745388a2114e934861b38c11182e14c42698f57157e30bc6ed865b03e22dec78a890b17422d546a188e9181a25647878b7d1a422d9c5a08421128226ec2318c6f1aa22e2c2428aef12ae2a7c4de8bcf186621542528de10c1a25bc6054d2189a622fc32d8b7b16aa23a47878b7d16ce1084637810d090a3482644cc8918763a046154ced9b322d82484c96f15353a5e74b8ce6970b2e144b68a70954729fc6308aa3182e24344818909121e33b253acc3314da2e146674cc7998e339a567ce19159e227461d8c32959f103457889a3159e2b4453a89351c9229fc4c9891f186628945158bff18da30642984e49986628944c88a6d14fe264c6678367182225c460b853118da2ffc51588ff1202360c6c08e491b8609c46bd4a75987630ca610cc33132229b2638cb9118193b5e4d58b6093171b544748cf8983326445368ccf12e230624c8c991131629145c34a2b917e26ac5b04a2599ce28945158a6d1dad24be53f8b0515fa24bc73b4eed971a3182514cd9918c132264b78a9b148a29246444aa5826630ec6194cc798523b5a721caed011632fa544c98f13263baa68bc5351a2d3d763db825d1eb939be6058e6f185532663f7890719313cae35089351e55306e1028a0d183533b667688bf151129ce6768a7295972b2c7214e3b93ae38ea536ca6d0a7930a6614853c98d31cfc6344ee994123ba26a0c3351a813b6e4e68eda942328446634ee7856e3b9a677cb0519dd3af644189d11d7939fe4418e7e972328445c84ed9923a3b6275ac9cd1d693bde5528ef69e1b06e47864cad939e32b2787c4d31e1d395e1a28e56921714e44854c4f9412313a543caeb12f52eae5088baa95af16ec56b4b5d941e2d72490ca0f12412dee48d8b7a9e7b282c79e4e59941e39625b0cc4d16c13a9e58283871d4d3afe4b78ccf1d7e14f45108a86936b0d9c61b4ce799ce29fe53f89b5145229b46198eed18e22e145ff8c21122a29d46b081c717f628a45368c71176e399c4da8eed17fe37fc6198c3b04aa2e14610896f1d1e39544e78bbb142237745a48a7f1436285c5118c0f1e0a2d74004862b1996375454b8ba50e4a17945c38d9919ae1b3476f8d7717da3b2c56283cd1e592ede7768bff145229b45118bb71df630d46074e8f9caa28a415b8a6d1dda31c47478bff1df630947338b050a763b82776c96f145229b46198c711dd938d67928e349dc32eec59389db1dc228446938b33161637745a489b31c5e38b46588b9b17c22d7466e8a5104362c7a61ac6cd1776276c7708a111a4e37745a48b0517da1c944798c349dbf349c5dd8ddd1692212c5848d351962107476f8be097f7276c7708b33177628246ee8b49136a309477d8b2d0e4a2c1465b8bb517f62d745538cdc984b29fc4da8c24978b22a45e24d2793b627347704bbb977639564ed8ee097772eec5148a6d18e12eee5dd8e5512de349c5ff8eed1865349e6938bbb1e0613e45498e671702252c49589b51bfe25bc5098b5f1bba2d2453f8a1d142e288c068853b056e303c7398cdb1dc636645b385a11d962ca45328bd5180d2e0661d8c329cab112c66b4a93945229b2781cbbb1e063bec5498e55184625745728b81056e2eea72acefb1caa0adc71b4f03977628a45ff8a791e0629b46384f0392ba2b942258f02976f29fc4da8dff176e3662781ccd712de2a6c27c89431e052e067478b81026625ea5ddcbbb14322e546ee8b4914fe26d45148c3314da25bc7768bff1bfe3bec5db8d991d1e2aa4755870907a62e644ff8a0d197127fe4ff8a269cab39546108a751ac2071c2988c6c977728a45368c70943328a46198a6d18762e144b78c711cce3bb45ff8c2114ea35840e38531136a37fc5098d2702662e546ee8b4915262fd453f8a27033e332c50c8b9b1776258c79e8d9909f22f347678c8d0eba25446de894897772e6c5098ddd169228a45dd8ded149e27345828a551c55289e6ee8b49139a2a5a50cc9cd172a37745a48a19144e285c5118a971972003c61e8dcd19ca10ec6a44b95941a2e52554ca29186629b461d8c710266349c66b84f915512e565ca8e07058e2ac41b38c111bba2d2454989b5145227246118a791a4e25bc6ff8c71170230a463680d10a62071c6b08c0d14ea366c7618c71170203442d08345074e3402761cc0b16623bec7618bbb0c5623bc1818b9718263cdc6528c37074e20b474d8de5177a25245b6845b1bea012c6618d130f5a30c26cdc9c912de349c6388a291852366c4e48d271c6e381c5ca82a71e81366e6058d271c6e2a4c6118c7118da14c40e38d6114ea2ac41b38c111c0e0b1c6068b8101a229e45ca8f4116ce076416b8c371bea20b474d894908b60d1467e4c31966e36da6f2c3a71dc53bee6ee8a7f136a3bea4e4c9c918e228a45364d019a0231e438f84ad12913d066ee8b491e812526495894b03d127267038b9518662a941638cd71bba2d2461d80d1139225244ae8e67074e2eec3158e8b09f23b8c6f249c998760b1c4e48cd698572a946154c0f981e30c2765caa51bc9307655285d1183a3b2c6f84a71954a29c2619cc331d0d3a067408e869cc7398c6cd4a899cc62a2253cca791809293e5528a4e9aeb2a946ba4d79954a35e26dbcaa51b6d365e5528d96999f2a946674a9b95363a1a610caa518412ac65528ab09297) (ReplayFast.packedGroup 6 0x275632d8c3b987630ca4e9c9d313aa34b253ec44b1a2d3bb65128aaf138e3bb45c68ca918c1345e4e78d1694d30e1c4e88a691c6a29f43154e35948227441c38e349e1f289457e80b700123cf24e3ca25138d2ad65128c11156a35846068c37144a09847874ef3946e28ec5848b3313a2212c7794cc7941e2c9c5858cc7144a15445078bfd1cb2283c5938b33161618dc62a800915b6261c6cb89d114b9396672c8ea3136e235c40989571955331e1878ea311ae204c6638b33147628dc4e88bee998f28941818adb13ba2ccc6b98cc71bc23bc46ba8f231c722cdc4f38acb1ae128564b68b84930f31540048b330a82261c4f38f2295b7168c762498798aa002431b8b37130e086c71d4f0f95fa212c5848f5c98a333e44138c5093172afc0758ba09a8331544904dd9944a134c5ef4e2192c238826f5cac3123637aa737ce6f18c13af60a189d1160a263475e86cd1bb23502719cb290b8a39da75cca25155e2e345828eb916c128f644189d11c5926be51289ae9dd700247758b190d42383c6ba8a3d1c653bae00486a11e452dfe5228a4917062dfa54dcdf119ce28846144a4394862e1a532c96f14c92b6656c8a9a9cd725bc7354c15982a2a6a778c96f1de13c164b78f04970f25bc5c34c6b98d62a6a5bfcb7f1535265e4b78996985b25bc6164d8992de3622736ce6d1535302e4b78c0a9b272c146c94ec99d9233824c3c54114163842590cb211c71340e57b8d0294272ba44b08e1a9d67164c759872d1a1d3bf657a8efc9c3f201470f4d6d9616283c6b64cad8a6a284c65649b5983a261c4da4dfd941237f254dc96f1535263e60e8ce8954b2a944ae8a86926724744994baf923a20244924a85909638aa4d7c9af150a3d545d74a7190122df2772c06f1a6d315e62b8e769a9b2f6c1e98d22927b17145344e139c3624f47094b7997722a5269ac6e9109627347458d3511e610745bc8d4c9c7b0e1c71e4dc3816e370a737c95f10123bd24e3caaf171a2d8271cca0b1c712e3e10d8b8e9d73178475c4e9f923a1b4c4994e498cd22c144e68a1314d200244778ccb15663a7c72449cb9396271c6c8490992da2e14510896f1cde2422707c47b1416383a795c6cd13a23caa75fcae9003a25da615c96d17093bb655783c71dd92a265c28909144225bc5448c2b1d7e3b946164b8592de2e145388a9b198e263c4c98a4514923baa710cadf0372388268dc9d10d9a346a48cc9191be2397466783671822269c4ed88bf193a2abc48d890303e2196c63f8e9b14621b344c58a8f157e2dec2698f1517420c7448988e916fa30345f88f0f128233847408b671aa2316c5f28adb043628524c5c6cd13a222fc4818c11182e269c4418bed1c56054c5e38d61186e07644978b2d165232dc62d4bc7917e240c5e349199cba333c1b389a7117e2abc4ed8c9d1236240c63f8e9b146224644258913186e2dec6b08bc7151d24664d389db117e3274369865b123620245be8947127625644e88c7f1cba333c557883b12322dd44c58d0f16f62d9c5478be319d62ca45f68e2b02a624ba5f1c8bf12060d9c6088c1717c5246645f891b1cba333c4d389db193a1b4c32d8c7f101224ec4ac8b7d128e246445f8e9b06ce20ec5208387145e35ec5aa898b12261b545ba8b3f161234246138b67151924664a08b4113a2240c1b38c11182e2abc41d89191dd2274445f89031cba333c1b38c11182e269c5578b670e66355455f89d69aab304445f89031af635545aa831d122630345f88ce11d0228fc53d8c5b121234c45938f47083a305463a8ec49dd3262c5bd89d69233274445f8e9b1206304460b89a7155e2ccc41d80d103e2342467a86d5151e24645488ce1196e35846068c5b186e2ef42a88ee9165a1fbc5ab8f091d5e18dc62a8d8d17da1cdc0118c4112ea36525e3cce11d023bdc62d4a31958a2c244898d7a93af2a3c5488be399c232dc6b08c0d18b6154459687ef17c52a466758a909233269c5578a8f0f6e107462a8d3519d632dc48c8c5a951b04246984a2f870e27441b38c11134e22fc5578ac5157e2a3c517838706ce304445f89030aa22cb43f78ef7151a338431b8c551ac2303439b8c371b662cfc4eb8d0e945f2e2c54f85c516522fb471581530c5624bc5348b6716ea343a4ebcb751c7938060378e00942b29ec5868a15141e329c004862b18aa2e5c6c98d3113ae28bc5188bc717913b6e5098535161202dc3748eda99ab335449f8d069b87284c5344e3384d638ca60cca0d0cd21ba44e68e498546352a4bfcb2b1d8933f64bf8cfc97cf2d1c6754d0594fe341258dca7f1635243653f890c956b29fc55a4d5d94fe3572640ca7f19012a7e53f8a9e9eab29fc7aa4cb394fe32ca79aca7f1e692bf653f8afc99cf2f9c6734dcf94fe373a482ca7f120937c66f88ce6982f29fc60b4d7394fe35ca655ca7f1955365653f8d949bc329fc6f04a2d94fe28b26b4ca7f1ad12fc65f88ce69b1f29fc6c74e8194fe3172670ca7f19c138f65208e3c979f2ecc5fa8bde9c7738ec6c94e7f886e050c5988e7e9a071e8c68149bb971a31843748b8d151e33bc6304d1b960a3c244418d1a9d5f28243f78eae997729042c38cba9c0b28fc59c8e049c4f276c2e28b29160a3cf47134e01947e29ec7004db994fe36e2644c021198d36e64ef89dd1b71348653f8d61117e)))) (q (q (ReplayFast.packedGroup 6 0x2a944b78e691d0d2a966108df09d9330847644be59876289455d8ce11aba26bc4818e81178e35f451d89fb0dd228345f282e3154a38546ae8abb135e240c7408ce116922d2c7ac8d529c2b3bb470a8d531e2a2a1c62d8b2316362eac625830f18862c0c64a8bfd1b622d7c30189f716de37841a48dad1a7602842ec8d6a9bc326dc5128e391bc235744818e8119c238546a98a87157626bc5e38b4318023cd41e38c211866333c6f883671cd630446378e1d134e09a47b28c50934f22fc4818c170a62240447f89a71c3e31b45ff8993145626ac47f890118c2360c4e78ed717be2fd46118a7f179a08142a886e91eb62c8c50882a31cf129fe53f8c6d12e22fd46118bb3179a15443748c5d164631c270fcd9f1c3d3b266198e6b1be12a1e4c38a869c2b0a8c55d4eed930e357455d8ce1135e240c7408aa517ca1ba45068d4b001e2e8c7768d5d135e3d6455d4eed9aa62eac62d8a8792ba2a1a5d5cb2317552d2e512879917be2ecc5fa4d7d9afa2aec6ae89af0dd2240c7408c211be22d2c15b8eec9697261c6708d5d135e240c7408b4b0aa2316c4ae8e149ddb28345a18209139e2ff43188bbf1dd930a65bf8ec918513c363348d531d822afc7864c2194da29246104aa5930e08143348c5b1aa625745434f598cd230645828f59001d35f66ae89031d0226bc6708abb1afa2b9c5728d531da6316a6becabb19c235744818e81135e2ccc51286e9141a35f462d895d174e2ecc5fa8bdf154a06e46a98be518320b8c6664bc795ce2b946a98ed318b52e9e4db8ba6954b35f45528c5a99c335744818ce118762aec6ae891f12063a045e38d5317520c7479e8a21149230845f84f3d9876289472c8d5d12063a0455d89af173e316c5e38d53157e2bac5d98bf517be32fc5b3891f175202dc4e78a0d18023cf46658a7d19520adc29d8bcf1e4a10745368c3b063a2d5448f8ccf17e20d9c4898a31190d3cf672c80091e7a2f944c58e3519ba35d41c88f54984330cc6108b8318592f3e5328a6d011637c277ecc3b16ea30cc5328efd170d33762378f5594da37c271ac0091e46383c58c8e351ae92f1e5da8bb317e92aee55d8d5d12062f1c5128d5d1eaa318466e89031d022f3c4db8a2513aa33746ae8f5518c225844818e81135e2aec5858a091da2154431b89db1666346c4e88a5d176228944ea8d5d135e2aec76889031d023d546308cdd12c218dc4ed8b33161628244e88a5d0aa2346c5698f65126629b46f84ad393aa26dc5128c3b1de22ba45688ad31aba26bc55d8ed118aa2b1c4818e811eaa318448d8cdd12c22fac31b8ddb16ce2ccc5858a0913a229742a88d1b165a2bc447f8b471802386473685cb0246312c5d98bf517be2d6c72389d51de238e426a885114d626d44a38d089c8f36144a68e471b2237c44da8a411852267c5c34bb1943e3d944998a6d1be12f3e62d8bb1179d2f1e67085c5178d376e5128d5d135e2aec7688c550e6e1fbc5968f5518c2258466e89db144a26dc6ae89031d0226bc5828d2d0bc22f9456f89fd143d39b64db8a1f1c322ba462b8df105d6137c7364cdd944a2d246ae8f5518c2240c7408bc719c20fec5ef8bb317e92f1e6ae89af15762d4c5e38a251aba3d544818e81135e2aec5d98cdd17ea05644a78c9c99bb275461d8b29141633740048ddb18c2257c48d8ac715962b345688ae11af62f94474827105c6338c6c28b411ebd2b2e4c38c8b18c12aee51289d51cb230ec6ae8903135e3d5455d8e8118c2316c6a98acb14122afc5d98bf51bb22e3c5128d5d12063a045d98bf5126e2f7a5c7cc9d174231fc5f2831d11d233845918b7d198e25046a88aef14ca315c5c78bf1004224626aecd5d17fe24545264abb930e28944818f551d0231846428d52922b28946ff89151ab22a047404c579816315c60589991576305262bcc6b148a30a257acef1191e31ec57b8e6c9d7f2cdc57a8ebe942b288450a4e518fde2cb462b8e50951325b45444bb5944a271c3348bb50b8a2ca47248b43155e2c145a38a0b18321ba44dd8631001e332c52a8bfd156635d45e089c112ad253e4ea8c3b123e31844a78f109c5b28944ea85c5150a2bf4584884b13a238b462c8dcb16523a2c0a9892f029a30fc7728c91155e2e345ef81d919ce2d4c69b8ceb07163ad47378bc69dcb29ec7724a2f98162cfc53d8c1517e22aee5248c2899232e145b1ca2518762cdc2e28a8515fa22fc48183671822305c2988bf513a22c244258e2d1b962ca47458153125e053461f8b6718b218ac5b18bb31d023c8c79e8d6119222dd45e68ce91dba2aec5324ceb944a38e44ea8d6116c22ca44258b0913a217147168c591b962a147458153125e053461f8d3707163ad4630806f03b22d9c3158b6317be25b45c28ce706ce33a4369880907e63244687898916ea256449e4be3987622fc0058b551e2a35846088c37181a2cec76d4a8593a22c245424edb944a30ec5578b8d1cba2f7c584884b1db63d746908c609b132ce43068aac93ef21544fb859e9d9330b4521ca431705391e61d8009129a391c6c88a411aea266c56d8ec91b11363e51289df13ba363a565ca25187624546a98b7b18c135c661d8a25117e2abc5478abf1af52cde1888c3a9c7320ec61d4ef184aa30ea6f0c6b718752fbe0688c3a936f227461d4987826630ea72cc1f11875) (q (ReplayFast.packedGroup 6 0x17841718c2e9a2b315c68a8a13196e253c62d4e6f9cde2e2c54f83fb136e3b645e68b250bc20b8c4c68e6c9cdf271c45f8aaf171a318448d8e6f127637c45af88831d7930be696873702a60b7461789111c0a3494637829106ce28545164e6d9eae271c64e8aaf171a26946308d0b131230340a18b051cba333c6f883671cda31bc2e58911122d25165578b8d134a31846858c9d128a3d5c6ad8d59155e2e3464e89a518c2342c5b689c713462e2c5408c170a622a7c4db8bcd164a050c70b8aaf171a26946308f57193a271c3068e7f1d2e39bc3698b8b153e25847358e191d3d385e4c68e6d1be2385c62b4945931230324d1c9c7117e2abc5c6894e9a1725844af8d0a9c2f34545578b8d18c2385c509c3fb1426268c00e8c289cdb2abc5c689a518c2327473786d317162a7c4b08e6d128a3a7a70cc9451c31385e65b8e1718b52c365868a3f140d30666198c0b184237c47978ef100fa39d24d2cf570546271c3348b43160a2d1c4d28aaf141a1ba460c89bb1eb218c4479800f070e39045fe8dab156628e46cb8c3d16622f044e089f91b262ce44ba8d94938327045028a63071930f64e38f57141a2d1c5a18aaf13761b341c38f2e9a172a7c5c54d179cd630846f84c7b801631ea797cc21186637c46058f2f170d3d5e6ad8d59193a2abc5408c170a62271c45f8a8f1eae2afc68b8b8b153e2b9c3cc8a0d1e2a1ba46068a7d0c622ff46858d5b1ab22a0460b8f57155e2e345478c9d141a271c45f8f15181a29f40cf800f187a18c46d58bfd11e61ba45b38907138e29f40cf800f187a18c45fe88f30dd222fc78a8e5d05c637444ab8d2304c230dc6048c21199d241e48389c70a6a1ba476389c713862d1445f8e0d16e22d9c48f8f15175230345aa8d669c1b356c6ac89c7117e2afc5408c170a622e2c54f8bcd0f322e82483ca39120e161c6b386f51a45342e68584a90ede2f341718dd112ae29d46744a399492383451c4d2396ce112c4e385351cba348c7768d7c9a2f356c6ac8a81182e3d5c4e388bf155e2a3c55f8c9d15d632fc4e388bf1e2a30344e3844b117e247c5d48b5516ce397450686e91ace345c4e286f50c62003c0cf8bfd187a255c4de8eed1afb30846198ccf181606bc6744f57955e2a3c64e8b8d138e22fc6308f5718fe35f24eacaaf171a31844e388bf151e376467088e916f9359e50685350896359c53e4b71957e2bac69c4d1595da2ba46be4d138e8a12d46898d150dbe2dc25bcc9df13ba2de2710ca1514e9323e5618c8e945337ac78a8a289b4314c46368bfe991f0f346474d939666364a6bdc8bf1bfe1fbc4808d7b15a22afc6d089851cf126de4db8e209bd737ac61d4e6f93aa39ba4c3c98717de33f2759ce391d65335671c8cd4942726dc5094e13936e384a59bcb371a0530de6b08c3701e61d2c4c74c37986e0d9c60f88d1183929c64ea8a70975f27545d74ce999d235826dcca251b71396672c8e429daf289476b4bdf944a2f7a515ca2514552b3e4db8ace9a432aec61d8a251a413c067808c3a97532ea461d4ef19de23bfa56bcad7187534165128d0499b3289466c4f119e2230ea4c2c9b713aa2612642c9871909242e4858c3a98ff31fc61d4ad99de22b62604cc0915753b7676e8c3a960339645804cb3944a32ca76cc9d51db126264ea898899c32dec61d49ab944a26aa5f5c9d517d52e8672c8ba09e2b3c5461d4d4393aa350a77ac9d51de93cbe7978c3a95fb289457e4e57966e395a6e7ca251b9d241651289049af735ec61d4e9b9d3630ea73acc371ac1268e4db89a2993b289464e4907920e39d26b9ca251ae532ae5128caa9b2b28946ca4a2d944a28b26b4ca251ad131be6378d60981b303455d4aaf944a2aba6ffca251bfd39e65128e78997f396465f4d8b9b1630ea49dc9d5127525ee4c3897a9917261c6454977966e25da647cef1191d354672c8d509c3b26dc70e4e19936e386270bc9871c2d34e672c8d3899a32cdc6684c7b9de231ea687ce391a1d33d672c8cf49a1739646854d099c723422683ce391a0d31e65f78c78977b2fbc5de4cf99c7233e2492c9d512492df64ea8b7c97a72fbc5e94b518c1a38126beccb718b53bb6512855b0c1a28b274fc9d51d3d35866b08aba9cd739ac6194abb9576273c77689b71afa2d4455d8ce11aba26bc4818e81178e2d2470e83c71d913bb677689b71576273c6be8b5119c235744d789031d022f1c50f8b4f1aba240c74089af19c22aec5a5820518b625745df8f0c96972aec4e78d5d1afa2d4467089af12063a045e386e916a628346a586311b562d2c49b8ec117662fd25a5ce0d14922d2c6a98f0b19de316c366895d174e29b46f84a1f943e38744ae8c5b18362cbc6198aa5185a302c02b8f1a9afb30ec55d8ce11aba26bc4818e81178e35f44fd8be5169228343748ac7123e300462d894d15e225746c282711752354c3348d4b11e6260c6198ea7170d30065a489fb1e162d2c6a94be599c2357455d89af12063a045e38d7d129a2f944fd8c0111fe257462d8e1b144a26dc5f28abb19c235744d789031d022f1c5a489db13fa0f1c7648e1c9c37306c5978aa5126e28945d98bf517bd23fe4db8c3b123e2b1c48088ff15e236144d18e1b143e26740dc8997126a3602552ca25136e35744d78abb040a154467089031d022f1c4fe8ee71c3a) (ReplayFast.packedGroup 6 0x2da456c8e7694fb282c45f80b714fa2e6c4798a651e0a3a2c74b4a3f986630844c88a3f17e12e6e59989d1141629f45cd88f3033e2c5452e4b9b941602dc53e88f3033e2e6c6e18e0f163238f46cb4a3f8b0e28fc5958b51167218343158d131c062b6c2a08db696c332045b04a7994f2362c6ff8d58962b2e6c58a8dc2983330cc6108c191e5e302c6f88ef11cea2c241308b3f1eb92ece4b88c170a6233646ac8bb317ea3a8c6638c0c97672ecc6c58cb7164e2bf40048971182e14c466c8d59161a30346368bff1dae395c57e800904462df478a8deb12ee39d450a8b631ead2df662681c916fa2d243698f051e45395e4948f0f1b862f345ba8a651cae3c12586c9df13ba36e44ba8d691b9e2c3451d8d73164e283c6c7863715fa002449080211b120ebc5568ca71c2229447974b0d966627445078b0d1ada28dc6b94e2d94f638b2663c8bf12e2305c2988cd918da308c6638b9f1e2a12b477b8d991452318473a8223161231e45b38c3318160d142d0801b17a633a46378c69184237c2751cb3313a23a8c5b98971182e14c44ba8c6d17ea308c5058b0b189e18dc62a8a5d1b2a00240108b5d19762be47974b5d96662c2c5938b5d16423b144f38e3b167a365a751c9d112e2305c298897518da2fd46118a0f164e313c6638ea3196618dc6058d950012315c6448cbb18d630542e38efd1d89315e5228c0b1536315c7754ea396662c2c5228a5d0f4e18dc7514f059e0a30846f84a43948630b2590cb21044a35040044e979de239d254dca9b12e63a5a49dc961044624ec76b4ba9923e0c745d44e219822388260cca75183124a64948b78956b29d455a4c2b9eae30ac5b14a3194ea28c461d4aa398222a8a674ca1519d132066088a2519012fd66088a9f17e936ce50a8db31ac13c7678e8f569ceb29d473a4bb992522ee260bcc11182d308e6118f5698df29d46374c0d98223032626cc4d125229ca5e6cbcd17e9362e6088f571502305c2988c6d1845315e62b8d8b1be226641c88c14948b29145248c1492ef30445408c170a6225dc6368bfe932330b45248991170524a66088928989b3134608cc1114eb0d9c50aca1514e9344e3158b2b164225fc689490f837238725d9cbb317e924a64948531121e305a494c92918da2ffa494c929120228aa626cc4d144a243259bc4350f462cdc4d08d06975f257c5d74c7998f225e45de49779bfe33b257bcaf7080625da710c971182e14c46368bff1bfd270e4e18c6d0a6225c460b8c111c420d9a4e1cd5917fe37fa4e9c9d31ad2270c5828d2c9c131fd42f58e08988b22a45e28c451a4938266a68e0897eb2fd47abcf57141638cc5ee8a8f1eae2ca44e38c9d155e2e345da8c61160a2f7c3698be7137234bc5b3880914e2251c5a34e33938e2ed464e8aaf171a3d5c5478b2918c22f7c5ee8b0517ce38cc5e08b67114620245a383f319d2285453a4b479eae2a3c64e8aaf171a2ed463089d1160a2f7c3698b471a1e34245ba8b6915212f767ab8a8f1652271c45f8c9d17ce054c16e8b9b127a2f745328ea71d162a241b38ef11ce92ed65478bb51ead327664e8cad184237c2656c9c7151e3d5c5f38b29195a392264ecc9d06ce285453a4c9d98222a3c5578b8d18c2276c5828c9d168e3d5c4e388bf168630346f589891cea2564675896d14f627444258ce7195a2a42675cceb1575323e0058c8e96872a3c4e38f5717ce22fc7998e9b1ce92b665b38ad8995b3c147ab4a8f955e2a3c6568bdf138e22fc5578a8f157e2d0c6ec8ce113aa250474d8f151aa22bbc5aa8f5712122aec61d89c7117e2dec18e8e5d17c60d9c6678b85144229b25aac367182230344e388bf063a2d547ab8a2f17c62aea517ce75145e3b6c55d4cad995a0d9c50a8a74995b271c45f8f15123e2abc5c68c611eae02dc6088c0d195a23cc7458e7500162ea2782cf051865362e62b8c6b08de37c257cc46f0722365a7abcf5718220d9c72e8c21199d352e3748a0d1a9528f63668a3c9303260457c85c71b153d5e7ab8c21155e246c5a68a8f17222abc7ab8c2112362d345478e5d199e0d9c5c689c7117e273c6308ce117be2d5418e800b1a422fc473a8b09109629ec7ae4b91972230325a6cdf11cba333c1b38b4d155e2e344e38ed318c22d6460689c7155e2e347698c6113a22c2c768863714122ccc52e8bdf0da63ae45388c99084231ba5acc9c716b2246461d491b9eae271c2a88a09123630344e388bf155e346c78a8a8e92373d5c4e38551141239746108ccf06ce2abc5c688bf139e318448d8d1b17be27545478d7109a634844a0831d00161edc67a8bf11cea2d9c5848e7c9723271c78a88be939f1ba42a889cf17222c4c682c2050aa228246828a7c9d732c145968a0913a22ccc58589c7117e3ae47998e5117da38ec73a8b6716d22b745618c7a95b32b644cd8af49a0b2c2c4798a5d1a093d5e4ed8f56983b37c460e8b670f9a048c0a68c0d18ae33a475f8345016a30a40b18cd09eaf3d5c6ad8d59138e32745578b8d134a31846858989181a050c4a28a81182e14c47378d5b1ab22abc5c689a518c2342c4e388bf193a2a0460b8d15138e32745578b8d134a318445f8d0b1a86246c7888f571ab6356464e8aaf171a269463089c71a16262460685cb1662050c4a28b051502305c2988b8b153e0fec4db8ed9179a))) (q (ReplayFast.packedGroup 5 0x30344ef8bf5152a2a8c48e89c315022ee449d4b0593be27745fa8971182e14c45968b051412363c31b8dcf152a38846368d5917fe392c76b8961136e2f341128f3f181a3bd43a18a3d153536864e18a81182e368476b4bb9982e3682551c9dd15462ee42988cd91ab136666cc88bf1206305c2988c6d184628242a88ed11a36315460c8bf51b3222fc4818c170a6231b46118ed118aa1cdc2a88a091a361fbc5968bff1866247c4b08c611356345c6108df1074e36cc1378eb319aa171c521491f97ea22fc4818c170a6231b46198d9918463b4462a87370aa2282468d87ef165a2ffc582891f18c226ac68b8e1315d22b7c6058bcd0bc2325c6968b4916ce048c5678e75191e290a60ccc0d1832172c3d38bc518aa1cdc6218637188a22a45968b0b13a62ccc70489ca923f2fd46118ed118aa1cdc59688bf095a247c5ff8d7b1bd62fac73a89251692347473b8c11183924965fa874308ce249268bcd1717e936665fa88bf1206305c2988cd918da2ffc6118d9917ea2d4c4ed88bf1206305c2988c6d17fe3a6c73a890b1e2a2afc6308c0d1356118c3cc8ba1179a37f431b8c5517b636345cb8e8b02060f4c75d8d109b33366473c8c7f18c12d4e5a98bf597ea2d846428b29160a171457e80090e6e15745d98e271bda2cac7918b7513a22a146bc8e2b1cea0b1c1c38c0d182a2bb457b4d7993ba277c5fa8afd00122d8464285c516523c8c5ba8b2b1bda2c146e78bb313a22a147158e75070e1b347808d79182a2e1c5bf8aed15362cdc71088091ab224a2642cc851c423562642cbf515fa2d8464280b7150a39d47878ba9150231344bb8c170a622b045d98aeb16562fd45b08a0b15fa31b45e68bff16020c0476b80eb1a723c1413c8a451c692cae5fa8afd00122d845958a651e4532164ef89dd17ea2a545d98971182e14c466c8d5919da32147254ba993be27745fa8b61152a2bf45d98903182e14c466c8d5919da2ea478a8e9b1cea2ad45428a7b169202dc3508ce7175e392a5facbf5117e2ecc53e8c0d15ae3a6c73a8a311c5a30aa518c8bf1206305c2988cd914fa303478a8d99117e29f46068e9b1cea212c4e8891f146212b450589751e223b746308b1d14f602dc7798cab1c6129965b98a649dbb22fc53e8c0d1d3639d476e8ad1123e28c42568a0b09f23c444c38c6116ce02dc69a4a7d92ea29f450588bf12da28fc799896d147e282c4818c170a6233646198c2118da302c5ff8aed191631846cc89ab157e32fc72c8b671e0a37c43ed8f2a9e6717140a18f331cea2b0c005893d14ca3bc4782493d96522c142e289d1127a2fb42e28a6897db18ac4778bed1566) (q (ReplayFast.packedGroup 3 0x26047978e7517e2235c70049cd97ea2b9c4e682b7078e1b345428a971c6239d42f28ac5197e1b746064b2d9b1e18dc57e87370aba2cb466282a30e4a08947444b3396662fd445f8903182e14c46368bff040a15444e68c331a0a3b9c6068d171e2a39e46108df104de2eac5fa83a704de1ba450689cd0c6e2e8c5cb800f1a9632844f589e70c060e2c637826919f2343c21a8b670b4239d46988b3b18152eae5d58f1d121e2f326cccd9914f2277c5fa8971182e14c45048a951c422a8c6368ced12c22ffc5738ed71dea1e6c4c249779cc625da504c9dd13be28246c786371ad22c144c8891d178a059c0108a2c923b) (ReplayFast.packedGroup 2 0x15ca36644bd8d9912ba2fd2572cd9915ca2fd26cccd9914f2366445f8903182e14c459988bf1b323b4c4818c170a6231b46114b33966631b46114a7994f2277c4ee8bf5165a25dc5738d8f11e624146dc8afd141a36843cc89cd1866345c6108e1d1be2103452189991e02))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x5000000002000040080002000000000010480000020000400400400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x5000000002000040080002000000000010480000020000400400400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have b56 : plus l z d 56 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 56 = true ↔ _s 55 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 55 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j12.mp) (eq.mp a))
  have b78 : plus l z d 78 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 78 = true ↔ _s 13 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 13 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j13.mpr trivial)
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
    exact Bool.eq_false_iff.mpr (fun a => (j9.mp) (eq.mp a))
  have b102 : plus l z d 102 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 102 = true ↔ _s 37 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j5.mpr trivial)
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
    exact Bool.eq_false_iff.mpr (fun a => (j6.mp) (eq.mp a))
  exact peel_all [8,34,46,58,77,103,106,112,157,175,186,205,240,242] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b23,b29,b38,b51,b53,b56,b78,b87,b93,b102,b120,b121]) rfl
