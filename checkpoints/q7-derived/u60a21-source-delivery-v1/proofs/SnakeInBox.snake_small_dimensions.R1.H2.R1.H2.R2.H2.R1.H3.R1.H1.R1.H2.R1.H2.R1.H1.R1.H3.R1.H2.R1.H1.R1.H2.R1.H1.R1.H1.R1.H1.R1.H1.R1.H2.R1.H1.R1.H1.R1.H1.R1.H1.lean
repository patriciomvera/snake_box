import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 478275953455)) (leaf 822053845287203943693542785036)) (.fork (leaf 17043571204103) (leaf 57731139264581))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 827006209981051255601953849414)) (leaf 56628003282983)) (.fork (leaf 95117218521101) (leaf 4440469)))) (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 807196750615330164414538596358)) (leaf 66526426865737)) (.fork (leaf 1134023806189555049689116655690) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 47380054034)) (leaf 46440415236)) (.fork (leaf 593) (leaf 112706183602245))))) (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 4358523)) (leaf 4407731)) (.fork (leaf 623) (leaf 55777923))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 88521357615247)) (leaf 56138415)) (.fork (leaf 53959077) (leaf 43354087511)))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 4555237)) (leaf 4358525)) (.fork (leaf 44535523123217) (leaf 466194883345))) (.fork (.fork (.fork (leaf 139105067229307) (leaf 931005867666333557036501762104)) (leaf 4260225)) (.fork (leaf 106114751783085) (leaf 1138976170883411369896697168012))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 43, 3, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(monoC true 7 4 (by decide)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1163737994057486516208356474966) (leaf 51132727140421)) (leaf 141304358985975)) (.fork (leaf 120407060602907) (leaf 4473223))) (.fork (.fork (.fork (leaf 455724622579) (leaf 72018481422339)) (leaf 841863303177095435342177665044)) (.fork (leaf 132505178595533) (leaf 901291679798411096616602468428)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 61029808201775)) (leaf 1138976170883411369896697167948)) (.fork (leaf 134706081079523) (leaf 136904835899593))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 1228113899115955198962762645616)) (leaf 56630151028807)) (.fork (leaf 35738356211759) (leaf 1143923699357457876775989264462))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 57730333745221)) (leaf 4440531)) (.fork (leaf 58203051) (leaf 4342097))) (.fork (.fork (.fork (leaf 42145980485) (leaf 643)) (leaf 970605442699177659059233914888)) (.fork (leaf 48856629288) (leaf 133606166782051)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 4538831)) (leaf 140200686117039)) (.fork (leaf 4522497) (leaf 470624609051))) (.fork (.fork (.fork (leaf 747749031476021552104815771662) (leaf 585)) (leaf 136904835915977)) (.fork (leaf 52232775721031) (leaf 4358503))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 52] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 43891023967)) (leaf 124801482793059)) (.fork (leaf 132503030849709) (leaf 18144022437911))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 4522395)) (leaf 30238650343447)) (.fork (leaf 4506031) (leaf 4334095)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 4489713)) (leaf 4555181)) (.fork (leaf 58384725) (leaf 54483429))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 70927023824991)) (leaf 58384669)) (.fork (leaf 48934106505241) (leaf 85218258280459))))) (.fork (.fork (.fork (.fork (.fork (leaf 1267728283010415679234809266304) (leaf 109411541508227)) (leaf 46732801122309)) (.fork (leaf 673482905652448238364382035976) (leaf 136903761928345))) (.fork (.fork (.fork (leaf 58384681) (leaf 443777786579)) (leaf 4440493)) (.fork (leaf 101716972740661) (leaf 51132995575837)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 822053844696854088489839919116)) (leaf 4210999)) (.fork (leaf 641) (leaf 64327672045637))) (.fork (.fork (.fork (leaf 4538769) (leaf 33538661785629)) (leaf 476799378221)) (.fork (leaf 56531679) (leaf 56695539))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [46, 34, 58] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(monoC true 22 6 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 451026428647)) (leaf 4505993)) (.fork (leaf 1252872095844639916863203786938) (leaf 698225385127853240133640929290))) (.fork (.fork (.fork (leaf 4506097) (leaf 4440501)) (leaf 452368769771)) (.fork (leaf 85214097530891) (leaf 125906229502117)))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 58384671)) (leaf 4260161)) (.fork (leaf 66526426865689) (leaf 134702322573365))) (.fork (.fork (.fork (leaf 129207851573347) (leaf 4309321)) (leaf 435857973953)) (.fork (leaf 4391263) (leaf 693292364427837482149534138376))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 4489633)) (leaf 40669405231)) (.fork (leaf 55528894341157) (leaf 42414448713))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 99509896421429)) (leaf 106114751766697)) (.fork (leaf 130) (leaf 128108474425541)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 48933166964805)) (leaf 85214231765019)) (.fork (leaf 129207986053219) (leaf 732911281978507899821858521096))) (.fork (.fork (.fork (leaf 96210421899303) (leaf 4407779)) (leaf 136905641074869)) (.fork (leaf 4522421) (leaf 648721082183211673325238550535))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(endC h 14 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 16084238292916330507)) (leaf 4538839)) (.fork (leaf 1138976170883397857448144502860) (leaf 1247920940039705221737177612408))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 99509359386645)) (leaf 99513654485013)) (.fork (leaf 121509793800269) (leaf 41743278143)))) (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 66524279136309)) (leaf 443509318355)) (.fork (leaf 99515801968661) (leaf 4227345))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 137997098901595)) (leaf 132505178595473)) (.fork (leaf 1223161534459014884902752075886) (leaf 48933972287513))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 4588003)) (leaf 4587977)) (.fork (leaf 4210971) (leaf 4424141))) (.fork (.fork (.fork (leaf 54696447) (leaf 128107668906183)) (leaf 140204444672231)) (.fork (leaf 473577759523) (leaf 827006209981051255601953849358)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 767577834835439091427274276902)) (leaf 87421443301511)) (.fork (leaf 4489725) (leaf 4424081))) (.fork (.fork (.fork (leaf 4571585) (leaf 85218258296859)) (leaf 5218911)) (.fork (leaf 1129071441495703231432567619656) (leaf 4489729))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119307817394327) (leaf 47830836387863)) (leaf 457066963705)) (.fork (leaf 54663675) (leaf 467805692693))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 125908377215173)) (leaf 4325755)) (.fork (leaf 100617059360903) (leaf 113810124955783)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 127008827564131)) (leaf 4325661)) (.fork (leaf 53008689) (leaf 112711552966797))) (.fork (.fork (.fork (leaf 4538779) (leaf 99517815234611)) (leaf 866625127531766708720460480542)) (.fork (leaf 66527500755017) (leaf 475188568873))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 35738356146207)) (leaf 134705812644067)) (.fork (leaf 457201197817) (leaf 70927023825007))) (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 4440525)) (leaf 52232238784583)) (.fork (leaf 64327403610181) (leaf 140204578791547)))) (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 96211495673871)) (leaf 4407799)) (.fork (leaf 120406926319643) (leaf 62129856700463))) (.fork (.fork (.fork (leaf 136901614280873) (leaf 62129722695761)) (leaf 85221614641283)) (.fork (leaf 4309317) (leaf 42280214599))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨(monoC true 11 3 (by decide)),(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39, 63, 15, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 34, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 40] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 39058595863)) (leaf 4407759)) (.fork (leaf 1129066605497276867736515969096) (leaf 4424117))) (.fork (.fork (.fork (leaf 96211495673899) (leaf 133606435217507)) (leaf 4391251)) (.fork (leaf 4260169) (leaf 26941055115281)))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 4374835)) (leaf 1084509830362490931464203714614)) (.fork (leaf 4522451) (leaf 478410187567))) (.fork (.fork (.fork (leaf 43756789853) (leaf 110512261243017)) (leaf 4268551)) (.fork (leaf 48933703852101) (leaf 679))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 57072417)) (leaf 1247920940039705215139034103928)) (.fork (leaf 444985893593) (leaf 47245819920))) (.fork (.fork (.fork (leaf 56630687899719) (leaf 135804250415303)) (leaf 455590388467)) (.fork (leaf 88521223397517) (leaf 17044242358287)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 16084304263614980227)) (leaf 851768033450251791294591041608)) (.fork (leaf 4588017) (leaf 1138976170883411369896294056012))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 1030033818471898054197563752480)) (leaf 70927023808625)) (.fork (leaf 54532587) (leaf 54712833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 123] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 60, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(monoC true 11 6 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 58384753)) (leaf 66528440279095)) (.fork (leaf 47834058006599) (leaf 4522493))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 53025075)) (leaf 911196409186092209084383756336)) (.fork (leaf 458543538941) (leaf 4260121)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 4342039)) (leaf 58384685)) (.fork (leaf 56187573) (leaf 91818415939715))) (.fork (.fork (.fork (leaf 58384741) (leaf 4260113)) (leaf 1064700371882249584611865968782)) (.fork (leaf 68727329169461) (leaf 43433863553039))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 1257824460501553204927940493436)) (leaf 911196408632676376074215096368)) (.fork (leaf 57662313) (leaf 1228113899115955196763739390064))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 51132458688581)) (leaf 1129071441495734758279361364040)) (.fork (leaf 4555201) (leaf 30239992635415)))) (.fork (.fork (.fork (.fork (leaf 4276485) (leaf 649)) (leaf 101717107974313)) (.fork (leaf 1158785629363652716749034520660) (leaf 4260119))) (.fork (.fork (.fork (leaf 66527500754985) (leaf 4473257)) (leaf 38655893521)) (.fork (leaf 434515632827) (leaf 673482904471784551806394269704))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 11] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 70927023743041)) (leaf 66526426767385)) (.fork (leaf 31339772813353) (leaf 55024167))) (.fork (.fork (.fork (leaf 460020114175) (leaf 4571571)) (leaf 1030033819615609697566438064160)) (.fork (leaf 631) (leaf 24740957921293)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 55630449)) (leaf 45501833335)) (.fork (leaf 4440475) (leaf 138004481728683))) (.fork (.fork (.fork (leaf 4587983) (leaf 125909316690019)) (leaf 54680061)) (.fork (leaf 138003407855771) (leaf 4342021))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 124807791796355)) (leaf 99509627953173)) (.fork (leaf 53205321) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 4227393) (leaf 4473303)) (leaf 671)) (.fork (leaf 4211023) (leaf 29140078338053)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 42334217674757)) (leaf 51944013910)) (.fork (leaf 58022805) (leaf 55530236715013))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 7129)) (leaf 56351433)) (.fork (leaf 4243763) (leaf 4555249))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(limitC h true)⟩,(monoC true 20 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 88521223397525)) (leaf 127008023044231)) (.fork (leaf 7194383321030331514884) (leaf 18143888220177))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 68727732084829)) (leaf 95115071070253)) (.fork (leaf 62127843385361) (leaf 56335047)))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 87421577420827)) (leaf 4456961)) (.fork (leaf 1079557465668652625655670014100) (leaf 106115288703145))) (.fork (.fork (.fork (leaf 4571523) (leaf 4309255)) (leaf 55433817)) (.fork (leaf 473846227747) (leaf 136905775440055))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 56154801)) (leaf 57731273482279)) (.fork (leaf 4276505) (leaf 141304224768245))) (.fork (.fork (.fork (leaf 110511187370119) (leaf 4456841)) (leaf 1138976170883411369896696709196)) (.fork (leaf 55073325) (leaf 58384719)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 58219437)) (leaf 114912858317001)) (.fork (leaf 4432411) (leaf 4276531))) (.fork (.fork (.fork (leaf 57729796874309) (leaf 109410601984131)) (leaf 4555191)) (.fork (leaf 940910596906454227163330347068) (leaf 135805324288227))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [107, 115, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 3 (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(endC h 38 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 52] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 441898509007)) (leaf 96217938911367)) (.fork (leaf 107211712913411) (leaf 117110136316053))) (.fork (.fork (.fork (leaf 4506029) (leaf 64328745918563)) (leaf 42336097181701)) (.fork (leaf 76425118900227) (leaf 57252663)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 67626072694811)) (leaf 69827243532351)) (.fork (leaf 140204578660475) (leaf 4522487))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 633)) (leaf 4407803)) (.fork (leaf 1163737994057491022556762914902) (leaf 62129722662957))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 35736342749209)) (leaf 54876693)) (.fork (leaf 70927023349823) (leaf 4473289))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 58039191)) (leaf 118211393167559)) (.fork (leaf 4210975) (leaf 99513654517813)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 136903762043093)) (leaf 436126442177)) (.fork (leaf 128106594902153) (leaf 4456873))) (.fork (.fork (.fork (leaf 4342109) (leaf 53975463)) (leaf 4391255)) (.fork (leaf 80814775779332) (leaf 4292929))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 4 (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56628540203047) (leaf 4473337)) (leaf 29140078370853)) (.fork (leaf 4276503) (leaf 681))) (.fork (.fork (.fork (leaf 470893077275) (leaf 5021876)) (leaf 4358453)) (.fork (leaf 16079734143533146123) (leaf 141304358985967)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 4440571)) (leaf 114912724066449)) (.fork (leaf 4407767) (leaf 39192829977))) (.fork (.fork (.fork (leaf 450892194535) (leaf 87421711769627)) (leaf 57269049)) (.fork (leaf 35737953558581) (leaf 53689057392))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 76424849481731)) (leaf 52822711)) (.fork (leaf 136905641205941) (leaf 110512261177481))) (.fork (.fork (.fork (leaf 4325659) (leaf 18144022454287)) (leaf 4358451)) (.fork (leaf 140204713140347) (leaf 452637237995)))) (.fork (.fork (.fork (.fork (leaf 59929625468997) (leaf 44535522664463)) (leaf 136905372803301)) (.fork (leaf 58384693) (leaf 95119232573485))) (.fork (.fork (.fork (leaf 69827243728991) (leaf 140204577906811)) (leaf 4522419)) (.fork (leaf 767577834835439090877182820374) (leaf 138004750229731))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 54] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 55974555)) (leaf 812149115899509316028228730888)) (.fork (leaf 88521357598865) (leaf 172))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 34636696870927)) (leaf 4571547)) (.fork (leaf 1228113899115946189564484649072) (leaf 84122371432583)))) (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 438945358537)) (leaf 136905775440087)) (.fork (leaf 137997233119323) (leaf 133))) (.fork (.fork (.fork (leaf 476933612333) (leaf 141304224768237)) (leaf 831958574674898568059919368264)) (.fork (leaf 37934560485379) (leaf 26941189365801))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 55237185)) (leaf 1015176725534081272640691126410)) (.fork (leaf 812149115309177476872504115208) (leaf 106113677893785))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 4366867)) (leaf 473980461859)) (.fork (leaf 861672762837928402911926845516) (leaf 472235418401)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 92919001325703)) (leaf 866625127531766708720460546126)) (.fork (leaf 127007083520135) (leaf 4456913))) (.fork (.fork (.fork (leaf 55531042021381) (leaf 458677773053)) (leaf 54335955)) (.fork (leaf 132507057627309) (leaf 4342045))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 48, 56, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(monoC true 14 5 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 62, 110] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43, 39, 63, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 55531042054213)) (leaf 645)) (.fork (leaf 58384665) (leaf 26941189365777))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 4243781)) (leaf 4555235)) (.fork (leaf 96218744217647) (leaf 62127843418185)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 4227369)) (leaf 45631544647683)) (.fork (leaf 57105189) (leaf 1030033819615609698666218192928))) (.fork (.fork (.fork (leaf 59930162520133) (leaf 1129071441495734758279226654792)) (leaf 1178595087991454503742496538716)) (.fork (leaf 100615985488007) (leaf 4465183))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 62127843434573)) (leaf 55253571)) (.fork (leaf 647) (leaf 66528037642343))) (.fork (.fork (.fork (leaf 4407727) (leaf 57629541)) (leaf 106113677910169)) (.fork (leaf 4424105) (leaf 124808731320451)))) (.fork (.fork (.fork (.fork (leaf 452503003883) (leaf 4342041)) (leaf 105015105904687)) (.fork (leaf 29138736029701) (leaf 463107498759))) (.fork (.fork (.fork (leaf 35738356211743) (leaf 47832447000599)) (leaf 69826975162423)) (.fork (leaf 55401045) (leaf 92919001391241))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(endC h 11 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 34] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 27] (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 78624276406403)) (leaf 99517413531813)) (.fork (leaf 817101480593356629586108497930) (leaf 65424633258007))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 1247920940039705221737177874552)) (leaf 1049843277800734667185996464168)) (.fork (leaf 4538777) (leaf 950815326183454880137596502112)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 107212249784323)) (leaf 35737953542169)) (.fork (leaf 117111747322053) (leaf 70926889590897))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 66528305913909)) (leaf 1119161876109595754168954421316)) (.fork (leaf 101716973658265) (leaf 96216999387271))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 131403384938543)) (leaf 98)) (.fork (leaf 44535388905489) (leaf 133606032564323))) (.fork (.fork (.fork (leaf 55450203) (leaf 118211393151111)) (leaf 1084509830362490931463398277174)) (.fork (leaf 30238247673863) (leaf 59930430972003)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 673482905652448238364382052364)) (leaf 138004616012003)) (.fork (leaf 57613155) (leaf 4391245))) (.fork (.fork (.fork (leaf 57056031) (leaf 103916265447477)) (leaf 15976151900248694787)) (.fork (leaf 114912858284177) (leaf 137997233135739))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70927023824959) (leaf 139105067032699)) (leaf 138005018599603)) (.fork (leaf 453979579121) (leaf 693292364427729395758477246472))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 130306155323589)) (leaf 85218258313243)) (.fork (leaf 655) (leaf 55810695)))) (.fork (.fork (.fork (.fork (leaf 66528440279127) (leaf 4260199)) (leaf 4522491)) (.fork (leaf 69823216672815) (leaf 70926084186217))) (.fork (.fork (.fork (leaf 4571561) (leaf 54499815)) (leaf 35737416605713)) (.fork (leaf 1228113899115955198964373258352) (leaf 42951385169))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 69827243663455)) (leaf 4309253)) (.fork (leaf 575) (leaf 757673105447744466510940487698))) (.fork (.fork (.fork (leaf 56367819) (leaf 464584073995)) (leaf 87421577486363)) (.fork (leaf 4473315) (leaf 432904823479)))) (.fork (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 30239724216359)) (leaf 111610833232003)) (.fork (leaf 52212482138) (leaf 51272843340))) (.fork (.fork (leaf 118208171532423) (leaf 114912858317003)) (.fork (leaf 114912724033613) (leaf 4456951))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩,⟨(incC true 15 31 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 107] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 48934106603545)) (leaf 122606352326811)) (.fork (leaf 42682916941) (leaf 48185458718))) (.fork (.fork (.fork (leaf 119310502125765) (leaf 139104664461493)) (leaf 134705544077493)) (.fork (leaf 135801968418967) (leaf 55417431)))) (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 118209782145159)) (leaf 56171187)) (.fork (leaf 140203907735727) (leaf 4276553))) (.fork (.fork (.fork (leaf 54352341) (leaf 4374849)) (leaf 792339655980340863884071403552)) (.fork (leaf 4276533) (leaf 467671458581))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 688339999733990172990103502854)) (leaf 68725718556749)) (.fork (leaf 92918464454791) (leaf 43085619283))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 62125695688749)) (leaf 136901614280857)) (.fork (leaf 56628540153895) (leaf 440556167885)))) (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 454113813233)) (leaf 4309351)) (.fork (leaf 136905775308983) (leaf 4456897))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 127005338427527)) (leaf 4243821)) (.fork (leaf 1267728283084202655529647472768) (leaf 61029271330887))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 75, 123] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [35, 47, 55] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 140203773255855)) (leaf 4227353)) (.fork (leaf 56548065) (leaf 53002939))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 138005018534011)) (leaf 139105067163771)) (.fork (leaf 931005867408065628105368862776) (leaf 812149115899473287231209766920)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 4211019)) (leaf 4530727)) (.fork (leaf 99516339658901) (leaf 55990941))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 57432909)) (leaf 4506085)) (.fork (leaf 4440461) (leaf 62127843434569))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 136904835670185)) (leaf 124808194449539)) (.fork (leaf 141304358985951) (leaf 58384695))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 66524279119897)) (leaf 53582199)) (.fork (leaf 46734143692805) (leaf 54893079)))) (.fork (.fork (.fork (.fork (leaf 4391291) (leaf 127005338443943)) (leaf 445254361817)) (.fork (leaf 99509359501333) (leaf 97318524526737))) (.fork (.fork (.fork (leaf 70926889525313) (leaf 138003542139035)) (leaf 55827081)) (.fork (leaf 138004481663099) (leaf 56629748359175))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 8 (by decide)),(incC true 2 4 1 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 51, 3] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 95118293082253)) (leaf 5014110)) (.fork (leaf 67626206978075) (leaf 125907840344261))) (.fork (.fork (.fork (leaf 4522401) (leaf 56875785)) (leaf 1109271653573455062324326301760)) (.fork (leaf 141303956250817) (leaf 822053845287203942044074016780)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 97318390276241)) (leaf 4440573)) (.fork (leaf 44) (leaf 114912858316945))) (.fork (.fork (.fork (leaf 1124119076801887445821395845190) (leaf 62129454243913)) (leaf 72018749874179)) (.fork (leaf 4432411) (leaf 119311039013063))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 52642485)) (leaf 129208120270947)) (.fork (leaf 106115691372719) (leaf 4440451))) (.fork (.fork (.fork (leaf 4489723) (leaf 140204310323383)) (leaf 4473301)) (.fork (leaf 83022322917507) (leaf 38521659407)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 62126769446957)) (leaf 110512261111943)) (.fork (leaf 31339638497305) (leaf 4522489))) (.fork (.fork (.fork (leaf 134702591025205) (leaf 980510172086854270676569718796)) (leaf 96218744414255)) (.fork (leaf 4309265) (leaf 29139004497941))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 51133264076869)) (leaf 53778831)) (.fork (leaf 4292909) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 69825364418639)) (leaf 599)) (.fork (leaf 70926621089897) (leaf 476665144109)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 72019286745091)) (leaf 4276521)) (.fork (leaf 35737416622125) (leaf 4227421))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 132507057823917)) (leaf 35736342700049)) (.fork (leaf 635) (leaf 118210990497927))))) (.fork (.fork (.fork (.fork (.fork (leaf 4391253) (leaf 57990033)) (leaf 965653078595662189055595044870)) (.fork (leaf 4587981) (leaf 4325687))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 4465183)) (leaf 67626341195803)) (.fork (leaf 4555177) (leaf 116008879808643)))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 136904835915945)) (leaf 48933703852103)) (.fork (leaf 4358441) (leaf 58384657))) (.fork (.fork (.fork (leaf 4440533) (leaf 4456849)) (leaf 472369652513)) (.fork (leaf 615) (leaf 4374811))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34] (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 132506789388489)) (leaf 68726792233005)) (.fork (leaf 921101138278652443468940214356) (leaf 58384727))) (.fork (.fork (.fork (leaf 54139323) (leaf 4563499)) (leaf 4596271)) (.fork (leaf 68727597867061) (leaf 767577834835439091427274178582)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 970595771292620742025836265480)) (leaf 1143928535060736335292688089166)) (.fork (leaf 48051224604) (leaf 140200551833775))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 58384705)) (leaf 4301323)) (.fork (leaf 121506572230797) (leaf 141304358969585))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 85222151577731)) (leaf 132507192058031)) (.fork (leaf 4227437) (leaf 138005152948451))) (.fork (.fork (.fork (leaf 4260137) (leaf 106115557138605)) (leaf 4456865)) (.fork (leaf 99517816021045) (leaf 139104933028021)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 1178586625400023222798062420060)) (leaf 454248047345)) (.fork (leaf 96214716899371) (leaf 95110776053773))) (.fork (.fork (.fork (leaf 49796268086) (leaf 136904835899561)) (leaf 113811198828687)) (.fork (leaf 69826572574767) (leaf 4407683))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 42, 122] (by decide)) (by decide +kernel)),(endC h 42 true (by decide))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 881482221023039860632889884708)) (leaf 4456887)) (.fork (leaf 732911281978543932467369525284) (leaf 141304358969537))) (.fork (.fork (.fork (leaf 53598585) (leaf 65427854876743)) (leaf 4596271)) (.fork (leaf 58399683) (leaf 54319569)))) (.fork (.fork (.fork (.fork (leaf 127007486173319) (leaf 46574649350)) (leaf 120407194820635)) (.fork (leaf 911196409186092210184164016208) (leaf 442032743119))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 119311441666201)) (leaf 41877512257)) (.fork (leaf 52883652708) (leaf 846815668756404478836625522758))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 443375084243)) (leaf 98416693764227)) (.fork (leaf 4522423) (leaf 4440517))) (.fork (.fork (.fork (leaf 57285435) (leaf 138005287166179)) (leaf 4456945)) (.fork (leaf 4497955) (leaf 70926889607277)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 135804116164807)) (leaf 58383297)) (.fork (leaf 464449839883) (leaf 139104127590573))) (.fork (.fork (.fork (leaf 44964896879) (leaf 56924943)) (leaf 440690401997)) (.fork (leaf 4424165) (leaf 4440541))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(monoC true 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 115, 67] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 99, 123] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(incC true 6 13 5 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 762606125262424593148619816980)) (leaf 135805189939383)) (.fork (leaf 69826438291535) (leaf 5021748))) (.fork (.fork (.fork (leaf 693292364427837485998026162184) (leaf 55040553)) (leaf 4456953)) (.fork (leaf 138004481728715) (leaf 4587991)))) (.fork (.fork (.fork (.fork (leaf 141303956250857) (leaf 119311307448473)) (leaf 639)) (.fork (leaf 70926889607261) (leaf 131403384971311))) (.fork (.fork (.fork (leaf 4407775) (leaf 437468783299)) (leaf 4325655)) (.fork (leaf 136905372803273) (leaf 34638307647519))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 4243717)) (leaf 58384717)) (.fork (leaf 4489679) (leaf 4358465))) (.fork (.fork (.fork (leaf 4588005) (leaf 693292363247137775041065943048)) (leaf 25839664226311)) (.fork (leaf 56908557) (leaf 1134023806189564056888371396682)))) (.fork (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 461630923525)) (leaf 4358509)) (.fork (leaf 88521223381137) (leaf 64328208916533))) (.fork (.fork (.fork (leaf 4407791) (leaf 473711993635)) (leaf 4325657)) (.fork (leaf 732911281978543928618877485064) (leaf 4309289))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [115, 107, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 39] (by decide)) (by decide +kernel)),(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 26)) (leaf 827006209981051255601953816590)) (.fork (leaf 4473317) (leaf 4235779))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 35736342732825)) (leaf 96218475782191)) (.fork (leaf 136901614297269) (leaf 54628696190)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 114912724066501)) (leaf 130304007577645)) (.fork (leaf 45636067449) (leaf 4587979))) (.fork (.fork (.fork (leaf 122) (leaf 1105924)) (leaf 141304224751809)) (.fork (leaf 4342093) (leaf 1084492905179650891422031331382))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 4522453)) (leaf 57088803)) (.fork (leaf 68725718556701) (leaf 4555183))) (.fork (.fork (.fork (leaf 4456857) (leaf 120406926254107)) (leaf 139104127393965)) (.fork (leaf 55530505150469) (leaf 4407687)))) (.fork (.fork (.fork (.fork (leaf 4309295) (leaf 85221748859011)) (leaf 653)) (.fork (leaf 4391271) (leaf 886434585716887172541300916262))) (.fork (.fork (leaf 135805190037703) (leaf 4538755)) (.fork (leaf 35736342732817) (leaf 931005867666333557035696324664))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 85214097530899)) (leaf 35737416605737)) (.fork (leaf 53565813) (leaf 1148880900271092483463989821520))) (.fork (.fork (.fork (leaf 673) (leaf 577)) (leaf 103915996995637)) (.fork (leaf 437334549187) (leaf 69825364353055)))) (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 1084509830141125496230477217846)) (leaf 87420906365063)) (.fork (leaf 464852542219) (leaf 56498907))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 54843921)) (leaf 732911280207620468745741565960)) (.fork (leaf 4342047) (leaf 131404458745903))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342111) (leaf 50064736314)) (leaf 4497955)) (.fork (leaf 4358513) (leaf 53746059))) (.fork (.fork (.fork (leaf 4563499) (leaf 86322064891931)) (leaf 4505997)) (.fork (leaf 1030033819615609698666218127392) (leaf 4538829)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 625)) (leaf 47833655336967)) (.fork (leaf 4235779) (leaf 1193447346517305449837751713954))) (.fork (.fork (.fork (leaf 4292987) (leaf 1262776220732490710621275799678)) (leaf 673482905652448238364382052360)) (.fork (leaf 80823433846787) (leaf 132504104607917))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩,⟨(monoC true 5 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112, 120, 72, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 26] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 4 (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 466060649233)) (leaf 54494462076)) (.fork (leaf 792339658304644129070137147440) (leaf 88521357615255))) (.fork (.fork (.fork (leaf 42817151055) (leaf 48934106112023)) (leaf 1153833264669796396540917596242)) (.fork (leaf 4473335) (leaf 5014111)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 14844950634499)) (leaf 955748349207967563039883952259)) (.fork (leaf 4456839) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 4440523) (leaf 4276569)) (leaf 24740957888517)) (.fork (leaf 1059748007188411278803332268172) (leaf 4571553))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 45099130993)) (leaf 44535388905541)) (.fork (leaf 132506789404841) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 435992208065) (leaf 53762445)) (leaf 4227445)) (.fork (leaf 935920755438411884356153589818) (leaf 226)))) (.fork (.fork (.fork (.fork (leaf 802244386511814693861076803650) (leaf 140204578889967)) (leaf 931005867666333555936184696888)) (.fork (leaf 4456905) (leaf 1129071441200555326253214793800))) (.fork (.fork (.fork (leaf 136905372803241) (leaf 4292895)) (leaf 43488321625)) (.fork (leaf 4210967) (leaf 4211039))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 50, 98] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 2 (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926084186193) (leaf 57809787)) (leaf 54303183)) (.fork (leaf 703197093815532109814848192524) (leaf 452771472107))) (.fork (.fork (.fork (leaf 846815668756404478836625522710) (leaf 46734412161093)) (leaf 55056939)) (.fork (leaf 69826572574823) (leaf 141304224751857)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 1267728283084220674327277469824)) (leaf 693292364427837485998026178568)) (.fork (leaf 95115071037453) (leaf 127005875364007))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 4358455)) (leaf 4309293)) (.fork (leaf 85214231748619) (leaf 460154348287))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 911196409186092210183895384112)) (leaf 132505178546321)) (.fork (leaf 113811198697607) (leaf 56711925))) (.fork (.fork (.fork (leaf 51809779796) (leaf 4268551)) (leaf 57731273269289)) (.fork (leaf 59928820162629) (leaf 4505987)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 4292891)) (leaf 4456879)) (.fork (leaf 69827109511271) (leaf 58384765))) (.fork (.fork (.fork (leaf 40132468775) (leaf 30239724199943)) (leaf 141304358985919)) (.fork (leaf 792339658304644129070137081888) (leaf 127008962797667))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [54, 64, 40] (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩,(monoC true 9 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 54] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 1049828770395719859609753681960)) (leaf 4506061)) (.fork (leaf 51407077454) (leaf 475322802985))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 121510330736797)) (leaf 18144022437905)) (.fork (leaf 132506789388457) (leaf 96210421866511)))) (.fork (.fork (.fork (.fork (leaf 4473225) (leaf 4358445)) (leaf 4260177)) (.fork (leaf 68727060930605) (leaf 134702322065461))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 56515293)) (leaf 39033669476355)) (.fork (leaf 437603017411) (leaf 455858856691))))) (.fork (.fork (.fork (.fork (.fork (leaf 121510599237829) (leaf 4489645)) (leaf 35736342749201)) (.fork (leaf 106113677861009) (leaf 53401953))) (.fork (.fork (.fork (leaf 4309357) (leaf 4506057)) (leaf 136903762026697)) (.fork (leaf 4243835) (leaf 134702322327605)))) (.fork (.fork (.fork (.fork (leaf 467537224469) (leaf 4571575)) (leaf 55958169)) (.fork (leaf 4588027) (leaf 4243757))) (.fork (.fork (.fork (leaf 4587973) (leaf 841863304062557166928214392852)) (leaf 68725718491165)) (.fork (leaf 4571527) (leaf 4522393))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 101717107974297)) (leaf 139100905971885)) (.fork (leaf 57465681) (leaf 742796666782183246296282071052))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 4407755)) (leaf 56892171)) (.fork (leaf 4210951) (leaf 53188935)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 1138976170440675999679115264076)) (leaf 58006419)) (.fork (leaf 1049843277800734667185862017064) (leaf 70922862583841))) (.fork (.fork (.fork (leaf 96214717030447) (leaf 1158785629363652716749034913876)) (leaf 141303956300009)) (.fork (leaf 105015105871919) (leaf 136905775325399))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 40266702889)) (leaf 464718308107)) (.fork (leaf 461496689413) (leaf 99513654485043))) (.fork (.fork (.fork (leaf 4358521) (leaf 46173003905)) (leaf 74225826193411)) (.fork (leaf 583) (leaf 4440499)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 53221707)) (leaf 629)) (.fork (leaf 53823291506) (leaf 139105066262651))) (.fork (.fork (.fork (leaf 4506083) (leaf 106115288703129)) (leaf 96218610196615)) (.fork (leaf 86322065793051) (leaf 4424137))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 133605898084451)) (leaf 1183547452611514839355532492894)) (.fork (leaf 130303739125805) (leaf 4456919))) (.fork (.fork (.fork (leaf 4276597) (leaf 117110136348821)) (leaf 4571537)) (.fork (leaf 140204578824383) (leaf 1242968575345848894931856703606)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 141303956299993)) (leaf 46843117578)) (.fork (leaf 4374789) (leaf 57826173))) (.fork (.fork (.fork (leaf 48453926946) (leaf 62129856897071)) (leaf 110510650499207)) (.fork (leaf 455456154355) (leaf 96210421899279))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384645) (leaf 140204444672215)) (leaf 134702322458677)) (.fork (leaf 4571529) (leaf 100615582834823))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 4588033)) (leaf 470758843163)) (.fork (leaf 58384761) (leaf 50467438656)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 15971647750865510403)) (leaf 96214716899343)) (.fork (leaf 4325697) (leaf 4342033))) (.fork (.fork (.fork (leaf 4424109) (leaf 4489665)) (leaf 827006209390692394298373619726)) (.fork (leaf 24740152582149) (leaf 53385567))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103, 127, 79, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 108] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(endC h 1 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 708149458509379421723259224078)) (leaf 58186665)) (.fork (leaf 130307497500845) (leaf 139103053717709))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 1049843277800703140339202981928)) (leaf 250)) (.fork (leaf 105015642808479) (leaf 120406925860891)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 4243741)) (leaf 439079592649)) (.fork (leaf 50601672770) (leaf 4407751))) (.fork (.fork (.fork (leaf 53926305) (leaf 4292941)) (leaf 4211047)) (.fork (leaf 665) (leaf 54155709))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 1163730740281207899548793618518)) (leaf 140204578857083)) (.fork (leaf 100617059377319) (leaf 132505178579089))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 66528037642313)) (leaf 31339772813337)) (.fork (leaf 4424129) (leaf 47782756376)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 445120127705)) (leaf 673482905652376172523805573128)) (.fork (leaf 132503030833297) (leaf 1228113899115955198964373520496))) (.fork (.fork (.fork (leaf 643768717489364360317315907589) (leaf 4243805)) (leaf 44535120453701)) (.fork (leaf 72019286728707) (leaf 72019286777859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129454243881) (leaf 119311441764563)) (leaf 57645927)) (.fork (leaf 42334217707533) (leaf 4211015))) (.fork (.fork (.fork (leaf 4292893) (leaf 132507192107217)) (leaf 132506789159081)) (.fork (leaf 112711552868493) (leaf 4473271)))) (.fork (.fork (.fork (.fork (leaf 827006209981051255051862458382) (leaf 43435608825863)) (leaf 1158785629363639204299945443412)) (.fork (leaf 443643552467) (leaf 121506840682651))) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 732911281978543932467369508872)) (leaf 119311441764553)) (.fork (leaf 57449295) (leaf 66524816023605))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 53286355050)) (leaf 105015105675311)) (.fork (leaf 4530727) (leaf 136903762043081))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 29139004465157)) (leaf 125909315919971)) (.fork (leaf 4325725) (leaf 911196409186092210184164016176)))) (.fork (.fork (.fork (.fork (leaf 70926621089857) (leaf 131405666967751)) (leaf 53942691)) (.fork (leaf 56630687948871) (leaf 4440549))) (.fork (.fork (leaf 55614063) (leaf 132507191861423)) (.fork (leaf 4309361) (leaf 127004935774343))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 104] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 119] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2ae455b8ab3178a1d0c4c08563140a2ee433b8bc7095d2f5e5de8bb709fe20544b380b90ac6266c5d14bd9967a21fc32b850f17aa2cfc2b7843f17b22e6459f8b35179a0bf422782cf06b6153413c813502d62f5a5ecc2c5074a0b3a5ebc62917a12f5659a85b517a71e0c5e8ca7307552f365ca89c515262a44130818d0d322e725e7cbb7146628c45158bcf146228ac5e2828b15b62b7c5e68602979f260456e8ae30516180c35580b8979b2f0c35582451797259c5e4c56313352f1e46783f8978b2edc1a080b90e861aac2b1860313362b941228bc392722f0c4fd89fd115612bc045847497872e4c42980f10efa022c4558a01095d2ea65ca89c504c2063434c8ba097832ef45db8bc109fe259c2b1881501722e8c4cd824501162ea42578a2515be0a2a5d4c64709fe259c2b180b9102a2ea25e0cbb7177a205427f80b9145228bc5dfc28b15b6180a5dec647176f081c5ddc7ef048a24e45dc8bbb13fa28045db4bbb97760aa438787ef060e09144c0808b156a12ba5ddc0f108ea214c5c989fb11562abc55884af1302188c183870e977327fc5018bb793762e4c4558bb58efa214a5d9c2c5074a10fa5d8c4330682042c39589bd0b0a035c48d80ed108d2ebe2198ae715c2275401985eb175b180c512828a97570fe42574ba98c062e8c572899b095e09140454ba5926a2e925d3c61b174b1c9c2094ba397462894516828b15ba26025d1c60315b62b8c1458a2713012e865b78b75173f109c547873a973b109c5b6873a97370b3c59d887e973325545cbc8e5172b27141954b938d1a16025c8c32f0a3d2e3e473851e971b175c28f4b8b84c6147a5c4c7350a3d2e1e210851e970b00ec28f4b83931a147a5c0c6650a3d2dfe118851e96fb147c1f181ba96f7147c49181ba96f3147c14a81ba96ef147c3b481ba96eb147c22f81ba96e7147c41e81ba96e3147c29181ba96df147c0e081ba96db147c1ba81ba96d7147c21e876696d3147c060876696cf147c4b5876696cb147c325876696c715ec3064b61843e18325afc6eb0c192d761e6860c96b701643064b59936618325abc7670d0a147a5aac7670636147a5a9c7670fea147a5a8c76709ba147a5a7c1fb0ecd2d36021876696971f943b34b4985421d9a5a3c7710ecd2d162348766968703a43b34b418d8e1d9a59fc767105e117259ec7670362117259dc7671232117259cc7670ec2117259bc76708a6117259ac767130a1172599c7670cba1172598c76705e21172597c7670fae1172596c51f03b20382595c51f070a0382594c51f002a0382593c51f13c60382592c7670eda0dc2591c76708c60dc2590c76701ca0dc258fc767108a0dc258ec94b0c192c6e16f860c96331f1c3064b17826e183258ac8930c192c4e2b8860c962308443064b0f8dc61832586c3c10c192c2e027860c96130e9c3064b078c1a00e41494b058c1a12ec1494b038c1a08bc1494b018c1a1bd41494aff8806038257ec08d01c12bee4a080e095f3189c0704af78716038257ac01901c12bce35f80e095e30d640704aef904a0382576c44d01c12bae070897b10752ba607082e910752b9e07084ab10752b9607088a510752b8e070857d10752b86070822110752b7e07083cf10752b76070805b10752b6e07089b510752b66070877306e12b5e070846b06e12b5607080eb06e12b4e070884b06e12b46354860c959f0cfc3064acd90261832565c37109fa0382564c371033a0382563c37111f60382562c3710bd20382561c85106e12b064f28370957f1ae41b84abd86a60dc255dc81d06e12ae61b8889d00012ade1b8821500012ad61b883c700012ace1b8805500012ac61b8868100012abe1b8831500012ab624a81ba955721f40dd4aa983ea06ea553c03d03752a964c881ba954719a40dd4aa180f206ea54fc92503752a7614d81ba95371dac0dd4a99837627d428f4a9783761b3c28f4a9586ce06ea549c1bb051a147a548c1bb1312147a547c1bb0fba147a546c40b05252a2e04b8292951318cc1494a87856e0a4a542c79505252a0e495845c9503119422e4a7f835a117253ec91508b929ee300845c94f31d7422e4a7788ba22a43b34a7588ba15fc3b34a7388ba10443b34a71837604e441d4a6f8376225441d4a6d837615cc41d4a6b8376084c41d4a6993a20a4a533c17105252996469829294c716f41494a618e320a4a52fc407052529764a1829294b718b41494a5985660a4a52bc78d0525295614980750c19294e307829294a30a4c14b860c949f0a4c292860c949b0a4c0e1860c94970a4c365860c94930a4c06c860c948f10d41494a45921a20ea521c75910752906066883a947f25d441d4a3d90761c7c0704a3b907602540704a399076251c0704a378c6220ea51ac83b0f220382519c83b02020382518c83b0a7a0382517c83b072e0382516c83b004a0382515c83b13920382514c83b06620382513c83b100e0382512c83b09e20382511c83b095a0002510c83b0286000250fc83b114e000250ec2930602183250dc15f052528664628292942f169c1494a15847e0a4a509c705052528461f78292941f16dc0004a0d871a0002505c01d00012826000887506e1281e000854f06e1281600087df06e1280e00088b306e12806000859306e127fe00083df06e127f6000807106e127ee000892106e1) (q (ReplayFast.packedGroup 6 0xb3c43f83a51a91358e5b98b7b16fa109c167887f0ba21b8424789db12d934ee1e88d3a9ac320342144d459a8a1bfa6afc73b10021cca6a6c933191e35326aec0cf1ab7051c1b94ad999262b6266fccdf1779356623885c90405355e1b58654973b123c20f85d110022e72680cc3b1a0133864948ce09aab0dac4a24c2f958a30ba6a6c21b05fe2402658ccb1059e2dbc685856f1a9a109a6a9c74d0f69354615f86aa9a432dec69082ce99c330ec638880b1a0134c63518d3099d72ef46758bbb19c21d7a6a7c27f12ed35362e8843f091e1aba6a5c6e10e29352621f856e99bb337448d4d4798c621e26a2c7ad0ad533865dc8ce106c12ee661c8bb89a870e4c15a4d41857e052403385cc9a7f052403388de974f32045d34ba5992e045a556c97d136d2aa65548aad174f0fd43858ba702762e9269ec9eb17530ab45cdc16b173609e45ccc03717322ea41624d2d815e203469688649a77171409084831a731a8c39e4d3788660d0415f8d279a4e173269ac6a307a234ce2e2848297a72f4c41380409a6309a403e4b97874a2e5c0564d2f92161f12696c5c511b6120c0ab86a31a5609a414e807c9a57263c62486669a53259c27f848911be349e033884702921dd428b84549a4b11540a480669a470e4c0b64d2196e62df42138bb390fe2e545d9856e99bf337c12c4ad995b22c945958b690389347e07b89129a3b246c68dc72b01ae16144de4d198f06143a5cdc20f026a2e6c21f4d1783de2c22680c07f135a340437f4d1596a60e22689cca308f134463028d0f930e08a43488417177934364dd88aa9a172cec43f4d0990ca2032683c50b037934165f68c7f18222a064df8a810b0d340e63f85011822161a680c7ad05cd331e5878acf165a2c9c6634cff86d6224267ec4a3026133565678cd499f733342b54cc78cbe159466381b299f330e40db4cf784a633d642381cb0eea20c2677ccef13f622ac23a8bc109121cac4de858501ae246c076884699e72a5c1f24a4f90ae293c1554cf198762cd41af86c305ca25cc3e5855118522b145648b08957f147455f828e947f05fc51f825099df2e4c42980f11782122439589bd0b0a035c48d80ed108d33b665c898099d7259c27f848919d31cac42389bd01da161448d80d697af27f44fd884701da246c06b8585137a1cac2448bc117ae11d42d888ab0c46339e55784ae99cb266c5e58ce38ac61d0c1454ce184b2337e4de858501ae246c66ec0ed108d336e3ce82430b9e2b3c61d83370cbe33440db4cc1998227e2668c37319a206ca66ccccf11212ee662d8836975728145d58bb897470d0433b83b70ac6259c3a186ab1745335e2e7883699ab197c0d94cd395662adc5e14cd192160742667c36b13f133363d6896899970e4c20c4cc992160de2663c9690f5a27ca662c50b0a5d330e3d681f299830dac0074cbf93f20dac4f74bc595722adc4c08a05145a2ee42578bc507f22e8c46786ab197a19da5e5ca25144e180c4c086ab179532f64b3856299772edc27f8489035d32e64cd8244977b06bc435819f17792f4e2da8bd2973721fc59d8b7116ee2e6c656873b151e32da5cdc261058a0e945cd4cb7884e0b3c5ca8cb5858a0e92659ccad0e7532c613082c5074a10fc1df856f12da21fc4ed8b71195f123c2e88426995b271434c4b95972a06325cbcb97014d32ae40a8bbc976f02e45db4bbb911a2eea654c0a3129d329e31a82ba994b1e642424ca3820e219a650c54503d5327e1cf802e993b0cf44084c9b89f6066264cc8f90bcd325e1368740992b10b405a4c9392c2190a648c2d10f79323e24d8126991b0ecc0244c8b932a19c2644c3050fd1321e2678160990b231c2d54c8384821c22640c3f3010931fe077884e98fb14cc0eb4c7b8702004263cc9e10d6931de1a7881898eb241c2fc4c7384fa1d4a638c503174931be0d18ba498db240c5d24c6b8be22e92634c2751749319e3a58ba498cb1a342ce4c63974a103c3064c61974a02843064b1d963a2e9262fc543174931760f48ba498b70e745d24c59805a2e9262bc9cf174931563528ba498a70cec5d24c51901e2e92627c4f9174931360cb8ba498970a945d24c49974a1ddc5d34c47974a11bc5d34c45974a074c5d34c43974a27745d34c41974a1ac45d34c3f974a0d2c5d34c3d974a141c5d34c3b974a1cc43064c39974a10743064c378d1a020261ac92f174930ce30a8ba498630a8c5d24c2f8d1a274a616c68d111530ae346856098531a342538370984f1b6c5d34c2587722e9a611c99d174d30861858ba6983f2e9c018829294d329a45d34c1d974e1a9c1494c1b92c62e9a60cc645174d305e1698ba6982b1efc5d34c13893a2e9a608c129174d303e4448ba6981b157c5d34c0b840a2e9a604c3b5174d301e5d286b7174d30165d28351174d300e40d8ba698032e9c2848ba497ff2e9c4848ba497fb2e9c3aa8ba497f72e942228ba697f32e9c0648ba497ef2e9c4b88ba497eb2e9c3278ba497e72e9c1718ba497e32e9c4d48ba497df2e9c138829297db2e9c3a28292948f291c5d34beb974e0a245d24be988a22e9a5f3c0d3174d2f964bf8ba697c70bb45d34be18fa62e9a5efc68d03bd2f764b0864301b52f6e32084f70a821c94127886502ae203444d842900f92ec65d8812a978f1edc14f4b99973215341674bc58682) (ReplayFast.packedGroup 6 0x120c3ec880d0d460f64432826903061c9403e8951136e2ebc3e8812b104e2f546738e1906ca1d8c3ec83d9030625445d7812b0b6237c45ca829e97ab34342d78bc3048a2f545cacb95108e2f2c16282bf1aca17343608d9c97472e8c15f85cd00ce052422a85170eea211a6e6c847175e1dd46e6879e97af2f5c0d74dd1908e07fc2ac85a5053e1dd40d78bab0a2e158c22a8d411ba1387e1b5873e97ab0a7c6908bd49c3b21a452c8db89c37131443286ed0e4934361168be30cb214dc4ad8a430de619645088a5b0ff12806647810c996b2c644058ca316c229d4636816f1969339e31182a908ea339c50089fd1a19339e6738dda97b31d8c3ec83d917b12f465e8829e9c1f35941628b9508f6383c2da4e199bba185c4234d119a22211a70bc35b089d34764238d1d197538563438e13813e38462a08d3d89ee37263208b9397260fb46e44ddd82ba38367068ddd1bb234f2707cdd905f938366908ddc9727011438183af1725382e70587030ab22ae414f4cb9835e2ac465c4e0b835e2ac46774b9397920a7a6b6ccd3053d38267048d6d1725382655b829e941306bc5578cb99bb612245e04b93835e2abc6774bb5976a2e4a6f0ce071bc2158a703ce07197228244fe8e049c0f281470189809c0b26ec5e14e039c06381407088d906e13816702883b10120382702c00111de0dc2701ce031c0a00042ee83709c0b20ec19a80e09c0703840bc83709c03320415e88c89bff295c63f8a4711fa302c2c34dfd80661d0a5d5ccd3048a2ae455b86771336233c5d589809bf72acc6ed8bc1091206ba6fcc61706c937665498a911bb137de4ff89fd0d120b1c1248a36975b32a438e4bb7976e0a2a655cac7159216e26a2cc1d021229641134cb5829a32d46a2830c99d72acc14f85590e0631e40d78cdf19d623341b04dc79b8e06bc24484ff1956259c3018bbb144a1d7c326828a997706bc5738ae1091232ec6558bac9beb296460e880507961dfc1138da99b520ffa687c0ed1a1d37ce6538c0117f62702672ca39042d36f64c98dbc97470d04219812b1746376c15485b102ce2f0c55a8adf15ca33944c04df1956e2ae46ef8cd29b3b195c03383d10292171422a84831b3a145a6f7c99b0b6137b64ab86f714a537ae2c584b29bd312cc2c587d49bcf1f444db4de58e4a21926e7ca4704552e5e5cb82ce9a1302bc3928d08979f195c1e885c509061a8c39e8b79140e0a7c09081af0b4a33bc3818559015e20344328725136e25f417e8bcf1b9e211a6f1c49717f618f26e1cc7f1b8537865148a2f177e042c39589bd0b0a035c48d80ed108d377e02584d502ce2eac1db89809bbb16d423d835b01a2088c0be82b90056178c44287b70e7a0a7c3518bd50906143c2e2865707a1376e078847510a622ac4fd8b929bb332c46ebcbb31965375638883d29ba7156411e4dd186822b9c57089670e861aac5d64dcf8eea0afc6e6c5171a4b34942e64bbf8682259c3a186ab177d2a0663f8a471501372e63f8a4703f230641154cb59876184c03f4bcd979a32d41674b9f83fe16925e4cab319de06ba5e5caeb15d22b9c570834117462f2c467828b17561d0c5e48980995b01ac5fe87fa972b2de45b98261172a32b45cf4d1d81da34726e4cd11108d371e5db84ff091206ba6e2ca130c4a1fe26e1c7ed1771370603088230b7136fe22c8c45123936e66428c1d1b7136f639684789b771ec4308811a9b73215460985829b6f31e408d4db598ea296c2ad817e9b67230c3b74db184c218da6d7c1950ffe247a6d6cb1f1642086269ac2e513e22d025ecc18312a12f1e1b588349a7b0bf469e822302fa0ae401585e3110a2f1c39e8bd91a692ece5b68b7516ee109c5d982ce9b570f4c6d4c71105dd33fe67f88349a772ea4360844f1a762f465cd8b3517a1369e6428b1d09c2024414185131342369667e80089b47122465586029b43009c30989ac9acb29cc6b24d9f9a162a3c6584d77832a35da690cb7d10fe2dec2b78d21087d34fe22a8d3f06c136763ba86a30b4a1cf40904d9b872602ca690cb791a422a3c39d82cf195a36661d282610589309661289f69b2f123c20f85d110022e7a6cacc8d0439364e39281049b230b1c0038a949b1f21642874d7596a62d5c2dc4d798bfe0c846bc4d0b974210fc1df856f12da342c43f8d75059d34063098d009b1b32544fb4d8b93b603126c4c50b0391361e265876e9af32c7c5908b231ae235e42454d7b994635ea6c2cbd50a1d35ee3368d7a9a7734ec14f4d83994a1cba6c0c5c50f2e08da6a4cd4910fd35fe42387750a2d35f60568427172a18da680cc690d4234026bdc5d9149d35e666586489a5b171424186a304d201f405789cd0dfa203443288db1a5a055c2a9829d088e02ec6b84d77859a015a6bac9db16ee35ce247873b1002107a5d0c4eb04c20b1435783a5091e0b3c20f85d110022e826b2c47b173616d41d58b31166635926b1ccb10b6a11ec1ad8657089e143c17e88591ac61c526b8c4a1160e04b2688c5311a21343e0da8d0e97532ea400d4b99973217ca5dec259177934f669e828697372e6c3144d5f9abe21ca5e2c96d13b60b3a66fc1ff0b4a11b41b287630fb20f642718cdf1a520afc38185630ab20a7c6698cb9178935be14f8d6d8ab21c0a6b5cb6516d20be26b4c36b0aa5359e25180029acb))) (q (ReplayFast.packedGroup 6 0x1e0c4134b9b87560bf45cd8e169a230eac0208b9b0d81346668c83aa9a3f347c1d54e1385fa1314709897d00b92ea617e80411752113a69ec2fd08f6385a556caad05f9385670a82eb05f93846708824f02ad364e11b8d931a79374e14f876f1ba6344269cc29f1a7204827aac0330c053d4e21380ad0ba21ea26afcd5f084d36c66d880ac9ea31bb42624f4f8dfa27340574dc99b920ce437e4d6180fa35845c94b9990fe1ed45cc856e9a97352c43f4f4d90fe01340474f4b808211ec3604d87808221644134e0d9c1a361a529c7110b2e294a6e8c711134a37425efc71108fa2f7a7a4c71107d13d1e38889b09e8b1c443ed4c038b160e0c6014f438b1603e45ef4f418b16269a79fc58b0d053cf62c582649e77162c11a4b41828e14b45a04b09828e12445844f39828e179279bc1470cf53cd625181cf16813cce2518115161130a6251875718513cc625183109e5f128c2184f2d894610da795c36b06fa2d02503c36b0c42281a794c36b019630a2793c36b064d3c961b580b6946f03543f98a369e4703541578bde9e4303544c14a95929a210454a4f1f929a1f847214f1d929a14d46014f1b929a22dc5294c1f929a130460f4f19929a091a78bc94d132d3c564a6814e9e27253432d4f11929a0bca576c52b0a1a2bb2787c52b07ee281a786c52b034a30a2785c52b0f4d3c26295826e9e0f14ac47b4a998726007c54c4b7f872616545bf4f0587261dec5034f03872613a2780c39303b53bfe1c9819a9dfb0e4c4874efb87261a7a77cc63b0b3e390a6efc63b06aa377a77bc63b049228da77ac63b061e3742779c63b0fcd3bc631d83449ddf18ec4514eed8c7618fa775c63b07cd3ba631d84d09dcf16641bb8a949dcb16640098c0299cb166444f8ce49dc7166442d8bde9dc316644ef4edf8b3224b276ec75f0866127a76dc75f12ce2eea6f7c9810cb20edc0b34ce7930219646f78ce69db31eb445a8b7e9daf1eb40068b4098971eb44988c4a9dab1eb42a88b089da71eb41428aec9da31eb43298c289d9f1eb43f54ecd8f5a1182765c7ad034d3b263d6866a9d8f1b5c60f4ec581c62a52761c1c715293b062948a949d7f0bec7214ebd917a390a75dc2f518053ae61198a529d6f12e45294eb593ce377a759c3871bbd3ac64588dde9d5f04fc6724ead89523392755c7cd19c93aa62c88ce49d4f235c51b4ea582ea28da751c78517bd3a860378bde9d3f054c5bf4e9d85ee2dfa74dc4bd16fd3a664248b409d2f18646254e9587e2312a749c87716113a460d48aec9d1f24445764e8d8112281a745c2a7140d3a262fd8c289d0f205c4b64e8593461c52741c1dd12253a0640680ae9cff213428b4e7d886604aa5dec9bd17792ed626a8bb49af3233c5dac3f9176932c66598cb09b43322c6d04d01991629d45b08d009b7731e46dd4dc598ea371251fcc75147d323e6478d78984b32546124e7b992e1eaa73ccca3134139de65186de9ceb328c33c4e7399460ef2738cc8f0f4139be63c895a9cdb31ec3564e6b99221632734cc9909b1320664081249ccf31d43fc4e6598f61412731cc970041398664088869cbf32042ae4e5d994e139a72dcc95097d396664a81549caf325417c4e5598f20272729cc9710bd394664b83949c9f325c07e4e4d99160f22725cc8b0431392664580569c8f322c2bc4a07940e11ca722cca71381390e53b86fa9c8332040b14e3f994e182271ecca701b938ee63d89d89c7331ec1a34e3798f2046a71acc95037d38ce65383229c63322c04c4e2f99161032716cc8b049938ae647843a9c53328c0794e27994614e2712cca90785388e65480509c4332a444b4d9d9922181a6b2cc7504a12e5664587229be3328c3bf4bd594ea20aa5d7cc7511b9374650387f09bbf28ec40f4d2998ea137a5d1cc750b8d34de63a817e99df323c05f4bc1991e17ba6edcc8f0e91337e61d807e97a3322c3734d3b98ea06ca54cca99138d373660e8dcc97af2c9c64d88ca9a8b32146a24cf394c22a02672ca6919c9373e63f8dce9b5b322c6d64d7b862e35ea554cc81155134165308d04977331fc5dc4d6b992a35aa695cc951a5536fe6538dbe986f2b4c61b4bdf97da2f7a60fcc1f19e532b66538cac9bc731e46f14a4f9946293a6e5ca570a02372a6e1cb151b85380e70183d49a1b32545358a6f06c62fa42904d4199460c325e5c15711b621926e6cc8500ca09542c14bbf9756158c5df82bf035d35b664087ba9bfb320424c4e199c320d943b187d907b2060c0d789511756158c5738ae1145228bc1458dfd0c05347668e8703108e07fc2ac85a51ada37343ba82450256145c5e584551a8206ba66bcc3918fe090c66b4e0f946208b45f18dbb0f12010470781511a1a06bc5c9815117ae2ea422783d10b8a120c3518d3b0d8216945e88cdf108e1dd428b84550292019c2d786751bb62f0424488df06c2295c5404cdf80fa09a42ac8cdf0e0633bc121836114ae2a025ebc97d136e1c94432880d015e10a466f807d0cea0d8452b8a809a1b34345eb8703035e34dc67385b11752113c1e885c509061a8c4ff80af04d2203403e88650e4a26dc4be8d3b0b4a2e8c55884d31302266c2b18d2906c2295c5404d3783fe382470585590b4a35b469b812b1bbd383e70782fd0d822bac68e86571c321c0c1e883651ba217143b180af035e) (q (ReplayFast.packedGroup 6 0x40ee51c8ae115722cf466980c31fb237646a48ba10de62cd45568de51d0207fc2d28d7f1a4a3d7c5df8e7d145a40ec6f74b35966a3f726a7cd4f1e5e2c8458f8ab31b5a30b672382d518592e7e6928e81173e35fa81dca5b02462e8a81cca5b02462eba7ecc5b51fae2cd47ec4fd79792379c70a8de51fad40de28a8ea09f4b2fc47d24b69967a2cd45b4503594e63462819ce6f20633cf43ea502f84be3dda816cae515c63b42815cdd90b6940a662e8f76a04f1bcc52d8eb70f5e34da812c9d71c81408e2708ca098532b7c56e8c289b733b746dc8bbaa043238c7bb4dbd94ba36f280fca2b146235445db501d87423e0280dce0d1afd32e65738b7e941337ec5048cb91da133fe71e8cff1a8140667ae8da31db62b6c49d8bb6a02f17fc73c4ebf900a078c6eb50158486233476e8ce69e4335846f28657155a0f4468e8d331a6140166a88bb697273d746d18adb176d2f6e5ed8b92a01325647cd4ffd9c1235bc6f08dd31ffa3f947058ced178638148048cdd1a3540265088d6f1eba40247ae8a111ade40147ae8fcb14222fb460e8a2507f62f946d18f210dde26e47898ce51f0e042408c8f1b15422a52790c41517ca0fec2e78b0b18fe28445f68c1d1cce359447484ef0e6e1ebc7c3814505de12c43ea8f2117be294c7708ce51e7a29fc5508f7313d23e3c41986d120063b6c62d88cd19d61324800836d1912366c80a8fad1b2217b475f50159dca3024687831f1cbe329475f5005976e2b6c6d1847710d2048c7c382ef1baa399a804d009142211dc43481231f0e401417750099b462b6c5db83fb19ba2ef46088f8905de3d148044fcd9ebe3f32805cf3d1c6e300c1b4900aa02730447c150119ffe2ee2807cbc51a9540366f28d93023a3582805c3991f2140266ea8f83200f1cdc73350059baa399a801cc131c6d400667584c91fff3c141b64ffd997a337468d8f5c9ff7399c39b8ff998223e0a7fbc1a11f0539fe65e8e7f1a4a3fd456d8d509feb3d7c6714ff395123ada7f8cd331d023d3c7f78fdf17953fbe6998e811e9e002c5e54fe39ebe3f8a7f6cb0b1fd7317455f4fe99b463d745128bb69fc72eec7f18eda9fcf2c3c62e8cd69fcb27fc5018c37937630da7f1ca251aa138566f38e151bca3a0468e4fe1935e19b46f84c1f8bee307a7efca1917d23a826cbc4eb1b2d3f765398d109fb7337468d4fd994e6385a7ebce811f912da66a58a731a3d324e5b48c929fab1ecc7294f579fa22a4c5488e851a963d5c5b88b771abd3f4e5998b3b1a96347a7e8ca3315262a447438bc516de2dd46af4dbd935e36f27e7cf5f146228ac7e64fb794e229ac7db8f4e9f9b3b6c5dd8adb1aa13f2e5188da314562b6c7ae8bb69f9307fc6b785a51f8f349c7da4fc597563b5a7deca2b176e3ef45188f5519c62eac69c8d510b4a349a7e1cfbd14623d5476d8edd1aa22eac7ddcd251a723eea7e0ca9315223efe6d88d7d16da32ca55ace0d1afe34945188a2b197a3ece7d98d5099cf339c55a86590cee059a55acab1156a2f0a7decddd17b13eee2d28d7e9f7331547bd4fb782d229444684fb5946228ac5df4fb39ebe2b6c6714a3395262a442758b9c9f633ec45198a3114563d7c6a88ae515c62b6c7028ce319d93ec65198a2b197a2edc6dccadf15ba33b47024c758b6631d45318db91b561fe2670ca7516b2338266dcc7518fe336a6bcc063095e22ac4c083b71af12ed603184af115619640258bb49f5f307464283a10b0536f66518a891b79369e6518b111b4d35de2698c8b1aed331e63a8b5d198d3eb65f8858b0dca19f27d5cbf101aa226433e4fa997e225342ba867c9f4f2dac2958905018d3e965b583930882031a7d1cbf10b320f1433e4d47952e1eb42498d4697ab2dac3d6874f018d2fbe5f781b917a93e8654b82c91a8d3e7e54b86391a8d3e765b585f5018d334658a8c7f18ba2b3c61c8c750cea12d44318cd1051d36be61c8c7f09a636ba681ca4714be340a6c1cb671b053e6e5b38ca503113e666448b2103253e5e5238c7f07b53e565238c7f0de13e4e64488809f23321c0734d9594e236527c7ca6b19360d3264ecc9d14da13327c6cc9d14da16a27c5cc9b164e16b250fcc77143e210a7c4cc1d190a01927c3cc1d190a0f5a7c2ca4718fe26fa7c1ca4718fe161a7c0cc1d190a089a7bfcc1d190a160a649cc931656149a650cc85163a144a68acca11a293df664e8b29085d3dee61c8c7f106d33e663f8cf8957f31fc61c8abe9ef331fc61c828e9eef31fc61c851c99ab2c6c63a8cd4991b2c8c6468b2d0eb53dd65918c8d165a0a02617ca1d0946151c6174c3780c612bc45586771af12fae5f587ad0e0230da5eeca1d0f5a0e8c6174a2394462f72632cc87163e31927b9ca550e2205dc3904f7194aa253426d87209edf29542cc85c30e413db652a824b0e413dae603858b025e082a7b4cc070ace082a66fca75028e230466f4f6794ea128c2d18cde9ecb29d41b5823b19bd3d8e53a87ad0dfe337a7b0ca7507d6337a6fcca7502b6337a687c8471a1e072a6eec8471bba37e25dec361177a035c2c24d51835e35443014da39b4606ba5eccbd9035d3d7e0d782bf06813d760d7848909fd3d6e145875f0bd6127a5ddc28b0ebe1d0c5dd4f59851617ac0954d8b859e362c3da4d999b320b3a7abc2cf06920b7270bc3ab0082) (ReplayFast.packedGroup 6 0x3a040ff4dd79fb22cd46eb8f091472410481d8a991bca2e7c8304dd79bae3f62822ce7d1afe41126ebcb351e1228e45138a2b1fae324464c8b2115722cf45918cd31a9240ec5d08de50de6054474081ff0b4a35fc6928f5f1f8e39f46eb8aff15f637bc5318a1315663c8458f87cf199639c46c988f51ccd2c7e6fd8b21163e392c7238999193e4192559ca130de628a45138ab915660e64733855b1af22f94750505d9316298c509905d1f1141ae5908b1f156641aa6ebcb3d1a922e844c58b3f1b32289c5d58ab919a639f476e8def17c2304c5318a131d523e246e68a9d1bad3c267848c2d1fb12c960998fbc985b2eac7fa8d251bb234846bf85a503fe3a046f28b35155941a63248ccb1ce13c267ec8ae1179237647848b3d1a922e844c58ae1175641a416d8c2d03fe16946bf8d251ebe2efc70e8edc9e133c2459280c31b6607fc7408de5166a2ab2616cdd91d02379459a8aac9e1339f47af8d2515c22b6c6ee8bd91eaa28c46bf85a503fe3a046f28b3515592c967eb9069176a3f645d58b251fea34946ec8d211afe16940ff8e811bca2cd45564b259fb22bcc5708c9119322f245d58b21164a2c7c5598dd91e1237645708e811bca2cd45564f0983fe16946d98d7f0c9a34947af8edd1a9e2cd481d8de520ce09cc05d8f091aae35a46958e110f1230b4790506b84e641ac05d4d4f967a35246ec8c9119322cfc5908b25163e061c12e8b99166a40ec7908d4f10f61b4c6958e110562200c5cb8e1318b20c4c1cd8e471b7e38f4173886f18ce3b62834ccfb13aa41a473e8f591ebe2b6c6928f551462411a834d0691fb141b66a9880503c6406a834d0691a4237645d58ff51a4a35fc2d281ff1d02379459a8aaca0d73c246ab8c2d985a392a834cbb51fae2f245708af320d22cd47408de520763f62834c1ff1f92169459a8aad1bca3f645318c91167a35246bf8ba11a4a2efc70c8d2ea0cf2c8c58f8d711b91419669f8c111f0934be59e8d491742262c59f8d991bf62c8c58f8dc9209e21a46b88ca91d7e3dfc3a38b99182a30446978b1116ba2e5c69f81e71a8138663798a63142a048c7334d85967a2ed4531904d0de62e846a48fd8952b3c4c5158be1182633947c48dcd153a2a52831ce55189238f281dcdd91a422ab267dcddd17b13f5e7eb8cfb2076349279bcf3711c140ee0ff85a51afd3f5e59a8fd71bb23f627ebce811bca2cfc7eb8b692076418c5e28cfb1a4a36143798bab155a2b9c70c8ddd17b227548328ddd17b22cfc7eb8b6920c62f146928d850de628947aa8e7d176a296c826506599c63d647aa8bb5145a41941128a11207141966928d850de608045d14d298dd238a25d1cba3149a34a26c2cfd716d22cf45d08fd11a9235fc6c285a503fe3a046f28aad16e62de46cb4cfb967a33ec81d90631ebe39f45da8bab1fea1bcc52d904c99f72e846a48fd8a09b284c6b250639fb22cf46a48d211bb240ec59f8d9920c62ecc659904d1a4a35fc2d281ff1d02379459a8aac96372a246894a99967a352459f8d99176632cc5d0898b182629646e6504d967a35245d0898b1f8e4184099904d182629646e6504d979238346d981ff1d02379459a9058a0c73f646908dd9207641048318d2517923f1c0998e0d1b6607fc7408de5166a4162831cd7f0b4a07fc7408de5166a2ab2820ca59167a35246ee8bd913aa2e844c58bab2082326c8318f891f0e2ff45fd8c131d8e29447548ce31eb621a41068f54a0832cfc59e8d491b322e844c58d211bb22eac820904d1d02379459a8aaca09b07fc2d28d7f1a4a3fd48308be118263e2475f8a9d166a2e647548aad0cbe286c6f28dc8a0832cd459f8b3d1a9236645478cb31742262c6908dd91bf6346c5d58aad1bca3a040ff85a51afe34947af8ff51f8e2bf41068aff1dba304c5f090411f122e646548023153a2e5c7548a1d143637247d78283209a33d432481111531417e2fb905ea0c72cfc59e8d491b322a3c6598ba11a4237646548ebf1732418c58d8d251afe16940ff8e811bca2cd45564b1b96362eac5918b1f1fea2f847548b35143a286c5568de50506372432f8b5d111e33ec73c5063a0c234946bf85a503fe3a046f28b35155941865d58f5f1f8e083476e505f97c2286c754505d97f63aa282dcb7916e63664829d053196d3f1e5d590571979416682c8ae71f8e2ab282ccbab197a35fc69290579aa228947fa50559afa36c4829ca8f196541467108ca0a09f29644348f86a03732cc657503b95c228e481d901b05b6413c7ec90511a49406e81d8ae114722f245d58b3d203637745ec8adb1ebe34947aa8a31208d406e73e8bb520363f645318a3915c22cf46ec8d4917421bcc59a8aad1bca3a040ff85a51afe34945df81231745406e6d9901b156a07fc6928e81177e37945568d851a922e843798a5b209141465708dd91afe16940ff8e811bca2cd4556504f97922eac59e8fb51ebe2efc76e8fd9166a35245568ba11bca262c74081ff1c3a36ca820cb3d1fb235245d0898b167e29948208f88a09b2c8c58f8b5d0f81412e54486e91a2541260918ba2a08f2b846bf85a503fe3a046f28b351559342668481fea08b34947af504395b62eac65e8d511afe3492820cebf1b312ed655c8cd31566280e6f789ff140628145da503f80163f7a81ecbe3206d36b67af8d7f1a49)))) (q (q (ReplayFast.packedGroup 6 0x382c7048f5d197a41ac5e184c9082a173c80082cd201a41d43dc8d0f1cce36ac83e507fa10226ec6bc855b0342399c83f8ff8a103296c7fd88e90152399c809907f9bd6017a83ecc091f5d41ee5f28a1305de12c45ef8ee119ca0d8c54e8f8ea0f32f945f68a1314d2296c3798ea91d42399c6b28a9d06c61b143d783251f1e3adc7b9837ea0ef0ca46b64fd394e63f4a7fdca111822296c7bf82ef1e8a37547fd507593322c2c5dc8d670fee0db46cd8d230daa316c18f8d6d1aea310461f8b6b1caa3b5c4a4810316c23d8a839cd6f1eb2337468d820d20e33d7476d506f859a3c12823cf5d176d30b66c58f4ca0d73f946764f559ade2ec27accd6f1bc2339c65e8cdd1a363d72673cfe519cd2c7e6748fca9b93195c1e88d331b923d3c6f28d1d155a3f2c68d8d6f19b939966b78cdca0cb31ec59e4f0b858234da7efc00b1fbd34be6c08fb58f7234da55acba102a2327c1cd8f8518322e5a6c2c4ef1a6d2ade54684430801375e52381511d6e07c47c14bbf987e35b267dc7ed1ef13afe60d836f045a257c2028e5d180238da834cc171f05419e0588707028238aa591cbdf1d592c860a6853f1a812fe65fc8bf71d6d323e3dc86e91bb53aae7898eaa983f17dc50d8bfd17f6307c7554b3f98263dfa5f3c75117ce3392826ccc11ef52e7627581e3100a2e725dac1e3100a3642553cc1d0de6262c5d788e90f5e2a9a822ca5f18223732559cd9902de024482950439b3218ac2dd90529e132d6c6338d469d8f1ee45d74c21951217dc6108ec69a1304246594bab975633d282cca1b20b12ffe50d8a5914d2262c2fb8a8d1d522ffc5fd8eb702323dfa6fdcff901523dfa763c69d1d8d2f26542811f1a2541867bf8fc791d2399a758ca1504ba3592553cf7f17f23ada552caa5154e3ac25d5cdff1a7d383652d90418246399a7eccc771cbd2cd66488d70967b2cf459a90411fb12cf659e8e0d175628ac59a8a391a4a3f1c8308bc91bf634245f08f09045a400a706cba11a923f62830cbab166a28e46fd90611a4a41047ec4bab966a2eac7068ff51a4a41047ec503b812205bc18990549c1b2cd46fd82db018638347ec8bab167a352481d8ba11bca262c74081ff0b4a35fc8218d251c3a3d7c76e4ab994b2304c7c44dfb97562cf459a8dfb157228ac5598ae715fe2bec5568de51d0207fc2d290451afe2ed46928f5f209a2cfc8268dfb157228ac59a8ab315ce2ab46f28e8103fe16948228bb50ada323c7064b3f9dba2f8459f8c9114b6284c6f28b2116461bcc7548e67193623d483390691b252cfe5d08d491fb1323e59e8c8f167e3f62647cba11a923f6259fc6f314b6284c7338b3f167a35246cc898b14b637946e488f511d2364c7c38c8f1d7e2e62826cab9156628ac59a8ae7155a379474081ff0b4a41145da8a5b167a41343798ba11a923f62559cab9144a2eac65e8d511a4a2cd455981ff0b4a35fa647ca131452289c639855b191e089464d8be51d512ae65d58ab91fea349459a8ab303fe16946bf4ab995722cd467d8bb51e1219345df8d2520823f625dfca5b17562cf47af8bbf1dba048c6eb8ba11a923f626ebca2f145a1bcc1168dd71ccd2ae65d58ab915b63fd46928b3520823f6255ccb3515722adc6c28af3156a2cd47068dfb19f62ed47da90411fb13ed66928bbf1f6a3f646488de514b634ba6c2ce391566152c68e8ed29c332d7480b4ab5966a2ad48208fd8956b33ec59e8d25177e2ad45d08d491fb12ad65da81230de62e8a6fdcb351e1237ec68d8bab16422cf45918ab5145638645738aff15f62ab46f28e8103fe16948228d7f176a34947af8d850ada3b745f08f0b1922043c0c3825d1fb2364c5cc8f211a9239c458c8ba1030a08b468390651c6e34fc6028c0d0a7e40bc67a4f0b956a28ac59a8e1915ce2ab46f28e8103fe16948228bb5167a3c2c5d08d491fb13c2e3798a5b2099361670c8ab514562cd45738aad1bca3a040ff85a5147241145da8afb15fe2c845918e0d1b0a298c648810f04ba364c7908e71030a096c7858d571cca379474081ff0b4a35fc50d8b3d1fb235245d08151163e2f6c82ccbe70ea23aa270ccab5144a2cd45d58cbd1aa234948208fd89487156c6e24ab5966a33ec5da8bab156a2cd467d8bb5148641047ec4a43967a290c6928e19177d290e5d08d491fb12ad67068ab5142a3c245d58b3d0c9a3f646a4903b17423794379822d1d0207fc2d28d7f1a4a3d7c5df8a431db92ad67fa8d2520823f62521cde31486296c7334fb597563ed47fa8ae1155938365e48bab1c1a36cc55a81ff1d0237945568ae120b1410681d90411afd33ee67d89d51cfa3d647af8ae115b634947aa8a3120d5419660b8e36973f36246504a99961a0c4c0f38d4f994232fc8174cd39aba2f427ebcbe3143240da6ebcde3142206ac1124f0997923c245158dd71fae2cd46848f0914723f1c6928cd3166a3a046f2903b1fb1334e0ff85a51afd342657381331a113f5e59a8fd71a4a2acc0ff85a51afd3f5e59a8dd71e1228e45158fd717922eac7af8fc71cfa2b9c5568de51d0207fc6d9856d1dba334c7ec506b955a35fc820cde520821692559ce811bca40ec7ec4cd397c228ac5568de5144e334c55c8def1426324464c8b3d1a922e845598ea91e42326c8358d4f20cd2ace52d8ab29a132ab46848db2a083) (q (ReplayFast.packedGroup 6 0x3f6c5688c612146325452c8c131c3a0bbc7a28a80992b368c66e8d1aa14741d463d8af315de428c12185cf187229643ce8b0f1a3a2c7c5568e091b9221a4818908d2066249c6878c771c26313c5038cd71e421b541b68d670f123b2c66690791e0a3cfc708895d084a323469a8b6100f60822851cda319ba346a84dcdd301863f6a6afcce71abe426c6e98b0d1422296c5f18dc915a2318468e8b1f155a385429b8e0d0de61bbc4dc805f09d62e847888ee31e7a321c84e8d0f04a60ca46268af315de428c5608abd1576325429b8a111c1a1bbc78884d320ea305c6794c959e4240043628e11214e41d461c8c9518363944626832904a62c348548d870daa135c21586c31eee35d483b8e5f1942163c6a58b6b1b622f12728cde31052384c7288c4d198641e46b5883f1cb62d946208c6f1ada3b646cd8f07014a0d7c38d8b8b1cc5394636a84d708561b347bb8d7520ee397c6208b6b083636747284c959e420ca470a8dc91b7639bc64c89271c2642a436a84d708561b347bb8d7520ee397c6208b6b083639646ce887aa1472f8c84e8d0f189a0ca41298ee3190e3b7c5868d1d163e2ab470a90a3189a0ca41298c87161a34747058c171f0a36ec7378c9f10c229ec64c892718ee3c847c88e13192a1ecc726844905ce1f3c6c48f071d9a350c77f907f1942397c6498fd5170e3df2851d07518723ee436a836d1a0e359c7658ccd1d9a330c83c8d9b08923cfc6a485b52146366c1948c871a3a38246e490a11bc631dc4148e5f20fe384c20d8c8d1a6a2d8410450a39e4240043628e112146378c63b882920ee384c62090a49abf368c66e8d1a9d0f31dc6448f049887173c61c8acf161e12d42d78d3b13e6003c0e88ccf19a2335c67c8c4320f23a1a7a9ce371cde249c50f4e87832a14fc0138b4116de2dd47e98cb31d0e32bc7a98d5f0d5e262c6a980ff1f0142b6790900d09a63ffc7dc50ab802e3dba84fc6d9213e0822728c87b214935ae6618c4d1ad639646208c6f1ada3b646cd8f07014a0d7c38d8e5117172e2c6504d9d9e5a3cd45b083370db208242fe8d9ca153101464c8cc31ad6428c72c85b518d60efc6d88bc4a14f305c7c288611b75429672c883f1cb5428e64c8e5918e2385a850cc87155a32648508c99190e38540e688031c2e384c01387b31c9942867088e591a56310456c88831ad9427e2728c8ca13b30342888e6ea137284463a8da319ba346a63ac12310d231d284ccc171bfe144478888ed1cdd425e5038e12a11b21542889032940f12d43d98d3b140e003a818cc131c3a40c46dd5033982640cc7bf4f559eaa3bbc849908d1ade37847ed908905b6339a84acc1114ae37fc6f48faea12735bc843d0871db542367aa8eef1eaa35bc846864d1fb542465098a5b1cce1ebc730cbe517da29a47708ce5200237b46cacaa11f1d3bbe5128d6f20f541ce280803f1f29423e3379076a11b42346b78dd31b9237847058e09211e26ec5089073161641d484084771b46337468d50739fb62b446188c61137628445f689ff163e3c840b28d1d155a30746f08a5b1c1241cc23b8da319ba346a839d08120e641d434486ef1372375461c8c5b0b9e3bbc7788f132106365483e86d506da359c6878ecb199a41e43fb866f1caa2bcc5ed89ab17d2384c7718c871d4a048c83f8d93191a020c1048d7114aa324478d82cb1bb541ce4dd8a111c1a368c66e8d1aa11f2f0c844906a97ab2fc45ea4f3f96ca2dac74a4b2196ba2c8283fc11d04ae3c127edcfdb208d42368468d6f1a3a372458f8aad1ba635bc52d8ffd195241fc4dd8a11210211dc83d507fa0ea23342e78b0b1772359c58585cf18b635bc68e8e0b1c121fdc135829910f63a3c4dd88cd17721b54666907f1742262c3798ad114222fb460e8a5b18f62bcc6b28e67192223a43d78f7f1d6e2fec52a8ea1190e1b6283fcb1f1c2a23345dc8d0705b231845688c390daa41e483f836d1df6356c6678c311376284452d8c7b15e63594377805f1e263cfc83e8d0f0cde423c276868b08fe3b548398b631cc22dac74f508f8cde30e44668bb90daa41e483b8e5f16d619bc4668bb91a0e0b641b68efb1ab6333c36a8c3920fe41cc1968ed516c22d8c76b89531d3d42366b78e0b1bc238245e1908920d5422e6749046a11332f4843cfdb1eb942165859017919a173c5dc5083919a2ee283dcce91b4541d666e8bbca0e30d8c750507996ae2d4476a50739caa322c7469073137639547468c99191225740558e2d15b2321c1b18e111cb62d946388ed6a0e72d3c4ac8f989eab3d546b7907320f2337468d90710ada41d283ccadb208e399468d4ceb937635e2800c3631dc541fe64882c1064a361c6c98e191aa6352a785c7b91e1541d66b78a13144e347458f8aad1b92374c1fd90751ba60fec5098a2714b635bc6f08e0b20fe296c7fe8dd31ade337468d8de11c1640048358f5d1979400666e8bbd161632a41fd8a5b163e38547048e051786132420a85cf119a400467586d506da341c6b38d231b363bec16c87f720f22e8483d907d1a1e0c7c6ba8cc31d9a2f945858c5b1916284c6b68e5f188230fc5b58b4f1caa3b5c4ac8b6115b23e648418c91064a361c80b8d531a95420e6b289b919ca3b8c64d8c8706c6396c70850759e42296c6b78de11c1641fc66e8bbd1616266468d8a5b1bc2) (ReplayFast.packedGroup 6 0x2f2c6f18a551eda24dc63b8ef90db232941398f071cbd3dbe7408de51bce3d5c6f28d871bcd3f5680f8ae515c606048358bc3082a173c6778d311faa1bcc84b8ea11aca399c5fb8c0d0d8a07942ef832509de1cdc3d78eb719ea3dbc1d68ebd194a397c1358d671e622afc6ba8d871c2e352c5998337179a354a7eacde51bce3d5c6c350a78cae0f446998d390b4a3d547408de5214e2ab41e88d331a7216946bf8fcb1faa34fa776cdb3183a304c52c8eed13fa2b845738bb71afe34947fa8d5119ce284463a4eed955a28c45488d7f1a4a3ecc67385b31422394471b8e6f124e2d946b28e6711d213bc39b87af167e1ee40a282ef09621f547758eed1e922f7c5298e43143e3e4c53f8f6f201627a430e8ef896cb296434486ef1dd63c4c7d78a1e9ad72964830c6f313164182728ca5911da176c7898dd520c136862698da11aee3f12677c5cf082a296c5388a6d161a134c84d836d15f241fc7828d8119121ee473386891de222846774d0d86c634347918072a15731545868be313fa31e46f2865707a22ab45708ae715d22bac5938b2b19762edc68d8d7f1a4a3fd46a88ce720d63ff45088537178626e402f8ee30b9e3cf4643909d19ea33dc6af8ccf1c3e35a47dc909b157a3c8483b9001188230fc72d8bca9f673ecc65e4fd59d0237946f38fd51eae37946c38de69c8728446b283991dc53f5660b8a5702a22a027abcfd11fa63d5a853cbe313fa31e47408de507a234cc5708ae715d22bac5948b2b19762edc6bf8d251a7e35447fa8a57182e41ac6738bc31ffa284429b86ef1372017c7888ee31e7a429c6dd8e6f1a6232644938c771abe3d446aa8fd49dbf2c7c5568ce9197539b65878cd7199e21c47364d5f90e238ea7feca5b1422048c29b8e66a083296c50890409eab3d547fe8d5e953f27ec49d8c1317c228948018e6f124e1e2450f8d0b0df1413656784b50cea413469d4dfb94b2304c8198e6f015223b47888f829cc330341ae8e6e9fef3fdc78886ef14ae290a84bc6f3045a3a8461ecd65073238da54ccc2b1f71426e62a909a9ffb37246b78cdd1a363d7465e8a291c1641ac7fe8ce71dde38245e184151c0a2f845158d1d153204cc6e9893b187a296412185cf159e2c3c25a8d3b001e333c66b8c4f1a1e0e848198c7713da425a61ecf2114b224ec6098ee11a1e0eb412185cf18722b3c5878415142e27ec5f08a251a1e0c7c6278cd70daa0db46678d231b363bec782800f1aea41dc72f8b4f1a7630f45b586931f8a3e645b08c971daa292473087390df2287c7374a999ade337468d8f5d197a28a4705906b1ffa339c7778e09178610547028a1717c228ac6e48bbd182e2a646b78cdd1a363d7465e8a291c1641ac7fe8ce702663bba54ccdd312764254687831f075a0ca454c8f211bf640046854ee197c2296449d8c13142e2fb453483a120fa40cc17784b10faa2f7c7708ce52002398479e8f8f059607c471b8a9f11e2218476f87110986390a76fc61d1dc937ee52b814b096237ea685ca1717da289c5348ee119ca3e3c54f8fa31dc92a665678b0f096a16bc69d86c913e6348c77e8f0120de41fc6668d75191a2c8c5818b6116ba16e476b8b751a292c8e50b888f0aca321c64d8b22a0df270c8374ffd9ade3bbc7048bc3082a381450b8bed19ba34745158aad17c229a46e4862514b642a45de8b0b0b9e3ff46028c13181a306c6e98d0f075a2a643798ea91d42399c6b287b90f5e42b475b832506c61b1479b4a99875a173c5858a5b0c4a105450b8a2b155a2a641d68181082a28ac5568be1142e26e43128ce514563b8c6438ee1174213ac5858e151b0e342c2e78b0b09a63ee436a836d1a46366c6ba90771a9231045e98b61004e3d8a685cf2120021b147088f8f151e342c2da8e1716622ccc5b08c711a962f1478f8db09533399c6b287b91b2642b41928c91174213ac0c085cf1616105470a8aff14022a6470a8b33167635245e94a999b0e352c6a98a991b622f127fecd6f19ba382470290a9177a296c3128a1717da27ec5e18eef1a3a28ac5568be114d23ff420a8af91dbd3ff66e98ffd1e2a399c6b288e90f5e2cfc17784b114a62f7c6728a7f154242aa79bcaa11ee60dfc7c74f1f93962afc734cd071bf13c563778c951e2641f276fc5cf1616296c3128a1717da2f845348a2b1dbe1ee43d790ad1e2a285c73089b89e2b359484887391c6e0e643c48ea317be3c6c1bf8d951d593b7e76f8a5b0c4a285c5f08a691cce1bbc4dc805f19ca3b8c79e8e6f1c6e249c7a04edf8b9e2c2c52d8625142e27ec5f08a251456325473387b9215a424439c86f91ea53d065f688331e823b8476f8f151f1e2a7c54e8aa1180637b430e8779059639a443088f11e3d39a67c88e6914f639126cfc4eb1b3d28065a98b551aea3cdc50050a994b6189450b8bed17c229a460b90a91bfe052c7888edf19ca3b8c37788ed1cce424471b87af106639446f650a9982e296c3128a1713f62f845128c951cce1cdc7c188ad1e223bac4768f529ca329fc7c84c9597c22894344805f1dd63cf47a94d5f9ade357a7fbca57182e3fda812cc0d06ba409284dd09b1f71428e7bd909b85aa3dda66cccd91eed357e6af8adb176e3d747328d1a9abf37847aa8e0b1c123f6c844906b1c0a2f0c6af909b1c12382c6f0908920d62f0c7028be31b92))) (q (q (ReplayFast.packedGroup 6 0x34b65758ae913fa28941e88d331a7216946bf8d2515ce354465e906b17862df45bd8b2d16562ca45938e811bca379c64c8d2d07221e247a88bcb18f63b862d28be31dc22bac57489fd144a35fc6928ae71aa232f48358bc319762df45bd8b7916e6285c5a58c0d1a161e745958b27161e2f8c62a85cf0486335c36a8d5b198639446958425190e3a347718c770e7239ba685cd3f1b0e37fc6a581511b2e2f12770cdb318263b8454f8d0b0e712d1e32b83d11a6634e42d28f551d0237946a18c7b1b923bb432b83d11a6634e42d28be31eaa3a046f28edf1bce2d1c6d98c43206229646098be313fa31e45708ae715d22bac65d8bb720d6346c6bf8bc31a4a354470e886905de42347a28cf5150239b2818caad206227f46bf8d251ad23f2c68d8a3114b22f8c5f689ff13f637946f383d1072210143c48f5117963ad452c8c1317c627ec84a8dfb143e426445c4eb59a7e3ad412185cf18721e747e58d1b152228c452c8c13183a2b3c5878c61186a361c7ab822d131639bc7d78c77143e33d445c8eeb189e3ea478e8cd71ed21b541b68d6714ea41e47828f3f084a3f1275ad01f1d6a07f42e7879d161e313c18f8cd706da348c6cd8d871aea35b472f8d4b16d60b0c6aa4eb599ea41f44c58f571b0d40c6801822d1eae361a621c65707a234cc69c8f551d02379476f8b471b6629646098eed0b4a2f8c4fe8de71b9234c46218ae115ce2ba45758b2716522cac5968b7b16fa2edc8358d7f1786349469690311aa1310e5568a9115263f2c6bf8d1b1a4a35a46218d3f1d6a16bc3ce8acf161e42546fd8cf518ee249c1948a071ea13ad6801909911d941465988a731a3d393e5b08ed69a87350c5568a311afe34947d94d4395c2349c7fa4d559f822f12736cd3f189e39b284ccf111501310e25a8b0f0f3a2b3c2d78d3b001e333c52c8c4319ae0e846278cf4968f3bb432b83d11a662d1c09980c31f792d1e58e8dc91dda2b3c587865707a234cc69c85a517c627f47aa8e811bca379c5568ae115ce2ba45758b2716522cb45b98b7916f62df465d8bb720d6346c6bf8bc31a4a1e746a88b4715d627f4574906b17861e741e88d331a7216946bf8cbb16fa2dec5bc8b73165a2cac5948b27163a2b3c5878be31d02379464c8d2d07221e247a88bcb1696426469f8c3918aa173c1218f7b1aaa331c36a836d001e27bc3e48cc31ca2350c69d8d2b084a24f47278e93091a13b48284b47968e1e746bf8d1b159e2c3c6f283d10b5e12d469d86c913e6003c6658ccd199e15945b08fc513860b348378fb91ce231dc69f8d811bc6295c60b9099016223b479e8cf51e22220c7c18f5101523ad25a3cf21168e2f8c52b8c171b7623b47888a80968f34fc61c8c550b9e090c7bd8cc70daa0db46838ccf1b3625bc00789ef1a7632443498d81168e02c441480830472378c2118ef11bbe063c7154b479ea22d1c5288a4d1416394c2768ed516c229dc7e24e538162366c6508ca91c42394c116842311da176c6cb8f191e8e38b46448f0518ee220c67a879b1bbe1f0c6c38e291b163a125a3ccc31976346c5be8b7b16f22dcc5958b27163a2d1c2768ed516c229dc7e24b47994238845f18e530bb61ce45ef9001190e2f2c46a8d2a9ad33c9c80f8ae515c635a2793cadf15ba35a68358bc29583173c84d4e53a13a378c67a8c770586397a75ac0831d692d2e3ce8cbb1a362de45b98b2b16522c3c67a8cf7065231344418b4b1ca210ac361862f094a397c6508e5305862b046638e209ca32df45bd8b2b164e330c76b807b1a552d2e44184250836394c72f8f39081134b664c879d159e2c3c7408de507a234cc69885af096a34ec69686c913e6003c4018d43199a355c7a885650f662d847278e4916963f12776c65707a234cc69c85a517c627f44fd8f551d02379476f8dc91dda28ac5128a171afe2ab46928ae715d22bac5938b2916562cb46a88cbd19ce41ac3128a5b1786394432b83d11a6634e42d28eed1afe3d547408de514562ab465d89fd144a34945738d51197a339c8548d3f16162bac574906b1786173c3128d1b16fa2dec5bc8b2b16522c9c50b8a3917c627ec63c8c551ad22c2c2e78c792136333c6af4d699e4235a458585cf147231e47408de519320e447a88d551abd35a68538e371bc6303463b8cf519ee357c6678e1f1ad23c9c55f90771cbe310461f8b4b1e562d1c4e58e5b1f362f2c64b9001215539466d98c131e2a39447338e371cde23a43dc8c9918ee249c59f8d811ea20bbc4ae8e53166a3cb404950ab8df2287a853c5db0e7237548484d55999e35547dc8ac1157a394a59aca5b1baa2f7c6b28c8716693bb632b83d11a6634e42d28be317da27f44fd8f551d02379476f8eed0cae0f446998d390b4a27f47aa8e811b92429c8558a311afe34947d98ce718f6284452d83d11a6634e42d28d7f1a4a3f2c68d8dd90b6a2a4462a8b0d17c62fb44fe8e811bca379c7ea8a1114b63f2c68d8a9118aa34cc69c85a517c62fb44fe8e8115be2b74568906b1786173c7b785cf1422296c5868be309a6426c1b68d0708923be4379822d1d4235947338c8719221ee46c0811d20fe392c63b8c991bc53be66f28de71eae37946c38de69edf34c47b786f3045a425c7508d651cce2fdc6068c870d8a0d8c64881e50bbe0e6419284ef0e6e1ebc75b8cf519ee) (ReplayFast.packedGroup 6 0x54452b8c171501362e7cd8e5e9e9b1bcc5f28a1b0c4a296c7508a3d9d5220846b24cc7931642046ec8d21155a37947408eef212635bc66e8fdb1a36368c70e80c31ba542066cf8dd91a422ab46f28e811ade42246f0908119cd3fee50a825d147d42066ec8d21155a37947408d6f19ba346c6d18e091c1642248358e050de631ec8204ee18046406a81cc477207137265f18a190c4a3a843c08ea89767374c80c905f17653bb662a8abe9eab3d547408de51dda3b7c6e4865707a234cc7708ae115ce2ba45758cbb1a3628144fe8d390b4a342c6bf906b1a4a2f0c8408c0518b6315c6288d3f1b6633d41d08ffb19ce331c0a88dfe998f1c343ce8cc7147a2df45bd8b7916e63a046f28de71d06365c7a68d8b1bfe37a45da88ac9b0b296c7138a4f14a2361273ccd0d1cf138e616d820d1f7937062e58dc0a09b05446824d0d9b4a32827fdcb471ff542067708aeb15d23d547408de50cae0f446998d390b4a342c8358bc31afe32ec68d8a3d1dda3b7c6f38dc921022c3c567870d0f3a331c68681511316037c41c82771b6629648268a5918223fe40548c7b1efd413669f85cf1772413436a836d199e31ec7908ccd001e41f469d8cf519221a4c3378d811e0a322469085b516fa2dec5968b271b0e416c6a58d530dd22f2470b899316c22e5464382089a1b2a546f250819dc23d547408de515c22b9c32b83d11a6634e42d28d0b1afe349450289fd1dda3b7c67390811eaa3a046f2865707a234cc7708a0515c22b9c69c85a51a1627f46738aeb15d241ac5e18d7f1a4a2cb45938eed1b922c3468688cd0b9e2ee436a8ccd1c7231ec6b84e399d022a546f24d0d9dc232ec7aa8e811bca195c1e88d33140a27f469c85a51a1635fc6738d3f1dc23d5432b83d11a6634e42d28eed18f63432840cdb3168e27f46738a1115d62ba48358bc31afe32ec5738ae1210234fc58588cd0b9e2ee466788711c712d1e23b83fb200935c63798a1114b641046b28d5119222edc6b88be5190e3a82785ca5b1e1534be52d8c9109ca34ba686ce811bca2b845738cbb1a362bac5748d0b20d62f0c5088a5b1afe349432b83d11a66343437981512082399c6b28dff1aa2324467a8bb70cde0ca45a34d0d9d022a546f24b4797ca2d1c69881651c59355628085571f2938b65968b2918e61ee46c0811d1e1e06147384ee19eaa3a046f2865707a234cc5568ee11f613bb67aa8e811bca281432b83d11a663bb47708d3915c22b9c7164b2581862c92725ce37124e39ba716c5a51a4e3f8a5a3ca1114b61bcc0a88ea11aca399c0f287371f292a565bc8b731b2e41466f38d8716fa2dec5e28d4a9dc33d547408de50cae0f446998d390b4a342c7768edf1b922ab44fe83d11a6634e42d28d7f1a4a3f3c77089fd07a234cc69c85a51afe34946b48fcf1d0237945089051152a0f446998d390b4a35fc6928fcf18f60f446998a5b142237946f38d871eae1bcc5a38d6517f63f1254aca951c5a2f2c0b98f511a6634e42d28d7f1a4a3f3c5088e2d179604f46ec85b514de29b46f28de71b0e3d5c3058e4b17f63a843628e1702b22cc45998e7b1a9602f46aa4e4b9bca379c6998d390b4a35fc6928fcf1b0e3d5c5088c7b168d2a5650883d11a6634e42d28a951b66392c5088d7f1f96233469f8c7b2101392e7258fcb1a3635fc6028bfb182230246868d3f19ea2f2c58585cf1ef619bc61990009c970f446998de51bce31ec5088b471eae361a828c3d11a6634e42d28d7f1a4a3f3c7408d3118f637946f390511932226c5e58e4b17d229ac5378bfd1c6a0a447ab8d869c9728446998de51bce2d1c7ab8d86a0a327f46998d390b4a35fc6928d6902ca284452d8fcb20a21bcc5a38d651cce30145fd8c910f723a846c08c87023a392c2248d071a5a36cc6089002a0a337946f38f5720a237946f38fd11fa628cc4fe85a51afe34946b481651422296c7e58a7114da3a0c7a68d2d1b66420469f8c5b1616173c7bd86d51a0e11246d08c91029a13946478d649dc3407c6734de994ae0e846ff8de91f01407e16d820d203d38b65f48d0ca003359c3fb8e549f8b0e647504e219866395254acd7f1a4a34b2801cd3f16162c8e2e78f7a991f362c6c086891de2323a696c64d0ada407a5a3cd391ad636cc2b6864d1f79281632b83d11a663ec45568ae915d638148358d0b1a721692676cd390b4941ae8358a0519d93ec67d88d251afe34e42d24eed98f6195c6e48f551d02379476f8eed168e28ac5568d2d15d62ba44fe8a2507a234cc69c85a51afe34945738d51197a41ac5e18b7d16f62cb45938b231e42285c6998d3917c6400c5938b2d16f62df45128d331a7216946bf8d2515ce354465e8aeb15d227f48358bc316461e7465d8d1b16f22dcc50b8acf161e37946f38a95180a305c6068d3f19ea33dc2e7824319ae331c1b68d07199e361c4b7800f13de34ec6508c910d2638846c08fc517c627ec1b1900106321ce437c8e2d1bc608e450f4fc597963f1446a8ee09f8b3f1463b8de3045a365c8074a9597c638dc1168d97178a352c6c350039b66296480188ed152a1ce2685ccbd1a8628ac5128d7f155a34945738d509697366c72f82c31f8b3bec6cd8f051cbe2d3c7cc4b238f3a285c5678b0f17c612d42d78d3b0d9227cc6668b231ae22d846438fc51dc641bc39c8c771bc5)) (q (ReplayFast.packedGroup 6 0x3a847f88c871a563a2c64c85bf0aee30346f18cf519ee31dc8378d8a98fb1e742d78be302a208b41e88a57182e41a47508ff118fa321c63d8e8b9cde38dc7258c7719323d4469587b319863a2a616cedf1ade3a0432b83d11a6634e42d28d0b13fa1bcc6738c2d148a3b7c6b78e8113fa195c1e88d331a7216946858ae91eaa28643798ae1155a3f2c7e18fd7207e34c45e58fb51b02296c2d2898b0de63f1c08e8c351afe318452d8b0d152a34fc61c84d30b9e2b0462a86d506da341c6b3907f1e7e31dc2698c3918c208b43798c7b15e235946f19079192232646bb4fc79b6616cc7e38b3e948b2edc6bf8d251fc63ff46a84a9594b605447bd4e519ca237947408a9521263bbc6b782db1fb53c760a88d02a0f721a483d4e519bca3a04777908113fa339c6b78a9521262c7c7048e0b20d62f0c7aa90871ca2374c52d8a190de631ec78e86f3143231ec7638d931316296c83e8d0f148a41d40c5866f1a393c767908fa984ba3592775cbfb1efd34760b28b0b20fe0db48414ec794b6043c7634a459822399c5228f7e952b37947409081210e27f454a8ce71dde35bc58f8f55210e3f5c7908e091c1642048358bc318f6347254acde51d0235bc3798ffd1b46337468d5087a10e28146f28e811c12382c6638da9a0d63812843d0871b5228ac54a8aac9b53421c6f28e811ddd37ee6f58f3d1e7627ec60b8dfa95d731947b14ce1848616bc69f8d310a2a2f8c50c8a57182e3b8c6704f239f6e3c8c36e4ae98cae0f446998f271f7a2ab45748aeb1d6b41ac5e15087a10e3a046f28de71d6a3d5c6c34eb5a10e3a046f28a95155933160078cc5199e33e40ca8eb4976b2f8c50c8bb49e8b305c4768f11150138a66098a5f1f05403e6c38bd3201d421e8438e291e892e767728b9c9c5335bc16d8fda973b2e846c38bd31a962f146a98d7315122e7443686e91a8a36a47145099999e003c72cc79d1a752f4e5998bd29dcb2cc45e94f45a12631ec7a24fa38316313c8514f4597c635bc58f8e091c16331c8358bc31eaa28648438fdb1a3a3c8428a8ee3096238b40618dd29a3b35bc7ed8acd17c6347458f8aad1eaa28644ff89fd0186374c60e8c1314b238b40a282ef09621f547a28bdf18863cf46438e111c6e32647bd9075162a3e8c84e8ef69f4730e461a8bed18c227fc6878fa3189e062c77290a3180e1b545d98cc3010e3962716ce1d19d2368a78ac2ef1e8a2a02843d0871e2a28ac7408de5152a2ab278aceef210d39b65f28a1b145626e473685f719c930b65148de50cae0f446998d390b4a342c6738a5b1afe34945f28f55143628e45158fe30c4a30b47aa8a29144a379432b83d11a6634e42d28d0b19ce35fc6928a391fc6296c3128a2b155a2bac574906b1786368c68f8d3f0b9e3b7c5f289fb1436134c78a8b0b0b9e2a2a78acdb318263c546b28e67192223a47168c77206530b67908eb18a2a3ac47a1805e99c3052c5404a8ba136333c6af4d1f94b62f945f68a1b14d2189460b8d1f182e27ec3778c951e2237fa68fce670e6e1ebc7c18eb99d723b8c0a55087a10e347c7408de51bce3d5c5454d1fa10e3a046f28a9515592a2e6f28d871bcd3a0e741871311a22a245458c911a3e33845988c2c9bef310c0a58d029ea741f47a94dfb9bfe3d4a79cc66f18ae3a045e58c331a6634c40b2889b1caa05ec18e8cc31e72395c6208cf7211d3dee60b8a80a10f38247058cc720d638148438d6f1a3a27f46738bc31eaa39446e98b1f155a36ac83a8c5b119a173c5858f7b1ace1fdc8188f211bf6145450c86ef13723c4c7718bfb1c6a37da6fdd0031b46337468d4d77889239246bb8eb5804e3a626d7cd671b5e2afc0138f349cdb1a243778f131b9a3642846cb0b1ef52916522907aa063296c7ed8c312062400c6d18cdd1a3540c664586ef13723c4c6218bdb1caa31ec337907d1a1d310e50c800b17d23b8a6d5cdab1b46337468d4fb594b6043c7da4e518c9a3f6a647c9ff13fa37fc4568f111dee1bbc820500388ee410271aca5b10d235c623b8f7e9b57304452d886908ee3dfc6d59040998f35bc84450879ade421c4fe908119ce331c68d8d6f19b9331e7048e0b210241ac5e18d1d1ade2c7c5568be31eaa28646ec85b51b46411c7fe853718ea31844dc805f1ba63b8c79e8b0d190e1454005909d1e4238446878c350652094c6268cb120ea30e42698ac10daa0db46838ccf1ace2bcc5788ecd198641e46cd844913de3cfc8508ca11db2378c5c088291cb216fc7094bb58a2a2f7a5d9c6d5199e359c83c8f3f1d3d34366b78cdc9d73296c6b28e6706ae1cdc75c8deb1f0532c67fe86ef1e22305c67950819ade42226eccdd91a422ab46f28e8121022b6c6b78de119ba346c7ae9047197a32c46cf8d0d19ce08346ec8d21155a37947408d6f1bc232f46cf8d0d19ce3d5476d8d9f1ade337468d8a3b02662eca658cdd91a422ab46f28e811c12382c65e906b1c0a2b6c6b78cdd1a36411c6f08d9f19622ed41068ce69963367c56d8dd91a422ab46f28e811ade337468d90471c12382c65e906b1c0a3d546f08edb1e9a339c6cf898b18f604cc82f8dd3182629646e68cb0a10342046ec8d21155a37947408d9f1dde331c6b782db1fb534366f28e811c12382c65e906b1c0a2ed65f28f551436296c7508c7b147b1bcc50d8a3c9bd3) (ReplayFast.packedGroup 6 0x34c412e85151f6e116c7e88bda9783043c3dc8fb517823bc43444b659826017c79e8e4b16ca39ba621cd3104ba14547db83bb1e222a02681cbdb1fa20544681500f983a403c63d9012a01f1bbc7888d049e3b2f6c78e8fd09bf730745f185b3202637ec02f4f239a62097428a8f229ea727ec76d901918263d4a755ceab1efd3b96772900e9d7331f475c8c4314b204cc6e94c439d723d5463e8d6f1886337468d8f5d17ca2b94571908120d62f0c76f8de514323abc6f481331ba63ebc6b08fd7041a3b6a6f4ceaf1d7231f46b78cdd1a363d745de820d1bd23b6a7d7cfaf041a3b6a7d7c2430b9e262c5878487182624ec75490591f5e3dfc64d8e111a1e320c1d68c4f1f461b541b68ccf1a46366c782800f1aea2d9c6954eaf9d723d5463e8d6f1886337468d8f5d15ca2b8c840906b17863b7c6ec8eaf1ade2c7c51d8f550266374c822820d1db53abe5de81331ba63abc5f28de5143227ec51d8c13127641a458f8e150266090c2e78ba1161e121c57c8bd31dca2f6c8078d731b9a12c45f38ce51c22326c8008ee5201e35cc08485cf19462a245ce8df51b26327c83f836d19f140066a9853f19f21b541b68ccf1e0a003c69550699ea63582757c20d1db53d4e5da859b0bb60bbc7a9504598222f9450c893b1e2a37ec8228f7f1d5e02a42fb90691b2222b25edcee51a96361a621cc7d1ade2b6c8238cdd1a3539466748f5c9eb32f8c7504eb99ade31f45718ae51d7231f47ac8a5b1ade3b7c58f8f55143239446218a6917ca337468f84c90ada374c1fd8e6d1f6a3ea46c98f21202634745de4c4398fa35bc56d904719ba346a75ccbc320d632f46748f5c9a3b173c68e50139432296c73387af0e6e2fb46088eb9202539b65f28a19137239b46218ee3180a30447088515177a30cc7908bdb119a173c58590012145347e6b78cdd1a363d7456d8ae11db635bc66e8f551a3e2ef458f8a5b17ca3ac479084d31616173c20a8edf14322b9457c8aff15fa403457c8b1f1e42134c58585cf17ca105476f8a1915ce42b4560810f1f6a0db434489b91baa3c147788ce51dc61ecc2fb89791c263534760500d9ba6304c7368fb51aca364c8068c911e1f3c3c50086bb030a3dd47384eb194323ac25b3cb6716d63202728cd591ea92b867ae90470c4a3b6a63ecc7d198f28146f28e811c12382c7028cc720d52b665468a9d08013ea650c8fa89a573b3456187b315b234aa5ffca5920f931f663e8bff18b62b844fe8e510cae0f446998d390b4a342c574870d1dbe35bc7409087131631ec13b8e391b662ab452c907d16e632ec68d8cf50cde062c6e18d670fee3b847aa865707a234cc7288edf1ade421c63e8ae117fe31ec16d8e391a7209dc6d989fd0b4a342c5748aad1316296483e8cbb1a3633d40c58dc30daa333c1b68d071ab22cac69885150e1a19bc3ce8f051912003c16c8a191d0241645dc8869209e3dfc60a8ca916fa2dec5b98b151bce3d5432b83d120a2361c82d90551a9641b43b2845b19222adc6578cb320ce20146c085891aa541b669d8b07164e35048364ee1979630cc72a813d20a2415460a8f891b9a3b82593c9cb11e63b5a595c9fd0cae0f446998d390b4a342c574898b14b241f45568cbb1a3633d40c58dc306da19bc667800f0daa2df45bd8b2b164e3b7c6b78d2b1fe12ffe63e8e510cae0f446998d3915c23d548438dd91dbe379c2d2898b0cae0f446998c7b04ee0b6c71c8db3155a29645b98b7d197635fc69f9045182232cc7bf886917722ffc657900e97732edc6938d5095c3195c1e88d331a7216947288d0b13fa339c52d8edf1ade3d5450c908708b61bcc6ac8ae11eaa195c1e88d331a7216947288d0b13fa339c63e8edf1ade3ce48434ae19a62097428a8ffb1f6e3a845568be515c22edc6bf8d251aa13ce64fe85a51a162ba40b28c8b14b62ac45578e811432262c379865707a231ec7638d81023a095c79c8b0b0b9e34745dc866f0daa0db46658ddb1da62ca45968e711922359279ccc7b14b63b7c2d28a1902a21bcc32b83d11a663ce463d8a5b1dbe16940a886f315c219345568db31f9635fc69f900720253ce67de8aad164e2cac65d8d1b1afe34fc6ff8fdf1cce33d479c8737202636ca6edcc7b1dbe1694570864d155a36cc7e5907d213333d468d4c7d9ca23b7c4fe865707a234cc69c85a51a162ba48438c2d18fa2ab45368a711f963ef47e18e298cae0f446998d6f1eaa3f5c6988d390b4a35fc6708e81161e2b3468d85a51afe1d944c5815118f6030c6d98c1314b22cfc7d780a911d2063c67a8e291a7e3e8c84c8c9107ba376c6c04d29951229746944c7d93fa394432b83d11a6634e42d28d0b15d235fc65d90871eaa286476f8d6f185a2b845938b2b1a3634947f18fd71a62356463e8d3f0b9e1e7458785af18f6362c52c8db31582315436a836d19863a2a6c5cc7b0cae0f446998d390b4a35fc8438f551ca23b7c5708d251fc62dcc4c58d8b0cae421c7aa8a1907a234cc69c85a51ca23b7c6b789fd1a162ba45938b2b1976346c5708d7f1a4a3f8c7eb8d31185a16bc6ac879d18fa34fc2e78c7b18aa2c3c560836d0daa330c7454d8b9b66304c70e8dcd1aa232cc5db8bff195e4142695ccc30b9e1e7458785af1e0a41bc76b8c71004e24a47b18d2b160e1e4c69d4e8b9e06366c5f1822d07a2))))) (q (q (q (ReplayFast.packedGroup 6 0x34cc75c8b79198e2ab47d88f551bb23b7c6b78a2b1a7216946a18a351e46339c7e58d7f179e34fc6928d6904862ee41068fcf1bce40f46988d590b9e2f8c58a84eb1c2d41f66098a59045a262c725907d1ea233d43d98fff1f4540f650c903d1eae361a5e7ceb9179e2de46638aad0cae0f446998fb11a7216946bf8d25177228ac6a18a351e46339c8418a3118f608347a28fcea107331c75c865707a234cc5bc8aad145634e42d28d43146a3c8c6738bb91dbe04cc6d94f2397723ae45bc8cc7155a28d432b83d11a663ec45158d390b4a350c6bf8d251ad23b7c6b78f551bce2f3c6ec8f231a4a3f2c8418c7b14b63a0450c8fcb14e228c45368d3317c63ac46988bc116ca31ec6928a191f9634b46778d3e96cb36cc5b28f451f6a359469f8d811922173c58584d315fd420e7e7856d1b66420c6818d3e9e4735647aa4d2d94b634b47e78c171e452ee6663865707a234cc75c8b79155a34e42d28a3114562ee47db8d7f1a4a38a480f8fc29e8b304c52c8be31e8a42547378e4b143e22e47888a809c53195c1e88d331d72331c76f8b79155a3ec451a8a2b1a7216946a18d7f1a4a35a47e58de714e229b46ec8e291fa22f6a7dbcf551d72331c32b83d11a662de45568fb11a723b7c6b785a51456350c51a8ce71bce35647db8cc71d72195c1e88d3316f22ab47d88a2b1a7216946a18a3519ce30b47e18edf1ade3d546f38f391eae361a7dbcd3104ba14547db845b1eae361a616c65707a234cc75c8b79198e2ab47d88c791bce30b47ab8d86998f3ae45e78de51d0238247058cc7147627f4702906b1ade26ec6f08e7f144e2ec46bc49fd9bca3a048408cc713fa3584673820d1bca3a047048e0b1d7242048358bc3198e27f46b08ce71ade2c7c70a8f55143228ec56d8b6d1bb239445f18d1f1ba629646098cdd1a363d7482390191ea63c848228d0d1f5e13ac7558caf1dc93aae52c8c1d14322fb454685f71d563ab408c8a52a08b29648224d1f9bca3a0484089fd1ac2339c0998cc69ac3296c6f28e811c12382c840906b178635bc58f8f551432331c6b084c91a3e374c60e907517ca0fec66e8e6d1d8e404c7d48d931a1a347479050759bca3a046638adb208e399468d4d1f998e15b46b0cd611bca3a047048e0b210241ac5e18cc715b6347c8238e651a3535866ac8f549a1b33745de4e519ca23b6a663cde51d02331c7778d6f1fb642044fe8d0d19ce358483a80c31ba60b6c8498c13163e3d545da8cc71ade3bbc7ed8e091c1642048358bc30186374c83d8a590b9e090c587879d163e27fc4fe82db21262f8c67481450faa3cf453b903310aa3bda819ceb916ea2ddc5bc90331c9631dc70987b31e0a3a341b68b41004e33e25dacf211bca3a047778d6f1fb6030c6e98bb505de38b2674cd6f1dde3f6c0618dd31c3a33a46d14d619bca3a04663908113fa34346738eef1ade3f6c6b08de51d02331c84089fd1a1a339c52b8eef1ade3f6c60b80c31ba63c5470e8da319ba346a6b0c2db212534366f28e81198e35bc7aa8d0d1ac2296c7528dd320f63c4c23b8da319ba346a789c51514323ea437789b91e263bac7714ea59bca34346b08e81198e3bbc6b78fdb163e3d54752864d21253a9652d89ff13fa2f8c5da8eb10a6e3a92686cde51d0238247058eb9198e42048358bc31dde35bc7ed8b7516ee3d54686909302ca36bc6638de51d023bbc6b78fdb1a1a424c6d5864d1ba536be83a8b0b18b619346d78dd30fee40c2686cd6f1a1a41d46588e091c163ae4663908120d62f0c2698b0b0b9e2f8c7778d6f1fb62c7c7aa8a1916f237642da853718ea3ff46e989b900be13845608c551dc63cf436a836d1a0e333c84e8aef15e63b346618d9b089227bc68790a11942378c5c38fd89963368c66e8d1a9a1b331c6868d1b1962368a75cceb918fa3a045028de498fb31f45718ae51d7238148358d6f21112f06644811d1782360257fc41515ca2be457f8afd1e1d3ae663e865707a234cc69c85a51d723a046f28d0b13fa3bc46738ae7155a35fc6928a2b14762c947aa8c7d0cae0f446998eb91d0237945738aad1bce28646ec8a950cae0f446998f551d7231f45728ae31a7216947408de51a1641ac5e18ae7155a35fc7e589fd1de2339c6708be31ab22c3c5498cb31dbe376478e8d3f0b9e385a54acd31207a3f445ed4b25841a3f3270bca911d0237946f38a190b6a2f6c7728fd1195e3a847f88c6f190e0dec70b802716be39a467c4f1d9d0237946f38f1d07a234cc5928db29de3296c63e8eb91d02379432b83d11a6634e42d28dd91a163bc26fdcc6d1ec53c8e5ed8fd102a22a02778cae515c641ac5e1865707a234cc69c85a515ce3a046f28aad1afe34945158fcb1dbe28ec7aa8ef11eaa356432b83d11a6634e42d28ae71d0237945568d7f1a4a3f2c5158a1914763c8c6bf8d25145628ec6fd8e811bca379c54a8f571b0d37ee2b68fcc9e4734fc2b68fcd17c63c8c5728ae320d62f0c63d8cee9de336cc7788d59145628ec6998c111bf63f346218e811bee2f2c6ac8de51bce059444d900f141a41346458a7114d628647e88a331eae3f4c7418d051bd6267a778cd3f1de23a046f28de71432304c2d990611fa22f6a778cfcd2107105426485cf119a2c2c841836d1e0a32246ac8a7114da3a046f28de7143234cc5e08d81023a) (q (ReplayFast.packedGroup 6 0x328253dca7b14fe2fda647cc6916b2323c71e4d21977234842da8f4a97ef295c5fb503798e240da5f7cbe31d412fde5f681511f0a3e545fe8bf703e22fbc5058eb6950b176416b8cac984f309c542882d023e2fba575cec915d5429e62d8f78986f3f5c6984b01960216e27e4c5d9079637c270acca1071e3dda6f2c4f518be38f25eccb0f0486173c67c4d2990da34a26a5ca5d0d3a3f82811cb0d2045339e7038ce69b1f32f47248d1b1eb934f669e8d490b692da65998a731a213f6e7778d6f1fb5379e1df85b514e6379c5b48bb91b1e2cc468c4d8f9bce2da45dc8d4b1b1d37764ea8ddd17b1379e6f38de51d02385458fcfc9163d40965b08b3115a22b7c7658ccd0db208242fe8c8c9e2f424c6998e0719ce3c5c8128c37204a3c5c8498d331b46346c7248d331c0e339c8538da31c0e3f946af8c0d147237146998d1b14222f8c52d8ea719ba3cf47a18d6f1a6231ec61e4d5f9c0e3f947938da31a36357c2e78c55147237145688d331a7216945088be3146e3a9c77b8cdd19ea33dc28c85d507623cec79e8f431ade3a046988363179624dc6cf8c7b06c61b145088f0b190e2f8c4fd8a5b1cce425c6b287af17f2324419283990bbe295436c8f6d1bc609cc5478c77143e3c1c7c68a231cbe329473d4d9f9772367c2da8f4a9abf34cc69c85a51afe34fa853d0a7161a34cc69c85a51b46346c5088be317da296c5dc8cdd1afe33d467b8d6f1a4a34fc626825f1abe34c46a88f25199e387c5db8fb9205e29a43128abd193e397c6528ee30c4a28444fd8a5b190e1b1464a90911cce359439b84ef0bbe3af2771cee31d462f7c4dc8ead1cce359453987af064a322c78d4c37937630dc7938be11b4634e468d85a51c92368c68d8d7f1e4a34fa7a0ce091c1636a2853cc0d1a7216946d18d1b14222f8c5f68a5b19ba35fc6b78d251a6235445db8a690c4a429c71b87891e823b8c7518bdf13720dfc7568e671f1e1ebc5508f1a9e832f8c6068625214e38dc7258e6f14d2284452d8c3d0dde26e402f8f4119c9322e5508f70992b1bcc64a84eb1b3e306c6454c3d94222f8c61e4dc59dee1a22812cf171c0e339c52d90931a66289429b8123204a381c6738ffd0de6367c6e25025937630dc79381ab1fb6411c69c8db31ade346c2d28d311afe34fc792879b13ae40942118ee91de63bd46ef88bf098e2aa464e5025a13a378c5f990250ce637546e884f320913c965868cf504be357c7928ccf1531322e2da8d8f1a322cc45998b611a962f146d88c69139639a47f64dc58b6a3d2c5dc4f179c0e339c8498d331e2e371478b90931a66368c68d8e491a6634e42d28da31c0e339c5088be317da322c52d8bb9151634cc69c85a51b4633b46068cd31d022b447038f2714722c3458e8a1117c63f947538ef71afe3cf43448d3f1a5e30e462a8ac10daa341c6b39079089230e47038f2718f62bbc71b8f3f19323682669cd1b1ade3372676ce071e4e368c68d8be31fca33b47408ad114722b7c5868b1d1a6634e42d28d1b14223a9c77b8d7f19ea3d0c3448d3f189a097c6438d2f18722b0466986d51ace2bbc5798ecb199a41e479f8e4f213d33b66b78cdc95172a2c6068ced14d23bbc3128d7f1d0234fc6f28d631aae357a6b1cd630c4a29a46068a1117c62fb46458a5b1ea21bcc1168ea91cce38dc3d788331d6e2a8453f8f489ea3367c2da8f4a9ac73a847718ea309d6367c4dc8739096e16d46978e671aca1ee43d78e6b1b023c6c5428a871a32358c30980271ea133b66768bb69b8b26ec61b8f271b4634e468d85a517c22a2c7244be18ab6296c6768bb70c4a2f846e28e611e7a017a7a4cf8f1f233e447a4837e9ea3392c71b8f51193215547234a8b9b46346c6bf8a8b1a7d323e7b1851a9e2f381c6738a5b212634cc512853702463c5c7038ce7191e2ee278bc9bb186e3c9c0d58fdb208e34e46d98d1b0b4a35fc69f8a8b181a1e6c4eb8f1708463ba477a8a83174d3c5e6f1909d17e639043398f171d661c4407d4eb39baa37440238eb31d7241241f08a4b0ad207845558c9c95172c3467a825f1515323e7fe86f31b3e16d47a54cd3859a134c84d819519a5424e69990931a662ee46478ff702a2367c2da8f4b17713fde60b8a571501323e69c8e510b4a36cc6d68edd18f63b6c7038ce71fca323c7fb5093a126291c5dc50939db6424c6988d390b4a36b476e8e0719ce33b476e8e071fca28946dc8cb51e221bbc63d9040996b295c6aa4a47948e05446cf85b51e95291e60b8a5715013eee61d8b611e65323e76d8f5d1a36295c6c78a25024635fc6928f5f1b7228447338c8f0de61bbc4dc8cf51742367c7888c4d0b6a3eec5fb8bfb1dc6291c68c907316622ccc5b08d4b178a354c65a814d1b4e365a523ca57148e29ec53f8f9503e237b27ddc6ef1e22295c5404a2f945228bc7dd8fb29c93337469c8db299db33b47fb4e4d9c9a22ec7244ff79aa235fc6924e418f363902854d0a91fee30da81bcc331895286e50d8be5206d2bee25a8acf15f634ea80ecc0920393dee5308f7a9d7314dc706508394c628645f283fb147a3a825dccbb915f231ec8418eb916f2331c556865707a234cc7d88d390b4a35fc6928a2b1a8628d46b48f2319ce3f2c5e78d3f041a3f3c5f18243162a121c76f8d6f1eaa346c6f3903d1a62173c83e865707a2) (ReplayFast.packedGroup 6 0x2b746308e99206a3cd48218e9b17ee319c5778fa71d2d3d0e5398f42993b31845778dde955318ac8114ddf9ace002436a8c6717be094c5ec4ef5962a31744318cd11ef22b1c76886d49de7304452f8a809dd3359c84d4f7395423dca6caca6914b61bcc7338ea90f5e365475b4ce58a6e18945c94d7194c635c2838cbe9142241c26c2c8390de60c946c24be1a05221747394c4b99ea39241fd8bfe9d272fb46cb86f3208e3d745348a17197a339c5708a5b1d6e1ebc7334b6f96a22dbc5af8f34995f2dc45bb8cb3195d2bd67a58d111662352257bc3d11a663922645cc6318d230ec5978c5d1e3e272c55f86d506da359c6678ecf1a8e322c78186d31c7a38fc2e780770f1e2bac6c1810309a62f5c57b8af51d26312c19683031e09322e1848f069e37365c4c58d99172e37746594ead9a7216925bacb6d16ea32da825cd971072412a510cb5d0cbe3502646ca211919415682a8c8c9afb35f46464caf995e32327dfcfbf191936c66d88c8c9f833f046464bdf8b762c346504ea3989a2fda75acad11da934f66cb86f313763d746d18cbd1a7a3b6a705cc3916263a4a646c6af191938267048e0b21023ad275ec07b1ec5405e80b82db1ace3a3a848cd67157d29065208f88992b317c09e8e3c948329047c04ee39bde2f0a55ecafd194134f67fe8ce6978b15dc71e49fb9eba32f479389fa97ef2c345fb4d4f84a6353a562cb4319e136d650a825d1b6938766cb898b1c392eae68d8d9702a235fc5d54bf59b2e054452b8c191f0539165a88b5920692a766cb898b14b2304c49d8ea9153a3e22632cc53022238fa753cd9702a2295c7534de59bca194409e8c649c030b5c1b78663006a303c7008bf51c892b265648ac51da92cce5398f4316622ccc69e8bc4a0372c6480d4f2598aa426c1c78ca0a037202c6a04e8f955e2ac47474b33966629cc7a14b9b986a30cc5dd4f439e862e6c646903515222a4c5b88b7720352ffe6cb898b17fd35c660481ed1ae139de1fe8d40a043030c7f44f3b80f63cea65fcc55204632fc8104bf198aa2d646d24b3d96b62cf2637cc6f16b6053430f8bf119fa3e7a582cc6d19e1373e2808dce9ceb39d45828e76944731748104f8d98b2408a59ecd0705b22cf27e4ca5d1f912cf61338b17089639ca5b4cc55162e2d6c19b8abf1ace341c00482d919421e1c7394dc798f215b46e34bb996d22ee2662cb3d19893c5e59e8f16945f2cf45174fdb967a3f6a6c7cb3d1b1d392659e8e48a1272cf48494b27967a2c9a840cb3d21013bbe59e8eee9ccb2cf4732502d967a40b2614cb3d185134466888bb89e532cf47944f4b9e962ee269ccb3d1a713a6659e8e989a6b2cf469a4ed7967a3b5a79acb3d1e693cae59e8f2a96832cf45a04e89967a3a2268ccd1917713b4659e8ed09adf2cf46b74dd3967a374a783cb631a8d365e5dc8d97174235247a54a1f99ba346c5c94bd997aa312a808cb0b119a4042660c24304ce33546608bd899f3134c67c4afb8b5e2bea6f1c9291ec537ee5b186131bf527ee59d8fe899e330ec6784cd98f0e0e3c66c8e729d932d846348ec89e17365c5d089cb206936965868283204636947394cf18d8633c46cfcad315ae312a79dcb6118e237e257dcb0f15f53c3659e8f0c9def0cdc81a4a3795ca280c5e14f0d95be2b747864c3d97763b747934fdd9fba2ee27a1cbcd14e62e6a79ecb3d1a71415e82b8ce6979b1abc5488a93179a2dbc5ba901a983f2b8c56e8d279a4e415a81ad035177128a66f38a8f17312b2e59e86d506da3b546cd8ac91b8a3b42802cfb31e4e2edc6a88b3b95ca2b8c75a4a8f951e2dc459d8cb69b5326ec7d98da91e4e40126d4cae515c636a26cbcba1191a2dc45bb8d96991b2ee45e28b33167640d66a4903494432a44549901a9cb316bc72c4bf196b605bc58c8d409ad33b2c6668b550f8134f65cb8fc11a792ce65868b371672112c76c8b5b02de39ca675cdff19e9425e50890969c1f31e47074e1996220c8470c4cfb98b62c5467d4e039c0633aa51aca351ad13e9e5f88fa69f3b2fc47ce4fad94423eb25eacad717a92d565aa8acb19192e665cc85b49a9335242da4b4b98a62d2a830ca5920c1375e52b8dd69cf32c6473c4aa794c62a9a81bcc3b206d37966348de4a11f31448474fe194ba3f8266dcb1719b542a651490a8950b19b45424a0b94ce282a7f2c5b31fc9355652b8d5495832c2c5604ec7942a3b1a839ca5d20e52c8658b8b20951b2a3460f505d87f64172810cb0b20413a9e60b8a8099af2c5466b501d94b2407284dcb1321353d665088f589e131c5c7844ff994be3fe27dccb131f713c9e7038f26977f2efc72a5057a0ae32f26e2cad515ae35b26afcd5f208e35fc69f4d5f944a35fc69f8da29a972a1c6a54bb997722cf663d8b3ca0cb27bc5e38e3c9bbb30540c88d44a05f2c2c627902e9aa730547c050a79332429a829cd990f161c5c8294d2194ae14047ca4d3d9a4234f25d9cd2117652ea66908657175240ac7a54b9b9a422e6a6f3cd531bcd2bb66908aec9d1f34847474e9b9a423a6a74fcd211d3d3a766908e9c96ff34845bf4ed99a423b62748cd211d213b4e6908ed29eb737747ad4bc5978a379a81dcde7178a40ec6a99043172d34868328d209fcb28446098d6a9d93184c7b14f1f98ba31a478f4a0b94220c946b24bf784a6))) (q (ReplayFast.packedGroup 6 0x36d27e2cfc51b2d290e7858a429c0338046cb4fc99ba23f2280ece0f203933ae7d28cea9d03386c7404d219f4a34826eece0f1bb9414e5dc905297df2fbc6cb4c27984e365a50dca1b1b2d33165dc8cc4950b41245424a7b94f6365a606cd970a2230341168663213a2fcc720503b977240ea6a5cdd11a95420e8418d969ef73e947bd4a0b9e16282a559cbb915653f967f28d96964f2ee45934d299ba234a251eca3d1b2d35567d28d5496af2d5c54f4e359c1e38d2801cf0b20053ff67858ffc9ff73c2c7fd4d2f9d023c2c6974da1977236827accf591b2d37266e48d969e9b3d346cb4e4b96ae392a820cf0b20813b1e7858ec6a12f425c6cb5061a0c2365a7d4cf0b1f5135ae6b58d96a0e73e948394b3f9c1e2cfa833cd1720cd2fe65fc8d96956f3ccc55b4dd79bae365a75fcebf1b2d2a9e5538d969faf3f5c6cb4ab597722ad2821cbb9208530866108d96979337445e45027a04e365a706cf0b1c19413e707904ea0bb41746cb5059a0b2365a55cce0f1571417e82f8d96996f2ee465b4dff9f4a37fa750cea11b2d3f7e7ef8d969d533aa46cb4bcb97963a026a2ce0f1a8937367078dcc9e9f3d3c8404e9b97723a6a74fcbb91d3d3a765dc8e9c96ff2ee45bf4ed997723b6274ccbb91d3134d65dc8d349daf2ee476b4f3597723cd2795cbb91e552d065dc8b409b973e946e54d819b023a02612cd31210136665dc8d989fc337447f04dbb96ae36ea75bceb71b2d2e5e5dc8b969fdf3fbc8404ff1a1023fc46cb4db796ae36da51fcf0b147d2a067d28a8099e73e946794df3a09237ca6bdcdd11af53e9e7d38c249bab375473d4ba59baa2e92737cb571cdd3e5e7d28f969f13383c7c44f879c1e3e1a733cf0b1ccd3e167d28f849cbb412472e4f819c1e3e027bfce0f1efd38de5ab8e369c6330d47184e2f986a38ba713cdd11c4d35967858d64972b30d45ca4a4f9ba2293a6f8cdd11be1344e6e88d12975f3c2c5d74ba39e162e8a69bcf0b1a6d28d65188a3496df374452e83cb100a37c2582c00916de2c126c6cbb916a22d6476b4cb997722d4c1418e9e9eb72f8c5f28f5a96b72ee45a88b5b197133063ce8cc0954737447138aa31a252ff67d38bfd17f63632704c6a11d9138ce6d98d0c984741246118481075238ca6e9d0831b2d3a067409080a117365c50c837b1d422f948455081a102374c7048d6f1ca242227f9cd97183a29947f94d91989e335a844cdd3211231ec5ff4b1f807e379a84fcbb9195e427c6a45089a11235bc7048dd321022c7c6c88e0f14b2287c63d8f8897332e645bb8a289b23383c6e98a5918f63dfa50fcd97023229645f68c1d143e285c75b8be51a1e04243478a9b1d5236447618fad1d7629f407a8ea094fb3e945dc8a7d180e1acc64d8a9b195e32a452a8f8f1eda308c35e8fbf1b9e314c6868cd70daa0db46b38d47164e2dfc3698c649ca32c3c6098c111ca2343410690169ba7374c840813301863f6a514cbb91bce28a46598d98a10335bc8408eb91a1942067858fa51b2e2ee4844908119ce296c63d8a111ade38245d38dff1aca399c6878c9118e61cdc3d78c5106523e0c5fa8f951ff22fe45fd8c9f14f2374c52a89e91d422c34129903b190e2bb45fb82d9001227bc6a08f311c3e35d48478b9918823d9c68c4eb99e16365c844908119ce296c63d8a111c122fb45d38b0b1d7229a47778be5150615b47338ea11a22374c47487af190e3acc75b8a551e3d3ae678590892102339c63d8a111ade337468d8e0d1725287e4348a1e9d67383c7bf8c151cc23d2a541cf0b1b2e296c5088bed14d22f947508e6714fe1ebc75b4f418c4a3e425d3ce091ade337468d8d3d177242246b78e512102339c66e8d1b19ca3d7454c8c871c122e9c6868adb176e3a4c52a8a7f1f223d045858f1f1a213d065cb8af49f232d5c6cb8a5b1e9a2f8c5088bed1836425c71b82b11f223652844d0891e812e9e7d290811ade339c7bd8e50a11335bc8444e479cc23d2a7a4ca731a3139865dc8b971cc22ee45cb8a971e924152730cd7d16e23522518ca2b14623eca7a1cb311e853d265bb8d48986f365c61b8f4e9d6b2d7475a4f519436365a6b1ca731a21427e79f8d989b7b37446de4e4f9f4e09ec6124cad977241246cc8b31193e0cdc6568b990bb21a7479fcb7519652f7e5dc8009155206045ef8e9a99db29a48454b3797722cdc2258b5d19da39ca669cadf15ba3b42676c7170f163a6a6fec7a51bf92fae5698beb15be3b42545cc671c7d2a666cb90891ca23d64673504986de365a6e8c8391b2d37563058d969f4f0a446cb4d178eca365a799c45b1b2d30d606f8d969c1f262c6cb4fa582a2365a5abc22d1b2d3c2e3798d96993b2b4c56a8e549d2f030c74b4e59896a396255dcafd19412bb65588aaf0c9a15b45764e59959e396267cc5cf19f12e865cc8d49149e20e45d04e97962631546308c391d2e2ee42e789bb13fe2c4c62a8adb14722b7461c8d2315762ee45898c5518c230e436a8d6700122aa464e8ed915e241e255dd0851f723fac8518abb1e16272c4798d3516ae2d446ba82531a7a3e9468d8cdd1ade3a047a183d11a6634e469885a51b5a33dc6bf8d251c1e31846358c351d2a2bc47994e0f979641c467390151f6630347074e9786da3fac4e588f31d2e2d5c5a88af11a2d3a5e5dc835f1552) (q (ReplayFast.packedGroup 6 0x2b862f0845720a6112c73a4b6d96da3d2a7a6c9fb13763ff47a68b92977b32e47394b6d96da34e47ae8cbd177a36cc5708da31792339c63d89fb137628447064d1d98f600a47638d1d1b012f267f48da313f626ec7ae8243162a2b3416d8edb17c6173c3ce8bc90f3a173c5668b15048631845d483d1187226ec6628e591a763d3c64883dd08ae31ec5778d81173202c452e86e91a5237448258c9f18ba3f9c36a836d1ace1b4c7f78aa51d0e419a552caa51b2d3fbe6548a1917520f447f78a1906f63cca7f7caf51b323fbc6598c6517b12f266129081179234ec0078ccf211a3f9c6028dbb1cc12f265d483d119221a4c32f8d81173229743748bc91a2216844c98b3120ce2e846898a9b213d331661c89f320f23312570cf5d15c228f44fd89bb15b6411c5f28a171d4227ec58a8c871e022b6c8238ba91fba29d47258af516be2d645b08cb7173230847a74e4b93f6173c243824315b6411c63d8c1b1376321c5f28a1707a23aa471b8e4b1cde20cc2028e8118ee2f2c6128c710f66009c66f8e8c9e0339847808f1f1fb928f61068eda95c32b6c8238f5d197a27ec4dd8ce715c227ec4dd8adb208e2f9450b8ba907a23a846438a3d19323b8c7a790852072341c6128bb90d8a2f2c57a8d11027a05cc6388b611bf239846568e8095c33b6c5708a9916163a4c6438a5514fe34447c88f1f1cc13c067f38ccf001e359c369836d1e02348c36a8c5d0b9e121c58a824316062d445838b271a762bf457c85b91e0a24fc47f8b4d1fba34546348b89171e38fa656c0bd19593b8e7a88fdf184a226c5e54a3d94b627ec4dd8adb208e285c5f28c5b1d4213244668f5d197a2c2c2e79085082a31ec57e86d506da359c6838d65147a348c3fb844919223d3c6ba8e551b4230cc6128bb917952ef65d483d116da3d7465e89fb13762ef456d9047142e2f94771820d14b2339c6e48ea120c2399c5859039190e30543d78c251cc22fe43628a551e3e34425decfe91b463d7465e89fb13763b8c16d900319cd3b8e7ae8edb1dc638746d14dc987f611dc5c94b6d96da37245de8f5d20322db41068dc8a0333a9c76d4bbd977a39247a5820d1dc53c6e78d8e609b933d7465e8ce71b923b6c80c89fb13762db456d904717ca285c7508a7b177a39248418b6d15b6411c7ae8e4907f627ec4dd8f4b1b923b6c80c8a171a723dcc3288d6b1832398253dca7b15ea35546e58b970ca2309280cc9fb13762db456d9047142e3d7465e9019184a355c55b8b6d2032309469c8f5d1ab2083476d8a3b1b663a9c6864d5799ce3d447b98d551779406655b89fb13762db456d9047142e34e460e8f5d203212d41068edb1aae2db455b89fb13762b6c8238be5142e3a843c08c7b1d51355e57d8d571dc63d2a6abcdb31a1a355c5f750199eba32f44fd8ce71b923b6c0b28b6d15b6411c4fd89bb1eba32f46738ba907a22adc50b8d2f1eba32f46738ab71a723d2c7ee8b311a9240646808c19172d372655b8b6d15b6411c4fd89bb1b9233c280cc9fb13762db456d9047142e33cc5de8e4907f635aa51dcf5d1db62b6c8238a3b13f626ec5ab8a5920320e8459f4cf196da2b6c8238f5d197a27ec4dd8fe5215233c26abcacf0b5e321c0078d5713e633343648efd14ae305c7c28dd7193e29545e8888f023a2d52841c9fb13762db456d9083208d2ade4fd89bb16da2b6c8238f4f156e286c6124ab796da34e455b8f5d1db63d2c7718db31d4e3432771cf5d1db627ec4dd8adb208e2f9450b8a3b1826406452c8a9d1b9a427a55bcb6d1eba32f455b8f4f1a722db456d8c1d208e27ec4dd8ee31bfe420c6d94dff93f62ea41e889bb208e3d2c5f28a171a1a37fc8458ff1204e3a846878af51a22226c5cc8c8718a2372c5cb8ab520a6323a55bc20d19cd3fbe6358c6717963fbc55b8cb696db3d7465e89fb1376368c5b68ce718f64102771ca6314c233c2584c66f0ca239525b6cfe905b62db261dcc3b16c22c22723d09f1e95412e436904b1a520ccc7234b0590da412a678ce49177938ce7a58fa51731388e5cc8f4a96db368c7ae8edb16da2ef470e8e4896db3d747538eda9c4b38945b68e229833306460a8e329673341c16c8b3897ef2d6458c8b1d189a2fdc3618cf1160a3b645a28da495c71ff428d8e3d1c7e1e3c6c14ae584a617fc73c4e7796b20b6473b8df89f8b3f145728ae31dc53f1682b8adf15ba3b8a6f9cb271dd929465288df31f892b665588aaf18aa04cc0618cd71ab63a42646c62b0b763232799d09f1e662b62720cc6919e136ee2028dbaa13b33940c38d649f4f2fa47d350499ebe2da62d28d7f1a493e9e2218fa6a04f28445f681871512409a6f2c00503ee31a427a8b591bca37e26f1cc711bc52e4658c833716b23bb436a8d671a0e386c00482d9194239cc5c88b691db1386e0b780911db140e64dd8a1114b6132468e8d810f7231ec7334f7397ca3a845348a5b17da309472486c517720fec6ca8ea91cce282c1bf87af1ee63ada58dcce71c3a3eca676cf9f1d35307660e8db319d941be269906e9e373c6c0118b749c1f099c7bb4fa583c6201484f4c379ebe3b7470e8ab912763eca840cc3721013bce7d28ef29b2b36546cb4d719c1e35c25dcd0711b2d36166c28d969e372ee478d4dd19ba22c6a520ce0f14813c2e78590389aa7383c6a94db59e16) (ReplayFast.packedGroup 6 0x3e346888ddf966231a474e8b5f1b3d3a3e69989ff1c0e2c3462c8d4f1e9e30e48248d390b4a2af46d68d27163a339c7478b0d18b2353c61c8abd163a36240028ddf187200243618d67185e41e451190a71e6a36fc634857717d62f626efcf8d19420e3c85186d51ace2f740898ddf189238f43288e3a9d1f30945b18db51c053b6e6998d390b4a3a3c76d4ad3959e30e462c8b0d0cea3de477a8ad31bbd3b5661c838f09da3b548144e41987200243618e411ace41e45118f34943b38f46358bca96c736a45dc8fd71ea22f2c6198bba9fc734cc6d489ff1c0e2c3462c8d4f1ab630948248d390b4a2af46938ce71872321458e8fe314b630cc5e58bb91c06156c5b18a5b187231645868b1d1ace40a4511838f19421b0c7208cfd1e6a0c9483c8a1d1a6d2d8e0048f8d194231ec1c784ed1cce40a450e8ed58daa333c83c8ed516c63a7a720cb611c8130ce6358c33192a2f6428d4d5b961a316455e8c851ab63f8c7268d331a7216946938ce7142a2c344318d67144631ec7cf8cfd030e299c6b24e4d822638ea7cfce091f3d356e4318c3918b22c74853865113321b546b38d5b1c9a1fdc64e8ac916c23f727f1cd331a72169478b8e8f9afe3492512ca251be23a3a547cd9916ee2a3c6594b1980121b0c7048cfd1a322c645cc4df19a6634e42d28df11fc604cc6f84fe384ee35fc6928ea71fc53a4601f903a9be337c47488cc91a66408469c85a519e6286a622cc6b19292f7e6998c9f14e600fc2ab903b184a2f7c6228c591cc22e5c68c8b1f16c2184c0a68f651122406a6f8c9bb1be234cc6ac8cf303022c3464f8a7314ee00fc2ab8c2518ce36a462c8ca1001227bc67e8bc718d238f42bb8ff098cf39847a54dbf9c7a36fc6338c691db2152479a4c579b5215dc7f84df19a66408469c85a519e637c40c08c569be33a446648a1b9d4633aa679c03f2075315e6998f4f1a7216947538bdf180a315c6798d7f19ce34947af8edc97bf34cc2ab8c25007e29dc5398b0d193e328400486c319fa2cc45b08e091bf62e5c76c8da5163d33f667e8f351a322d4c5a88e7317313a3e5128c9f161a3a3c5b68d33161a289464f8d390b4a10540c08d7f1a7e31542e78abf06da359c6918d7517be39847a54bd189a604742728bd09d1f34cc69c85a51d1e357c6b38eec9e631e940368e5e944b34846998b6d1a7216945128f3115b235fc69f4f319a663d3c7988df1143531c60048e8f157731545898aba9be332a481d8a89135e29746f84a1b9a66173c62a8b0d137634e42d28a1b1d1e349c6b38ce72146296c6128c7b1f513cc65b68d331a7216946bf8d3e944b28946ac8f311a662db45398c851a7216946388a731cc2410c57a4c719a3235fc6928d3f18e2424484e4f319e623d2a50dcd330b9e315458689bb1a7216940c0856d194200246b38d7f214634946128f5f1fae286c5dd4a259a662db469c85a515b235fc69f4b9198aa2e42848cc5516622c345ef89cb212128be7478a2f1abd3cc66998b6d161a321469c85a51cc235fc62c8d251a7e3cc4650818118e33a3c78b8a2f9ace421278bcd331b5234e42d28d271e2e3f8a798c5cf161a2ac455780090d86359c7988ed31be610540c08d7493ff34cc4ff4e079c0e34ce6998da997520f427cfcc6915c71b0c62c8ea31f1a2b8a7c0ce1d1bc62ae2792c4771e4935167d28d451f02427c65cc18f1e113c961fd90049e8714dc8024e018bb23802606ca5b1486275c6069004957b40b43618abc945b28b47af8e7d1e85367e6698ac91b3e3b4a783cc6d1e0d3d0e7e28187142a359451f8f429b1336246838f2499f3429c67c8eda9bc724ec8024baf8ab62eba5acc4571a81368e7678da29d3733f474d4b17962e2d6419b86d51ace341c6678ecf19a6378c16c8e73197231b45eb8f9e99172d7c6454f438c4a401266eccdd2041289e5138f4307a234cc69c4a278b4a35fa4ffc9ff1a7216924ffca2d1afe3492516ca2d13fe289c6d44e07945e381a734cc4f004e2c2c12f8e6921453af66388ebc9cef31a45978d071cee1b546b386d31dae36346348f6315d62c4403b8e3c9db73d7c61e8edd1db6289459d8d509bfb1f8c717ce3108ce38ba629c69718ca314c3458c411bf9308e21c8c229a8b20146a24f0983c62a1c6f84b1196221b546838ccf1e120b645de4e91955e2ac47484ac5968a2b12795cead1ebd3576609893b1b992b0e69c85a51afe34947af5049a09234cc5d483d0a09339f469c90489d5b3ab46924c9d993a3a247488ac318623952726c999214e35747264fbb963a3eec79a8f2b1d362d8c7054fbb96c23eec5a28cec9bbf2c746ef8bb2a043346c5b64ead9d5a35fa5b6cb6d1b8e40827d3c00b1f4d408681089fb13762fb47ae8cbd1db62f8c69e9047142e339469e8fe902662db2672cce719ca296c7a68ea91aca399c7498a7f0f722a847b8866103aa39ac5dc8d949a7b3d7465e8d3d14722e4c4fd89bb1eba3ff476d4d3d99ce030c5b6509d9cc23d2a810cf5d197a40846738a6713f626ec5088ba907a234cc5b68c7b1b8e282c76d8c2517c63d64643909d1e9e34f48208a7f15b62e4c57a8d111d263aa47c88b9716c21a846348a871936410c7b28fa1196d40865b6813320412db65b68d3317520f426d1cbd71e1129fe7ae8cbd19ce27ec4dd8edb1a7a3d6456d8a7f1d25)))) (q (q (ReplayFast.packedGroup 6 0x2a2e5458ed89cef39dc54e8b59193e42747b99059153a2c3c84e8f731fce2bec7a78d670da62d646888c5d193e26ec6348e3d178a32645e58fa715ea32dc5ba8c8aa0b32bec7f38b0f1e9e31747a58f351a2139de5cb8af49e6b30945988e771e692bee7f38ccf001e2abc55886d51da60db412185cf15f52a7654e909d16b241647648f4f155e2ac464f8fed0daa3b4c20a902b1376380c2d2906318392a765cb8af49ebf34cc84e8e491ebe2cec6734ec9955e2ac464f8fed0daa3b4c6b386d31a0e26ec6ac8ec9184a2a746228bcb17d20d8c6cb8a171d412a767248a591c0616946bf8d331ec634945158d1919ce3d6c76e8ff5142e2a746ae909ea0b3380c2d28d7f1a7d2d6670185a516b241645488a93179a3ef47e08d7f195e105469f902b14ea40d282cd05914e6380c2d28a6f145e380c2d28b57213a356426484151376380c2d28d7f1c9234cc69f8a591616173c466908520223b2436a836d1ace341c6128d230fee31e46738ead14da26ec5f290851a0e0b646b386d306da3bec36a8b0b18be2cbc6348b61139638f478f8f3b1932014c6438bcb1f32393c70c8f4b166229646a48b99196e35147838c9b17f929b668c8a6d03ce2c9c6468b9894db0b6452c841514da2cdc0558b991b023e943d186e9149d29b674c8b5316a22a3c6ba8e731bce0c7c6a28c0919e92d5e8318f4e94df26ec84e8a6f1ab226ec70185a51afe39246998d3f1d9230945158ce71dba3ab45ab893b17fd29be60e8f4ea057173c62e902b14de29b468c8c6913963fb41b68d670da638fc71e8ca50f1e32647408ba51baa31dc64481591e0a134c6124b5996b242747b98a731fce333c007836d1a462abc55886d51da6090c2e78c5d161e26ec5f68afb1e9e28647248b6f137628645578ab11fce1b547698d0705b20db469185cf161e2fb44318af51b323fcc5708b0496df2bd46cc8a8f1fe62c9c7a58b991cee34425accb9716e22d6453a903496b32e5c57a4bc598ba218c5e24ae1961e2b846c68b58960b2e647a54ff394b22a247f98b0516de29246c08dc119652bee587879d1c06169457d8acf1a7631ec57c8afd0d262d2c7248bff19e93dce70185a51afe34fa82ccb71172e416453a9034a0b32e5c57a4f519fae3d445dd4f5f94b2380c2d28d7f1a4a3d7c7ad8edd1fea357450b8a9d1f7d38860f18caea0c7132462f8d7f1a7e23348428d670fee1b4c8318e211376365c63d90589c432f2c09e8e20a0c7317c328886320c531e66128c5f18f228445dc8f7317962e6c09e8e54983b28645f68e03213a30747248d3314b22cec6738ead1eb63b7454e8c131aba24ec7628ec317fe41647d58f6b18052cee50c8dd31776304c2d9906094573f945088f7317753d8e6348b611e763d8c5e58c871b2e2fa450b8ea0991b35146ba8c09063e33d2764cb0b0b9e317485188630daa3b24688509d9c06169484e8d7f1f7a3f045488a93195e32345158ead16762aec69f8df11a412aee5898c711576359c6f986c2a13b42747958e911a413cae7958b71172e289453a9034944b289470185a51e562dc45cb8e61213a346453b9043163e2fdc67550439a424272795cf2b20862bd453a8fdc9e573cac512909d04ee3b6c60b8a5715013cae84e8d211e56427470185a5144a31645868abd1a4e339c6908c9f163a3dec76d8651185e380c2d28a61181633dc5ef4a6199ce29845404c2f99d63a8c00486c313de30bc5e38e3d1b7e311c83c4f2b8aae3092699cd331e552b0e6998ac29d5b34cc7568ff49f8b27fc7e24f739a663dcc8104c4ba04234cc6254d979a66365c69c85a51afe349456d90471fea346c6738e6520e234c2840cd3321012cce8108d7d1666078c57b4bab97562db279ecd331e7933ae67590209d032ea47404d8f9a66363a724cd331c924082849cda9212534be6d48d2ea02b27fc80a4fab93fe3eaa5e5cda917953f0e6998fc29e9f34cc7a74def93fe37ba701cd331a7134fe69f8b6c9f7b34cc7de4d819b523602612cd331849381e70389ff1c0533d667a90209fe336a47f84cf799ee40827fdcf511ff640125bbcd3316da34e42d28d7f1a7d427684e8b77144a357c8218a7315e9357e6998c59161a34e42d28abd1abe29cc64f8e8f1a222c3462c8c39157a2c745978c691446367c6c68b991e953a3e6998c9f1d1e36244c98c249d1f34cc64f8e8f1ab6264c6124a238daa288c5714d8998b22c3458e8d8915a62b3c7208f8c96ef2ddc84e8a7320862bd25bbca2516ee34cc5868d390b4a316455e8d5f205229d47ee4b7794e62e5c57a4b7196e22ddc82a50299a6640a47f18ed51396344276acacf161a316458e8e411f1a3b546504fe39fc6272c6b14fe39a6627fc7038da91ab630948248d390b4a2c3462c8abd1a4e339c61c8dad163a353c7f1825d16c6380c5d18d331b52309412e8c391ace3cbc7bc8c2b18662f2c48b87e317292e8e3698c7b1746283c7188b951932245c50e50299e9e40a443189cb03ce2fac6125029987241245868c59157a2c747478d89205234cc4ff8e07184a3d3c00486c313de359c5e38a2319f63b6c8408e031bbe2ea45988c691b7e38fc64c878f1c5e131c7404ddf9b7a33f2814cf8d19420e3c81486d51a0e377c6884beb9a323cd66de8b989b133a3c5868c5918722af458e86751b123de436a8d670012) (q (ReplayFast.packedGroup 6 0x28445dc8e671d523cdc3d78bf8a12f26ec84e909713762fb45348be5142e3a8475483631c6e3adc80a50979fea2eec5f1cce717c6425a75bce671e6e1ebc75b4e37880a38da84ed09d1de639da84ed09d1c9139de84e8e77202240747018cdd1b6632a470185a51afe349452c8c7b1f123e1c8278109200a2a34723501d9c0642748088cdd1b662ddc73b8ca90b4a296480e8c4f1c0633746d98c5d159e32a452c8e030b4a35fc6928f25209e3e1c80288e91426399a567cacf1a4d313e6bf8d2519ea313c5678d271e4a413c7c48f87200a04640848a1320ba3efc5508bf8959f3d3c5678ca9203a29645858c391c0616946bf8cf51a4a097c7c08edb1b861b541b68d9b1a4631ec7c38c831b8a3b445638cab1aea2e2476c8c6317062b2a808ce77202240d47af879d0b9e090c84e8c371c922dc45cb8ab1155e32a470185a51ab2407467a8c4f1b221b541b68cc31da6366c781831f075a2cec5c68e5f20ee3c146f3905516b62d3c7cd8c41187e3bdc5c28ed70f6625644758e5715d5404673b8ca9213a380c2d28f4f20223fac121879d15f6392480e8cf51b22359c66782e1001e38927f5d09d1fd62e5c5b88e4914b236c464f8ef71bce26bc7848fbf18f635926d8cfeb1c061694654909d1c92407467a8c4f14b236c42e78b0b15622abc55f86d506da3b4c6cd831f075a397c5c38cb3021231ec7c350119c0616946bf8d3e9ebf173c84e8c371c9226ec5588aaf1952380c2d2901d1ebe33d462d88cd210a19bc36a836d1ace3b4c6cd8f030fee105418f9011177e397c5c38b4f20112e365c38b8d1cbd30de7248c3704862c545588aaf0b9e1e747f386d506da3b4c6918e030b4a32a480e8cf5063e0eb46ba8b3b14562e647a54c37986e392259dcd291b021ca4782811d1b7a309261bcaaf1562317469990a30daa3b4c6b387f706da366c2e78ca91c06169461b88cd09922cec80e8cf4986f26ec6548c3696770c7c72f88af177d30de70185a51afe34946998b3b186d28ae38b878b1db1428e2e78b0b137642148518f51184940d670185a51afe34fa712ccd51c493fae4dd8ca91c0642742d28e491fd6327c04d8863139640d45478d7f1a662c9c69286d5210a28aa81acde7206a31ec7104feb995242747018e49203a2c2c7a78ab1155e16947f586d51da610545858feb06da348c6cd8d070daa31742e789bb19ea0c7c1d68d751e623b5c7048f62945728ac61bcc3719cd39de73b8b771f4a39846b88e03213a33746d98a751b9a327c43189cb03ce30947a48d9914ca2a243968e27154637926e6ce0314ea2c5484e8cdd1b66373470185a5151e366462e8b1519f61b541b68d671b361b4c5ba8d670da6380c2d28d7f1a4a31a471e8c651bc63b6c3288f351e95319652c8bff1aca33d46328cb296eb3b5c63d8a5917fe359467a8c53196533ee70185a51afe349467d8b751bc63b6a6e6cc7b1c0616946bf8d251b9a2e647a54d71972e29d2730cfa51c06427473b8cdd1b662ddc7308a8f172e35c44e581e7164e1b5463d8b751e9135c670185a51ae233d463d8bfe9cc33e9484e8e771cc2380c66e8db30b4a28846bf8d2494432ddc5108c9f1396079c81a8de718f63882510cf4f16ee2c5470185a51442380c2d28b771fba31747a78b1519a219d429d847f1ef23bd41b68c7b15aa2b5c6cd8bff1ada33d27eecc251fba378c76d8cfb1ace1b4c6228bcb184e2bd27eecb771c0616945ff8cf51ae22cc47ee4a219bce288416c856b1a0e33ec8178edb1bc62ffa817cfeb205e42645044e619cc23d2a6f2c1e31e7d373670185a5213a33746d98bff19ea40bc68382d91b9a2d4c5a88e729b9b380c2d2909d19ba36cc5ff8cf51ab237348178d670da60db46cd8d070daa37946228ed71b46314c76c4dcd9db628d452c8c131c3a2ae46e6900520be2eb477385c094eb2bd453a8fdc9e932e647a44b759b32296470185a517fe359467a8cb304be2dd46e181e315723b6a710ce2114b235947c38cb9195d378e70e8de29f4b380c84e8e7719ba36cc5bb85a51a4e3e945cb8d7f16e234947638ef71bce3c9454b4ec79c0616947d28d7f172e427473b8b771d8e412470185a51afe34946d88b97213a33746d98d2714c63d3c5858c4b205e1b54683902d05b22d1c54b8de716ba39cc1418d091d652a5e5318d651f7e2a5c0f18d7d209e284c8024d7d9afa2ccc5438f891f0e04645fc4d65821220147c34fa59cee3e945bb4a3794c6097451b825d14c6359251bca3f2009349e8248e030b4a339c6938c1f146d35961fd8d649f4b4124701909d19ba36cc2d28fa51e16218c6128a8b1afe3492785d0491c0633746d985a51afe34947e28c4b15163c2c6128187149e35648178b1717323d2a527ca731a213e9653990491c06427466e8db30b4a2bd45478d7f1a4a3f146258d71193e218c4e581e7184a34645cc89af1f4a0c945274ec7a092380c66e8db31a4a3f146258a8b184a40bc36a8d07205a0b645a38ec71b02374c50a8a89030e2a9a6e9cde70bfe01a473a4f0b942a296478590051ba60fec5d78e0695173f1412e8db5142a3c2c7038dd3200935c65858f4f18ba30e481786d506da359c6cd86d31ae23b5c3d28c53151535c68168c6916c231946cf8c631db1312e7018cdd1b6616947e28cf5189635c48024e21900a388273bca731ced) (ReplayFast.packedGroup 6 0x2c6a642cc851c9337747248d8f0c9a37747248d8f01862b7c51c8add1c922f0c66e8e030b4a36b473e8c3d1ef6280a724ce4919ba2b6c8398d55184941ce8398dcb189941ce8398a731376329c81d8d21193e316470185a518fe315c7f88bab18d641947514a7394ee41cc4dd8a731bce2e6479f8fdf179605345ae8b0d19ee327c0fc8bdf1a8231bc5b884e11d3533de6ee814d15a2380c2d28fdf17960a7467b8c0b06863e5a5cccb991e95379e6ee8c6115a22c346538c592076379c5ae814d073636947cf8d41163233f42b58ea30d2a1b4c76b9079188e33fc71f867f1b05379e6f38b99151e34643098b6118b2382463486a10d862b8c7b08aa90b762dfa56dcddd15b633747538f4f018619347e190929b1f37746c78f2699bb380c66e8e4915ca3a5c6124cdd99ba2ddc6d98add15be31846ee8c551626334c36a8f291d123c346148e030b4a36b473e8a771f7230ec7a78f9d21363ddc6128dbd1c8a2a3c6bf8e991a4a2d0c6da8e0b159a3f12722cadf18c2377456e8f0d1d123ca461d8f4f1786379c7228ef71c16289c5668d251b6a280a7cecadd1bba318462a8c3904be3e745778af11d2a382c5a88b491d313ee66ee8cd30daa25942e9909b1f72030c3268c2a987737746308ad1162630ec7058b511d313a5e70185a51afe34fc6ee8c551d2e380c2d28d7f1a4a2c344dd8a7714e629d45478b971a962acc6ee8a8f13763a5c5cb8d4b17222e647a54ab39a323b5c5cc86d50d862acc7768fd71942408c7a78af315e213b47dd4fd7947226ec7eb8a191c0616946d68b23210a40547e68a5b04ba28fa6a5c3a91a9636642ec8fc905ae35ec5288a8495cb2b9470185a51afe392469f8a7715821b546b38009204a29d45478ed717223ba46548fe11c453ba66ee8c6118723154774902315de2f646368ed8a04b31846ee8ac10daa30e45898f4f15a241e476b861315e64092572cddd1c0616946bf8e491a7e3a5c626cb9714e92b6e56d8ddc947328e46ee4add95ba3772630cc611bb92b7e56f8ddc99ef2d7467a8cf7189a3a8c5728e791b4e1b0c6b48b530c3e3b626eecddd1b9642726eecddd1469336e01181911b3133061218cc119b63d6466a4e359c6a40147928a1320c1377684e8ddd212e008c6cc8a74a12f296484e8c1518f63e2251aca7314693cfe7a58a7515662e626cccf3f1b3128d67018a351c92425c70185a51afe34cc69f8c7119522c4c61c8b1d13762ac45578d5915b2173c85186d506da2f7476990790ada386c7a88af9184a134c83f8d811a522e647a54c719a6631c46b390a2946b33745bb8db3146a41246884a35946a3442824d049158a29748244ac5958a3d2a52ecca91fc24272824d0491c0616946bf8d2514ba30946da8d2704ee3b6c84e83a920923f5c2028dfd1c0d36d66da8a5b1ff6381a52ecc551626297465f86751cea19d45898c55157a2c7461c8b31004e3de436a8b5f1c462fc476c4e759a322e6429f84571ef2359c683800905b232843c38e74997f29746938cbf004e296c8248e030b4a35fc6928d591dd2385467a8bd51ffa30347034cbf9a322e6429f8b1d162630e46ac8e15197e2f7483c8ed6981b30345218f4294bb380c2d28d7f1a4a297468c909d1dd2380467a4a5d804e2cc452e8b1318aa2af458e8c391ab238545ea8a2d0cea3de46b3800920463b645afcb5f18da367a5eacee917aa3b3c0138b31163a31545898edb19f240dc6b3800920463b645eb8b5f18da351a7acced713e528d651a8e0319ba36cc7ac8a351c0633746d98d851e9e184c5b08f4b1662427470185a51c02352c67a8d491cd22e0465b4d85958a3d2a7accc251eb232a484e895f1b0a349c13b8edb1836101472e8c0118f636da7accac51e9536166c2909c9ffb42747fe8f591e824012562cb3117322acc6a44a359c0633746d98a35184a2b146884cbf98aa2c4c1338cbf1c1e2ce470a4e0f91c6383a562d09d1c0616945628cf5181e42747008f4a981f303c19b8b991e95303e6078f4f16c2385475e8c231795385662a8b130daa1b0c70a4ac5963a31545898ea3158a353a51ace0319ba36cc5898c55157a16946bf8d25146a3d3c5908f4f18aa2c4c0138f1716623d3c36a8d671a0e37ec00490231d393c5e7bc90a70cea3c5a590cd191dd233d45908d191c024272590cb9916ba2c8429f82d919b22e7a774cea304be3ba40044e018cda352c700909e9fc32a247f050a398aa428a84bce49212e32a470185a51afe34cc63d8d251a7e31c456c8d671582309450b8ce319ce26ec52d8bb715b242748208d510ada3f3460d8ff4a12f425c70185a51afe39246998d251a7e348c5478a749a47348c6128ad9213a2f946918c2518f6285a5f2cce319ce36145f28d1917322acc6a44be597222e647a54d8592be361250bc9bb142e2f945348bed213a3aa471b90571772296c5058eb6a0af2b6467390570ada3b7271bcc1b1c6d348e2e78b0d1e9e2ac455784d315821b541b68d071d9633347678ed31a46060420a8d7515f241bc83f8d3516aa2d8430980271d7a37ec7c58e9d04122e24580509798f6425a7facff517c63f3284bc9bb213a380c2d28d7f1c9234cc6928d3f18e22b642e78d671f722b048428c25212e26ec5058ebf2029425e84b8a5b19ce40547ad8c1b1c6d425e4dd909d212e2fec60d90151776))) (q (q (ReplayFast.packedGroup 4 0x21a48278eb3195238cc0f38b5d17c12da67018b69200937be7018b689e7b2b7479e8def0b4a36b473e4c85947239246428c5b184a29646ac8b1b1c0616946bf8d251a7e42147d48ce71f66392443489bb14b2305453a8f4b172e29d45478d670da61b545939053188a3fc25cbcb971e36354a7d4c9bb18f63ea262dca391636321470185a51afe349469f90851ace1fdc62d8e491c06169472a8cf518f62ffa62dcce71f66392452c8c5b10d229d46ee8e4902ca30c470185a51efd336e66d8b969cab37748428d670fee316c0b28c310cde39546d48d1c990b28e47a78b1b1c0616946bf8d251a7e32146308ddd1c92421468382d918722b4458586d520f229d460a8b5d1d6a1a6c5088e491952336c7398b27172d284663d904e990b3ecc6738c611bba392464290851ace1fdc61c8f4f15a22c2c36a90791a0e233452c89bb1c0616946d68a111cce37747248a391376284470185a51afe34948018fb3089233347658f4f15a234bc6d0889b17962fa47508c8714ee3a645b08027111e2f445aa4e6798f62ffc7338cf511d219bc63c8eb29c6738cc7244c159c9231ec719904e9eff3dfc60a8c09172e2c2467a4f7f9c9231ec7bf4b1b9376380c2d28b1b1afe349258dca391c92380c2d28dad16363b747e6900319cd2c6e7248a391fca) (ReplayFast.packedGroup 3 0x39246308edb1c3a28e45b44c6185b637726accd591bba318451c8e4914ea26ec70185a51afe349412185cf0f3a2c3c5668a59182637747248a59151e380c2d28869180a335c36a8c7b15e63acc5ff8f87164e33d46548e331622359c6c64c139f9a304c8408cc51a7631ec22b8e331f1130167248c0518ba336c5204d679ace1b4c1b68d9b03ce2cf46298b7e990b32145bb8adf1472392470185a515ba2f0c5618f3d1afe30f46928c131c692b7656e8adf1bba28e45858cd30ad61b547448bc314ea2a3c79e8c25214e06540138b40984b30945318adf1c922f0c79e8a151bde28da531cf4f16d239245318b0b08ee)) (q (ReplayFast.packedGroup 1 0x32146308c851c06169469f8ddd05b6321269fcd3f1c9228e470185a50f3a35fc6928d591e9e29d45478cc11c6631ec55c904f1f9934fe6bf8d3e98c3) (ReplayFast.packedGroup 0 0x6088c851502321452f8e48982332146088e48990b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x100000000040080060000000000040481000000040400800400000100 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x100000000040080060000000000040481000000040400800400000100 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have b23 : plus l z d 23 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 23 = true ↔ _s 22 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j4.mpr trivial)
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
  have b48 : plus l z d 48 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 48 = true ↔ _s 47 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 47 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j13.mp) (eq.mp a))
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
    exact Bool.eq_false_iff.mpr (fun a => (j8.mp) (eq.mp a))
  have b57 : plus l z d 57 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 57 = true ↔ _s 56 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 56 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j6.mp) (eq.mp a))
  have b80 : plus l z d 80 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 80 = true ↔ _s 15 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 15 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j9.mpr trivial)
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
    exact Bool.eq_false_iff.mpr (fun a => (j7.mp) (eq.mp a))
  have b112 : plus l z d 112 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 112 = true ↔ _s 47 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 47 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j12.mp) (eq.mp a))
  exact peel_all [8,34,47,58,66,96,103,106,114,161,162,175,186,224] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b17,b23,b29,b33,b48,b51,b53,b57,b80,b81,b87,b93,b112]) rfl
