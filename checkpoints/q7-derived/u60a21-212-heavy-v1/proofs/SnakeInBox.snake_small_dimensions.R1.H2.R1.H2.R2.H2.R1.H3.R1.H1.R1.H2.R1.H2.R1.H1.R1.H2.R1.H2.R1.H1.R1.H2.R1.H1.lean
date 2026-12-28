import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 66527500509225)) (leaf 4424149)) (.fork (.fork (leaf 4407791) (leaf 1109271653573455062323789299776)) (leaf 4456945))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 762606125262424593148619816980)) (leaf 4407783)) (.fork (.fork (leaf 35737416622125) (leaf 55089711)) (leaf 136903761928345)))) (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 4465183)) (leaf 457066963705)) (.fork (.fork (leaf 4473321) (leaf 29139004465157)) (leaf 4522419))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 123705863954585)) (leaf 101717107974313)) (.fork (leaf 53331750035473) (leaf 4587979))))) (.fork (.fork (.fork (.fork (.fork (leaf 123709890961621) (leaf 70926889607277)) (leaf 4210967)) (.fork (.fork (leaf 107211712913411) (leaf 1010224360840251973481320742936)) (leaf 57269049))) (.fork (.fork (.fork (leaf 53598585) (leaf 57072417)) (leaf 1158785629363639204299945443412)) (.fork (leaf 4456905) (leaf 140200551833775)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 135805324288227)) (leaf 134702322458677)) (.fork (.fork (leaf 4440475) (leaf 1105924)) (leaf 8246941245443))) (.fork (.fork (.fork (leaf 123708011454609) (leaf 53332287299657)) (leaf 123709890928845)) (.fork (leaf 4497955) (leaf 72020360470531))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(monoC true 13 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(monoC true 24 7 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 4505987)) (leaf 16516663028425121947)) (.fork (.fork (leaf 53017886822) (leaf 4440501)) (leaf 54680061))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 26)) (leaf 955748349207967563039883952259)) (.fork (leaf 96214716899371) (leaf 1158778375661147563935220793428)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 123709622395033)) (leaf 1015176725534081272640691126410)) (.fork (.fork (leaf 132506789404841) (leaf 112713163448397)) (leaf 172))) (.fork (.fork (.fork (leaf 476933612333) (leaf 4358445)) (leaf 55056939)) (.fork (leaf 112711552868493) (leaf 13745036271623))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 85218258280459)) (leaf 102814739554331)) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 643)) (leaf 96218610196615))) (.fork (.fork (.fork (leaf 54696447) (leaf 57990033)) (leaf 4473241)) (.fork (leaf 128108608643271) (leaf 4407751)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 478275953455)) (leaf 56171187)) (.fork (.fork (leaf 50601672770) (leaf 33538661785629)) (leaf 124805778268291))) (.fork (.fork (.fork (leaf 122) (leaf 15971647750865510403)) (leaf 54122937)) (.fork (leaf 91818818592899) (leaf 141304224751857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 125 109 77 (by decide) false) (by decide +kernel))⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 29, 77, 93] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(monoC true 29 8 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(incC true 31 62 10 (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(monoC true 8 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 4538829)) (leaf 4342093)) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 1049843277800703140339202981928)) (leaf 16476099295160590435))) (.fork (.fork (.fork (leaf 67627146567755) (leaf 55531042054213)) (leaf 4342049)) (.fork (leaf 138001260109979) (leaf 114909770817679)))) (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 42951385169)) (leaf 57645927)) (.fork (.fork (leaf 26940786663433) (leaf 72020360585219)) (leaf 1109271653573446052925511303232))) (.fork (.fork (.fork (leaf 4456857) (leaf 87421577420827)) (leaf 52231030431771)) (.fork (leaf 70927023611969) (leaf 4522489))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 432904823479)) (leaf 122606352326811)) (.fork (.fork (leaf 7194383321030331514884) (leaf 53331750412305)) (leaf 56351433))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 136904835670185)) (leaf 53330676293649)) (.fork (leaf 129207986053219) (leaf 62128917192721)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 138004750229731)) (leaf 105015105675311)) (.fork (.fork (leaf 137997233119323) (leaf 1262776220732490710621275799678)) (leaf 1208304440598833875863278518376))) (.fork (.fork (.fork (leaf 48453926946) (leaf 53331750395921)) (leaf 85218258313243)) (.fork (leaf 4473315) (leaf 24740957921293))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 104] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [9, 17, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123710025212121) (leaf 132506252353681)) (leaf 114912858284177)) (.fork (.fork (leaf 4227361) (leaf 12644987756547)) (leaf 4522389))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 55237185)) (leaf 4588001)) (.fork (leaf 123709890896077) (leaf 66528306044981)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 127008962797667)) (leaf 1247920940039705215139034103928)) (.fork (.fork (leaf 136905641205941) (leaf 89619258433539)) (leaf 69825498701855))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 53221707)) (leaf 139105067163771)) (.fork (leaf 1223161534422098876556561989742) (leaf 463107498759))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 679)) (leaf 53331750395977)) (.fork (.fork (leaf 53330676293661) (leaf 22541666164741)) (leaf 43488321625))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 127008828350631)) (leaf 4407799)) (.fork (leaf 57416523) (leaf 442032743119)))) (.fork (.fork (.fork (.fork (leaf 53332555800661) (leaf 101717107974297)) (leaf 58006419)) (.fork (.fork (leaf 53330676293663) (leaf 112705378295877)) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 4506083) (leaf 139104664461493)) (leaf 455590388467)) (.fork (leaf 136905372803273) (leaf 113810124955783))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 6 (by decide)),(incC true 7 14 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 103] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 4473271)) (leaf 635)) (.fork (.fork (leaf 136905372803241) (leaf 990414902064898750246649167888)) (leaf 106114751766697))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 140203773255855)) (leaf 639)) (.fork (.fork (leaf 68727060930605) (leaf 4473257)) (leaf 46732801155093)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 455858856691)) (leaf 29140078370853)) (.fork (.fork (leaf 124802288099427) (leaf 54843921)) (leaf 4538755))) (.fork (.fork (.fork (leaf 4407727) (leaf 67626072694811)) (leaf 53942691)) (.fork (leaf 62127843385361) (leaf 1193447346517305449837751713954))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 116008879808643)) (leaf 615)) (.fork (.fork (leaf 130307497500845) (leaf 46173003905)) (leaf 16512106102483017787))) (.fork (.fork (.fork (leaf 470893077275) (leaf 1163730740281207899548793618518)) (leaf 87421443301511)) (.fork (leaf 464449839883) (leaf 1188499817268455153417690808416)))) (.fork (.fork (.fork (.fork (leaf 40133852209157) (leaf 53385567)) (leaf 52822711)) (.fork (.fork (leaf 48051224604) (leaf 127005338427527)) (leaf 26941189365777))) (.fork (.fork (.fork (leaf 112707257344075) (leaf 124801348558883)) (leaf 467402990357)) (.fork (leaf 4555177) (leaf 121510599237781))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 29 61 125 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 54, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 17, 113] (by decide)) (by decide +kernel))⟩,(incC true 24 49 6 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 74] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 59930430972003)) (leaf 1104319288879598739917588643902)) (.fork (.fork (leaf 17043571204103) (leaf 35736342732825)) (leaf 97318390243373))) (.fork (.fork (.fork (leaf 4424189) (leaf 119311441764563)) (leaf 464315605771)) (.fork (leaf 53823291506) (leaf 100615582834823)))) (.fork (.fork (.fork (.fork (leaf 443912020691) (leaf 56695539)) (leaf 129208120270947)) (.fork (.fork (leaf 647) (leaf 57432909)) (leaf 125907840344261))) (.fork (.fork (.fork (leaf 1124119076801887445821395845190) (leaf 454113813233)) (leaf 1049843277800734667185996464168)) (.fork (leaf 99517816021045) (leaf 1129071441200555326253214793800))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 1208304440340565946931072008296)) (leaf 5014110)) (.fork (.fork (leaf 453979579121) (leaf 4440525)) (leaf 15976151900248694787))) (.fork (.fork (.fork (leaf 72020360486915) (leaf 4522453)) (leaf 445254361817)) (.fork (leaf 121509793800269) (leaf 106115288703145)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 85214097530899)) (leaf 87420906365063)) (.fork (.fork (leaf 53332689936415) (leaf 473711993635)) (leaf 57731139051561))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 649)) (leaf 74225826193411)) (.fork (leaf 4432411) (leaf 1010224359954776731096469012504))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩,(incC true 22 44 5 (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 8 16 7 (by decide +kernel)),(monoC true 22 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 17, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 4440499)) (leaf 123709622493385)) (.fork (.fork (leaf 44535523156041) (leaf 138005018534011)) (leaf 125909315919971))) (.fork (.fork (.fork (leaf 141302345490649) (leaf 137996964552763)) (leaf 40134925950983)) (.fork (leaf 136905775308983) (leaf 58384695)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 4555249)) (leaf 1168690358493065901385463300184)) (.fork (.fork (leaf 58203051) (leaf 135805726941411)) (leaf 55024167))) (.fork (.fork (.fork (leaf 4587983) (leaf 123709085556937)) (leaf 1109271653573455062324326301760)) (.fork (leaf 132506789388457) (leaf 1138976170883411369896294056012))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 131404458745903)) (leaf 66526426767385)) (.fork (.fork (leaf 123709085573265) (leaf 4268551)) (leaf 113811198828687))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 443375084243)) (leaf 4456879)) (.fork (leaf 58384693) (leaf 131403384971311)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 54368727)) (leaf 85216110796811)) (.fork (.fork (leaf 44) (leaf 16079760531812474907)) (leaf 681))) (.fork (.fork (.fork (leaf 137996964618299) (leaf 53332287348821)) (leaf 136901614280857)) (.fork (leaf 101716973494325) (leaf 53328528777233))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 29, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100, 124, 76, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(monoC true 9 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 29, 77] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 29 13 77 (by decide) true) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 29, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 226)) (leaf 138004481663099)) (.fork (.fork (leaf 57465681) (leaf 62125695688749)) (leaf 435857973953))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 52642485)) (leaf 58384685)) (.fork (leaf 132503030833297) (leaf 80823165411331)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 58384687)) (leaf 140204578857083)) (.fork (.fork (leaf 575) (leaf 56515293)) (leaf 53002939))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 469148033815)) (leaf 4571537)) (.fork (leaf 48856629288) (leaf 4456929))))) (.fork (.fork (.fork (.fork (.fork (leaf 65426780774423) (leaf 62127843434569)) (leaf 127008023044231)) (.fork (.fork (leaf 141304224751841) (leaf 4506057)) (leaf 827006209390692394298373619726))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 140202833862863)) (leaf 85214231765019)) (.fork (leaf 76425118900227) (leaf 134702322573365)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 441898509007)) (leaf 4587989)) (.fork (.fork (leaf 57105189) (leaf 49259331630)) (leaf 138005152948451))) (.fork (.fork (.fork (leaf 40132468775) (leaf 4563499)) (leaf 31339772813337)) (.fork (leaf 141302345244833) (leaf 125906229502117))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 26 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(endC h 22 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(incC true 2 4 1 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 27, 43, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [107, 115, 67] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 24 9 (by decide)),(carry (missingC h 22 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 132506789404873)) (leaf 100615985488007)) (.fork (.fork (leaf 70926889525313) (leaf 46734412161093)) (leaf 470758843163))) (.fork (.fork (.fork (leaf 4506095) (leaf 708149458509379421723259224078)) (leaf 43432789811215)) (.fork (.fork (leaf 85218258542619) (leaf 841863304062557166928214392852)) (leaf 4473289)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 66527500738633)) (leaf 645)) (.fork (.fork (leaf 461496689413) (leaf 4374849)) (leaf 99513654550581))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 22541666164743)) (leaf 67624193450011)) (.fork (leaf 1188499817268455153417153937504) (leaf 4456897))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 124808731320451)) (leaf 24740152582149)) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 106115557138605)) (leaf 141304224751809))) (.fork (.fork (.fork (leaf 4506097) (leaf 66526963769429)) (leaf 51944013910)) (.fork (leaf 4342091) (leaf 133)))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 42280214599)) (leaf 139103322218701)) (.fork (.fork (leaf 99515801968661) (leaf 4407695)) (leaf 66526963769417))) (.fork (.fork (.fork (leaf 4571523) (leaf 461630923525)) (leaf 911196409186092209084383756336)) (.fork (leaf 58384761) (leaf 138004481400955))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [29, 45, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 140203907735759)) (leaf 56531679)) (.fork (.fork (leaf 118208171532423) (leaf 4505991)) (leaf 58384669))) (.fork (.fork (.fork (leaf 89618989211651) (leaf 841863304062557166928214507588)) (leaf 16480616639220310139)) (.fork (leaf 127007083520135) (leaf 4440517)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 4424137)) (leaf 46732801122309)) (.fork (.fork (leaf 457201197817) (leaf 1228113899115955198962762645616)) (leaf 140204578398331))) (.fork (.fork (.fork (leaf 96214717030447) (leaf 43435608825863)) (leaf 137996964552795)) (.fork (leaf 1030033819615609698666218127392) (leaf 136904298930389))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 62129722662957)) (leaf 1010224360840251973481320841240)) (.fork (.fork (leaf 51407077454) (leaf 140202699514015)) (leaf 96218744414255))) (.fork (.fork (.fork (leaf 136905775456473) (leaf 4489645)) (leaf 140200686117039)) (.fork (leaf 631) (leaf 136904835899593)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 140204578824415)) (leaf 45501833335)) (.fork (.fork (leaf 14844279480323) (leaf 30239724199943)) (leaf 4522493))) (.fork (.fork (.fork (leaf 139105067229307) (leaf 4538775)) (leaf 140204444672231)) (.fork (leaf 57039645) (leaf 4587991))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩,(monoC true 21 7 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 107] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 17, 65, 81] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 17 35 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 472235418401)) (leaf 57449295)) (.fork (.fork (leaf 141302345490653) (leaf 72018481422339)) (leaf 87421577486363))) (.fork (.fork (.fork (leaf 673) (leaf 990405230067978467210733617168)) (leaf 4530727)) (.fork (leaf 443643552467) (leaf 132505178579089)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 4374817)) (leaf 68725718556749)) (.fork (.fork (leaf 44535388905489) (leaf 34637770743847)) (leaf 127008828055651))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 46574649350)) (leaf 4571547)) (.fork (leaf 70926621089897) (leaf 58384765))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 112706183602245)) (leaf 39033266823171)) (.fork (.fork (leaf 54663675) (leaf 124806046703747)) (leaf 124801348558915))) (.fork (.fork (.fork (leaf 102815008776219) (leaf 45099130993)) (leaf 122608365592731)) (.fork (leaf 123709085556881) (leaf 478410187567)))) (.fork (.fork (.fork (.fork (leaf 132507192058063) (leaf 140200686117023)) (leaf 123710025179351)) (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 85218258296859)) (leaf 138001260044443))) (.fork (.fork (.fork (leaf 129207851573347) (leaf 58219437)) (leaf 132506789159081)) (.fork (leaf 55204413) (leaf 41743278143))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩,(monoC true 26 8 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 33, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(monoC true 14 3 (by decide)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131406606491847) (leaf 1247918824308831417896466317432)) (leaf 72019286728707)) (.fork (.fork (leaf 4424177) (leaf 53332287234073)) (leaf 41877512257))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 53332690001999)) (leaf 114912724066449)) (.fork (leaf 57613155) (leaf 470356140827)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 132506252353741)) (leaf 98)) (.fork (.fork (leaf 57662313) (leaf 16408563441617887363)) (leaf 139103053717709))) (.fork (.fork (.fork (leaf 43756789853) (leaf 130306155323469)) (leaf 4596271)) (.fork (leaf 30238247673863) (leaf 734096635537178628))))) (.fork (.fork (.fork (.fork (.fork (leaf 138005018271867) (leaf 54155709)) (leaf 58186665)) (.fork (.fork (leaf 469013799703) (leaf 99509896421429)) (leaf 85221614641283))) (.fork (.fork (.fork (leaf 4588005) (leaf 1084509830141125496230477217846)) (leaf 96214716899343)) (.fork (leaf 141303956250817) (leaf 57826173)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 67623924949019)) (leaf 4555181)) (.fork (.fork (leaf 911196409186092210184164016208) (leaf 4489665)) (leaf 53746059))) (.fork (.fork (.fork (leaf 55220799) (leaf 577)) (leaf 1084509830362490931463398277174)) (.fork (leaf 665) (leaf 4456911))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [99, 111, 119] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(incC true 26 52 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 27 10 (by decide)),(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(incC true 25 50 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(monoC true 14 4 (by decide)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 440556167885)) (leaf 437603017411)) (.fork (.fork (leaf 18143082831881) (leaf 137996964618331)) (leaf 136903762026697))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 1109252612881106658073752371264)) (leaf 140202833862815)) (.fork (leaf 56187573) (leaf 4358465)))) (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 1084492905179650891422031331382)) (leaf 827006209981051255601953816590)) (.fork (.fork (leaf 70927023349823) (leaf 4571559)) (leaf 4489627))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 119311307448473)) (leaf 99513654485013)) (.fork (leaf 58399683) (leaf 451160662759))))) (.fork (.fork (.fork (.fork (.fork (leaf 713101823203087120943374598160) (leaf 4972590)) (leaf 35736342732817)) (.fork (.fork (leaf 4374801) (leaf 113810124972175)) (leaf 4506089))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 85216110796819)) (leaf 4210999)) (.fork (leaf 4243811) (leaf 114912858316945)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 469416502039)) (leaf 911196408632676376074215096368)) (.fork (.fork (leaf 990414902064898750246514917392) (leaf 11545744547843)) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 4538779) (leaf 445120127705)) (leaf 53332287332425)) (.fork (leaf 4555201) (leaf 4440549))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩,(incC true 4 8 4 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(incC true 13 26 6 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)) (by decide +kernel)),(carry (dblC h 22 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 29, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(incC true 25 50 10 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 10] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 133606166782051)) (leaf 792339658304644129070137081888)) (.fork (.fork (leaf 31339772813353) (leaf 88521357615247)) (leaf 4309293))) (.fork (.fork (.fork (leaf 69827243663423) (leaf 4588003)) (leaf 46843117578)) (.fork (leaf 641) (leaf 53401953)))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 4211043)) (leaf 132505178546321)) (.fork (.fork (leaf 55528894341157) (leaf 99517815234611)) (leaf 14844413698051))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 625)) (leaf 1054795642494563965795006758954)) (.fork (leaf 101716972740661) (leaf 16512158879041937563))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 18143082815497)) (leaf 54303183)) (.fork (.fork (leaf 623) (leaf 138005287166179)) (leaf 55827081))) (.fork (.fork (.fork (leaf 4489723) (leaf 66528037642341)) (leaf 931005867666333555936184696888)) (.fork (leaf 1228113899115946189564484649072) (leaf 44025258081)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 132506789388489)) (leaf 1143928535060736335292688089166)) (.fork (.fork (leaf 4456839) (leaf 585)) (leaf 55777923))) (.fork (.fork (.fork (leaf 49796268086) (leaf 30239724216359)) (leaf 4473301)) (.fork (leaf 70926889525345) (leaf 124801751228515))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 125 109 77 (by decide) true) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16] (by decide)) (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 1 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 747768376060085868192602603558) (leaf 38521659407)) (leaf 1129071441495703231432567619656)) (.fork (.fork (leaf 4440533) (leaf 125908377215173)) (leaf 792339655980340863884071403552))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 1049828770395719859609753681960)) (leaf 53332555767885)) (.fork (leaf 58022805) (leaf 103915459813421)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 13745036271621)) (leaf 4587977)) (.fork (.fork (leaf 141304358985951) (leaf 633)) (leaf 1247920940039705221737177612408))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 72019286745091)) (leaf 129207851311203)) (.fork (leaf 655) (leaf 1228113899115955198964373520496))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 26941189365801)) (leaf 35737416605737)) (.fork (.fork (leaf 72022507954179) (leaf 135804250415303)) (leaf 4506063))) (.fork (.fork (.fork (leaf 4227393) (leaf 62127843434573)) (leaf 123709622509769)) (.fork (leaf 4588027) (leaf 70926889590897)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 53331750363153)) (leaf 67627146567723)) (.fork (.fork (leaf 95115071037453) (leaf 106115288703129)) (leaf 96217938927759))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 96211495673871)) (leaf 671)) (.fork (leaf 4276533) (leaf 87421577519247))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 123] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 140204578791547)) (leaf 134705007239381)) (.fork (.fork (leaf 132503030849709) (leaf 68726792429613)) (leaf 121510062301261))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 911196409186092210183895384112)) (leaf 130304007577645)) (.fork (leaf 136904298930329) (leaf 4571545)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 4555259)) (leaf 98416693764227)) (.fork (.fork (leaf 4530727) (leaf 140200551833759)) (leaf 88521357615255))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 62126769446957)) (leaf 599)) (.fork (leaf 123709085196433) (leaf 1044890913106860332580175134758))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 475188568873)) (leaf 54494462076)) (.fork (.fork (leaf 4227457) (leaf 120406926254107)) (leaf 123705863905425))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 1138976170440675999679115264076)) (leaf 136905372803301)) (.fork (leaf 4538777) (leaf 134702322065461)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 57809787)) (leaf 127008023060679)) (.fork (.fork (leaf 66526426865689) (leaf 4407779)) (leaf 40133315338245))) (.fork (.fork (.fork (leaf 109411004637315) (leaf 4522395)) (leaf 53582199)) (.fork (leaf 72022508199939) (leaf 96218744414351))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 122] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [17, 33, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 54628696190)) (leaf 52883652708)) (.fork (.fork (leaf 57056031) (leaf 64328745918563)) (leaf 106113677910169))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 4473305)) (leaf 1005271996146377638875499642902)) (.fork (.fork (leaf 4407767) (leaf 140204577906811)) (leaf 4440451)))) (.fork (.fork (.fork (.fork (leaf 55384659) (leaf 118210990497927)) (leaf 4456887)) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 47380054034)) (leaf 38655893521))) (.fork (.fork (.fork (leaf 114912723574861) (leaf 57482067)) (leaf 653)) (.fork (leaf 105015642808479) (leaf 466194883345))))) (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 688339999733882083300511727622)) (leaf 55401045)) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 56302275)) (leaf 1064700371882249584611865968782))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 131403384938543)) (leaf 18143619768329)) (.fork (leaf 906244044492249402425136169038) (leaf 124802288148579)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 100615985504407)) (leaf 40669405231)) (.fork (.fork (leaf 464852542219) (leaf 1188490447982663666200514658400)) (leaf 1064700371882245078263190896686))) (.fork (.fork (.fork (leaf 4424153) (leaf 4424089)) (leaf 91819355463811)) (.fork (leaf 4424105) (leaf 95119232573485))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,(carry (missingC h 49 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 67, 91, 107, 11] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 15 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(monoC true 26 10 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide)) (by decide +kernel))⟩,(monoC true 15 4 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(monoC true 20 4 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 51, 63, 39, 119] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 22 44 9 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 1134023806189564056888371396682)) (leaf 132507057627309)) (.fork (.fork (leaf 135805190037703) (leaf 5021876)) (leaf 4301323))) (.fork (.fork (.fork (leaf 4522401) (leaf 4407723)) (leaf 136904835801289)) (.fork (leaf 693292364427837485998026178580) (leaf 70927023825007)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 4407683)) (leaf 464718308107)) (.fork (.fork (leaf 4473239) (leaf 66528305913909)) (leaf 4571563))) (.fork (.fork (.fork (leaf 131404458746027) (leaf 114912724066501)) (leaf 95111044505643)) (.fork (leaf 53959077) (leaf 97318524526737))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 119311039013063)) (leaf 68726792233005)) (.fork (.fork (leaf 4292909) (leaf 66524279119897)) (leaf 476799378221))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 76424849481731)) (leaf 461765157637)) (.fork (leaf 95117218521101) (leaf 16084264681195659291)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 7147429601283)) (leaf 138001394393243)) (.fork (.fork (leaf 55269957) (leaf 53975463)) (leaf 475322802985))) (.fork (.fork (.fork (leaf 4571561) (leaf 136904835915945)) (leaf 53331750412365)) (.fork (leaf 1223161534459014884902752075886) (leaf 26941055115281))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 119] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 29 13 77 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 14 7 (by decide)),(monoC true 7 5 (by decide))⟩,(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 139104933028021)) (leaf 1228113899115955198964373258352)) (.fork (.fork (leaf 44964896879) (leaf 58384737)) (leaf 139104127393965))) (.fork (.fork (.fork (leaf 460020114175) (leaf 133605898084451)) (leaf 1138976170883411369896697167948)) (.fork (leaf 45636067449) (leaf 54729219)))) (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 66524816023605)) (leaf 40134925950981)) (.fork (.fork (leaf 4489679) (leaf 141304224768237)) (leaf 48185458718))) (.fork (.fork (.fork (leaf 56367819) (leaf 14844950634499)) (leaf 131407143362735)) (.fork (leaf 85214097530891) (leaf 4456873))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 911196409186092210184164016176)) (leaf 468879565591)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 140204310323383)) (leaf 106115691372703))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 56154801)) (leaf 822024830477183337389646970892)) (.fork (leaf 448207512287) (leaf 127005875364007)))) (.fork (.fork (.fork (.fork (leaf 4260207) (leaf 4522393)) (leaf 4588031)) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 70926889590881)) (leaf 1010224360840251973481186525208))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 127005338443943)) (leaf 67627280851043)) (.fork (leaf 4506001) (leaf 4555189))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(monoC true 11 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩,(incC true 25 50 6 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(incC true 11 22 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 137997233119339)) (leaf 1044890913106887354177939357734)) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 1064700371882249584611597336622)) (leaf 55433817))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 134702859460661)) (leaf 448073278175)) (.fork (leaf 4588017) (leaf 1228113899115955196763739390064)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 54712833)) (leaf 58384717)) (.fork (.fork (leaf 106113677861009) (leaf 1129071441495734758279226654792)) (leaf 5021748))) (.fork (.fork (.fork (leaf 70925010280529) (leaf 53328528744465)) (leaf 95115071070253)) (.fork (leaf 56908557) (leaf 124802288082979))))) (.fork (.fork (.fork (.fork (.fork (leaf 95119232770093) (leaf 96216999387271)) (leaf 99517413531813)) (.fork (.fork (leaf 105014032031895) (leaf 53332555702301)) (leaf 1183547452611514839356069757022))) (.fork (.fork (.fork (leaf 51809779796) (leaf 55630449)) (leaf 58383297)) (.fork (leaf 4506031) (leaf 1030033819615609698666218192928)))) (.fork (.fork (.fork (.fork (leaf 139105066770555) (leaf 43891023967)) (leaf 107211175518211)) (.fork (.fork (leaf 112713566101581) (leaf 56924943)) (leaf 140202699579551))) (.fork (.fork (.fork (leaf 4538769) (leaf 123708011454617)) (leaf 25839664226311)) (.fork (leaf 101716973658265) (leaf 54319569))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩,(incC true 11 22 5 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩,(endC h 37 true (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [57, 17, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 127, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 33, 65, 97] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 70, 38] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 43354087511)) (leaf 35737953558581)) (.fork (.fork (leaf 56122029) (leaf 55040553)) (leaf 67626341195803))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 466060649233)) (leaf 35737953542169)) (.fork (leaf 15940171481205268579) (leaf 47245819920)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 43433863553039)) (leaf 4506061)) (.fork (.fork (leaf 42686259806) (leaf 137997098901595)) (leaf 132507191861423))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 1267728283084220674327277469824)) (leaf 134705544077493)) (.fork (leaf 100617059360903) (leaf 4424081))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 134702322327605)) (leaf 434515632827)) (.fork (.fork (leaf 56548065) (leaf 141302345474265)) (leaf 812149115899509319876720771140))) (.fork (.fork (.fork (leaf 40133852209159) (leaf 70926621089889)) (leaf 629)) (.fork (leaf 29138736029701) (leaf 54483429)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 1025081454921766890906921844766)) (leaf 35736342749201)) (.fork (.fork (leaf 127008828317795) (leaf 7129)) (leaf 4456919))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 985462537371051437238592258062)) (leaf 96218475782191)) (.fork (leaf 140204713140347) (leaf 1119166712108022117865006071876))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 19 4 (by decide)),(monoC true 13 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) false) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,(incC true 2 4 3 (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 128] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 47782756376)) (leaf 80814775779332)) (.fork (.fork (leaf 42682916941) (leaf 112707257475149)) (leaf 4407803))) (.fork (.fork (.fork (leaf 4538837) (leaf 124807791796355)) (leaf 4407743)) (.fork (leaf 55761537) (leaf 42414448713)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 29139004497941)) (leaf 54876693)) (.fork (.fork (leaf 53795217) (leaf 141303419248833)) (leaf 117110136316053))) (.fork (.fork (.fork (leaf 15976165094388424707) (leaf 42334217674757)) (leaf 250)) (.fork (leaf 583) (leaf 62129856700463))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 460154348287)) (leaf 96217938911367)) (.fork (.fork (leaf 42334217707533) (leaf 69827109511223)) (leaf 136904835915977))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 127007486189767)) (leaf 114912858317001)) (.fork (leaf 68727597867061) (leaf 871577492225609515379708264480)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 16084238292916330507)) (leaf 443509318355)) (.fork (.fork (leaf 4972718) (leaf 103916265447477)) (leaf 4506087))) (.fork (.fork (.fork (leaf 4571585) (leaf 85221748859011)) (leaf 4440493)) (.fork (leaf 747768374289135386171611070478) (leaf 56335047))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩,(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 17 4 (by decide)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨⟨(monoC true 6 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(incC true 19 38 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨⟨(carry (dblC h 22 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 51132995575837)) (leaf 80823433846787)) (.fork (.fork (leaf 96210421899303) (leaf 97318389293101)) (leaf 46440415236))) (.fork (.fork (.fork (leaf 54139323) (leaf 4473337)) (leaf 106114751766673)) (.fork (leaf 124805644050563) (leaf 72022508003331)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 123708011454623)) (leaf 4497955)) (.fork (.fork (leaf 131403384971431) (leaf 455321920243)) (leaf 137997233119291))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 58384671)) (leaf 42336097181701)) (.fork (leaf 136901614297269) (leaf 64328208916533))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 141304358969585)) (leaf 141304358772929)) (.fork (.fork (leaf 58384665) (leaf 4555261)) (leaf 54335955))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 1143928535577249675704961974350)) (leaf 141304224555201)) (.fork (leaf 72020360519683) (leaf 747768376060085868192602603534)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 123709085573325)) (leaf 128106595147973)) (.fork (.fork (leaf 140204578660475) (leaf 136904835899561)) (leaf 123709890961617))) (.fork (.fork (.fork (leaf 4424185) (leaf 140204578889967)) (leaf 871577492225609516479488393296)) (.fork (leaf 593) (leaf 4334095))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 33, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 119] (by decide)) (by decide +kernel)),(incC true 16 32 4 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(endC h 14 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 11 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 17, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 116] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72022508068867) (leaf 4506027)) (leaf 4227373)) (.fork (.fork (leaf 22541129293831) (leaf 128107668906183)) (leaf 35736342700049))) (.fork (.fork (.fork (leaf 42817151055) (leaf 35736342749209)) (leaf 72022507970563)) (.fork (leaf 4522497) (leaf 138004481728683)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 72019286777859)) (leaf 124808194449539)) (.fork (.fork (leaf 1168683104938148213610415063128) (leaf 4260113)) (leaf 18143888220177))) (.fork (.fork (.fork (leaf 53926305) (leaf 141304224686305)) (leaf 103915996749877)) (.fork (leaf 133605897822307) (leaf 54548973))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 136905775440055)) (leaf 62129453998121)) (.fork (.fork (leaf 62125695672361) (leaf 140203907735783)) (leaf 136905641074869))) (.fork (.fork (.fork (leaf 42145980485) (leaf 438945358537)) (leaf 15971660945005240323)) (.fork (leaf 138004481728715) (leaf 39192829977)))) (.fork (.fork (.fork (.fork (leaf 99516876496949) (leaf 1238016210762704572061983604852)) (leaf 69827243532351)) (.fork (.fork (leaf 131403384741935) (leaf 55531042086981)) (leaf 471966950177))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 4407755)) (leaf 123710025162911)) (.fork (leaf 473846227747) (leaf 476665144109))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [9, 33, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)) (by decide +kernel)),(monoC true 10 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) true) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(incC true 27 55 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 55810695)) (leaf 455456154355)) (.fork (.fork (leaf 85216110829595) (leaf 133606435217507)) (leaf 40133315338247))) (.fork (.fork (.fork (leaf 467537224469) (leaf 51132727140421)) (leaf 1084509830362490931464203714614)) (.fork (.fork (leaf 128107132035271) (leaf 4555257)) (leaf 56711925)))) (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 53689057392)) (leaf 53778831)) (.fork (.fork (leaf 106115691372719) (leaf 125909316690019)) (leaf 1168690358751333830316596461656))) (.fork (.fork (.fork (leaf 57285435) (leaf 97318390276241)) (leaf 111610833232003)) (.fork (leaf 132505178595533) (leaf 55530236715013))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 50467438656)) (leaf 4522421)) (.fork (.fork (leaf 16480603444543774819) (leaf 4366867)) (leaf 35737416605713))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 4260143)) (leaf 131407277777123)) (.fork (leaf 120406926319643) (leaf 70922862583841)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 4440541)) (leaf 965653078595662189055595044870)) (.fork (.fork (leaf 64328477483107) (leaf 54499815)) (leaf 141304358969537))) (.fork (.fork (.fork (leaf 4440523) (leaf 673482905652448238364382052364)) (leaf 112707257376845)) (.fork (leaf 130) (leaf 4243757))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩,(incC true 16 32 5 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 116] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 22 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) false) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 4407707)) (leaf 4309265)) (.fork (.fork (leaf 55614063) (leaf 53025075)) (leaf 72018749874179))) (.fork (.fork (.fork (leaf 4506029) (leaf 139105067032699)) (leaf 120407194820635)) (.fork (leaf 66527500738601) (leaf 128108608643239)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 16476112489837125755)) (leaf 4391267)) (.fork (.fork (leaf 4522423) (leaf 4489631)) (leaf 742796666782183246296282071052))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 4555237)) (leaf 4456953)) (.fork (leaf 473577759523) (leaf 89619526868995))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 16404006515675783203)) (leaf 139100905971885)) (.fork (.fork (leaf 4473237) (leaf 53762445)) (leaf 70927023808625))) (.fork (.fork (.fork (leaf 58384681) (leaf 1257824460501553204927940493436)) (leaf 1188499817268446144018875940960)) (.fork (leaf 437334549187) (leaf 55990941)))) (.fork (.fork (.fork (.fork (leaf 137997098901563) (leaf 70927023743041)) (leaf 69823350956063)) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 1030033818471898054197563752480)) (leaf 4235779))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 457335431929)) (leaf 473980461859)) (.fork (leaf 105015105871919) (leaf 950815326183454880137596502112))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 16 6 (by decide)),(monoC true 2 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) true) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) true) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1223161534459014884902751813742) (leaf 22541666230281)) (leaf 106114751783085)) (.fork (.fork (leaf 442301211343) (leaf 97318390292525)) (leaf 14844816416771))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 451026428647)) (leaf 123705863954577)) (.fork (leaf 1143928535577249675705230868558) (leaf 137997098901611)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 1138976170883411369896697168012)) (leaf 99509627953173)) (.fork (.fork (leaf 100617059377319) (leaf 1158785629363652716749034913876)) (leaf 990414902064898750246649135120))) (.fork (.fork (.fork (leaf 54352341) (leaf 4538849)) (leaf 56892171)) (.fork (leaf 16079734143533146123) (leaf 70925010083873))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 467671458581)) (leaf 1064700371365736244199323451438)) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 58039191)) (leaf 5218911))) (.fork (.fork (.fork (leaf 56679153) (leaf 35738356146207)) (leaf 469282267927)) (.fork (leaf 137997098901619) (leaf 37933755179011)))) (.fork (.fork (.fork (.fork (leaf 120409073868827) (leaf 1188499817268455151218130681952)) (leaf 70926620958785)) (.fork (.fork (leaf 58384725) (leaf 4456903)) (leaf 4342113))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 105015105904783)) (leaf 56138415)) (.fork (leaf 57729259741193) (leaf 53188935))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 87, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 7 14 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 22 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 41 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 71] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522485) (leaf 58384719)) (leaf 103915460059181)) (.fork (.fork (leaf 88521357598865) (leaf 141304358904033)) (leaf 1178595087991454503742496538716))) (.fork (.fork (.fork (leaf 455724622579) (leaf 40266702889)) (leaf 4407719)) (.fork (leaf 22541129293829) (leaf 141303956119745)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 137997233135739)) (leaf 4489643)) (.fork (.fork (leaf 40133852274697) (leaf 132507057823917)) (leaf 4473223))) (.fork (.fork (.fork (leaf 67624059232283) (leaf 105014032031887)) (leaf 4555235)) (.fork (leaf 4424129) (leaf 792339658304644129070137147424))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 1143923699357457876775989264462)) (leaf 141304358985975)) (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 4465183)) (leaf 440690401997))) (.fork (.fork (.fork (leaf 55450203) (leaf 66524279136309)) (leaf 70927023743073)) (.fork (leaf 123709622509721) (leaf 18143619719177)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 4489695)) (leaf 4440573)) (.fork (.fork (leaf 112707257344069) (leaf 4276581)) (leaf 4424141))) (.fork (.fork (.fork (leaf 134702591025205) (leaf 141303956119769)) (leaf 5218380)) (.fork (leaf 35738356211759) (leaf 62127843418185))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 3 (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [30, 13, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 54, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel))⟩,(carry (dblC h 37 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 29140078338053)) (leaf 121509793341517)) (.fork (.fork (leaf 136901614280873) (leaf 1247920940039705221737177874552)) (leaf 89620063739907))) (.fork (.fork (.fork (leaf 119310502125765) (leaf 881482221023039860632889884708)) (leaf 439079592649)) (.fork (leaf 44531361882121) (leaf 133606032564323)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 70925010329689)) (leaf 138005018599603)) (.fork (.fork (leaf 113811198697607) (leaf 58384705)) (leaf 56859399))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 107212249784323)) (leaf 4596271)) (.fork (leaf 11545476112387) (leaf 139105066262651))))) (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 4407687)) (leaf 114912724033613)) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 443777786579)) (leaf 123709622067353))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 67627415068771)) (leaf 436126442177)) (.fork (leaf 4325697) (leaf 931005867666333557036501631032)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 4391297)) (leaf 57088803)) (.fork (.fork (leaf 54909465) (leaf 53332287348761)) (leaf 15935667331822084195))) (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 4538831)) (leaf 70926889394241)) (.fork (leaf 55530505150469) (leaf 55417431))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 70, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(monoC true 23 5 (by decide))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 5 (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨⟨(monoC true 12 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 54893079)) (leaf 54532587)) (.fork (.fork (leaf 53565813) (leaf 57219891)) (leaf 4268551))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 85222151577731)) (leaf 4260161)) (.fork (leaf 439213826761) (leaf 130305886822477)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 4292929)) (leaf 137997233119347)) (.fork (.fork (leaf 4587981) (leaf 119311441666201)) (leaf 4424117))) (.fork (.fork (.fork (leaf 55941783) (leaf 767577834835439091427274276902)) (leaf 841863303177095435342177665044)) (.fork (leaf 4522457) (leaf 817101480593356630685620125706))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 138001528610971)) (leaf 4407759)) (.fork (.fork (leaf 53205321) (leaf 57629541)) (leaf 4555191))) (.fork (.fork (.fork (leaf 4374829) (leaf 53286355050)) (leaf 62128917192777)) (.fork (leaf 4407711) (leaf 35738221977645)))) (.fork (.fork (.fork (.fork (leaf 4440491) (leaf 55974555)) (leaf 4538785)) (.fork (.fork (leaf 53008689) (leaf 138003542139035)) (leaf 43085619283))) (.fork (.fork (.fork (leaf 55531042021381) (leaf 827006209981051255601953849414)) (leaf 118209782210711)) (.fork (leaf 85214231748619) (leaf 5014111))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩,(monoC true 10 6 (by decide))⟩,⟨⟨(monoC true 5 2 (by decide)),(monoC true 25 5 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 18 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 3 2 (by decide)),(monoC true 27 8 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 1 (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 2 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 91, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1163737994057486516208356474966) (leaf 99513654517813)) (leaf 69826572574767)) (.fork (.fork (leaf 4587973) (leaf 23641312026627)) (leaf 4522465))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 58384753)) (leaf 136904298930377)) (.fork (leaf 4489725) (leaf 141304224768245)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 132504104607917)) (leaf 132507192058031)) (.fork (.fork (leaf 96214716899367) (leaf 437468783299)) (leaf 1049843277800734667185996234792))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 4440571)) (leaf 990414901474535384244131266576)) (.fork (leaf 67623924883483) (leaf 470624609051))))) (.fork (.fork (.fork (.fork (.fork (leaf 16404059292234702979) (leaf 70926084087873)) (leaf 4538839)) (.fork (.fork (leaf 130303739125805) (leaf 43433863536647)) (leaf 62128917192781))) (.fork (.fork (.fork (leaf 4563499) (leaf 140204444672215)) (leaf 138004616012003)) (.fork (leaf 52212482138) (leaf 85216110813211)))) (.fork (.fork (.fork (.fork (leaf 125909316427875) (leaf 127004935774343)) (leaf 16408510665058967587)) (.fork (.fork (leaf 117111747322053) (leaf 657)) (leaf 54172095))) (.fork (.fork (.fork (leaf 58384741) (leaf 70927023808609)) (leaf 69823350956087)) (.fork (leaf 138003407855771) (leaf 57252663))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 29, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) false) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 8 6 (by decide))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 95115071168557)) (leaf 940910596906454227163330347068)) (.fork (.fork (leaf 67626206978075) (leaf 1208304440598833875863278780520)) (leaf 122606218076311))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 4489711)) (leaf 4522491)) (.fork (leaf 4432411) (leaf 56498907)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 1158785629216065251710269030484)) (leaf 55253571)) (.fork (.fork (leaf 140203907735727) (leaf 124801751212099)) (leaf 467805692693))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 16084304263614980227)) (leaf 4358453)) (.fork (leaf 55073325) (leaf 58384657))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 4571565)) (leaf 136905372803303)) (.fork (.fork (leaf 16516610251866202171) (leaf 464584073995)) (leaf 472369652513))) (.fork (.fork (.fork (leaf 435992208065) (leaf 4489713)) (leaf 55958169)) (.fork (leaf 56482521) (leaf 4587993)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 39058595863)) (leaf 62129454227497)) (.fork (.fork (leaf 141304358969569) (leaf 4456849)) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 112706183635021) (leaf 56875785)) (leaf 1138976170883411369896696709196)) (.fork (leaf 1059748007188411278803332268172) (leaf 141304358985967))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 33, 113] (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(endC h 7 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 29 61 125 (by decide) false) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(monoC true 21 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x34d65118d309a671acc698c7ef08d134be6978b5b059134be3498c3505922d745414d2d99de33dc695c47d17c6200a694cbe517da349e23e8ced100534966928cb719de25bc5f3847c9a4b0ca45df8be512de33c423e4d2394ae34864ea8d1f95960e3268ec4b510ce20e268dc4b509be20e268cc7450c35345e47285aa9a2b276c2d54d13853a16aa688c7ff0b55343e23b85aa9a1b00fc2d54d0b952616aa684c71f0b55341e13085aa9a0b16ac3e281e09a0716ac21c81e09a0316ac03a81e099ff16ac50c81e099fb16ac35281e099f716ac16d81e099f316ac41e81e099ef16ac25c81e099eb16ac07981e099e716ac49381e099e316ac2d881e099df16ac0f281e099db16ac1e581e099d716ac247883899d316ac062883899cf16ac536883899cb16ac37c883899c7184c3504ce184921a8266fc4230d41337603086a099b72adc3504cd990721cec2d54cd790720dec2d54cd5907223442d54cd39072157c2d54cd192e220e2667c22310713336022883899972a6441c4cc98e4e20e2663c3611071331646088389987151c41c4cc18f1220e265fc839077612d265ec839122612d265dc8390b3a12d265cc83903aa12d265bc839140e12d265ac8390d2a12d2659c839059612d2658c839105a12d2657c839095212d2656c83901be12d2655c839150e12d2654c8390e1e12d2653c83906a212d2652c839116212d2651c5ab03f603b2650c5ab07be03b264fc5ab002a03b264ec5ab15de03b264dc839108a0f1a64cc83909760f1a64bc83901ee0f1a64ac83912560f1a649ca450d41324607686d50b55323e07683110b553236076886f0b55322e07684e30b55322619c86a0990f227c3504c858a361a82641c14d0d4132064c386a098ff18243504c7d847a1a8263dc7a30d4131e620b86a098ef015c3504c7587fe1a82639c6a1007a0b62638c6a10e3a0b62637c6a10a7a0b62636c6a102d60b62635c6a10c520b62634c6a104be0b62633c6a10f860b62632c6a1086e0b62631c6a100e60b62630c6a1142e0b6262fc3c7015e20e262ec3c714aa20e262dc3c70dc220e262cc3c7063620e262bc55501d931560c280ec98a726dc0764c518c7e03b2627c27301d931363ee80ec989711440764c49811a03b2623ca2d01d9311635e80ec988712840764c4181da035c4904c3f81da29f44904c3d81da0d1c4904c3b81da149c4904c3981da05544904c3781da26444904c3581da18544904c3381da21241e34c3181da12f41e34c2f81da03e41e34c2d81da24bc1e34c2b87421a82614c3c70b0e03b2613c3c7037203b2612c3c713d603b2611c3c70cea03b2610c5c3078d307e0fe83c6983b0f841e34c1b878e054c0004c19878e263c0004c17878e183c0004c15878e09040004c13878e1e9c0004c11878e106c0004c0f878e01640004c0d878e2ac40004c0b878e1ce40004c09878e0de40004c0789f60782602c12d03c1300e39181e0980321040f04bff83c22c0c2d54bfd83c21e3c2d54bfb83c224642d54bf983c216942d54bf783c207642d54bf583c228342d54bf383c21a6c2d54bf183c20b442d54bef83c220cc2d54bed83c212bc2d54beb83c2039c2d54be983c22a2c2d54be783c21c5c2d54be583c20d5c2d54be383c222dc2d54be188c60b625efc09d05b12f7651e82d897b71b3416c4bd986120b625ebc86505b12f5625a84dd03c12f4e25a811103c12f4625a894f03c12f3e25a85d303c12f3650184b497970b1c25a4bc9905212d25e3c4b50c3220e25e2c24f09692f0e25a87b310712f0625a8abf10712efe25a874310712ef625a89c910712eee25a865510712ee625a828910712ede25a87ed10712ed60f0814f12412ece0f0898912412ec60f0860b12412ebe0f0823f12412eb657082d8975724841cf81e09753248447a81e0974f24842c281e0974b24840db81e09747063416c4ba1937a0b625cfc64705b12e7613d82d897371f8c16c4b9988ba0b625cbca3905b12e5636482d897270c0416c4b9190ba0b625c7c2d900ee1a825c6c2d914361a825c5c6a705b12e2616c82dd0d412e1e16c883f0d412e1616c85b30d412e0e16c81e70d412e0616c85a30d412dfe16c80e30d412df624482d896f716444904b79924211840764b779242026c0764b7592420c140764b73924221840764b71924213640764b6f924204340764b6d924225340764b6b924217440764b699242081c0764b6792420fbc0764b659242008c0764b6392422b540764b6192421d7c0764b5f92420e4c0764b5d924223a40764b5b924215e40764b59924205640004b579242264c0004b559242185c0004b5385b20d8c3504b5182f20b625a7c9ab05b12d3613582d896971f4416c4b49888a0b625a3c001143e24825a2c0010d5a24825a1c00105ca24825a0c45500012cfe0488000967b28c40004b3b8d82000259cc01900012cde5668000966b1d5c0004b33871e0002598c8e300012cbe00084f3078d2cb60008125078d2cae0008963078d2ca600085e9078d2c9e00083fd078d2c96000803b078d2c8e0008a91078d2c86000871b078d2c7e000835b078d2c7600088bb078d2c6e000853b078d2c660008169078d2c5e000899d078d2c560008627078d2c4e000825d078d2c4600087c1078d2c3e0008435078d2c360008071078d2c2e0008a15078d) (q (ReplayFast.packedGroup 6 0x23bc4a987eb157222a44ff8bb717822f9c5fc835f19e611f433184f115d229bc20a8d430b2e1c1c212865109c21d9c403813705c232ac6598d25880608844dc81069b23364467c8d0310062fc41af4d9192de2fbc5fc880319f60d7a734ce690eea13c45df8bef1b220c741fd8d250652198c67b8e649cd325bc65b8cf119f239a472d880317c62fb47334e698eea13c414c8663063a0fec6924e6788fa0ca468f831d07f5399672d88029b0f089c05d88ef12a61fac55c8a7f0b2e361c4b78bb7178234ec1d984a3084a19442708767100e04dc1708e63995632cc6a64d87844e02ec47789530fd62ae453f8597195e32e46c38caf194e2eec6a64d8785c204dc403876709c2194421284a30766361c2674e6185320c741fd8491082a1814537896f15d233c472fc4f10cc611f272ec227017623bc4a987eb157229fc2cb86411afa133c1d984a3084a19442708767100e04dc1708bbb1a85396e56587549a3f347c0d04d219a4202c272cc8f91ab9355e0608d569ab725ec6ad4d31851634c272bc0a51491395636c83129ca721c42724e51822a2552727c5dd042539361fa802c9c972b7c3b64e49873a23ca723c583036939164f486709c870aa44054e41890a02fa71fca610ddd38f619688909c77142409d4e398812012271bca9d0e5538d61b288c49c67152c0bd4e31935a18d2717c26d0fa938b622480849c5703f449b4e298b7a07e2713c3db00213896576877a9c470eac47f4e2193ea1a0a70fc2b9103934d62c58d349c3b06fc69a4e1b93e234d270cc67b1a69385e1588d349c2b204c69a4e138e8a1f2a708cd3508ce1a82649cc931a69383e2ec8d349c1b083c69a4e0b87e634d2704c0291a69381e56e8d349c0b1da469a4e03873634d2700c8f11a6937fe2c08d349bfb06c469a4dfb85ce34d2699cd35109634ca6fccd35098234ca6fbcd3501f634ca6facd35126634ca6f9cd350b7634ca6f8cd3503ee34ca6f7cd3507b234ca6f6cd35001e34ca6f5cd3515d634ca6f4cd350ef234ca6f3cd35075234ca6f2cd350ff21a826f1cd3508e61a826f0c7450101377e3558d349bbb1d1429083c69bb71e6c6994dd980a234ca6ebcaa31a6537563988d329ba70dac6994dd19a6600bc16c4bad975a34ca6e7cd330ede0b626e6ca631a65372e3788d329b93224c6994dc78a1634ca6e2c13d1a65370e4bb8d329b8317e46994dbf845a34ca6dec40b1a6536ee69a877d1a6536e669a83ad1a6536de4808d329b6b34cc2c68d349b6734cc3428d349b6334cc40f8d349b5f34d424b8d329b5b34cc0678d349b5734cc53a8d349b5334cc5568d349b4f34cc15682d89b4b34cc40782d896fb2df46994da39a660b1469a4da1894a34ca6cfc0db1a6536765408d329b371c246994d99869634ca6cbc8ab1a6536565de8d389b271bb42bf85d70fd60a144a9817311de2634240807c9a8f25cc444880705c21d9c5dd84e11a8e10943284d919a3e2b2c14c875503422f9c5f78d269b1f34d41f989150da636360068d7787821582691cd231a3e2b2c01c85e7063a0ca414c81a10eaa34a26c4cd5d1aae162447c8a67018217f454f8d2e9b17348c65e8cb9196632ac6c587070b2e35f465e8cb3195618142488d891a3e2b2c6918cbd19660a640d08d770eaa0d7c69484a306520ecc2f384cf056a05246c34d89863a00e41fd82b5065205246c44d8b92de2edc5df8bf908060884194835f0bce128c15a83b31306233435f4d89977235362018d4d0441361e2ab82209afb25046598d7c9b0b0aa44058c97193625226c1cd1f1596068418e83fb092218146c08597115229fc4ff835f1b0633ec3cf880314de1d54574866309e1360e1018cb504ea08826c0ccb51aff25046bec9b9044135ee5898b1b16422c943da4d7997be074c4874d779a3e2b2c5f88be9053206843aa8d269aeb355c5b78b6b16c635d45b58b631ad20b226baca83186a0b243498771018135ce5338d718bfa2a7a6b7cd1912722b045b98b6f00ce10ac4ca852d1506214420689b1089535b633b82c89ad72cfc12b4d699aae0e8c060880d0ee217f43498a9f186e359e1378d609acb19043028491177200e41fd82b50652052465885570441358e4fa8683059935865138d6116162c344ca852d011213226b0cd19127203fc4288089132a2c542964d379a3e2b2c14c81a10eaa34b26afcd571abe16240608d3716b60b2269bc6f50b12299c2fe80c111f234da6afcd570b1203045af82c89abb1bd46abc22f1ab723241378a271ab2356c5868b151aad356e6ad82ef0fae23241b3826f15060224608852c9ab703fc26489391a322c2c4ca8c09181614b454186b906ce1f5a6accb0f162e355e5608d559a3226546a9c8511271354618e83fb0921353e6918227017623bc4a987eb157229fc2cb8d47084a19442708767100e04dc1708cb3197a088419485e7056a32ac0a484031a9b155c42b4d479a3e2b2c6918d4709460c741d98299034234ec3aa81491a5a0ad42f383289a97094c4234d4996262c6c59387b503a1351e38385971a8600e415a81490c0a34ec24883b307f6128c6a2c32919fe0d7a6a1c9410c8226e442b8d389a831a4c5ad82c89a7f2c4c58d8ac11a322654033893910a234f6225852c9a77061c26786bf0aae34e62018ca5044134de3498d2f186e2a7c296826f0111) (ReplayFast.packedGroup 6 0x112c53787670f3e1f7c4a08d95181e306c74d826f153e17f44068033149e35526cac2e11b2a00cc40685fd1ab62a7c13786391ac230345608b1103a20c5432d856900d605841a984ab0b421e3449887cf135217c405d82a511de254c3f589c5157222a44ff890b0406041c047827500aa0cd406383a712c221f43fd88e10a720d6438c8a8f03be3aac65282209d5f163c0f14ee191020d02755cac11b4a100c1108eab1dc23abc5c68b9517462e6c4268af9110e0ee4698849f1bc6381476e85f71d7a337c584849b12fe104c029837502c602e403e8dd5110a35e2757cac1169236945d58ba517162e3c5ef8bd70bee221c69882eb093e3aba770cac1169236945d58ba5108e2e7c7708b8b15922e3c5eb888718fa127c7438dc91b8a36f477280b9077207b41e186fd041221ec19f807d0a020c940994e87908e2e7c5d38ba50c3a352c71385511cae010c45a83851d0e2a92755cac10e163aac5608da5181a2eac5d28b79192632147718ead1dbe307443982eb1a6217dc5a78bdf18562e2c5cb8b911db6221c1dc869f19be378c74a4edf990a2b046d28bab174a3b7c7598ac1159232146d28bab174a3b7c76a8b911b4a2eac5d28b3117153b561dc8de3123a2c2424d800d1daa2e5c5988b8a9dab321474e88869d670bac69885f7169e3acc5c5800d1722126c1dc8b091bc6237c48e4ee3990a2b046d28b2917562ea45d38ba5109a2be46988ac910e617dc5a78bdf079e2e2c759878b001a07cc19f849b13f2213c0c48b0911323b8c14381ed1daa330c24f8887173a3b641dc4ed588ae318c6348ed51c9a331c48784c71b62375471180b902fa278c14883b89dab3b545ce88870e2a3afa771ca3304ee330c24f8c63110e2e7476a4eab908e3b8463d8ac910e6211c6d28bab17522e9c5d28edf1d562e2c5a98b371dc600341e9849b057a2c2430f8ee50c3a36dc6a58e271bb6375472b879702e602e402187a506aa235a771cba7174a3a7448a81d7110e389c1de8ee308593abe4438c87066e1bf41dc807d1dba058c7578ea71d7d3ba61e0897e9dcf14540a24ee59b7237141dc8de312393b8e42f80429d572e845cc888707720a846f18eab1da93b866d28bab174a0bac57c8d31172617dc5a78bdf17153a766158e9c9dbf2e3c5ef8bd7110e30ac38a85ff1cfe075a76ece4d1b4a06b415089e300fa221c05c878717ae37544874edb972e2e4444382a107713b666f181dc9dab07741dc4d958fbe2fcc5ba8875149e196c03581610956168449887cf0be202ec47789530fd62ae44548d8313fe0744101810704ea36526aac1d116222c646aa4ed796ea2db47698e5d06be3b5c11380bb11de254c3f58ab9115227fc5fd8b751da639741af8d0312de2fdc67f832917d633cc23e8bf319f6200c72d866309e22ba4537879f040609d476384250ca213843b38807026e2d84164867702822dc420689b11a7e3b541704ed7987a2a0a76accb304413b4e7678491047218146c34ecf97ee2fcc5f5877509e23b3c5fd8bf317d63b4c7304ecf865233bc67b8ece9da7396c1fd8803063a33b468f847c9adb2d845718d6c9da333d467e8ecf88fa200c72d86629d9b24c42d084ab02c201ac32d83151d832db45b48b611d813b2e5fe843e9d8f1c1c2cb89410fbe1e7c5378ae909e23b1c4018e5b1cc2198c320847d099e33cc1d984a306bd3b2649e8b8505e93b1e6768cfb08fa0d7c68f84a3063a0ecc1fd84cf092218143204ec59bca32b465583b70f0a0cfc53b88a30bd637746118c2718e93b0e25f878d03d93b061648d699aae35a43b88a83186a1a4a75fc053110d3af61dc86610b513aee6ae8a829d6730ac642891503ae0acc29a8eb29d7330242964eb78bfa20341644eb590e619846158de507321c5475481dc9d6720ac064807c9ce739cc5844eb19c820b7c4c68ddf02e13abe1dc8de31c0a06b416a4ead9c0a381c1dc8a7110553aae61587151d530f2474c81d69d4f3a3c4bf4ea593f22042751c3cd02be265a6acce0b123934f658e8d3d1ab13a866e782f110be10b2697c3a30e5a10342fe8a67101a1dc46974e899c6231ec0a38e889d3f198448e4e9d8e2a075a74dcc0f182a358274ac3c31d2a1e4a74cc9f903e53a5e61583551d2239fc5044e95867e29dc49185eb0b5a31d2749cc2b0a2e0d547488e7f05993a466158ce3098a0d5444b4e8f87822c22746c5f71a620bac63d8c2b193232545048e7f12f93a2e4408a689d1306544864e87828a145430f4e858f163a0e1f4846e9d0327e41e64e7f94d2220457f4e7d8b1e16e273dc715112d39e64268d309cef220410e4e758e0a39ce1e0800c9ce30f4c28a80069cdf2c24736c3c115e935ce5ad8b5d0d262a0c3b88d729cd7299c2fe4bc182360e8c6ab880d0b121dc42fe84eb0d2607445b28c0d150635846aeca9f04dd36262f08d8912b206ec6ae4d899b1207441378d91981a304c6b04d459a8a364441c8247096936466c885ab0a4a07826c8c4b50d9e07826a2cd451b2212d418581e09b2316ac45381e09a8b20e430884b49b0f361c6a28e69092208e46c38d911cb6089c05d88ef12a61fac55c88a913fe2f044b78ca7195e32e4681835f17d239846bf85970e0e109432884e10ece201c09b82e1177634926a2cd45196e340c1948bf506bd35164b78bbf17f235125e0c2270176))) (q (q (ReplayFast.packedGroup 6 0x3eee27085970ca21c1c2124fb981fe132449c899516163462696cbb9176e3dbe7308d7f9aa239927accc1b196a35ec7ac82e1076604dc403876709c2194421287070946165c1af8d7f1ede340a694cd291a593ede3ed84269f6b17c41344fb38c423ec656387f29af335e432d4faf9c6e2aca7d6cc171506304c6068d6104de2a7c2fe89310b4212ac0b0806b139a2d8408d8fac9e2f11f440188e11e2d3eb61d1880d05913eae2c48d5705913ea65ec83ed020535c66498e31121934966598cab177a3492693cc19182a303c4988ecd0b4207442558b1116322c7c59181611a3226542968a8300d624e432d885110ea112c4d8840d1ada050272dcc931c62051c5004d1f97e62fac14c8d1f1cb6349a767c6051d9e12426c1ccbb17f625bc65f8bf706522fcc5f58b751b0611f46768cf306be200c53f8e5b0b2e39846c04d73987e30f461d83a31a5e35cc4d882c91a7a20346b88a829a5733ec67982991a3e396c6954fa799d21e2a7d2c51507a53e8e03286dd04ed3e86739891c9a6317dc6984f9f896237c45074f9d9ca2337c15f809715493e6e7288cdf057e28dc5524f999bc624747398d629ceb3e2c73a8d629d330f3474c8d629e0f390464d8c951dca2b0c783821c9f2f38a42194d39976e34e25e7c539179d3e564d488469f270a643714f91835a237c5084f8f899e3cf465782209f1b324c348815b12193e2e64a8c9704893e2670884c519c6259a7c3c33f15fa33027c2c197149d351e1af8eeb0496064c18680270cda351a759ce31192624341fc85989cc70f0448d4d479112351c73182e09a8f0d7c775824b03260c34013866d12e6351c4038d8b1d6535466768cf719f211f46a883289e032c4c5868f009f07109c3ed834e9f030b7c7ba8ab31e0a234a751cc79032a3d6a7a6c9f31c62324c5558ea31e993dfe25585329efb38c46498565012e0afc2cc8aa51ef73b9c0034f799aee2bd27b9c0250d522aca795cbb91a7535966b28f2a9e9738c4649855b098a3d2a763cec717c6398267fcc7f186a30dc0ca8f5b076e2bd419f849b11462c246ee86611ab134c61758d309e8706b47a14d039a0625bc67f86051ee61242778c4ab1de20ee27aece2d1eb93dde1f480bc9ee733ec7b94f759bbe26343694f7399422f8c5f28f7190060ca472d8f0387f60a6418e4ca19e0632827b7cbb71a993db627884750cc623846954f6b930222845204f618f3e09d2680ccfd1ec234027b4c7eb02253d9e6a185969ecb0afc3214f639282165a768ced109e139e62fb8e789ec30c744018e5b05313d1e67a8f471a013ac670c8eb09eb7324c7ad4f5f99aa33643214f5d918622327adce310c06243279fcc95192e1ea279dc06d1e753b1e6968491082a18145378ec712de3cfc1944ee18d523b827acccb5099e3cf41104f579c822c127aacae9018d3d4e2c781ea9e7731dc6f1868b0baa3cec0294f519afa165a7a7c65110d6099277ecefd12dd3d3655589f30acd3d2e2b38ea39d461a427a4c0b908fa347c3714f4788fa347c18e4ee19c2e1d947704f458fa637ea7a1c32500b53d066c085969e7f2ba467c84f11006238423a4d2d8ae60a6418e877507f613c419484750cc623846964f2b899e34dc3208403194e32a47954e698a2631cc0a14d239a4619fa69dce691a753bae77582c29a6f34dc35f4f3d9cd2155a6c3ce691b0d3cee75382d49e7332b465a8d249e473c8c4b04e639cd22ee47314f3794de2ba41944f279e4e2aca79ac2e11e6717c43e74d019a0234147954f319c22338c70e89671d620c7c797c3c10bd93cb64698bd58a2a000a5e7cbcf17aa2e2a795c32912de3ca61fd8efc9e4f12747578a109d7f109475f4d4d9cd232b465a8d4c9e4b23bc2404f23900623843fd4f2181a23c7e0af83c89e3b38fc6194f1b8986195c1154f1987821c12781cbed177e33cc67d8d0308fa200c781896e9e2f1fec537896111f934a62b984750cc623846944f1589e211d433188e11a4d3c4e554827504413c4615e86e49dc337947704f019c721eba730ce61065233bc76386051e0211f2787c815110d3c3618a87709e1705cc03e8563054a13843b34ca199fe32841944f098ac61382783c8810f713b7e3b38ede9e0b0af453c4f039cb61814780c663092213c43ba4eff8f3e1f7a77ec4910c093bee2518eb29df338444b34d599bc6356277bc3e906053bd60b08ef380d6196a778c1611ddf01ac4e64eed94fe2ae2775caf305f234de0c38e699cd20ad4691c0391a4634dc18e4ebf8ca204dc2708ed58ece201a759c767084a3a5632884e09dd33ba43824edb9afe242c0214edf854a01f2690c3fb1a4202e2756c9f911313b8e2c7873c9dcb2a5c69987209d0f20bc4594d79895605840354ce987d20622650ccf31a0611f46a8c96f1a3e35443024c339866326c6508ce903d13af608389fe9dbb1fcc0708621158d3aae42b85969cd308e40a48e6909213b8603f8ab31dc21f326aaccd507c5357e72884cc9b13020c1ea8699151209543a5846d0bc236246af8b11163213246cacac113293b1e65b8d4512dd3b5e5b486931dae18cc25f83bf105e22cc217819717f62fdc5f98beb16ea2dc45b08c3f193a327c6518cf319f633fc68182c90a5a11f4401832912de355c33b86b91cb63b1c3b881410cc6109420684f10ca226c457484e11a7e) (ReplayFast.packedGroup 6 0x35d64908ad901d932866508d7512421d8c0764d7583c219242d54ca18b561eb40764d879926381c76b4d439ca20db27c4cea51bf23e2268ece3b14be269410c86789d4b384428b8e211872306c65c8c15193232546718e9106aa30ac2628e97055e3a9436e85b516fe1a8c2d64f1182e627144a94f8997fa326464a8e911f123c442454ecd8a2a197268dce3100d20a3430e4e7f9cfe39a26b2cddf1ac935b66b68d1b1d9a347400081ab078d3b3641c805f078d35b668e8d6d10722ad41e34d6d9a3600042bd83c69d8321d460d8c0f1d8235b418a8ecc9cbb38b44464ed399121c546158d629f5738b42834e9f9bc638ac74f4d6999be25f2736ce6d12353f6e1e088089a5737741f488a29f731e2c57f83e91102248c2f58c75184e2dfc2d64d959c76047258acc270b593ae635c82ef09923ae458a8b0d1b293ae675c8fb89f0b20bc459842f1f093cae013830d03263bae1258eeb01b20ecc795831d1a56133c7ed86409f673ecc6b481f5141603843108ac70fe613ac7d54d6983ea282c0708621158e1fcc08d8d6903a130f661e8ed31cb9347e61e8d1f063a3cac6bec3b3094530f66928c3d16ea0d7a75fcc3d1a4b1b7c0cb842f116620bc1df84bf0c66349475f8d7d1a86361c5fd8beb1941350e5de8d429d7f165c3838ebe9a4b35f459382e11afa361c695831d0dbe065c21788b3105e0efc25f8633044e02ec47789530fd62ae44548d2513fd2c8e5918caf06e235d4229822096470dc4591808f1e6617246ba84531a712c8e591873512dd2c8e5178d749b0f2dd41af8d7d16ea1b7c0cb842f116620bc1df84bf0c66361c59180a91a922ef45e18d4e9afb2c8c05486df032e10bc459882f077e12fc3198f5903a13bee39f8d3b814236262eb8ef58afe1bb458dcb1b08863ecc77a4b2391b21eec38982cf16020b8c0bb8b231b1234ec1d98efb12e536266c48d7d17f225cc403876709c2194421287070b2e2fec6a34b239b1235f47edcbf906bd36266be8bfb1a0535d61f28f338d1e3ccc0ab873f0142175c2bf86ed1dea303458d844303ea282c0708621158e1fcc08d8d749e67055c39f80a10bae15fc3768b1b088607d450580e10c422b1c3f98c3f06be055c39f80a10bae15fc37680470f9e3ccc6c4832b035e082c521852906fd362654d8d889deb3bd458d844303ea282c0708621158e1fcc2758faa9deb011c3e78ef51d9b050458c81d09637011c3e784071e653f667ec87cf0be2306458d82e09fb33f646058ecc9fb33f6460b81d09e673ccc6a48b1315823b32799cd2705c134a63ba8d2909e13eae5b08faa96572cac7998fda9657305459582e09fb73f6c6048ecc9fb7304c7ed81d096332c644d8840d16452c6658c844b163e3f6c2964d6996323f6c6b44d5d96462c646ae8a2696332c645888d1896332c645888d949a33354c68c4b2396463f645414fdb96322c440334fd996322c4458f842a96432c940a0848707460c546a44b25964a2c6e5898b1b164210aa595cb131636019a69dcbbb1a753f5e7eb8d5d16562c347ea4fd7963a34fc5414fd5958235827deccbb17f625ba693cc1b1a4d34fe69f8fbd01da26fc1e34fbd9f7a248447580ec9f7b00044f083c69a7f34fc7de80010cd20f1a7dec921072e03b269fc0ed031e0f1a592cb21164a3ef469f4d4996422c946a44fd39c9a0cf445088689e5339541694d3d9d3609bc60c8c150e5a2a7c4d88d3d1505349665c8bfb12de32f45e18d251e520ca27e8cdd705fa15b25face4d147d3b5e71886909cf7326464a8e7a9acb390464d8c9502a2386445f4f8f90e619847d04f2b899e34dc7958f8f1e7a34e46b2896e987b30f45b68ed715053e867158de31c423e8448a4fad981a304c6b0826f182e2a0c54f8c5b1dea3eb428783b91ab220aa5fccbf917ea2fc45f48f6e9a9b369455d8a590f8e2e945d58b8a9acf38b44d74d419cae1f9a6abcd57059139666128c270c85351e1af8eeb0496064c18680270cda351c444896f19720b825e0ce25050535ce6e781171726094a61fc11b0746121c0a08c3f1ae630345608b1103a230fc61e8c3b09d62f0472c8d409ae735cc6b34ed798762da476b8d81842e1a4a7ddc98514e21ed27accc1b1af60b847ac813717d22fc44038fbb1b0234b46a64fbb9f761d9a7d9cc0d03ea282c76080e11f66046a619cc5b18b2082470685a89c7f38fc4948c329df73bec4034fcf9856337c644871503ae0db47e6cead03e534065f38be517c63402697c7e91bde29026b4c3a31ad2121c2968141089634bc4d84bd997b21d744b685c49f97389c0264d7d92e635f44038bbb0ece350c7dd4fc9976a2ebc5ed859b0aa53f1e54f86389ad32c3458e8ac116be2d9c6b482c89f8b29643e38b8a9f7b3ef44d84d4b9302230c2324ef5926216846b684ab1dea21d26c1cc1b1af60b846068b6d174a2e9c6c18ec11572046c3f587f312a62b1c4778621017603842f88a0b0f9e07d47d682690772211c6e28d4a9f871fac4a94f3996fa095a767cc1b1af60b846068b751d823b3c1af811b1e721fcc4ff8ac70692188439f80e10142282c2eb81f50afe110c37684069f8308ec19b87b49a4334841944fbf9c56356273dccdf1cf53ef62068a829d4b31d444b8ea509e935f632084cf076603641258193061a009c33689731112201c17087671afa)) (q (ReplayFast.packedGroup 6 0x373c71887b6a257373c7188068a253373c718842ca24f373c7188252a24b373c718861ca247393c66a8016a24330bc71185029f2f316c7cb511f98b638a43de511d9c62324c2cc511b9c62324c50051199c5e323421451179c62324c0e74d559c9e355288ace4f19aa0ec264fce49193e19ca889ce1f184a272a888cde31c56247276cce2b1db1443e6f18e2b142144367158de305a9442e7158de305a9328e7158de30b513a766448e211d3938e664c8e391946208a6f0cda30782099c6f04f0180ce14b44ca872d20a13ef66d186311bc130ce7158c831865384e7198c951c253b3e6508ecf1f792f4e5e98bb51e0134665608995144e346258fcbc702be269c58f4f7f978e22043e68b1ea0a72f1c0ba8b1e9ddf2be41dc90531ddd3bce57c90531de53ec657c8f7f1f613a1e1dc8e87085e15a2786c1d11e1a1a4a7c2cf8503a144260e883150745441e0e884eb0b1144160f68931122d440e164882b0cee143a6adc2c9105620346ad5101859219dc0a04f5586523d544434b238652221c59183a70df53c0e7818328a1ff0ca41d383349afb100c0218857121534de201835f1a6e35f27d9c403008634dc3c14eab9d56100a75ecebd080534ee1af85451a7629fc0314f6986be133c6be4eed9dda0d7a77dcefb06920d7a6c4cd89050a05ca784c1731dd63c2277ac2651ed23bd2795c2e100fa3cac4f381369f6b0b844238fb51f653b561708ed5026d43f6349811b0ee1360601986929a4b34946c050fb88fa02e4331887c9e473c8c23e4f939f2602e287cc7b10a893c9603e8f2516353d864b78f610441348e4b788871a46181277fceff12dd43de4b78055011d43d64dc82209e7b3cf411050f38086133c3c150f1808625044854b8b8fb618b45c54db78c460f746db4d0782be22f46834cc182be16dc6604f4582be3d1263ac15f09ea31d2877c15f160d43b60af866ea1d714543758132a1d314540f88cc0a1cf14540938c74965314545128b289bbb14544108ddca1cb145408250e38a2a1932870c51506e5437e28a848aa1bb0f041e88cc0a1b70f0435b8b28a1b30f0414050d78782240a86ac3c10545434e06e816f1715434606e8a84a19f037444a50cd81ba0932865ca470b7e36da864ca4713422e2a863ca470e1943162da887f18e9310e2da85951885430e2da81c51bb943062da8a8c9a930fa400d8d48a17f0fa43158d06a17b0fa42808132a0570fa41b7902aa1770fa44138c42a1730fa44278b28a16f0fa42b850b587d20802859c3e901e942c61f489faa15f0fa43b050ad87d214aa855c3e90a6d42a61f48ac4978b1b9c4568bc4a14f1b9c22050a58dce1532851c62f069a2f12850c62f002636da84fc82b05560cba84ec82b090e143a84dc82b14ce356a7e3ca830e1610340bf4eb995061c2c7e38eb8a13322044cf8d06a12f22040058cc09bf722045108dfaa12b22042f58c74a12722041608c42a12322043818ddca11f2204463508d9102071a845c8810e493b2e3ca8ecaa113129c5e2508786b236da842c2631715420e21d8b8aa10314e45c54fdd93363f725d6c625175941fe2698d48a0fb05b4683507b86ba341a83cc53f1a0d41de4968cc0a0eb1abc6fd5073888e37ea838c96518e941be553902aa0db0734621506b8d1a310a834c9fd1885419e0438b28a0cb0bb459450638d123772830c8fd14dd417e10189fea0bb23bc05d505b897e0efa82cc9310b41415e08d83a2a0ab121c0a05053905e0d4a827c54f209d41464d8904f889634627b7cbf317f62fdc5f58f6ea09b38844528705067e126c413800d0b3e145c6214e759c6e39d279dce2b1e753d2e7258f4a9d2f388474b4e939c423a4a783ce4b1e0d3dce71b8f729ed738947b54e8d9c423a32770ce37178e33847704fd19caa3f427cecc7d1f393ea67288fa897b339445ec4f759c4a3dd2825ce45093141267288aa4a08f39443ce50459ca21cca821ce510825410672583849c7738ec18b503f9c7613b281ece3b10ed40ee71d895aa073391415d50379c4e1dca81ace210b3d40ce7108a08a063388434b502f9c422452816ce4d0da140ae5bb88ca9c87390c00f50299c5a25d2813ce2d0be9409672a856c9c8339042a050239caa20d2810ce41117d407e7208170a03b392c3a4501b9c96235a80cce25013d405e7258566a02b392c56150139c6e1072808ce371565403e71b8244a01b38dc02d500b9c4a1b4a594cb29098d402662f80caa00f38b40be50059caa1a72801ce5501d140067138ae69fff389c1d24ffd9c8a1a1a7fdce2506453fe672582109fef392c2ed4ff59caa1d3a7f9cdbb11f53fc671d848c9fdf39440814fed9ca217127f5ce5713153fa6725876a9fcf392c0154fe59c6e192a7f1ce5110a53f865e3890e9fbf38844e34fdd96ee24126a9ce3b13dd2c7e6f2807e9a8f38dc3d44d4f9ca2014a5e1ce2103ad35265ff8ad09a37373c68d4ed799263b5a6b9ce311ae5396e6428e5a975b2eb41214f399c563ce27adce071eb53cfe71b8f3e9f1738dc7c54f8d9c623e326acce2b1ab13b967208ee49f3f39547cf4d399c4a34ba6f0cc2d1bc13b2e6e88eca9e6739044928db50b5d3b267288ec89d13324c7444fbf99023efa751ce071d4535d66b682509e8f34047a34d3f9a7e10aa650cca11aea16ac21080ec9aeb35d40f0827f0b55) (ReplayFast.packedGroup 6 0x3f9c37f8d2d1e7a3aaa8fccf51196632ac8fc51fda0b647ee61e8632a3f3173c1c88d2d1e7a3aaa8f2cb6716ca306460791e51cf22d347ef889d167641428fbcb6716ca306460786fd0c0e4142827cc191d36303c7e3cfc7161e2c5c58e904ea3eb26648f651f396d23602736cc791c12257c3638f291cda47128f8c16323d947be79e8eaa9fe332cc8b651e7a0ba2d9c5b28bfb19723bf469488371832303c8f38b4d169239e482881390ad6058c7a78d2316820ba43d58ff0a3db3c147c551e797f632e477e8d290f7e15ac0b18f4f23ce348a8f5cd8923d32dd477651e78a0a2e8c7ef51e596ce2d9460c8c0f23c22d248f1c7a120a147865ca81391fbd45ce8ed8cb3195645ca8efd1db196643d487851dda3b6475465e8bf71e2a3cda8edcb751df52c568628b7f19b216d43518b14a3b32fac5f98bf722c1475e0648d74a3ab417c5fd8cb319723d828e9c2971945474661b8c35212146963208f63177646928e7cca51d55473656080671a7e430a8e5c6ff0b9e3b2a8e4cae5200d471e36e902ea38b159488e51c393a6328a8e0c3f7224d34de3208bf9176e3cf46528d36a37f30f47ca51bd9a22345c8204ef9987630e485f4f1399e633d483451bb98ea07ca8dccc7d0d16353a6bfc8e7040a35fa8dbcf251f863afc77651b59e1a355a78ec5c113320b7c8078ee511063c726aed1551aba2d846c9d1071aad3c2e19e915c9dd73bac0f787871e152c6e6c98b1aa35f1ca40cf8e0b18ee46bc1c191b4a32b2cac79a8b711f6a46548c28fd91d7635847ea91551aba3afc8db91b920b235e48ca8d5d22aa2d845b4863b235a2cac5b891851fb23aec7ea8d611d7e46ec7138ba71dba34c482c85491e261524698846b0aa22dd477d8f6f151e3c548d48eed1f860cdc37e8ef11e4a31dc3308e0b1ab20f0c5ea90b911a60c947b58ef89e27449c6dc8dbd1b8a44147788383033e31dc8da91aea3773c346ab51b996ea2e9c5b48b6120b235e48948a8f1e2a46a477691b9174e44a41a78a8f02ba2fec5fb8bc516ea3bec82f8bf717e62fac8dd8caf19e233e465b90ff1e2546ee78a8b751df6417c5fd8bf317d646ec6588cef19ee3c5c7b051bb97f62dd477d905f21ee2eac5a48da51b9e2e2c5eb8d3108d63f0c5fb8b6120b235e48848f371eaa3d8463e8ac9066e227437e8ef11ab63c942a48d59064a45da8dccf0d1aad46de8838b611aad46d66ac8de723670f0c8d8cf771cb946be63b86611c1644447968bc0a35b44246ad51aba2ee356287fcf2321fd46a67b78bfb17ee3d8c87a8caf234f32c46b3512f97f62fdc6538ca91acf3cdc77f50a59f863bd40978f24a14f429c8528ba9174e2da48038d6700f244ba8d2ceab194a43d28d1cf111e493be687a90f0a2ef42e41e15195a32a2a3c8cd5195a0b235e443a8ae31b9e2e9c89391291b7236b46e48dbd1b8e389c265844d0aa2465476e910517562fac5f98bf716ea3dbc77d9199197e45ac8b48f3710da3c548408b8f1d6e440c6c088c322ba0cf48bb8d391cca0df472f82791c2a131477c51a19302228463b8e0b22223abc5ea853111a640546288f6aa33f1e8444e87b4a33b3a3c838519b96c22fdc5ba8f1523323bec65f8f3722d1466682c8d79232f21d45718eb722022c648844d4b97b642028bbc33d157a048417f91771eee270c0ed8d4b1a663ca278acbf317d63c528cad057089a3ada680ccfd19ea34048b78f46a32730e45ae8b652323360475b518f99fa33d47b6518d98ee462e706910ca31331ec7068e9ea30f41545718d8116b644028c2cb0f162e460e5608f00a3032d6c7864efb9d7e3bea8bfc96d228145f66ed9140a2f7029c819517996da3f1a8bbcc5f18b604847d54f6d8ae63db28baccb5195a45ce5dc9171a1ea3af28b7ce5f17da39928b6cf3d21e545566068fd722aa2c3c58b8f00a2d743c465a90f4a2d3417c5fd8cb519763d827fccbaf17623fe43cb8ff6a2cf2ed45d78bdb0aa5459669e9155212d458e78791619e0630466088e66a2bf30b46178bc0a2bb3e4c7a48c1199da39928aacc1722a93ae675c8c110e161cb40bf4c11981630446b0515b994e33847dc51598f1600348558d771f2e230c5e0515789d215248178d8d1781455675d8d90a2a738148885151a22239bc6b8514fa2123ada78ac5731e294536615874d1ac53e0671b898d1f013c9e71b8de31e4d363e6408e251b1d3e666408e2b1f313cee7288f3a9e9b321c7258f4c99ff38ac7028cfe9d6b38847158eb4a0a3019c296899515061034828504f80ce14b44ca870b0096413a6a5ce251c02352a8a5cdcf1c620fdc30e4f7d9ca231f47be4f439c6e3d0a7f0cda70c462bdc7f04ef997fa057c52d8ef8a293336428a883b1629451e66c83e912462c528a2cbfd110213dc77c500999d6220440c9008a287336444080ef162945066d381df1fc144fe5fe81291df144f65fe80b31df144ee5fe86e51df13fce67280371fe544e66758681201144de66c84b7162934be11b8e250a9234ba7e8cdcd1fa13e6e45a8c7d1f353f263fb8b4f1f913aa66408e2b1c1a30ac6f18e210a6a254475482d49f23378c7158f909e632ff435a8f309ca730bc711813499cf339c729819ca26b38d464b81a8a2672f4472783429ad72df47158d6a9d432e847188ea0a263391c64e8636a25f388c5ab8842a25b)))) (q (q (q (ReplayFast.packedGroup 6 0x464c5fd905d1f86340c6208c391e8e36047a88b6b1dd9340e82e8fc3242e47f490e8ea117ee464c65e8d3d1836465c8ee8a8f15c64404827905d1f862e7c75b8e4517f6325c65c8c951ea2340c77e8d8b084a3a546bf910323e23fc48fc912b1b9237146908e871a5a36046228c4b21f2377c90d8d64a1f33c442e689d91dbe43e44a88d8523fe404a8f3c22716ea18cc82d8f6f24533d445cf8d3d1836465c8ee8a8f15c6476c8ea8cbd16da2dc45d38beb17e647648109125225236e46e48dc51b8e457474391031302477c42f8f0f0412320c736920d236d3f7680c8b3d9a66400a913c89d0f4235d26a8cb6716ca3064607823b066e41425fccbf91a063bb28ffcf05013134b65cf91ff1a5947c64c091f09aff2fec6818d8b084a3a5465e8cb91dfa3c0c5cf91dd151e371c15b88171a3644ac76f8e871cca35fc6a88d230042320c2ea8d211c1a48328f8cbfb1a06362c2128e95192e306460a8c951b0241a45b28b671e0a39b476f8999201d464e6b68c1b23fa3e126cbd05d1dda3f0a90ecb611d422fdc90e8d97044e18cc7b78f511ada306c82d8f8520d6413c5718d271f2a2dd465e91db23aa3cdc8ee87bf1a7a3adc91591df1dee30e48c791931b022d9c8f891031c0e39b48db922718f2488e6988ef3169a4782913d1dd123e1efc72291db23aa489c5a4833723c23a1c9118e78a44f2d9c48f87bf1c8a476c8ea8c19181e489c8288b3d04763a1c9068e4d0baa3c3c5d18fdf17122d347f68d5f1cf234c444781a51fb939b630386fd1ae93bde6b68c1b044e18cc82d8f8515c62dd475f8e451a7a2fac5f99021188a312c3019103021228d456780951dee47ac8db8d3b22ba361470c80990d9639b48f6506b95c62d848804d97a0ba3f0c90b905d23ba349c8df8d9716c23a848278d6d18362fec5fb8f511e8e47f47c28d031b16109474a8cb91dfa41747228d3d1d6e48ac7f8906b1dbe48a46b68c1b23fa3e145fd8d031b16109464b8c19182a32548348d811e0a479c807522b9a7a3064607889b13e636045c28b6516ce478e44e91e2a45335b460d91fd1f0a2b8c6c584251f86391469e8cbd193632546228c4b0c06440c0848acf012a3c4487c8d211b0a386404c86cb23da39dc7728e6d8d6a32f465c90990c7a39b46985227968a30646078b6504524142835cd6d183647f47c28ae31b16109469e8cbd1832305451a85cd0d8a440c7888d210c063594797906aa44b1a2c81f4d979ada306c5fd8bf71ea23d1c8fe8f8515c6340c6c5842519723bf47e18e45197a326c64a905522022d6c6c08c49188a312c301889b213e3fc46cb8109159e02547f38f1121f234846988d851c12386463c8e6d0fca1b2c7a98e77213244746868ee4a44748344a88e4d0baa3c3c5d18bdb24433fb490fc57707da252c8ae520d992e32549009012a40b1eac7f751f19d42413c72291db23aa38948f28a3520022e8c8db812323e23c3a904ccf319f63db290ecd3d18362d848cb521b9c16391427c8ee320313a867b78d6d1a7a306c7508f511ada34f460d921b193a487490d8c9d1a4e35b469e8c1b188a08dc625814723fa3e1457192091ea2485a904cfc320ba089c7ca920916ea45cc7a88e451b8e042451a8acf012a47ac8db8d3b1b0a0264365845f1e0a39dc87791dd197a476c8ea8f37151e481490685cf0722457290ecb751dda3f0c82e82270c66416c7c290209d43477c28b91fd1f0a40828c7ccfd19ea463a5bdcd9716a22eb2908cbe11d953dc64c28a711ae940865b08b69232148169028c9b192a38641f890211bde48348ed91d5197a395c42f83911e523c3c4af8f70a41b2e9c896521ba436089c82e8fc31ea2485a6daccfb19e6463e8e58f02a43732f48ec8d6d183618cc82d8f85197a476c8ea91731e6e3d447228d3d1832326c60a8c951d7e2dd490d814705662e1408491eb1dca13e4621918f1ada306c82d8f851b6a2da46c0521b9d7e35b460d863320b63e1465e91db23aa45cc79b8d271a7a3e5490d8c3919ea33f48c78a8f241a484465e91db23aa45cc79b920d151e3d447228c9b192a2dec07891eb1dca25a486f920f1cf230ac37f8e7b1cbe3c3c7508e64a42336049088eb6a43735b460d905b1f0a2b8c7a88d3d2436311411b8c4b1dee482290dcebf1ea22dd47228c971832326c60a8c9520d242ec78284011dca47ac2e691b70a6a403a8e5d1cb1ccd486669e8e6b1ada306c90a521796ea328477652159e1a2d6c8cb52139e923e4c8e5cbe31cc92e165719103213a301e5ad8d809b6b391469e8c9b1932325484e8eb7021228d46cb91eb236e3b944b490df1fce14d47344fe796a229cc5d65211a42244a48968b83172636bc5d68a731cf148469068a8f242248345098a8f16a229cc5d68fe71b6a36bc603912b1cca2e148e58e5ea42339e45c98117225639946d88daf1cbe03345d68b891d953a862738ea0a41f2e4c4ab912896f748345098a8f1fce1ac45bd8e65225244b472f8b851b623b2a906c5cf0722482e7328e5ea4132d848814ef796ea3afc7228c9b192a042456791eb1a763b946c28ef70801481e64c8c9519be225a902cc97192a404a901c6fd0c0e4142900cf21221547fe54787bf173e30646078b6516ce47844ab8139169244a4828888f167a3f72696d1f91ea2284c5478e79196632ac89484e716f6) (ReplayFast.packedGroup 6 0x3f0c82e82270c662e9c5f58bf3224a37246de915d1d86491c19e88c317653e268818dc7174e44925d9c8d31a714a2e5f48bf125162fc45f48baf176620c46448c3b24d63fc47c48e5f1cca143473d85c123d628147998e452036491c30f528b946e26ec9055275992e325493a52899af23b02739ce7322214a1e7ef8b4524d6464c5718d3d200239b4942d10324ee49ba941cd3d18362d848cb5281a326408469e52499af236e46de8dc524923b0a93fce0b24353cee64e8eed1e7530165d08bdb1cae49ac7f891db196632ac547891f225644a47f78fed1b623724602915d1f26399487a8ecb1a263af424a813123d649bc93ec4191e0d49ee29a9200a4f3217c5d08a8f174e44a293bcc97192a266493ac8a1201d49ce8ed8cb31956096407291e924de1eac91c9170a4e33cb46ac526f96ea46da936d21b1d0d304678183910b9e3042935cf6f1ea1472e781818b012e472a934cf030d8e19148e552679a7a2d8475b52659a7a306c5b09196a4c7242481f52619a6231e464c8c9519be25f492fc2af10223d4c756911b10b24122750cf4f1e4935a66988c7d19be1c546b48e8d10220bec750525d9c16362a92dccdd24b338548a25257a0560eda92ac88b1fbd494e37f8be115a6374c76552519f4a41e277bcc7b0dba1434819901b1cfa14c28ffcc99192a47fc7344e7b985622d473d8ef72081493e0208e1d22792eb65a88baca49b3e5c651524b9186320469c8d8d1ac5492674382971f31491e7d28ed2a48b3ab47cd52439ce2446a920c831191248fe4508e74a44b322491280a7033239f48195235a46a3c0a91ec4c520f548ee4a8920ca4732f5c0988d5ea46f31e476b523588b6156c8e5522796ca2d9c9135233a3ea187c80b52318a62143480d4b3d967a402a917cee91a8548b6782900ea3ff3bdc80b4d859c0a3b5a90dc5d5242f22849064ff196c23fc28b9cbfb1972217c8b18d2322e543e629a8bc29aff3afc8f44ff19fe2464c69e8d7f21f2349c0a39020a453025c0c5837524253d1e2568c851c0a3d1a87ccd3d17ee3dbc87c91df23ba2a3c7f8919315c648a469e91dd151e3adc7f8919315c62da46c082372206371c90b8d3d1836465c5fb8f6f21f2477c26b8cbd23b6475479b83910b9e457472b8ff123263adc5b48d8123fa2b8c11b91031b8e311c72891dd151e38845d3912517323a1c1048fcea42f2e9c8965229a45208dc8818dc722c62e9c8965229a326408469e5163a3b6475465e839110be173c8b150f99a7a3fc48c9851720413fe6884909ca3d347a477a4d7f9ede3d42912cc971932029c9124e859d0a40fa6b4cc2b1932325438a8d689fe32d847f84b57831642627f8d19315c634f48f8904f1fe22d5c3018d7f22052d5e69e91932041340e75089ce9aff2db45b891e29fe33fc473c8d7f23e2413c5ca919315c634f46938d0316ae47745478ff91afe311c6258c3b1fe226045ba8f6f23be1d445288cbd23b647548ee8a8f1c7a39e45ca8d31192e32647768ef5207a273c7568ba723b244a487c8f0e9ff3440c6e38ba722492d5e8c990211a7943e672b868b18fa337c8244d039afe349c7f88e7923e2413c5ca8d0323262b8c8ed91d51a7a32f487c8bf71e6e3dbc8ee87bf04b62d5c8ee8a13151e47f468191931302477c7fc8b6d16e22e9c5f58bf3245244947368dc9242e46da5abd1031b8e3fec5a18b5723c543e68c990211a793fc65b08ff0975b367c40d8bac9fe335fc8c98ae31a7a47c48278ff121f234f47f891dd151e35fc7b791f1209e464c5718b9f243627448ef89812206371c5d39124a4372e7c69e8cbd23b647545fb8f3723ba284c16b8a8f04b61efc7b791fd18762d348f88d0323262b8c7ef8b4516763fec881898123be3fe47768b6d174e48a47368d75224a2c6c5998b351b6234b287ccd270c06440c5b68b7123c534b628e8f569ff72e7c6e3900116af2d5c5aa8ffaa3f3382c6418f469fe3464c8108d3ca42f1c048ae4d279a4e3e54113905d242e3f0a8f8d19315c644026bfcf6f1ea1362e0b18f478baa48069008f3e98833c846a350019fbe2d148f1cc19181e478a8c7c18b1a85483e5b28b671cd9340e5b08d029e77391c2e08bad1b3e3622915d19320d53a8675690489a07464c57191011a0634f47508d2724563dbc7a89216a4573f0c82e82271f2a051c8104ea196ea3afc7b78f511a7a4774547919315c63a84776922b23be27040d991b71e763a840d98fc320ba089c319905b23262b8c8808d031a7a3adc60d91971c7a391411b8f8b1b0212749078e7d1cf23bcc61585e318f6463c77a4f3ba206371c5d3912ca31f029c5e1522ba3262b8c8808d031a7a145c8104ef79d161ee2681cbf71a7a306c7508d03209e465c75b8e3d1c8a476c8ea8d27197a3cdc8c98f6f1ea23bdc7b78f5120ba485c7e14ef7844e3afc5ba86331f2a3bb482d8ef72326413c75089d12456477a77bcef7209e464c9154ef7a3be237452887511dee46dc77a8c39231e36047878f3b23da048c8004f3b99be34c47038d511e763a1a681d19315c644048c98ae31d4234f48278b9f23ba2a3c7b78d03174e44948948dc70366440c4c091de9a07464c8108d3ca3cf0814905521d9916324464c8c9512fa31d44084ea196c23a845fb919315c6487465e91db23aa3cdc7229101209e479c69e8eb717ee)) (q (ReplayFast.packedGroup 6 0x4a046438ee71e0a350c94385d517363a1a6b4cb6716ca301c736904e9e0f301c82792811fe2464c69e8b611d6e36048f08b53169a4982603d19320aa301c8f852899e0a001a6d5cdad1b564202940cbf716c24a0293fc3331a854a0665e91db23aa3cdc93592811a4e39e45c98d3123262b8c69e8c1b192e32648cb91011ede47748ec8a8f24fe477c9448c3b23fa3c1c65e91db23aa3cdc8ee8a8f250239e49358f6f23b249fc8ef8d2717263fc46b48ba722513c1e8278f071c7a1d4446e8a511e1e49bc8f48c7d19be1964345903f139e3ab48dc90490baa395c8b18e869e0f47f45b691dd123e2a3c3df8f07250234c463e926b1a4e39e45c98b71174e44947368db91b8a48ec9374f07a4d6349c9408e79172634c48ed91d51e1e45cc89481a513ba3c1a8b1cdc5225535a673c8e571ad2458a91dcd8b1d0d3c1e7f78b891fbd49fe69e8c1b232e35e48ee8a8f23262b8c88092811a623fc48ed91d524fe3c1c8fe8b6d1a7a306c8cb91dd151e464c571910124d6349c9408e79172634c45b88ba717d62fcc89291e31cda36e46e48dc5220649bc8ae8e87067a31dc91d4f07a09e491461583551e0e3c3a940cbf723ba4a049358d2724f22d847c4928124d63fc48c98ae323b6475469e8c1b197a465c88091d91e1e3a5c61d91fd1de630f471e89d10bc6413c91291e8987b31f48fe8b6d23262b8c8808a8f0f7e4a0465e91db23aa3cdc7f88c3d23262b8c8808d3d1836465c9358d27169a2e7c7ef9001168a2cec736910324ba35d261ed04f18561c5436e903303e63ab438a8c2b18fa337c69e8c1b232e49ac6938ff1174e2fac5f98c3d1a0618cc5cc8e871e5e49248964e979a7a464c810522598564892797ce5709ae350c104915c9f132d849358d2717262a3c9408cbd23b6475479b919315c644048ec8f0f23fa3e2471e89d11a06413a7c4d26b197a476c8ea8f3725022a3c9448b6d23fa30ec8c98ae32202349c5c987bf23f2413c681919315c644043df926b1a4e2e4c9448c3b23fa2db48fc8715209d340e66f8c891a7a306c8cb926b1a4e3fc45d38beb17e644a48928e5709ae37148ae8e870412492e7698fcd1a8547e68c98ae3220234f460d919724d62d347ef9001168a222c2f98e6d220647a46ba926f066e01b48fc8e86a51334f48c99020a50347749408e3d197a476c8ea8f3725122f6c0cd8ec11ede477c5b08d7923262b8c880904f2496464c8108d3c9f173dc48815265a2063dc4743524ba4d6349c5d08a8f1b9e2e9c5d58c3d224a18cc6d6924b16a6420293fd193204234f2944d28125124a0465e91db23aa3cdc93f8f6f23b2477c7878b6124c949fe69e8c1b16c2465a944cec11ede477c5b091db23aa32f48ec8f0f23262b8c69e91012512337c5478e3d24d6349c64b8c99173e0a5408f926f24fe30ec8f491fd027e3bcc7c58c7d0cb21a2c895903d1cae340a93fd19315c6440469e8eb71b0247f45b28b671de635448f18c7d1d0e49fc5c25289a09e4a2481052659af249ac6938b9305ae2a3c8c98ae31a7a4404932904f1f12464c8108d3ca4cb49ac6938b93151e0a5493791fd1f162e9c8924f8ba3262b8c69e8db91b8a371c74391031906486a940d1dd250232f48ed91d51e6e49ac6938ff11972326464a8a8f1f1649947b791df1e5e30ec61c8ec1245647f47798e970f7e2e845ed8dcf169a3f7c5a28b3b16da35d46d28bab21013a5e8278355185631ec36e90331d2e2bfc73e90990a6214347838b6316a23cec82082ff18093cbe8c990211a7949966bc92649e0f492c61e8632a49749ac7608d2717423fc48c98ae31a7a492c5d391032517371c8924f8ba5023e2c5b0926b197a476c8ea8f3725163c1c7b7922b151e349c5d0919315c634f4797904f245e30ac9358c3b1742247c9398ec109662a3c7f8924b0c66089c82e8fc31dda2ec45da8be917e235bc8fe883702ce2e848ed8cb319563a4c6408e871b8a49b2749cc2b187649ac7f88c97193232547498d631cbe1e2c0068e651d063c64286927724de34748f48a4d207935be6b78fc9169e49bc8b388a100123b948f5522fa206371c5d391249f173dbc8ef4ee58b823b92936cd6b1ff713fc8b8524ba3fa2e845d38beb17e644a4892810b1b7a37148ae8ec31d0e0cf49254f2fa4d64a2c61d922b0f7e349c5d08c9719322d347ef8e1f111647a446d813f207a0a4c78c8b6d250d3c1e6bc92649dcb0d5461c8c3b197a32e464d8c99192a3b9478389691e5e143486f8e9120f94a2e8c990211a794a068ee928125163fec9448f6f23bd3fee945926b245647f4547825b0f7e349c8c98ae323b6475469e8c1b197a413c5b08b4d173e3f7c8cb8b4516763bcc7b791d923be3c3c45a8cdf18fa3fec8fe8b9f24d62db45d38e6d1aea449493783371b7249b27fdd1031b8e0adc7fd8817225649bc7228e871cae3e2c2ea922ea51347f47f891db23aa32f48ec8f0f248a3bcc760524599120d546158cbd1972326464a86dd1d2e40cc3c581f3248a3be292ec33724de4974743528ba50232f48ed91d51e6e4a2c9448f6f23be47647878b6124d6349c5c982d7151e464c5718f891a794a2e9358d2717264a0461d922b0f7e325c64c904f16c22d347ef8f6f1c3e222c8ef91e911b604fc81e82931e322db49434f899f1230ac61d926b1fe24904937928b1dda) (ReplayFast.packedGroup 6 0x47ee8fd8ec2a4bf49ac8f8928123b6475465e925f167638f482789d10ea229446988d7f1f3a30ec61c81950cb22d5c8ec8f0e9f3b464c8108d3c96af4a0463c8ff1197a325c65c8c990d1640fc0cc87f5139e3d4c756911b1f3a2d5a8f8cb6123e12cee59d87bf23b92cee9408b3b1a6231e493591e52456413c73c8b9523fa497c65e91db23aa3cdc8c98ae31a7a2d8494191dd23b22db45b8891f168a49bc91d8f0f200249ac5b68b4524de477448f8b71250231e45ca91fd23262b8c69e8b89169235d43d0823b22063a1c70392211d4540067ef90010be6222c2ba91031aea35fc70383370ad63a1c9008e4d12a2487c764523ba4d648ac8278e7925062db45a2926f16e22e548fe9281197a32e464c8c9519be48ec0b18b5324c225f40c580971df21bda59dcb3b0f7e477259dd1dd23ca48ac8278b4d197a476c8ea91d91d822db45b88b3b24d630ec915904f169a47f49408ff1197a32e46438cdf23fe48ac736904ea3ff49bc0b191ff2456413c5ca8b6123f147fe779819524762e6c8ff8e870316025c7028ef925112cee7878ba317b63f7c59d8d751b4a2eac8f65289876e35c291dd281190e413c8c98ae31a7a2d847ef90011676440c6ba8e07066e48ea8f6cba5210147968c990211a792d165ca8b45168639b25a5cc871c0a17545a58ed6980f058c2ea8d42a443001c5ea910b1c9a2544910525fa4be49ac6038c3b2456413c61c91e51c7a4a047f891db23aa32f465c8c99192a47b494091db23aa32f40cd92891f1147b66988c79032a47b46988e3d19323254003878521be3b9c76692631cd147b688d92351556116c2ad8f0f1df241e41c486f724de39a452591eca4bf3dbc8ef4c07980e3dbc8ef4c07a3ba49ac603904f23ca38f48c991db23aa34f465e8c99192a497c90c925f180e413c8f291db23aa32f40cd91d91e1d486673c8d3116ea4764787838924de0c3c90c8b5d16b62d7c79d8d811cd2030c78c91e324ee427290cd1fd24324a0463c8c0723262b8c69e8eb71b02489c6a891031d0e381c93b849d1d5e3d4c6ac83e71d65497e8f292811556497a944d23515563c3a8f2d1e525024a24698819518f230ec915904f18723fc465e8cb916c23dbc5b68b7123be4a1424e83411ea6446c22d9162a50b49ac8c98ae3250a34f28b1c55b21314a268ee91e52512458c3df922b209e2d3494091db23aa32f465c8f4d246a2aac22d855b1e1e3be45d18b61114a2db494351639ede477a8f2d1e52502458c6988c791cf23c1c8ee926b180e413c5ca92812326476c8ea8d3d183632f43df891f24f22d8491a8aab1d6e465c7878d8123fa47dc8f08d5124de2e2474389991fda381493351e59ede477a933ce4d2401458e783916323ba49ac603904f2502464c57191db23aa34f465e87bf123e49e491a8aab24323c3c8fe8ba317b6499c5b08fed1b02354472691e5241e488c743910324de31e490b51639ede477a90bce05242d3c1e9408ff11932325472b8f072456413c8b18e3d1f1234c463c81952236001c3c290df1dce3b3473492631ede477a8b1d16323b9498e71e8c3918764a0493591db23aa32f465c84c521323e7493191e9015647647875263992e326432c92629f1338f461d926b169a066c14a811f24de47a47c48c39187632f48ed91d51e6e4a047f88c97193204fc7b6813f187230ec9408ff123b6475465e8bad23b23c3c6438d6916c249f27b6cd291e1e321c66f8d691dae446c6f88c5311aa40f47b68e83227d3e267b791dea27f131489f4d6999be32f465c80070f0a3d4c77385312092410441284c5213149f65b88b6d23fa4a047f8919315c634f476b8d871c0a440c7b88e86975b49ac7f88d3d18362dd48cb8f3b175a49f48f55163a4d63c1c915904f1cae4a047f8919315c634f48b18f071cae4a247a68f6f23bd458e6988b6118f2065488d8f6f16da2dc400391df1e0a4a1673691e325093d36935922b209e2d343df92811fe2464c57191db23aa34f465e8f4d24d630ec915904f169a1efc8fe92811fe2464c5718d3d19be3b045b68b711cda49bc8ff8b6123f240048b18ef32206001c7514f4da3b22db45b88f0f17462d8480092871cda440c24e926f1c0e3d4c771911716f7313c7b551ff990e47f45ca8b9b1de63a1c0ca85d522362d2e7bd8d42a5134a2445a8f6f23bd4a26944926b2456413c5a687bf23b6475465e899924de47645b68f0f17462d12944cf6f23bd2d167ef8b451cd93c1e8ee8f071c7a49ac603904f1cae3fc48c991db23aa34f465e925f16ea3dbc8ec91df1e1e066c1c4926f2512360475b8b5d16be2d2c79d91ff1142478c5c25289a50234c463c8ff123262b8c69e8b5b244e4a24881525f9c7a49ac603904f2502464c69e8b691b023dbc8ef8b751d6e2d2c79d925f03fe0a545bd926f213a381c4508f4ca4bf337c9408c871fe2326464a8e791a62497c7345261a5023fc49308e789e0f3c1c72b927923b93c1e7b791dea4f332f48ed91d524f249ac603904f25023fc48c98ae31a7a1efc90c91fd23b23c3c5d18b611d6e360491191e5241e31e4881926f2513361c9449276a4f347748c98d3d24f249ac603904f116a1efc7838e79169a47f490c9281190e3fc48c98ae31a7a2d945ad8d6924de458c0038ed71b0e38148818e871736479293ccd8116c23ada8b1ccdf116a))) (q (q (ReplayFast.packedGroup 6 0x1c046d0912f210d39fe628901c9d0b29447ef4f3b931a218c0878f3b1c7225f47348ce3226130ce63b8d5917aa234c1e18f7719d21e4c70583831cba3d7c6f48de719d6406484b8a3b021e33847bf51b39c163dbc5fb8bf317d62dd477d9199247a316c62f8cbf22d245ac6de8dc923b23cdc42f910522ba3c3c4618383236630ca91ecf6f174e46648cd916b151e15448924d83974a2ea46d28da1210d3f4e61c8ee31aee3f4c2988ce31b053f4e61c88d31dc635dc87385311c22360e80e850d20f9488663b8e0b1bc62e945d58b6d16e23f6459592711ac246148cc919b18ba3eb4840879317aa2e3c46990951be6402a938cc770a9219849388d38a23f27b4853501da0360cc480e4b8996c249ac8bc8c2b1a621b7463d8ebf164a3cd45ba8efb20b235e458c8e7917d62fcc5fb9263046e2e241aa9033223e00340f98fb521b23ab45c99221195a316c65d8cb5197e45548b491ed23b2466c79b8a8f1b06395c77b833d1fa64574085923ca44308dc69886dd185631ec1aa9033001a35dc57f8b191f122dd482c91d1158234bc8ff88a11de2124c8db4b89a4d645e46158d310dba31ec5928f35046e2e249108e79172638c411b8d310dba31ec5ba8efb20b22e9c7b78e8518b645548b58eb72336415c54791ed1de2360c6e28e7e9d0b08dc6ab8d3120b22dc458c8fd91656466488391851faa35848ff84931de148867da8ea3000e3e948174b89a4d645e45c482371aae30ac69886dd18f63afc5928f3516ea3bb482c8b191cf246dc58d85350e0240cc88f8aff001a3ed47478dcf172648845ba8efb20b2316c8aa8d591d09488688391d1158236946d08ba717522fdc5fd922123c62fec5fb8ba9174e2b046d08da51cf22e4c6e78b751df62ddc8658797224e057429790a11bb62f128f1d12502ba14bc8508ddb178935f6878864121ea32946be4f3b99ae334c67891310bfd2d6e19290b8a433069c732523d9e1e337c6a14ef78dba30ac63d8355206639f42988c391dee48f480b5263a20645548d64f899aae415c8838eb722a947b67058fa0a51344948fcc797224d47fe63d8e0b1f1d49868788f6f234f469c65790f4a34f3dbc5fd8bf7234e43d2865cba91f9644bc8658510a44331ec6dc8dc51d3e3bc2897d0f11ede19045f98beb1bae376c8ae912f1af9388e3cb8fca971330ac69886dd18f63afc9358b251e6a2dd47768efb16e23f645958e79171208dc61586dd18f63cd482c85352066447c57f800d1f6a35dc7478d2f1a72474471188c318b645547df8eb720ae3b7477891051b8a2e9c5d4919b13da1c648034b89a36e2e2471e87150e9a3bd48008d61230a466465f91692336476448f8f0f0f562e5c91c8ece971308dc69886dd18f63cd45ba8efb20b239e4819911f15fe00347da8d771d1e2e4c69791d118b645547df8e84a30b461475d5001846e34bc6c6902e9d0b3adc82b8ef11b8a2e9c7b7919b22d62a3c6c18e7f8f2e4492935cb61220145e65b08b251e6a2dc475c8fd91656466460691791ac13ae68c28eb89fe31aec8275193a32634f45b48d8116c23ada8edc7850f26381c8ee891f1ede49447138d871cae3fb472691db22163a1a940c701241947963bb9250a50717549004f7198e6410a5a0cb411fc94996442925f97be4502928cbf723262b8c69e91fd24a2497c7608b6d16e22d84932525fa4be3dc4615928323ca30e461d9281190a324c7f88c1b197a32e46f18e0524d6358a7b8d251250647948fe925f25023fc48c98ae31a7a3b045b68b7116c2440c7a38f711d0d3d1e36e8c851c0a3a247389030a3b7476c6598cab1ff549ae57f81f31f723a046718f8d213149469288e5125064794940925f190a49ac7f88cb3181e32ac7038c2b223e3d1c7f8928124be47949418c2b223e49447288e7f17b647f4642926b192e32643fb8f6f23ba3b048b8891f1de62cec5cb8d7f1abe29347278e8520653d1e9378e751ac61c043c5800d03e642ac78c90d91d023cfc6b8902d0ca63e5c7cc5251a3fa4a0492f8cbd23b64754935919315c634f48ec8ec116da2dc47878b6124a2440c7a38d3d16c2464c571925122062dc45b691d69e8f49bc7a38f711d0d494692f8c2b23b6475465e91d91e1e4a0c8f28c3918764a046428ff119723e746b1818b012e494288fcc850dba3a8c73890329cff4a0c8f28c3918764a0492f8c851fe232f46598cb9181e34c40ca86dd18563a348198c6919c61e2c57f81f31f4a42648558ce91d0239fc72d8e051bfa344488f8642a477439c8a4cb7f22912d166f38e5ca507497c8ed926b196632ac71e9283168a39e45cb874d0a6a35fc93787ab1ede477448f923921ea3af25a2d25f24d62d1429a926e968b464c5718d3d16da2dc45a291d716c2440a5a2d26b24be4a0c8ee891f23ca3b047288e3d23fa4a046428ff118561d346bf8b3b1de61b7475180071f4a40ba941d25f23b6475465e871523b23c3a64ecbdf22f939fe0038c2b1a6239e49408c851fe232f465c8c99192a3e346b88c8d09a241e48198c9d1cfd479669e919320412d5e4508c2b1ce93e766428e991b0d45c68ed8cb3195604c48b84b3ba3b6475465e8f6f23b23c3c5ed8b970f562cec6af51d78296475a59dd1db196632ac09891709d872e5c8ed8cb31956395c39b845b0ab63fb4909896d22e13f368188fcd2089) (ReplayFast.packedGroup 6 0x2fdc5f98beb1f6e33c465b8f23164548966e78b4f1b4a2f6c42f8fc50a5e44a261ecf911db5416e113863320b63e148cc8ae31e6a44045924ce58f263a3c5ea90a119ca41f274bcb131e6a466289fd0951c7f2dfc89b501f846e152463d806508d6382c8ff86611d3e319c1e18ce92056345c3214d018f16456c7c34ec79c023b1a673ce071f1948b6469856b24592f968508afea2df2f948b74ec78e522f02694cd2917ca3b1a6b4cc21146534166828cf51ad2339c6804e4195fe39dc3c590b31c8238fc80f4d69882a1dd46b48efca4fb38148864d69977e351479b4b89971241747308fc29ef73dec8244bad9b7e2eb27bdcf7b22392eb64f68f389edb333c81451e999be127c6a74f439ec23bfc7a14ce797ce2fbc90550b78202022c8c851959b0228a475b521798b23174708914b99c642525dccbb91af947e61fb91f92295370633091109ef315247518f791a713aee5ba8ca11dd946168c28b1d1d7547267bb90270632488e8578f772172409c667913498bf19848a94f43994a3af27b9cf731e864592933c2250bf640aa92bc89b24ae3aca730cb7519423bb25c4c2270c66416c5c48ae310ea35e482c8f351af62c9c7c24e858e2a1d34742906697132d845c44e73985614d47398bc2a3ef051c8fb4b5b95922d6a694cd290ae6105477e8e6120c233c467c8bed1e452c8656d910d1d5e414a763c5731d8d2e265c48f3522022c925c4cb891d7e3f646988e7916e241645ba8d791df63bb45909267181a317462d8cbb196a317c65f8b2d22aa488c8e4926b1f123b745b68ba717523dbc8cd90510e322a3c48f89851b823bc48828c771bfe0e0c90b86dd185646547da8dc71726449c8928e570f2e389c8b583551dee40cc3c5800d19d23ddc85b8e8f0c8639747d58ca30bde059468a8ce6a42f467c8bc51c9a4ce48c48aa4dc19b820ed48e4522396ea3bec933916922aa2cb465f8cbb20b235e45908ebf1dda2e246988e791b4a36649118f89174e2ea45d28beb17e62fdc7b7919b1e6e2a3c48f92170dba29c477891951f6a371c5c991250302449c8438e2722d6395c77b91e91d5210648ae8dd71b1147a606491b6a42f49ac5c4889d22f1488e933923122a946560a38d31032a324c61586dd18f632fc8ec8efb22d2316462d8c5d1cf238148f08e89236e001c7d290e121ce40cc66f8e3d1e1e2e5c8ca520f9d4e328a8f0c5351c0a3e62933d0591af22dd45b88b891fb22cac933926b1aae465c58c9107230a3f546b0889d23c23ae2933d101163239fa78ec4191e39478682c8c2b23c234c45f98beb174e11ac6bc8b211df6499c907814720b214d47a38a711de1483e06491b6a4cf3ed46e38a711de243ec06491b6a1f719846f18c2b18f614d45e18aff001a07cc7478ea91d3e3b646f590a1035a17540128cc119de33dc93c8e6520c2397c87d8f230eea2a3c787810b224d47866988c7b08d635e45908e7917262e447da8ef1028e19848fbce051f4145de852917722a549e66a28cb11ec2417a5c4cb611712440493c9155164a3cd49185279964a3cd458c8e7e9e9b0acc7a6902e9e0f30ac1aa867d1ac54a1e61582b3244e3d367d28e0722c7001c6b852859cbe00847c94d518a32124c82850fd9cd641647788b6921f9489e29a8d629d0b33346aa4faf931a0b7c7d74b1f99c21aa458f4ceba13e2c64675910322a933ae82c8d79235941ce6748642a01336a48044ce599ca33ac8394c0799be301a7dbcf151a52417c5fd90f717ee3c3c7aa8cb11ec14886097828f217139fe82c8d791aae2da47865231a0b235e443a90209f0731dc8d9c6611ab1428666c8cd3212938c652e913497132d845c4926b164a3cd482c8d7916e22c647ec8b2b1a623e249318b6d1c623ed47518c79000e2f54850918523323f047d650a19a6241647ea8d6119fe0cdc7784fd3958241428f1ccdf070e350a79dcbb71af948e61c18f5c9d9f36f48a54f5d98be316c7ae5195997e476466f8f0f232a48e4767519598b631746988e791c9e1eac32186591de933fe6068cfe9c632db458c8f891cf22e5475f8b251e6a2dd482c8b711fb234c471891951cae3cec6368b5323c62c945b68f3516e23f645958fd3230a466430386fd0f69478e8db91e3214246148cc8fc12341428645089811656358493890a11de1478e5ba91b71ede2e9c76e8e79172a3afc7768efb20b22dc47ec8b2b1a62478c77891b322aa46146b0854908d619846ac83c321720c948528c33111644146de8f8321ea43c28d0ccbf1976316c45089991302416461c8ef123423eb42628eaf1d1e48c483e4f838aa229448928f831fbd3f4e37e8fd49e7739e45ca8b251c6246545b68b191f123afc79a8b751dda2dc47ec8f3b16da2dc47ec86fd1582181c8284f3ba36e3cec85091851f82466279dce5716da3b7482c8b711d7e3f645958d311de2378c7058c771e76260445092711ac246148cc8c5d197632fc7d68fd31d5e3dac2988e7e9e7734c463b8ba71cf22e545ba8efb16e23f6459591b322aa46147ea8d611b4a2d242a4846b0cc235643c983c3211a3a2c84790b9064a04bc852888b186644146de8f3b2442389c8928a8f069e3c547db8e8524c1428659583371fa9432e82f907d19623d828f1cdc51cf22e545ba8efb16e23f64595923d230a0cdc7ea512fa4c23c545d28ba91636)) (q (ReplayFast.packedGroup 6 0x49c2852cb612149359e5dc8d66a14b4a5c74b8b131e6a30dc61a91851ac2431c92e91fd16223e14571926b22f241647c490a51f222e6c5cf8ece9f234a5c61b8c351d2e46146b090a516263cd458890c724ba47f47c28ae324d645e47308fc320b22e247c88b111f1233fc19b8ef09f233ed47c88c37186a46146b0854916223e2478a8bab174e49745ba8efb20b22c3c80a8f1517562e9c5888f89186e30d48c28d611df62c3c713898124c227449128b231f5e0cdc7785015866e3bc43309271252a228477a9261023e40527c8c6fd1e493b3e7788cff1f6942965898f35162247f47c28ae324d645e444e8cea9afb3c5c86e4e9796c23a5a863cb61218e47f45888f8515c649ac8bc8b89252e2c4c79a8b111f123b745d28b95169e36945d5908117be2fcc7328beb174e3a5c16b8a8f0f7e2dd477d8e6120b247f47c28ae3161e3dbc17b85c7145622746758549066e1bf45998ef1236e35f470585491e362e545898f35169e389c3018c4b188e49547da8ef5214a3b3c2b59105033e42e486d83c3052624fc8888f912076320c8914d7d9afa2dd437e91b71e362e945ca8b4f1b4a2eac8408bdf17b62fec5f58ba711723bec82f8c7f1fbe08341f58e2922a6469c7578e5f066633c4677918f23b23c3c7a14fdf98fe15245a78ba5172a36945d590810b8e3c6c5ef8bdb17f62fdc5f98ba711721efc7308b13162249547ef8e1f22ee38a400e90a301a644ca6becfb5163615448d38d7d1cbe22845d8899919e233bc7b9c8d303223c147b94b1b9c162e5492a8fdf1d9e44948528b1b1c3e44146d8819f1eae2ca47228bb2a34f2fec5fb905f234e3af46528ca719523cdc7b04b1b9dea36248db8b1b214a3dd416f922ca18f2c4c79a9297186a30dc86391fd16223e14571926b20b645e2863cd612336461282dcb95252e2c4c79a8b751df6398482c8b11161e2e2482d8b611d2e3e2476e8ba717563c54863906117124a5c5898f351cc2416c5b090c71f86403c61e8c3916ea3bec730854916223e247038bfb17e62fac5d28bab174e3c6c5ca9059169e369461d8e37066e3bc463f8f2316462f6c7e2820d128e0fac3ad8e290f5645dc3f88ef4987b1bf4792500fa52e2c447c48e611f862dd482c8f6f17120cdc778900f187a274463f8de31c0e324c61c8b111f123b745d585491e362e545ba8efb1cc22d3c71b8b35255231fc6f18c9317563bec5a790cd1a9a028c5c78bdb14562c8c0b185d51696443472b87931d5e3fa48a19095093a39145509010a55349547ef8ef5214a387c2b592a922ee441471490d31646337c2ea910d0f263abc8a19095093a2f4a61ec6fd1e49403e7e18efb201e3c549308c7f1bc6381c6498549187a2ec49398f5b03223b8c8508c570a62103c917500f8dfa3c92830cfb5066e1bf477891b720c22e945d58ba70a923c6c5ca8b751df62d3c6d28bb111a62f548078ef51116432c6418b2317b61eac7e289470eb5432e7058ba5175638945a78da516162fa48868d59220a17547148dbd1646429c5ed9082a0c349844e890158aa248947d78b22a01f152409f88db11422ec409788d31dc63c14298900f06d24052791cc7f19be058c2ea8b4b221a062c7578e8f1e460ccc8308d4f19aa432a5e9caa11a8d434e77a856b17f62fdc5d28bab1c4a2d3c6d28b1316222c2c5ed90c9210a434c84183450822429c5e98db10aa614748448d891f023f82863cb131e6a2c447c48f1517562e9c74b8b951f862dd477d9059161e389c30189811f6a49844e8922516460cdc7788faf0dfa3c927d7cc831c16337c5d381630baa44343c98eaf093a0ccc7d78d431a9e362472b8cd50a3a44a478b90c71ee61b5c7228fe8987b15240038af517aa35dc7b58c3ca0b747f45888f8515c6416a939cbfb17ee2fcc5f5905f21ee3c5c93990fe9e2f2fcc5f58f16a55331fc7308405033e45da82dcb131e6a2d8444e8ceaa52f4a5c692cd251d763f0c82e8b2b1fb22d848808fd51632416c8c252a797be4202952c9b52547060c84a52a197263b3a7c0ce4d1f014a7e6429286a49331fc9245291990a37f49488d62a52f398494b528d8a6a4a3294ecadb13c6425a94dc1ad1a8d48165ed8b9724094a66218903ca52f3f0c82e8b6116222c4c79a8e7ea52b31dc91083c31ab149565ca811f24a94a4e8c28fd49e6732146498f32a52339c46b8515198f6198470291509e6730ac71f8f33183a40ba947d1851ac14a365e18c05801a39f47478ed9035a3012799ce051926378c3c5800d22b63a3c7c388df222139ee66c8cd50125491e66c8cd508ad3b964398c7b1856378c33082770ab233a484a878b22cf26d45e14e9399aa33646f186612142156422b4f1799de3c5c93c4eb58cc2378c4398c7b18561c5475a8e9d19be44dc3c58ed905423e1a6b3cf3b21e23a4c6b34fc9926a3fda7dccfb915fd492670292489f7342847dc51378f263a3c84a800d226e34764398bc29d2732c476d4d6f995e3b6a5f8cc2b1ac52fa60cf8dff222138fe7028de3190a454c7cc8e8f136a38fc8384bb1914234e2692cb691a49463e67185d502c6463a939cc7f1c0a33c42ad8b51000e3b5a917c999114227cc80a4c05804a41da5a8cbd51f22443401290e8a49335c40038af517aa3e44886802521b93cbe63b91109a070d3c5d58b8aa4bb41647d88d5c9647) (ReplayFast.packedGroup 6 0x33f47e1905d1d2e2c4c79a8a71214a2cac7ec91851ac233e467b8b0f09d23402619cceb203e42945b08b9316ea3bec5bb8ba717562fdc5fd8d591e2a30ca58fccdf191230ac11b8df71f7237ac6f991569ab32e4c6e78b4f1b4a2a3c6ac90809e673a9c6a74fa1a52e33f45ba8b1119ee33e45c488d51f42051c7994fa1a14a124c53891b7253e33aa799d1511e65407e11b84e919ee33f467c8de3203e32047058c2b1f4240bc8ab88df15fe37cc8ad91649a0332046158f1b0a6a4a346808bc311be37d457f81f322ca009458f4f25972a4a5c7e1905d16263cd45ba8efb16563f6474b91851ac22c445c48b4f1b4a2c3c6928bff19ee33e47b7889d19d6152419b86fd166a2ccc5b090a5236e3e247058edd174e2eac5d28bfb23b23c947da91a71762417c5fd90f723b22fdc5f58ba517562e9c5ca8b4f1b4a389c4c08fb70f7e2a3c8409255224a2f6c5ef8ef51b923d54787856b22ba3bfc3808ee097632ec479d8d670f7e2a3c16b908117b628ac78791f71635359e78a8fb70aa2359a770cee11d793ede5d58ba71e2a3edc9128d66a34f337c0b185d5190644347578333180e34446a74f2599ee33e446a8603249143ee6bb906ea14b41647788d5c99d747f47c28ae316c233aa692cd2516223f0c82e8b6116263cd473f4ebb9d7646da680c5351902378c9468bc311be340275dc66125193cee4e8819b1e763c3c8785297a52e417475d8fc2a52f4a5c61a8c37214a3f548c290fb164e3cd45b09198a1f74a5c61a8c37214a3f548c291fd1f0a2b8c9358b251e6a3dce5b09198a14b429482e8e611f852ec65d8899911423dca93ccd33178147de2a890f09e63395c7984d039c363dfa6b7c8b51a8542965b090a49acf35bc6b350899c22338c7dc4df7846e37b46fb9156a523051c32992909b1b03945d88d8d17e145460ca814722a143c66b78eff21e1429694b8c37186a3a5c8c28d61214a13a45898f3516ea3bec82c91fd16223e145718f8917d62fcc732908924ba30ac63d8d0323ee31ec6158b131e6a13a45cc8fb5032a29c47a68ceaa3ef3bc433090d123ee33ac7da8ba1019246dc29a8e73178637ac0068e931d1e3b642ea81ad004a49e486e4d03a14a4a5c74b8b131e6a422492e8c7b18562c4461b8c35230a35842748e611f862dd477d91fd1f0a2b8c7b78d030cc247dc7da90d119d62fcc5f58ba709d2371c87d80c91e49340e63d8c2b16263cd45888f8917f62fdc5d28bab174e13a47108b7520b22e245a78da516ee3bc45388ceb046e40bc0f98e811d463ed46e28d0317be469c5479125224e1e5c7e58bc50461469e77d8f15234d340e68190c9224a449c2888e22a4f333bc93c50d1846e47fa844d29718722c4c79a8b111f122fcc7328beb186e30d474b91851ac242942748b751df6416461d9089185643445918b8d17262e5c5c88fb51de2051c6f1902f1f2207cc6698ce319be49e46834b23951e30ac61c8b131e6a2c447c48edd174a2eac61b8c351d2e46146b084e920b247f47c28ae317122d3c6d29081171e2f7c5918b131e6a2fec5fb8ba71c4230dc61a8e97230a35845bb8a712106431c7da4b239de2378c6408f911f6a2c8c6408de3174a2eac5a78da521022e3c547871918562ea45d38dc72516389c2a1902f001a3ee47478deb17d23e848828e29200d2c8e67582371c16455c8178df31f714346852908918564a5c61c8b131e6a2c447c48c37186a3a5c8c28d6109d22dd477d905921a22e345c98b9717223ed45918ef11926051c66f8de31771434694b8c3916263cd45888f891dba3c54852908918562e9c61b8c351d2e46146b084e91c422dd477d905923fa3e145718b0b16ee30ec7b78b8921a230ac61c8b111f1213a45ba8efb20b2324c642814721063bc46f18e3f205e237c57f800d22b642846be50d19f6a30cc7788c8121a232046f18f1518562e945d58ba716ea3bec7308b4f1b4a371c5c58e27030240bc930878b15fe07cc1aa904d2166451c73b8ead210a36645d28ba91df636946db80c9236e3c746c48ddb234d42164579085224e2e3c5ed8e5718ea2c8c708904919aa3c5c6834b8b9902378c6158ba517562e9c77d8b4f1b4a4a2c1a780c9171646dc5c78bdb0a6a2c8c5e185d50f1600340f991471d1e44bc63a50d199d608dc8f68e29033e44146de90d1214e47e489282311f9549e672f92790eea3c3a7c8cc2b1872324c0a38bb99f7240ba897cdeb221930ce5fd8bf7174a2eac5d38b4f1b4a37145388c33174a2eac5a78da5069e2e2c5ef91a69867449489387971f9614448648d5997be431a841c147190a324c6158c3916223e2476e8ba5175613a48fe8f8515c62d3c6d28b0b14e233ac7038f4d205e455c329878b03e637dc88291471b7e447c63a8b8f2105431e5898b111b8a449489387971f962f1411850899e362e22868cbfb17ee2e945d58b4f1b4a2c4c588834f21a22e2c5ef9088a14b2d848529297186e30d474b91851ac22c4c79a90c724ba47f45888f8515c649ac8bc90591f1235645cd8b9f1de23ed467f889d19d535665898f3516223e2476e8ba7151e30dc61a8e97230a35842358b751df6398482c91fd1f0a2b8c6d2889d19d615246ac8cff066e3bc26accfb5066e3bc4705866118ee35641e18bd52172234c37e91b71ed62d6c61991051b7a44947138551225e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x407c615823718b2316c62e8c93190a381c94391b716ba2db45b88c17181a354280fcfb5203e2db45b88c3b1dda3bec60b8c0d1ab22ddc7128e21165a3e8c5968b6d16e208dc8b48cbf18b2317487e91bb18f63aec7b79175173237145be8dcf151e059c65a8cad17b63fec6b58f390f6a2d3c59a90f521023af454a917d224e3cc46c45175a3b23c3a7d1cfa318f6322475d8f6f16c245d27d1c237187230ec5968cbf1976316c62e8c470f1639f46748f77217e14c47d18b2d1eba3e845cc8dc5151e3dbc1fb91f9224e45ac72b88a1242d3e8e7d18eba9ab335448db4f6580ca3d92626cc4d1a7145d68ba8b991b8a059c5b68b7122d22fec65f8cb5195a2e9c5d591d91ab23c3c93687b4a42f143480e4f5d9c022af47ae51bb99c6384461591bb188d3e868828edd1f414a1e6428c2b187230ec65f8cbb250e311c46a8aff242e42628cdd2951af6398461d8eed1f86417479a919b22a9407e80f8c811c163efc8f68f990f262f5462689b5212a234c7ddcdf317812d765ae901e9f4f3e9c32150fd99c638446158c8923763b4a5aecfbf1f321e4c4da90949cc34a547308fc320ba2d728c8c2f104e24642858d08104363ce261fd29522aa35ec61f8c3b1dda3f0c82e8f3516e242c45b690fd252a35ec61f8c3b1dda3f0c82e8f3522aa42c45b88b6d1f76407c77d916916ca316c5c491e11f6a3d641e28c8122aa30e48588c3b197e316465d8c5b18ba30ac6238aff001a07cc90b8e8f1a0e444476c8bff1bd637bc6f88e0d1c9a175484a872f009e39046c48beb17ee476479b8f0f22ba042c7e84f59a336455287ed1b7029603243da4c3f994235e443a929522aa2e1494a8c3f029603245b88b6d0f6930fe5b28c3f21fa32046508d7910ea4a5477d916922aa2fec7ac8d7b197e46dc6098deb1b7238149188f351f2a41747e18bf91dda45d46798cfb1b6a3cdc6948a8f1856467478791951a3548c6918929498273afc5b28c3f21fa320494a8c5b22221e4c60b8c1316f2424a61fd29516e22db47dd512b9856145c8f3c3552065311e29a8c2b244e311c5e151e19856051c8f04d1b9742346c8f3912aa32b24ec8ca519d98b2316c62e85d519be467476c50fd99424a548aa8d7b1de243f461f8d971e692d766bd8f3524612d965ba9295182630346b091551af62cb460b8efb194249ac7e38b651c4a2d7461d8eed1f86417479a8b7116da3f04901901f236e382c91c9295182e35ec5ae8c3b1dda3f0c82e8f3516e249ac6068c131ac23f1c5b69203236e3f0480f8b6517122d3477d9169197e2e545af88b9151e284c48f8fad18763bb461c8efb17f632fc65a8cbb18b6180c63f91531eea2dec3c983c31d1e2f546c48e83216a2bd44698ea319ce3d6c6c3909918a6313c62b8e570316485c69c912303060bcc7228aaf1b2a34ec77a811f240a348c8b5851d1f913eb67da8dcf1f5a31dc6418ba7175647647878bdb1b5642048928da5041a1ed459f83ea9f5b2a3c5ca901f1c162cb45b68e2522d2455465f8fad07863abc5ea8f770a62234c5b08ba717d62fcc5fb8f891e6e3b7491e8dbd1b9244148ae88c31eba1c046248d38a47b48f4893898111423dac72b8c5120392d7e94a8d7b18763bb47e1905d1e6a466c8aa52399d7631dc7d683c31d1e3ddc57a92391d463ed45cf8b5f151e2d9c76e910516c22e9c6de9127247a395c8d04b67965a2d847c44b5fa33645528e0cdbd23812dee63f8b7a96bb2d7482e8e611f852d7694a8d7b1e6a48c28cfcaa1212949ae6508d7910ea2b8c9354b65a52a45546bd8b6518763bb47e1905d1e6a2dc45b6919f21612d966508d7910ea4a548aa8b85113a1e845b24b7b9c0e44447478bd515ea234c5bd8f5aa46348c48aa4b65a2aa2d946c08eb716ba2d7c3da4b6596ca2d9c3da4ca1a52a35ec82c8f3520ba3f0c6508eec9a534a5477d916922aa2fec6bd8cbf1a5245d479b92091dda3f0c82e8f35246142c682c8d7910ea2b8c5b091029eeb381c8a98bd511a63dd275dcfb11f41407e82c8b2d1de23e865b08f88a52b398494a4f25985614d481a4b0d9b7a47e294bcaff1da5349663c8ce6a52b47f47e1905d16563f6494a8d251f8641747ec8b2b252e33dc6768cf9161a2c3c5888b131d2e3cd48c28b751ac23c9492e846b00ca3e8475c8c2b18f6407c63d8c2b252e2dd467b8cf914e2032475d90a4a03f33ac2a48237203e400481790a50f162bfc2498ce9216240ac745908f236e14345328d170a6a26345ad8e39012644c48b28c69234d4a567ea9185252a3cd45938b251f0a41aa94acb612331469e35488969f433f0c82e8b131f423ed46e792971a4a3a5c79a8f2524ba01945958fd9230a35842358b751df62c445c48b4f1b4a33dc67c8cfb1ede2e7c19b86fd113a42948db8ceb18ee382c33091a716a2152488888d3252a0f0c7b58ef517562fec8ec8d6719d242e479d8837210228cc71a888317b607247278d3b1e1e354c49a90f09f433f0c82e8e9716263cd4792925d1a4a47f45888f8515c649ac5958fd9230a35847d09179066e22748528cff19d535a60a38c7900ca11ac3c581f319d23a0472d8d131a2235a48154f25a52e3f0c82e8b131e6a2cac7ec8e97230a35845888b89161e2c346928f6f1e4a3ae47d08fb518663f0c82e8d25252e3a5c5868f251d722dd45c480c9236e) (ReplayFast.packedGroup 6 0x263490f916923d6375c8128dc91a4e4a7c64683e723c2424a93dcf8b1c1632047a88e4d22e249ec9374b779fda487c6b28b769a4b3e2c7028f6f1ea239449288e27183230547269171194249bc5ea920d000e0cec3808ea31a4a36147898feaa4af45a48ee8dc91bae042c1e29024a03b3e2c9288e27196632ac650901d17e947d663b91f4a2433a846a850b7a4a234f485b8b84a38f30ac8e351f5832a30ac36e8f4ca1ab49447138f8b18ee38148c981951ae22bd486a800717aa326464a8c0f222226648fa82970b9639a42ae80312242495a7fccf8b24a2389c0728f469adb35b469e8c1b1ff12cb669e8c1b1ee64944596910304e246fa920cdc9224d41365b88e6d24dd3fee4cb804f20812d0e64b8c9912f238ea953cda7254d4a0e7c58e0b250539d67c58c8124a2389c73a50519a4e18ec8814b77a3d643d464e8ebc9f173e2c7b78f5123e2413c5bb8c19181e08ec19b8b7116da4142750d25118323a6c6078ea0a42f066c7f65233a32630e49288e27197a32e44cc923323ea131430f921720f1405e61c92511c4e32f465c85312036405c28684c520f53a8604589b31d4134de9288c191d36303c2a882711d4344047e351e399be350c8f181631d413fc66b692511a7a306c884919720aa3fc484e4c519ada494469e8c1b2212465c82a844d209d407619e901d18a234e27a5c5311c0e30e49288e27197a32e44cc88a11e9634da71bcd6d24a234f460d9109232e415471b4d51a4a234f4881909f1c6f1f648274d37a42e41ea809cc97192a404a7c5cf8b1ede3d427c5cf8b1a6e2ddc71b8d509a6f14d49374f8b96ee3e2c69b8b4316ee3fec6a88b991b8a49447b791dd151e30ac82691df0f2e2e9c8934ffb98563fec69b8b4316ee35449288e272482494469e8cb31ede3d0476d4b599ada34f460d910916b242727fdccbd1ff6476477f504d987249447138c19182a49d4450904d189a12727fdcd3716862ddc5cc8dc516fa373c6598cab1ede3fec8ee81671ad635448168c7b1a622f6c5a38bab21022cc45b68d7496873dbc7a84b47968e2d0c8405191a4a2389c925cc8919be492a69bcd37232232249288e271f1a323461c8cfd1df6001c7d28ed2a323349c7b78f50a50f2f7c9434efba4a2389c69e8cb31ae2446c7038aab170a42dc76d4f8d99123e3477d8e811f1a494471391911da53bee9288e27183230540f990310dba41b28c8cc8924a2389c60c8c150f163e948c8911b032a41a28c8ccbd183232e460a818b012e3be485d4f8d992632249288e27183632f465c8c2b19be3b4c7dc81f31bda3a0476b8f8d0316341a69bcb771a6e40b46a88f6f1ea1354660c8c0f23e249bc5b68b711aa134de6428d271ede3d42626cee3189940b69288e27192e32cc64a8cab1856489c73a800d1e3243646a3852320593afe75f8d369e833d048c850b79e8242da672cebf19c9461e7a091869ff73fec77d52639ece498a76dcedb1df53bde75f8ef6a3b747f48ed51eb9d7e47aa5c2cf41170940867a090209dff3c3c77f509f9ece427a621cebf188541a675f9068a1773afc85d4d819e823602743d1fd1d0d341e75f8d06a0f33afc83c507d9d7e41f283dcebf20f542fe75f90bea1333afc84c506d9d7e41b2880cf672201424e75f90929ed33afc7b451039ece440a777d1fd1ddd3bce8fe8ef29e6f3cdc77f504d9d7e4132914ceff1e6e48a478792691a41472e8e5818b012e45ba7fccfa31ff145a65f58bf322b93e8e6b692511a7a306c045914e96b335b49288d3d183628a48a74b5596aa2d648434b2d9a7a306c7b99251030246fa5bbd1fd1d0e3b026acd1951a4d3e2e7b38d3d16c22dc45b68f8aa32b3d0492891951a79327657d8c9c9f0b27cc7c24b5d8d523dfa590ce0d1c2e2c826b7ccdf1add46de143911ca50f375419383cf22812eb65c88bac987730ec8014fd59f8e3f5280fc1c11dad2e266ed8bd7122204c48a04c5b8f0e45fa62cc3cf1b4214746ed8f569943382c8854d2d9b4200246eb89451a5949ae5eb8b97123e059c27f8fe3053e0c8479c8b311b552d966338642998b199c20f8fe29e533ca466290029e03074c92f4b1da23a0f9c6514b0f8cfa2fc28bfcbd71baa45fa902c95d240934165c8832717593e1670487371dad475666e9048a38b31e48e24eb99fae3ae2915d22b209d34de7b486411a6e3bf28ccd0f319623cf261fcf41230e30fc5b08b251e6a39fa597cb2b1fb22d846b08b2f230a3cd48cc51e1a4a2389c6598c0f18fe30ac8f092919ac64a443c590ab1f2d3af677d8f63233632ac75e4eff882a3bfc6578efb23aa466c87a8f629dff3bec8ea919b1ec62fec77f4f6795c63d067a08f6f1ecd3d067a091fd1f093bee5ba8efaa3e347c48cd4cfd99fa341258bcb17161e2b0458e8f00987f3dbc7b3cbbd1ada3d9a597cf6f17762cbc7b3cf6723353d067b78f4099773d045fd8cbb1df93d0660d8f412335460e7eb8eb923063f5c44e8eb8a3071e848c14fc396563f649494eed96c239fa61dcf7f0b4d31061929153035a3102730cde519c2439a8f9d1fd1f0a47ca8d2d19b16c23dbc8cc91a51daa3e52806d0131346403278acf15235135ee8cd90591e6a3dbc8d252959f6643cc6528f3ca3372dd48cd92951af6398461d8eed1f86417479a8c3f16ca08dc9358ca118b2316c62e8b891856)) (q (ReplayFast.packedGroup 6 0x3d4464b8c990fee25749378d7f149a4a6291fd1dd123e48fc7468d3117b62e845ac8d5f1de63dbc7a391df1ea2393c3d58b431afd48fe6938c93247e36140038e811ff6439a8b8cf6f1e8e477c7a8917124de26649288e2718563cfc24e8e7d244d451e5bf914698a347c47c592511a7a320463f904f1a4e18ec226910299573a0c8558e8d1a622f6c7b78f4723be3d448f88f8b192e32646558b8d190231fc8278d270336314477991dd123e38ec7468f8b1c163dbc7a391df1ea238ac6598c95181e39348b8926f133222848098f27093a3e5c77188c31ed538ee6af8e4f0f5638ec6bf4caba1563a347b78f511e8e477c7288cab2502247c8ee5281a50239348b8926f13324802940ce8d1a623dbc7a891f1209e066c5d18e2517b62db465e8f371fda4a0472b8f6f1e8e477c7288f8b24a2389c6c2800715ea3a047a98bd521c635dc4cb8f4b20394a06693810b2502413271dc8db027e38ea91fccbd1972156c22d8ef899573e2c70592511c4e32cc6078cab18560d5491f8f071f3200347d28f971aee3a3c86c861f1186328480e8d3913ee2fd2746cf6f1e8e477c7288f8b197a32cc65c8c99192a32ac63b8e8d1cea475c783878b15fe00347d28e8b1aee3a3c86c861f1d2232845fa8de123d640726f0d0211a7947ae17f8ef8a3af3dbc7a88e7524de2db45b88d3d16c2475c8814e759ede3d1c8ef8e8d06aa30ac7c58c771ea232f479b92511c4e34f464c8c95195648fc73a92270832147c3c58aff001a07cc7d291eb1bc23a2c78c8e911e7e3fcc5c28ff91a4e47745b0916902160f147e89102970b3e2c6f18d3d1832305485d8b851916323c8ca8f451c0a349a746cf6f1ea23d1c8ef8e8d24de26645b091f1209e3e2c63b92511a7a40fc72692010eee440a81fcf6f1ea23d1c8ef8e8d24de477448f91f1209e2e8c81f8bdb16ae32cc7f68e5721ea3af464e91eb083248ca900cf8b1c164802746cf6f1ea247c48278b6d16e239b281fcf6f1ea22db47a391df23e22dc49288d3d192e326481f8e7916ae3e2c63b8f6f1e8e477c7a891f1197a3cdc9288d3d0f563a3482791dd16c2247c92b926f241a3dbc7a391df1ea239e48f887ab1d1a413c92b926f1332464c6b8800721be3c1493a90d4a41b349c31d92812206042c70588a11d923934906503f9afe236c81f9193209e04fc32c903d16c206641498f531e3235c4693863b220649d4736926ea4af2db45b88e6c9d1b39e45cb8b571ede3d1c8ef8355243a2e3c7f74d719f1631dc9288e271c0a06546b84fef9ede3d1c8ef835518563d4465e8f3723ba247c6af8fef22e20e5493791690a3e39d290ecc2b1f1631dc6f192511c4e306460a8c99192a48744be8e8d055e1b746214f3f9ea239348b88f3f24dd2d5e7c58c771ede3d1c8ef8f5123e232f479b92511c4e325c60c8c99192a3a6c6078e3d16ae495c5ab8e791c7a3dbc7a391df1ea247c49288d3d192e326481f9193209e04fc32c8389207a49bc3fa82931d163c6493a90d516c2414292bcd7f015621e47e3926f185639d46b18e450832147c57f800d03e647ac7458f191d0239a46a38a4b1c9a361492b8d26a07f39e47c58c7724a2389c69e8c97193232540538c2b22f61e2c57f800d03e63a0c7458e8f1d0240fc81e8e69128604fc10a8fbf1ab12d5e71e8f8b18ee3dbc7a391df1ea247c49288e271a7a325c60c8c991d36303c0cd87f712ba3f1c9378d7f014e30ac5ab914d1cea1e2c0f98e831d0240f409f81191ab32e146c28d58a5033e2c69e8b6122d2440c70692809e8f3e2c7b78f511e8e34dc6938c7f1d4235447258e371a6234947b78cb31cee2f5c87a8ebc9cef3dbc7a88f471a6e349c7508d51232638dc6988ea30f0a39dc0038ecd1cf232f479b91dd123e49448f8904f07022e8c64b8cb31932357c7f68e4f0f56487c6bf90f51aca196481f8ebd23d615ac5c4926ea5033e2c4a892809c6f32f479b8f471c6e477448f8f8b1ede3d4469b8d271c0a31fc649925123e2413c1c08ba31d4235448c98c3919662f6c8ed8e7716ee3e2c7b78f511e8e34dc6938c7f1d4235447258d251ede3d447a38d371a4e3a846a88e3724a247c4827838117463e2c63f8bdb23b639dc65e8f3723ba247c6598fed243e35948f58c9d21ea3af25bbcb771ea23e2c6f18c1b1c9a45c493792011942060c4da8e8f227d3d1e7c592511c4e32047a38d6d1e8e39e47b78f511a7a49ec71f865f17b62e8442f8fed123e477271fcd271c7e40826b6cd6d216e3bcc5968e051d12001c7d291c69e8f3dbc7a88f8b24a2389c69e8f4723ba3e2c6408f6f1ea24944713929f23c23dbc7a8929f24de15bc93d8cbd1e6e477448f8b971f16320472892511c4e306460a8b3b0f5634c47d48ec91cae15dc8b98ed11a4e36148fa8c8ca3c335fc3a6914d23c23d449378f8b1856320472892511c4e32cc6558d6315fe003473b90d917ea35948f58b8921ea3af28f0c00d1d1e32827a3d0b716c22db459691031e8e2dc48eb4f47a4de14d47a391e09c7f324c7c58e0b187232046f192511c4e306c61591f51a6238fc4da8c531f2138fe9288e27192630e47c58d31183638fc6408cb3181e4a42629d23b18a6458a646ce8120d94a7e7b7927b1f16382c6158cbd1e6e47741e28c811ea249447138c19182a14d491392011cea3e6457f89511c8a) (ReplayFast.packedGroup 6 0x40028d8d1570f16379c8d84c178e2a47a2762cde51d89483e73c8d3110b20f9c907904296bb338470b8b5ca487278c77e4ec58f0a3b14618cc2d186237ea62ac16323d1311e63d8c46a0372cd47e95161835a3bf265bc2a11df93f1e61b8fc71ac1430e8f88c37186a430a658cd9d04e23f9a58fc4e9163e3a726a2cd45196232dc7b14cef99ee33bc5f58bf324152efe5df8bef17ce45828e7d1cf233546068808d5b1d6e26145388fd71fa52fc633e88a101ca32147ce8d8717e2308c3c28af5212635dc6178d38a137442484e909b1ab64a4c8c04bf1990a2fc480d8c5518ae490c8184bf18c3e1ee47d28bf09cff47c48c38b19164a3b545b08f951cfd2fc68f891d109d240d46368bf0a2db45b48cd52159d7248548c38c0d182e3f1c6c84cbd986a40828ead1f1116a337c6788cef1376131489d8ee721d2350c66191d4a4a32fbc77f8bed24393e2e8a78d571e1a306e61b8c35251d46d628b91b497db2fb45f18cf1196e399a691d14f252646d287ac8b5208d38e613c8e151c1e0cf47945293986e30d494951cf9d1a42248e78efc9e6f2fec79b8cb719623bf278acf1523353a9e7538ed8976b2ebc5da8552a28f321c6a15149a11a3a2c66b88969b3f206c6cf8f569b530e1c06a9046a2b731e46578cb1093e426466e818b2085346675c9185066e08ec68c50eb95920c948754b1f9872303458f5157846e455a620c8df18fe31026c6c67d1b1932b66f28cad22b53e3e63d8f8e9f9f38847288fce9bef31ac6fb52659baa074c9324b0d97262c3289cce0b1902442a7e9cd3f1fa5323e6478da92271317662e9148a28731745bf91429923324462e9146a01330c4647900899af335c6148e389ec73d8c69190f49dfb3d8c77e90f4a43b348c32050899dfa19028e4ce0323913e466428f909def145c77b4f7b990e3dea772cee51cf13a4e63b8e92a38f31ec8e3517b98f645ea925c715249547a663e91e899eb33d48444e73990239ca7bcc6031ef1400627490009e9b32147a652279856489a7cec2b31f39407e642901e9d77416475d4c5f98ee317a92acb4d24a9301e6418c06a38731dc8e14e9f99023a7a8e0cb932381472e8e587749b0b31fc6c2515398fe454a92dc7e124b5322e63f9152a37f46fc82c51ef8dd23c025a2cb45203148568c38b19242a39aa654d19b195232c48f74e8da336329c65791ee9ea32d847438d5716d23c327b1cf63233747c48cd4d739b92069c6b9507f92be1bcc83f51d398ee37fc8e951f1a3e23d447468cdf1916487460d8df31c2237ac6328e8d1ea247c46158f8b190249447138cbd196632e46078f8d1da63e643c5915919d23be478d86dd057e01940494f8d983638446f58f8d1d1a337c7a891f118563e2c64092511c4e32f46598cb9181e2cb476d92451da6362c7cc878b15fe00340f98e7d21563be474590d71d5a3e5c51b850d2322481c82490170412170468a904b0bde325a90ed21d1a61322e6458e8d23e249447138c19182a424c94b4c97992e326c3f2877f1c85306e6458f8d1d1a337c7a891f118563e2c6408de324a2389c60d90bb209e42ec6458e8d19be3d448f88c2b1f1632047108de324a2389c60d8c191c163b4c7cc8aff03e63ee4745908f212a3ab414b86dd248a481c14d9009209234348988ddf1b1e10f47a2504f965a3b6c9228fb91ac5390e721904aa177322c74691f124a2389c60c8c151da642ec3c54c8b9d1a337c7a891f118563e2c6408de324a2389c6488c8b212a2bfc6b14f8d99263a3466f8f5123e230ac7c58c811bc649447138ed31f1a2bfc64890949ea347c438a8e8ca3e347c47b78f50a3e33a348f88b6d209e477c0b1904ca3bf47c482791df1db62db48908f8b1d1a320c941904c9db732cc76d51df9d1a337c7c58c8323be34c469e8c1b232630e47b98de324a2389c65988b51d363a347c58c8316e22fec65c8e0b243635c477e8f5123e22db49378e6d209d3a6e74d91bf19262aac6c280071d023b9c872923b132e41242079041237a04fc88a4e9ba4a2306474d8c0f1e8d477e7c58c771d1a477c84f8e0b24362dc45fd8cb9245635c477e8f5116da39b49374d71997a476284fd1df1d1a34f460d91931ee6494460c8e9b181e427c45a8cdf18723e2c9288e27197a32e47028d7115563df43c28af51d023d4c5a5909921ae265c80b84c5249e410492d84d52095427e8df8f479e8e1134514909f1f8d3d1e9288d3d2202440c31d904ea3bf32cc8ef8f471ede3d427a3ce8d1f1631dc7a3928316e247c45b6926f1cda413a8efd1211db73dbc76d4e8d9d1a32f48ec8efe9e8f3d1c7b78f509e8f058c5b891f116da49bc736904e9d830afc84c4e8d97ee34f48108f6f1ea23a347608b971a622f6c7a391df1f1632ac3c58c51190244ac5268d7f12ba1eac7f74c519ede3d445b68b7123e2413c7a391df1956229462892771cda49ba760cef31d8131467468d311ede3d448f8904f033632ac1db8bdb1e8e477c65e8f371f1649447138d3d18a23fc477991dd16c2247c881863b1a4e3b0c6c24cab9ede3d448f892511a7a32ac6288e8322e2413c5b0877722053a0e60d8e8d1872451c7b78f51195631447418d311e8e477c8f88cbd1f16378c9288e27183232e474d8c0f1d4a32ac69e8b6123ca440a752cfc718560d547528ef90a1a48fc7468d311ede))) (q (q (ReplayFast.packedGroup 6 0x468a7beccbf0f4a27dc5dd8f7d1c1a1e944fb8d83237a3bfc6b783331d5e442a7bec6011ade3bfc8de8b2b1fb23cd46b08f7323093d1e7a38f7d1e6a3dcc6758fc314e242927a3ccbf1d362ef45dd8caf1a623d1c82e91bd1dfe426c1e7909f175e3b7c2498e8722122dd475f84251e22376c6cf8d5aa13732fc78a8caf17762ef46988f4720ba426c65f8e9b19be22d482e8d31195e32948e68b751d7e109474a814b1dbd47365ba91cd1d7e087c3c082af066610947098d6f1b523c446368cd715f6376c6cd88971c8e3d5a84dcb7521363afc74384251d2a3c4476f8ddb23dd3bae5fb87911b1632bc775827916f241e2775c7911b1632bc5bc8eea9f5721ec7d54da19c2a09e48014b4b82623bfa775cbf7227641e2691ccbf1d0e2d845b48d22a14b32fc7b990a49efb32fc5de8caf194a41747be8eeb1d3632fc82e8bbd079e427c5d78edf09263a1c5ba8ebf084a3c446ed8d9f23593bae775842516ea3da2775cf151d3632fc5de8ac120ba3a547888edf193a2bec6ed8d9f0dd23a1c5b48f8a9efb3df47758baf1dbe124c743910916963a6c78a8da11bb61bf45c48f571dfe391c6eb88b519be18048458e8b1c261e64615922b1d712d2e7888d1f08493df678a8cbf20ba2ef45608b751d7e109474a8f111dbe2e2477f8dd70666430c8e685191ea148ae064909ca13f0f3c0648baf1dbd3d1e65f8f351ee633ac7e18a71214946f682e91bd1dbe3c545c48f11084a2dd47b44c4b97ee38346f18caf200a179443d90991c22312a88ace15200946f674a842516ea3da26c1ccbf16563f6484851a39e2a32fc19e89f7177a2eec5ba8f351d7e33ac87284250192407c8d18fb51bb6371c6c14baf9e1236845d750e5997e3dcc675889d1d712ebe74d8e951e1210946ed8f69175e3d5a736cc2b10e60d545e1526f878a3c526b8c91f1e29486e5098f149d370b5c78a519389663c5269ec0eb1e294a0e5478f14a243059c78a504d8f7e3c5280ccc2d185e4062621c5351a39361e6c28c49223944f60e58ac91465386e70d913c9ea7302c6048f531b0e180c6214d1d985634728efc46b032a28ca7a2c6611db1363e5f58bf319ed343636391c4a09f2f5400387931c2a37f41438c4a9d3332140e0901f18560d5474c50bb997e3b6c0038e889c8732fc6408e0d12a23aa48858c2521221e4a64dd15118354a5e6f5910a982b31f46f185d520e23b643fe8bc298332f548a94c6f9c0e31ba90bcba317b6485a64bd0d1236534fe69f8eb89baf31f46b7528f997e4a3a6eecddd185a402a6eeccbf1f4a377465dcc23184a40ba90ac98124294a169099219250933de6788cf91cbf399472f50fb9e2a2a3c7818d211ae639926a2ccbf1dfe35147818d211cca0cf4032850d21f533b66768cf71ccd32fe65f91d91975482e66f87151a853cde9058f3697ef33bc79b5285a50a3cda914cbf7245145a68b48f3698232fdc6085213a4263cda90fd21f1e6d49a65fb9268a46b2fdc91a4e6797ee399a7a4cf491e6d397e72f8f369e072fdc781515da2ba3cda7c9cf931e6d34865fb8d20a277385467184c5227537f63228c79223946de6fe91b69feb375c7fa52119ba64842825c8731f9d489e64292269e6f2fdc3ba8f36a33346648b68caf21313cb61aa8d62a51f2cac7ec8e97251d3e267968f88a02f3abc24e9010a40f01ec7bf51b3a3662f5476951919c1e05448014f978fc2216c84c50d7a23a312476b50ab990a3ae28dbcc79236d39f663f910a98df0acc6374d3f9a3208ec19b8d3e9f3b14d47ce4d8b8bca0bfc7cf4c8b9a62378c6428c9319163e643c98e8f136a450c8385245971e337c8408ba11dfd32a66548bfb23b2473a8a2cce10f162bfc0f98ead1f3642fc4dd91449a57334c77e520b812e062c9054c359c0604848024c37986e30d46954edb986e30d46ee4c27984e308c84a4b2d87ce44728acc8ed1a853b4e6048c0b20d13cbe6ef8d5aa28b386c26291449fab2b0461b8c351fa94a8678a8a8f25413e265608b111816302469c8f890a92308477890930f263cba7c6ce571a65303e2278d4299732f54003911c996738148e28e6f23854a8e66e8e112545468e28f87a5234531be6428ed6a047400c6879022a08f2d7403d91a2a08b411463790469e17131469952158cfa485287dd0fb23a2064469c50fb89d243ec69750f39c1a470a8d4ce09238930161cc8c831a854a8e3c983c31d5e0ccc9514cc5972e3312951c2a11906378c6a19043093e3244951519b989230fa8ccd199233547c68f88c04a51b47c49464c3fa3e230fa597d1f1165d35ee8f88d7aa52b4a548cd51a5a3e2469294ed1f125393ad68f88eb49d2f47c474b5249a3e249225a8d1f116a133fe8f88cfe9edf466c7b7864117e62fac8d48f0b21e547468f891d0a39b47c48e64fb39f66466a695d1f11a5540e6879919a9dab47c476a5077a3e241da7c3d1f11f0d425e8f89096a1d347c487450dda3e24372660d1f11981418e8f890629d573aac8cd4ddda3e23772795d1f11e5542468f89090978346a48cd4f35a3e23cd27dad1f11f6934ce6719144989740246fd4ff5928a3fd28d5cc77235546c670091b0a1a330ac8684d49943a3dfa681cce30d52340a83fd07f1f3e35248028c4b0a1a34cc70c8bc1207146c61c583830a9231ec61582372362471a6c8cc7b1856) (ReplayFast.packedGroup 6 0x9dc674878b23cd487690e8cf92489479e5fb8cbf18562d845b48bfb23b2363c8449039236a479a64bca71214a37fc7c750b1997e484c597928f236230fa5e6cf1522422f345e590b099634a0c5bc8b2f16263cd49478b111bda484c6588b93161a3e847518ba7251132c665f8b79165e2c4c79a928f162237b49098c7b1962371c6e28ceb192e4292658cf15197e2fdc9419213185637b45978e7919622c4c79a928f162235ec63d8e211dca37ac7088df3187e455c6758181174e2eac5f591d9251644b47a48ba124493d265cc8e5709ae3bfc7a48c0d15822c446c98d791de23ec48a7820920963ae2772cee5214a2e645d392889d4732fc63d8dc71b8a33ac85291b3046e46ba944d283251137b65978b131f6a484c597928f16263cd46f6814722a242948e38cbf162207cc7408ea314e233aa6f6ccbf187d3afe65f8bf7028e30ac4398c7b0e2a3afc38a8cdf1bda37ac2748c2b1872051c819878b15fe07cc7dc8d6921423a040ca90bf0316446a75fd0331ce23a22922cbf71dfe49447328f02a4272cbc5899213197e2cbc74b8b131e6a491465f8b2f251e3afc7c18da51d2e3ae45a48dfd21ea2e7c37e8793078633a47158e451b5630fa922cd3f2149484e9098fb49b572fdc9418f151d36198463b8dcf179e39e42359247174e2eac5f58bf31a3e47648928dab254e109484492451b6236bc6e48a2b05ee3aac8ae8f5716422b6c8234e2b997e4a0c5bc8b2f251e3afc7c18bd511a60f0c7bb866118ee382c7158e971d722e7c6fe8b6116263cd45888d7b1f12386c2a48c49168a3e846de8ba72249386e65f8c3ea1eb32fc6fe8b2f16263cd49478b111d7e43d48528e0b1f06198470d83c317aa3ddc4699187197e2cbc9478ebf16263cd487a90a519fe30fa8c3cfb525423e84394918723362d1287accbf165e3a5c69f4e1b9c3632fc6fe8b2f16263cd49478b111d7e193c8c38fa125423ed467f8c3e9c3732fc597928f16263afc70d9283197e3afc87a8b2f251e3a5c75c8b951bfa2d245898f351b4a2c449508fa1174e44a478a8cbf17ee395c3948dcf0e0239547c18eaf06660f0c3c9866118ee2eac8ec8d8f1ede420494e885f171e3bfc821868b05f621648e44e1b9f6a33fc61f50f5997e2cbc74b8eb9172a37f458990f5197e2cbc9478ebf19fe30fa87acfb5174e4a0c89291291b9233c481c83910b9e45728c3ccbf165e4a3c75f91af187d37f665f8b79165e3a5c75c8b131e6a4a3c6bd8ebf1bfa2e548c38fb521ea32fc5978e971a7d43d68528cff187d461e78a8e271d722d246d28dcf089a15445e78bab21022e3c69f9283197e2fdc6c791d9211240e45d390a518ee3e0c7c4879307863abc7b783332482395c0858eff230e1b6c65b90f5057e127c85f8e1b212d461e65b8d429bfb32fc5fb8f15165e3a5c75c8b491626369473c92131f6a373c5cf8bcf1756476495391cea42732fc5978b131e6a4a3c75f9213197e2cbc74b8d3ea427429467f8c3e97372fdc78a8b9b1cf22d245d58ba517f6476495391ce9d7f2cbc5888b131e6a4392597ccbf15822cba678cbf71a4233c45fb8d2117fa2f9c75f921299e345747a48bef19e2422291bc3550e2a40e490f8efe9eff32fc641839919c2378c19986011d5e442c76c8deb1be2198458a8f7f154234c27c4ce0b1f12370288cd117246e446275fccf921112ed679b8efea15748dc76b8f47215531865198c610d85360e78191bd99da399290ecbf71dfe2efc90e4f9797ee337c7cb9042977b32fc8e78caf21123bac81c8b791c1a2ef45dd8e7917be46f463b91c31d5e0ccc7be8eff1b06197c5608b4f079e2ed475f84251d2a3b546fe918717462e847958edf019234347ca91a519d6434475c4f2b997e2b0474b8fb522a23ae28c3cf151cf22f7c5a78da7174a2eac8404dfd96f23b4c6c14d0d97ee001c68681951bfa41e26c1ccbf239e32bc8448eeb20722de48de8c771c1a470c75783331efa3bfc3c98e79177a1e446c191d120ba461c65f8f151ae238348e1879323a23abc1998bdf17763b547958e9503a611c42128f6916c62dac5b78b73176a44046c08b83169e2d347e98eb71d72305c77f8b8902623c247f68e191cae312c0a58f2ea30f461c68f84251d2a3b7c8108eed1e2a2fdc73c865f239e2f7c6d38caf0f22001c0e98b8902623c046d98fd7176a3afc2128f111e522e847ca8d0d20f2338c35a864524b13df65fb8caf093e337c7be90429e533c545d590809faf3c546b88d3d02623c046dd81d31fae2c5c32f8bdf17062d3c7f68fd31cae3ca47228b40a37b2ef4779925d23262de45dd8f35237a2fdc78a8cbf1d362eec79a905d1cf22b041e78b4f1de62f7c7068bbd195e1e4423880c9176a3afc2128e951daa41a46498df51c223e5483c8cb1204646b4722815118b141a646f8e0d177a3d1c6058c0920d22b0473c8de30dfa443c75c87931d1e320461584e9228600348b39070a37b3b7c74a8d1f0849464e65f8b6116d23e2a92eccbf1ee6497262ccc591e212ed68c98bb49efb1f8442d90789e8f32fc7798b61229d3bae7758cbf239e2ef45dd8caf211239144fb87a5067a3d1c65f833d0f4a473c5de8bbb195e42247be8c8119063bfc8de8f351ee633ac75c889d1f853df670687a513ee473c6579089000e3df4560918b1d5e0ccc6b78eff237a)) (q (ReplayFast.packedGroup 6 0x2fcc5fd91d91b1e421c6a58d831a0e36ec77f903913763c2a5c0d125225a2e045d08b99214a3e3c6f58e0d1d263ad477f92671e0634840329218a333466457f4c67a50632c471792131bda2de45978b11251e2c4c79a8ea317260f9c8928e2718ce42947168cbf19620e0c61f4e2d9f4230ac6f1887318f63e3c8178e2d1bd62f92633ccbf19622cbc5888b131e6a319c9419121242637b45bc8b2f16224a3c5898f351d4632c47178b93224e395c4398bad1c9a3f3c5fb912b23b23bfa633cfa1070630fa658d283224232fc78a8bf7242637b45bc8b2f16224a3c5898f351d4621cc6d28dcf18f632c46338c6919b22dfc6318c6517262c3495091c10cca1d647138e571c5a42945d6912b14e22cc47268ceb205e420400681f31802398c75690431dfe48747338ced207243ec707833d1b41319678a8cbf18c6484c6f68b79165e2c449478b131e6a3a8c6588b7f19b2319c6d28dcf1cf22d3c6329245214a2e649538bcf21022f8451585c714e233ac8588c3f197e2fdc7138c7b10e640bc0f98ead001a35dc3c590010a92391493c902b1c92486c8a28f9b23aa341a90dd21b242a177c3a38d831fee40e2858cf15242637b45bc8b2f16224a3c5898f351d4632c46328da51cf22d3c92290a516fe373c5cc8bcf254e352c66c921d1d5632947b14e2da5062fdc9508e27161a2c44751887318f647fc817800d1d1e3b645f58bf317f647646c18cb71c5a40e290acb9925124a52922ccbf1c4e319c4398c7b23fe40bc9228cea98cb2fdc65f8ded16f22cbc6d2921316224a3c5898f351d4632c45bf8e79169e352c66c8c65242a2e648528eb517ee476477f5215a5062e9c8924d4b9e2a373c5d08d4aa4cf32fc61f4c6397ee32fc9098ded16f22cbc588928f16263cd47518cb116fe33646348c6718ca318c4398c7b1f420e2c9338cbf16f22cbc5888b131e6a3e849098ded251e3a8c6588c67242a389c8588c9719d548569418b9316223a8c5d39124a4cf499c90a8ceb14e242946ff928d23ce0f0c78f91371eee33a485a874d18c240c42029223204e02b43888e84a06332fc61f5215997e2cbc9479213236230fa933ccbf165e484c9478b131e6a2c447d0887318f640bc0068e8f24ce32fc597928f242a484a933cceb23ce29c485251e79bfe3a7a90ad1b1187d491665f8bf716fe33646328dcf03022fac5f98bfb23b2360c81c924517422e6477f8eb52149491678a8bf716fe336495390811d562f6c8a28efe9af72e4c5d392889d4736f47518fa0996332c49098b2f251e21cc5888d7b1af237b4922921523ce4a84713921316f235ec6bc8b2f16222c4c79a928f10e632c49339039242a479c6f69245206238b465f92131af635e45978b11251e21cc658921523ce36342a48c3e9b1b44845fb9215242637b45bc8b2f1af635e49478b131e6a32c49229267207240c44398c7b1b1a32947558d051f0646ac1e18ccd20e53416852912b1a0a3bfc690833d1a72234c8708b29199a190a6c6ccb124ce40e49098c7b16f22cbc9478d8d242a37b46bd8d7916263cd4922903110e6329c8528f83236649c48d583c306ee33a4857902b226a00d43214e2da5063c5465f8bf72382395c7168da51622373c6758d9914e242946f18ba917d62fcc8ec8d8f210e3bfc6dd810b22ba4624706879317aa3e3c804929d0f2231c46fd90030f4a3ef2653cf15197e44846f68b932072484c5978da51b9e27b479c8b31179e44ac61f8ca7224213fc6828eff1ec62fb46a24ca79d56329c7b15215997e2fdc9098ded16f22cbc6bd8d79251e2c4c79a8cb1248a499c81c9031162238845648661184242945388ceb242a39b48ec912b1dfd49e66f892789cdb2fdc65f887318f630ac736878b001a07cc6748d771cf63e1c6f28ce118ea3eee6f58fbaa06344845fb8cbf10e62c4463d8e21106240c47148ac90cc242945cc8a711e7233ac7268b0f242a1e2c6748d55250631ec8e089431cae3f326aace7b228a3e1a818d28317ee32fc890883110e62c4463d91e7254247047138e5720621e2c0f98ce91d5a190c7af849f1f0e336c6a18c051c9a2eb485251e798f609dc674878b23cd499e9229213165e4a3c4398b131e6a37b463d9267243a3554597928f1ee22b2479e4f719e2a37b492292a11c4e2e4c9098b2f251e2c4c79a9267243a32c44398da51b9e31ec7b88bb7179e4a5479e8b531062127c7d38d629ee34a0c89092451bda470472b92a11c4e484c597928f16263cd4933921d10e63dc45fb921316f22cbc94788731bda31ec5f98d8317fa008467891890f260f0c67486431ebe3b027b8d0a5175a39347b8849f1e7935566aa8ac91e79355613b8ce90f163a727b8cc7b0c8633a43c582351ee240ba6c1cbf719ee360a933d2831e2a2fdc6d28dcf1742499c95091c11c4e0814473810b19ee457489590a51c1a3e3c5a98bcf1b05499e78a8ba11b4a373c73c8b4f17b62eac8404d839b064222895d121175a13fc65452459962484c597928f10e62c4c79a8b111af635e463d8fa1071649149418bf7197e2cbc5888b131e6a3e84658928f1bda484c5c98ba7224e44947138bfb23b2363c8449039187e2fdc65f84051cae0e2c4398c7b22561e2c0f98ce9215e42d485c902b24ce3ab432180350a1a33346aa8f87226a20c46959158a25721cc63d912aa48b) (ReplayFast.packedGroup 6 0x46ce5bc91b2a2b72de48ad4f51997e3d425f8ccbf16f22fc28e0d2832381430e65f90c29b3f3a6c6cf4b5596aa3c527c5ccbf1f15364e65f8d929ae74a0c6b94e7f997e39fa953d2a71e292d1e5a38f149a5b3a6c696525fa4be3c52943d2871e29327664e8f1498b7316c78a5265a4ca3c528bfd17f1e292e265c48f14a3e32fdc65f91f0a4532fdc91451f3997e47ca8e5cbf7239533ae65f8cea975b44845d6529d97ee32fc94e52059ae24812586d28316192f3e5e78f14a47732fc5bc923aa4932fdc65f924896a32fdc65f8b5099cb2de4672528ba5064a2a77bcbf71ded49a65fb9268a46b2fdc91a51d1997e4742929d2531e292c5665f8b7916293f9e7f38f149df32fdc77c51d997ee4762733cbf71ccd45f68be8f14a283450478a505d9e224172656cb791959341e5fb8b791a0d41e65bc8bf720f141ee5bc8bf720f542665fb8b79213141de5fb8cbf20ed3e1e65f8bf71f0d425e5fb8cbf212d43a65fb8cbf21d1437665f8bf721b933065fb8cbf198141b65bc906ca0c732fc8314c5d96f231727a7cf4f20b93b7e76f8bbaa2872de48a1509396f2424a848ccbf21213c3665f8f0ca20f32fc8835109997e44228cbccbf232d46b665f91ac9e072fdc7815087a10e3c52765cecb1e2942068408f149a432fdc6904bd99ae22f6279cd1211e7135ae8908d6aa25b4a0c8965129a50644a2812d26f2049449e9419126a24b4a0c8924fed9ae23fb269ecd3d1fc93b266b88ec89fc735c47f14d5f9ae2357a7b1cbf71ec62efc77f4bcd997e2fdc6698cdb212d41f65bc8bf719aa0afc83e519f96f2450c8cf50678a92419a66ecbf719a6337477c50118a6a4042758c5c11d6136ce78a8bd71cf22e5c6d28d3109fe2cd48a08b311b6336c46d98bcc980735c47f68c031abd2d763b28b5ca0bb41745ddcb79197e2eec8268fb51e6a3dcc5888eb9162630fc3018cb0a09b32fc826928317ee3c545898e27165e484c698925d17763cd47b98b111d722e5437e925516563f648c28d61169e36946e78bcf174e44948948dc51cae42945d58beb17e6347c8ec8d8f1a964a9c6c184251dfe32dc7558c831efe478a588cb2f16222eec79a928f197e2c4c0a38c3ea51f4a3c7da4bbb977632a2947ccbf16264a3c6e38ceb046e30fa947d28324ba2e4c5898e27174e4492589ccbf24ba484c5978b1116264a3c74b8f3517823ae4615912f19ea3ed47a98cbf19de30fa7a9d0a51bc632047a9878b15fe00346488d771d1e3efc46f819f18423e847dd8dbd21423cb46bd4cef9b1e2fdc65f8b2f1d2e2f0475c8cef191249745898f35162244ac78a8bf7165e484c6988b4f24ba2e446d28b1319ea3ed46e78bcf1c022f1c8ec91cea2573e8489591d91dfd30465fb8c1110be3bfa700ccbf25062fdc8978e0116f22cbc94785491d2e2f0475c84e9242634c492e8b91162633d47da8dc5185637dc81a863d06aa35ec0378ec711a606441be8d77165243b46678e5d204e37a47178abd224e3e3483e4ec7997e2fdc597928f1d2e2f0475c912f09d215247008ec71bce34bc5fb8cbf1fb643740378f6d21b534be6ef92791a5e30ac6fb90350e9a3c948328cbf250623dc5978e9717823ae4947912f185613a481a83550e9a3c947008549162633d47da8dc524ba2e4472e82a71eee2ca40e181db198e333c23c8ffd200a395c8938e2f20de344c64f5065a12e120c56b90651c6240a26bdcd7b22d9397665f8f1517ee4a0c8978e01242634c45978b4f24ba2e446d28b1319ea3ed46e78bcf1b8a3a5c5e08eb920523974529887b1c5e43ec8939089246d37de5fb8cbf1c021e2c0068f771f0e35dc0378ec721b6379c7b64cef997e3c545978b1319ea3ed49098d311ea633bc5a78dcf1b4a49745c8878b19223a5c5e08eb918564a3c8978df715fe00346bb85491f7642545c78bab210133be65f8c3e9ea732fc597928f1d2e2f0475c8c2b205e13a461f4cf5997e2cbc9478e9717823ae48979213187e3e4665f8bf7190a30ac2748df71e9a40bc7c888d50f1633d46698ef8a25f32fc5bc8b2f1d2e2f0475c8b131e6a484c9478b1119d644bc65f8b2f16222c4c79a8ceb1ea632fc92e8b9316f22cbc9478e9717823ae461f921319de2fdc8ec4cef9b1e3c546158c8109d240bc6988b4f174a36945e78fb91756352a7a9ca71214944be7da8c93191629c48524fb9997e00347478de31dfe337c65b912f1f71322e5fb8cbf190a30ac6f18e051916237c60e902f0f162bfc65690a11f0d321e6438cdf1a863d4c1994bc19e2a484c6988b2f169e2e9492e8b9517564a9c5fd8bc119de47648e74cb19c422cbc5898f3516224392796cbf7197e0d546f18c811c163cb47cc878b15fe237c84a8ce11f0d49769098b2f16263cd492e5213a42632fc6588c49187d484e9418cbf17ee484c6338c2b196238bc6f68b79165e2c449478b131e6a3a8c4398b81197e484c6338b79165e39e46588ded251e2c4c79a8c3f197e3c545fb8c2b18f621cc81781f315fe2d3c5888ea31b4a373c0328f0b25063c546278c5700ca30ac63d8873205e3e9430f81f31d5a00346bb8aff1c5e3a8c6e791ff200249e46fb90a51732449c9448bcf1cae466472b8355067a41042629284a33340e48cc8e1117fa338c69990951b06068c47392510c7a4122785cceb1b3206045d48bab17d6)))) (q (q (q (ReplayFast.packedGroup 6 0x3c565608e791e2a49ac7bc8e0922b93de674a8ac1032a31e488e80070f0a3de47738ac119522f1c6d98c8b18aa476477f4c8b9b1e425a7bcc4931dbd49ae81083371d713c5672b922917de49ac78a4bef97de49a45fd91cea2bb2fac5f9915c9ba32ce47268c931ba232147bc814719163a547268c851ef245a46c78e091a1a3e948ec8bfb028e310c71c91cf16963b7a645cc8b1dad374682b8b391c9a374459c8e4d1582376459c8e4d18f23de4643819518f22ce47268ac122a2001c5ea927d2481454688e8e0922d137666988b4f1bb231fc702910d17aa361c9148b971df137466e88e79190e45426e8ceef18fe38148868c8717aa361a8cfcd310e5e467a7bccd5d16323b4c7a88bd524f92ce65608da51aba2c6459c8f791a622d3c6e88e21190a30ac7448ef322d2321c5b08b6917562e948ec8e091aae477c77f8f0d0e2a13a40a390331ce242aa6e8cf7916722b046ae8b1917362ce47bc8dd11a613a265608d31169e2e4477c4b9b9e8e2e6c75c4dd197222b045a78ef997562e949538ca89b3f367c82e4f7996723de474a8c7915823be474a8ac11ba2051c91381f31d023a245f58bf31c1245726e8c4931dbd3be67698fa51886124c76f4f799672321c7bc51df973a36c65ed90809cf7051c58b80071f4a471a7bcce951ef22b048b48e091cf62b046d88ca89cf72e6c75c902121c2124c76f50e188d6065463c911d000e438473d8af51cc60edc3c28b5d21d22b24335913d23be3be466591149b632e445a78da51b62497a7bccac11cf23de472b92291b6640bc6e84f799cf22eb46058c091ef235e45fd8d8f22d247ec8ec8e09071646dc143878515ea424c7ed8405204e21ec77e4f799ef2408469f502fa4d22fec8e74f799d2a357458c91091582124c76f8a7116c22fac5f98d5b1ef21c048ae4bef9a422f9c8e74b3999262ce46ae8b1917de30ac64d8f511b1e45a40a38e091a1a3e948174bef97de321c8a84bef990e39e45608d5d163249045f786611c0a31e40ca911d000e2f548884bef9da640848f98bd51f06460c5b08d5a96732ce46158c851dae378c7028c8b028e3b4c5ea8c5d247633247308f9096732b046988b4f1bb2321c63f8d8717aa49f45fd8d8f22d247644f18efc9f23334c8744ed79d2a32145608d5d16323a1c7a89169190e44240a38b611c123b5c7c880071ab63e9406492271dbd48d68e792352529361e0038ed31c0a31fc6c34dd9a0ae34c47778d439d0e2d845d58ba51952465c9538ff5972a3ae28a8cc7922a22b045a78c791aba2c647438f5117f6363c8b481951fea2d845d58ba523b232a4704911d232e4a9c68687851d723b9c5d18d431dfd37465cb8da51a422f9c8e78bd71fc60c8420f915d1ba237648408b3922812f9e5f38bef22b9490663c8da51aba2c647438f5117f6363c8b4819516c22eac5d291d919523824686911d232e3bf477387851d722e545a4908117ae3bfc23f849f1f2d321e5f58c869feb363c8ec8efca2a3381433091511da62f5488851518cc2381463c8195223a001c5ea91109937326c8a89020990f45a45f986c70c8a397a74ace951a3f347c2124f399b9606f479c4b17832a396a8a3ccdf02c6451a8c0d1811d6e2c5a94dcd31016a39e293fcf1f20d92c566158715162a49fa7f3d1d10f0a435a926cc271862424a860d04306663b9c75790c11da6493285ec59312d642f27c5c43117852c3658691bea2032fcc5fd8beb1b05416682c8d7916d22d848808b191f1544065b091009abb2d848804de997b6197c7f64fab8ea23fb2903c3271e7134d669a920699b7385c7578cda961b2c348fd4e038ea630d470187411bd23eaa735d21d1d5533268858cc9222141b66048c0b20d9362e28f8d8aa20f2f6c5cb9080a0ab31e470289d3222143e68108eb8984b309461190f8a0334064836500d936a1cbc80b4f2199423c848065017a02e442a672d0a121d1413e649904f19c93b7676e9057a0ae415458c91071cd6357271ccc2b0e2a358a5d9caab246a3bfa817c87318f640ba594c549130211ac5948bb29a0f43bc6c58e391a0d36766ce8fe6a12b375492f4c1d90e646b260fce1719b532b629a8c811bc632b460f8c1d22221e4c1e18eaf2286428424e909519c21cbc94d8f86995b14d46408de3178639cc57f81f3195a237c660d0a1198146b63308c2b1ce637ac3308c771886378c57f90a123e146ce63b90d12365487e32f921f1dd32f6c7f650538dfa3ae2652ceab1d1a32947b14c0fa43a3bfc81c8d2124a6399a8adceaf0666456a66dccdb0666303c829525ba032424a8bdce7122f53a7e2b7921f1fd9326e6058c091c0a326c74f8f1f20d93b1670b8ec49a8711fc66f8d43208618f453d925b213146e609791b91dd2351a6c9cd931d0e3bc48d68c87237d352669a8d48a4bf0f3c92f4d718316025c84c501b95e23fb262ac80518a93bae3c88eeb0a3e3e7a651c2a1194547068df91c123f52d565eb8e79172e3694698917f12da2ce47f1832121012d1e6d38b91064e372c6b58b4722822d5480d4b799baa25b43ae90249f732de47dc4c8b96f2322a643cb79190d3e5e5bc8f969a1b2de46864f7d96f23df2625cb791895485e6b89216a4df49bc7fa4c37997e30da941d28324812fde5fb8b7922893b4e5bc8ed29db732fc76d5211a4223c52662cd711989) (ReplayFast.packedGroup 6 0x47648808eab15b646348728cdb1f2a352c77f520f9aba2c64743910916c23adc6ad889d1d7145f61028cf697131e4463b8e0f176e2f1c8c8905d171245f45c78bdd19f23bfc9078f7d1ebe3bf267cccf91cce425c70a8ccf20093b4e6ae8b191da62edc560846b167231dc7068661175647646c78efd13c6470c1e18eaf19d20ccc66e849f18d133766d28ba51dfe2e5c5eb8b31210131a68218c691eca337259ccb61174e2ce27eece0f0e0225447ee4c3b98763b7c74391970dfa3ae261dcce11c2e383c380876518753b4e7698f5117aa31dc706866122212ce66ae8b251daa2c648528e871f2a465c9318b931d7218ec9454f219e4245a27cecc2b1f393c867908b391aba321c69890a9190a48a45f7873724d22fec6f44c859aba2ce47908c851aba2ce47908c871a62444c5ae8dd11c1239343748edf0e02445c8108d3e9c1335745ae8dd11c12324c64e905d1c32377c69f9021197a3f9c61b8edb23e6323c635907496bb29c45ae51139aba3c848898b3918363c82889d1131dbd32166428d47222637446ee8edea22f382486191d10c0600140c887852006445c6279278983738246ae8d471ba21c048808eab0eca385c6708c3b8d5230ea8f9d1d10c06194c3c291169ba32c646e891f318362d8488150a996323bcc8c94c87990e3c8459c90a896bb26145b850a99aba42a476f9113892614645b850a9a152357458c8e0918f23f9c8f98ddd16c246026eece0918de0acc380800715ea35dc6ee4d47930a29c45b850a99c1231e47f390211a7d3c867909168a33f30ac6f1853519921e4c1e18eaf1d1e467c854849d001a351c8898bc2a3532e5c90f4f219aba2ce46398f21190e357458c8e0918fe3f9c8f98de3192632a48d48b5d1dbe39bc4f1820921d231bc6e880c902962dc2737cc9318fe38247f38b5d1dbe2c648f98e6f1ba203240a58b70a35335747048c7f1fce408475c91a91aba382463f8fe720423ae458c91f319423b146e851a9a3523b7a6f4cb971cae37a47c24b5d92a22d72737d1391cde31ba74ace951cfd32fe74a8cbf2349417668f905c9dab3a5476a50579de2415a7a7cd1f1e9d3b7e74a8ede96e32dc45b68fd2a20b441476e4fb19f62415a777ceef20ad46a65b68b710c0e1bf47e94ec59aba3e425aecde3185614d4754910b0f260f0c757919f16ba4284854849d1a8e425c889c96b22253e465b68b71113a3e42639cb191d0e464a790d1691e422ce46438e091c9a31e46ae8b191fce3d446398e9516da2dc463c8e0916323f9c8f98c9318563b148d48c6f185a374476f80c9203131ce74a8c791c1235747f390211d7231cc5b68b7118f2382458c8fe723e632846e8889d0f423f4a639cedf1c123f9c6394d099a1230c285ecd1f083e1eac7328f4f1a1e42f27c8c7a11fa5309e77f8cf91ec53c866438b3922d23a545b68b7118f2324c6ae8b191c123f9c7a891f31bc63c84613895113c6082476f90e91f2231bc6e880c920313e465b68b711aba408475c86070dfa3f4a613ce9516da2dc463c8e091aba2c647f391f31926309c68f8f21178e31e47048fe7192632847c8905d193a39e48c18e0918f23aa42688cb92215309e76f8c2718563b146378dd10192052c7e94c2796da2dc46ae8e091fce408475c86fd0c0e3f4a685cd0b1a1249327d5cba31f553e168b69039195e422280cc14b1fa5413e58c91fb1af2464a639cb6d16e235748108eb90dfa181c7e950e99a3e2f1c003878519ca43a46398cf9249a3bfc70c8b8920b93e466f18e190c1a400c3c885a717aa49348798f909e433574790904f13c62b6c79e8eaaa09f3a545b68b7118562c6463c8e091fce47cc6498ec5235231bc6168edf1ba203240a58fd299cb001c6728784985b30ac6f18e0918f2442c7218c2d209d3b166f180070f0a3b145ea90a121e643a2790ce9516da2dc463c8e091e423b7c6ae8fe720423ae437e86071fa53b166708ec49e4331e47048fe7230632864a88de31c12324c65087010f262f5478f8f2111a6001c80c8f85184e30a44088b8f19a6338c6908ce319c2334c0f98c25181213bc1be89e51c16425c84c84fd035a33346688ca1201a0f0c6988ce91cb215943a08fff1ca634e2690c793194206b44a884db060e45b45fd8efd1cce34846e9925315a639a47238ecaa307357458c91f32042460c6e8cb611ab52ce674a8ac1167239346e88bef24d63b9c59c8dd124d62fbc5cd8c85028e489c0038e5b21ae23547048f9317e639925cdcb391ba249ac6ae8ac1173634c45608b4f17223be2773ced31dce2f9c74a906d21de3b4c7828d5d163247cc8108ac11a6239346058c931c1231742498b3517963b7c5388d9f200637e468c9011190a30ac397923aa023404469f4c5d9c1241b47408ed318ba357458c91f3204234c45608c931a7e3214615922718de407c7308e271f6636748c04be79a422f9c8e7849309fe3b7c8a38efea44f3a546158c8519263e9462e92271c72398476f847b0dd239aa5cdcb19173533e67818cf917da39926cfcd1f1c8a1c043068d9f1ab53c562f29098a4d72fbc9358f151cf649aa78ace951da63e9463c8ac10926310c76f4bef97de48a2935d26b1e2a2fbc9144f159e2a43848b4526ba04234fa5f7c4ff17dd438674a8ac11c1243842498edea32338648c84f1595823c545a78b911df1)) (q (ReplayFast.packedGroup 6 0x2fac5f991d91a963bfc8c5c7e110b6397a921d24313c647645fd8d8f1df9490e72b8e791e422e949218b931a6231dc5608da5181630248c5879321262d845d38bab2252449c7138dc724e235e48e091af22063ae45a48f97210149c67138b611aba2c648cb92631d7249c42a88f6ea48739e45608da5197e2eac5fd91d91b1e3ae45ca8b492102490c7cbcd8f23b234c463b918b0f263abc74783331f2e2f5c6544f979dfe1f8483e8f96a1f315447c2827905fe397a907cd5d241e31cc87c906322ba47648795063a3b23c84907915d1aba31cc8318d7917f6363c9218bfb23a639e2831cd5d1632464a65dccbb22be418a879cd5d164a3b5479090591f2a43cc726895113c6082476f8bfb1dfa3bfc3fb917d17423ba2879cf2121e638346408de31e42363c9058d5d164a3b545d38d8f17f6422482c8f9517263204728928b1c4e430c747800d240a30ac64083551ac5481681c885f240a45347a750c39c1a3204885520b9dfe3c6c9058cdf066618044bf8b152186398c6fa8e111be6401484c8c4b1a2a048486050f39aba363c5fd90a921e62ef477e50f39b1e2fec8798efc977b2f543c8812311a61e4c8e88c2b1aba42a47068bbd13a644ec29a8e431f3230bc7ee9036a2772f543c887932276362c84c528b9c1a44a49458c111ba23e1489c8bd511a61e4459e4f85a52a2edc7c24b3d867a19f459e50f9a2d247649078d5d18e643e473c8b4d164a3b5479090591f2a3f1c5cf8ba517f62eac95391ce9f8f357475c9021197a3f1a87ccf2121f247645a68d5d164a3b5482c8f9517262e9466d8bab254d336e5fd91cea1f33c8487c8cdb13c647645db8d8f1df9336e8ec8bb723a635e46ae8cdaa1f347645fd91ce969b35745a78b4d1faa43e28e9cd311b1e474c77e8b0d21e63e143c98bd51dd644ec78a51d39a6231dc7068de323a61e4c1e18bd51eee1e4470b909710f6380c88a4e17a3a2385c6708c35249a384484c4cdb9632464a907cf211aba2c645608da5241e34c45a78cdb1de6336c9078f2122ba2b046988b4f1a7a3aa476f80c9163e2e4c77c4b1f958234c45a78d5d164a3b5458c8f951d2a33ac8ec8ef9163e2e5c77f4d3d95822d3c6ae8b19164a3b545d290a51ea23e542748b9317564a9c69e4ef39dde3bcc7d89169237e2d845b48bab23b2355c6a58f0d1dfe13a41048fce9d5332047068ea912a213a493f910c99b72b049078d31169e3c846ae8b1919b6483c6988f2115822d3c7fa8ac1169e2e4c77c4cdb9f623d1c8df8bc99d722e7c77c517d91ce45f27faccbf1fea3be2907d15d241e32a46058c091e422f2466d91890f26424c8c48e8f001a2f543c883af11a60f0c6748eaf0f2619847068c7b10e62f1c72691ad1f9e471c76f8c45189204c485c8f5f1dfe3d8c67c8ccf199a3c0c5f1907f1cc9336e790920f19522f244398bb7158236946ae8cdb1cf22d3c83b4bc997922edc5e38e4d1582302c6048e3d231a1e4c84992471c9a4634757833317aa1e4c63b8bcb17922f1c7cf8edf026247646c78eff1efa425a923c46b231a2f543c883c319d21e4c3308e0d18ee491c84b8c61189e01945ad9099177a2ff467c90b898c3491c630913d1996445688a90989f3f46345ea879111a63024605879321262b046d28d5d16322c9476a8ba51f3e43947ca8b6117522eac5c9908116922cdc75c90871b8e440a71ecda51aba2c9476a8ba5214a3a1c7ca8b611756465c75c8b49173e4202907d20f1e4238f473c8b2122ba2b045a78bb710e636946ae90772312311c93f4b219c7a3c84590915ca41f45745608da518163024790920f1582302c6048f2119523b4c63e86611f061e4c1e18bd51d5e424c67488d30f220ccc23585491fba42e476f87871b1e4a748c88b89193a417263eced3176e2b046d28d5d16322c9476a8ba5214a3a1c7a88f951b1e4424235854917262d845d591d91d6e3bf475c8b4921022e3c5eb8eff18fa11fc24f9043046a1bf45ad8edea41f39e45a7920f187631dc3308f830f260f0c5ea8eaf212633a4469879108d615249238fdd253a3b7c8c8905d193a1bf475c8cbf175647648808d4b1d56307c77f4f9f8a923f7283bcb251daa42947ca8d8f175647646a58efd1dfe11fc7e74b21985639e463d88731816302469e8e0d0cc246247c7879307863abc747909319d200346228c49248e2f0c85c8c61136a113c6668b2120ed34f65608b4f1b4a35745928ed5214a3e545d591d92202352c7558eff0afa3f3a71ac0c91dbd38f68ae8c0b1812336c8c48793212632a4623cbc723123a3c0068bd50f220f0c67487930cc231ec4398ac1188e30ac8e38edf1786311462487871c7a42e47af8e35253a425c69e8ccf1c8a3e7a66dcac11aba2c645928ed51e422e9485290571d0e3d447ca8bfb1b1e44245c98b61174e2ea48ec8cdb1b7636946e38d99210e4a246ed8f8520ba1e9477b4dbba13a356a66dd1d917f6473a84ecd9123622c347b74d5f97ae21e43d58d5ea0a7032484e905298772b045a78d5d16322c9476a8ba5214a3a1c7ca910916c22eac8808eb71d722e7c9538c3b1d55483e5608e79181630249078c771c1a198466d8bc7193a497c82e8dbb1b821e4c1e18bd5212633a43c8846b248e4a7484b9003200a312c2f287c91a66426266dce791aba31dc5608b4f1b4a2c9476a8b191756) (ReplayFast.packedGroup 6 0x2fac5f991d92202397c79b90391dfe25b45eb8b971fc63a7c3d58edf1ce63d3a605cdc11816395c9078fc7172a2fac5f991d91cbe3cdc7c28eff0ea225b45eb8fec9f073e5474a8cbf20b247646c792931dfa237c7c19265212a2d3c76f896d1df23fd477f8b8d09d247c474e4f83a0b24a4c6ae8b191a6211ac7c18d3120b2357458c90d1183a33ac0648ede9f073ae48728f830a920f0c5ad8e8e9d6f32a45db8da7241e35745928ed5163242947438f511a4631cc7ca8d8f16c22eac5d28beb17e6476477e8eb7212a2d3c8838e4d1a863bfc2748f371f9d3ade9078eb71cae3cdc5aa8efe9d6f34c423581951aba2c648848eb71ce2369c5ca8b4921022e3c5eb8eff113a127c6ad8e071ef6058c7474e719d7239c46158f4d1dbe03249314d0b9ae2342c6074d2b9c0a31fc5db8c27239617542568d2b1dfa442c66a8f32998b395c9328edf17be25b48bf8b97198a46a47f18fed1e06241c9088e5e9e373e2c72b920f169a3c6c80d90bd1a5a3f1c5ca8ef89a5b499476f8c7f1926378c56090951a5a393482e927d05be1e4c757914306662f349528c40979b2f1c6139097179a058c66a8d4ea0372f7c4b6917f172e406a7c5d20f24ca3b7c7028c7f1926378c6c38fe71f163c6c74c919f22da46a46138cdf0baa2c528d4ce5512da46a27c5cd87169a3f1c5ca8ef89b0f31fc9078ac11b0e42545ea8e4d24f939ce0538c2b1c0a31fc6498de31ce63e2c4e98aff198207ca85ecbb320723e148e5921c9e0745b47c289d3035a415478190bd0785302e9078dd51582302c76f888518b61e1c8a08bdd17e647645da4dc19a6238145db8da7178e483c6ae8dc117562e948ec8d8f1dfa328c77f8bd7172e42045a9918318de454c6e88edf1b9a11646af5183a3b234c45db8d8f1dfa328c77f8e0518fe37047f3920f1f8e460c7d58d851dbd46f68de8f029abf34c45db8e5512da2f5c5cb8cc51abe3a7c5bc8f4f1b061d3481c901f038245ea8a9cd311c0a31fc6498de30a6a31e482a915319ca2cb26c2d20f1aba316c3038b709f57381463f8c931bc62f1c4b68bd7198a3eac6c280070f0a2bd45ea8d7720aa33948b68c231142496a6c2ce051b0a47144f98e651e063e127d5c94b1f5537067028c7f1b0e2f546e04e8f8dfa3b7a89cce05056644e263ccc2b192631e43c98bd51d5e3a3c8508007001a44748e28bc320f6275c8a54e35913a1e845b851b3958246cc60e8e3519d531be7028c7f18de0acc0038af51d023e946bb8cbaa33f06b48cf4ca39c0a31fc1508cb31946456c58e4ca393a6328a58ece0518fe1e4c3c28b1ca36f46dc14b8c19000d441e5d28bab220d41e60c5809720f1397e2ad845b1cbd302e69886611c0a31e46058c0918be1e4c1e18bd51d5e4234745908f212633a4003819508d63acc7af9249188a2d6c9108f8719ae338435480251a6a340c898907b046634445b24e719a6231e46218e71162d483e9078c7b1cae3c846e28b99174e449a790cc7b241e3c845d28e95197e2eac8ec915d23164a4c77f91df1b6632a28efcb7d169e477a63dd20f1aba2c9476a8f21174a31ec82c8f9522ba32a46a38dd11a82383c8ec8d8f17f63bf46e28b99174e44947139101251240e45d48b7d0a3e19ac683837d02563ac482e8ddb210e368c8054d419dbe124c28c8b7096d308ec19b8b7098f7483c5608c7b17322da45a78ef896d3483c63d8b991b8a2b045b08b69174e2fac5f99289224e44948008d41119e433c7108beb17e631ec9078b991b8a2e9c8939289158240046a0827d220240e48ec8eff1a6245746c78bfb16c239e458591971af23f2c71291fb1b7e447a8fdcefd23f6124c24f847f10f63b7c8758eea9f972d849078a712205388669f8e2114e23f2a800cdb319512ca619288a1165131ee560920f1aba2c645928ed51e4246fc7ca8e95197e35e45b0915d221231ec8008ebb15822d3c5c88ef89d773aec8c08d910e02124c76f50019a7e483a63dcb191a6239e469f8c7b1856351c675900123621c048828edf07ae2eb2907cd5d164a3b54790920f1cae369482c8c731f2a31dc6a58c81174e2fec8ec8d8f22ba462c8d78e0d1dfe2e8489391291b8e389c89c8dd09a9731dc6ae8b251daa3c846d290591f2a483c72b8fc7169a2e7c5d3915d1a9636b48935139a0ae44e28d7ce4d196e458477f8edf174246ba63bcd5d1e423694639920f22ba35745928ed520b23e5473c8b931a6231dc72b8b191c1a464c73c8b931cae2e9c5f58bf323b243e489451939f8e2e9c8c99129224e35e47138dc72382374414b8fbf20af2f547478f1f11a6003465d4da5a41e3c846ae8ac11b4a415c5a792711b62457282bd20f1cae3c846988e7920ae490c8ae8873235a3b7c61591b3158235745928ed5163238347c78e2722d23e545c98ba7225145a60648ceaa487490c8ae50579cf234c49078e571e4235745928ed51632429482b8e871ea23e548b4910917262d845d38beb17e647648cb9129224e371c6ad909d21f23ae28d7cbdb0fee3fb2829cc7715823e0c8298edf22c23d126d8cac1169e36946a58ac1169e36946ae8b19164a3b545d291bf1f2a3a5465f8d7916c22eac8ec910923163bfc5ed8db121023ae45cb84e91d7646b48d98edf0192356a8c5cbf317d6462a6d8cba31b6149c65928ed5214a3e548b48d4b9756))) (q (q (ReplayFast.packedGroup 6 0x43745a38bdd19ed3cf66d38d311f8e322462181f31d5a315479e8e8d19be3aaa6d3ceb7164a2e649078da7174e4a0a7e3ceb71aba3f1c75b8ac11daa3adc5928b9916d23adc5928b9916fa2d3477c4b7da41e2c946b98ac11d6e2e646e78dcb16fa29c469f8b3116c240845e792071a623adc5928b99241e372c714929b224e4a2401091bd19ee3bf45948f84a40f481c6544b699cf22d3477c4fc796d23f1a76ac4931dbd369e5928da7241d2c966ae8b251daa378c5d590591f2a3f8c6ae920f1d6e372c77f8de3175635745928ed520b23e545c88bb71cae483c75b8e55250e30ac6528b9d0926487c5388edf252a2fc46e84eff96e230ac6b58b9d23b23bfa5d5cde3241e3adc5608bab1a3a4a1c6544bab95823adc5d58d229bc7378c560920f1d6e372c5be8ca91baa0c9c59a9141170e2ccc5d4908696c32d848814bb79aba2c9476a8bb717b62edc5d28ac11d6e483c68e928719512f6e82c8f9517b63f8e75b8d5d1fc63adc6ae8beb17e6351c79b8f9d1ba13f8e76f84930a322dc25edcd5d17b62dc49078eb71b9630ac6b58b9d23b23bfa5edcb91241e3adc72a8d5d250e30ac6528b9d09262f6c90f8a711dbe3f8c94a8dd117a248d45f84b919d6e483c6ae8e79172230ac79c8eb723b2400477f4f399e722dc2615ceb7241e02dc1938ca499bf1c5466f8c2b1912310c47686a9237134766448ac11d6e34c424987151dbe34740f98ead18aa2fec8ec8d8f1df92e965608eb71a462eae5d58ba523b2477c77f4d239582348c8008eb69a47476477f4bb7976e348c7e34de39f8e348e75b8d5d04760cdc5b84bb79582483c75b8dcb16fa32a46ea8327166a45045998b871752421a90ecd6b16e1329690e8ca49d6f483c75b8ca9176e348c6f18d031902372472b810b09ae00840d391bd1f0a33dc77f8cb71dfa30146548bb7241e3adc6e491bd0042069c67b8efd02163bfc6918cb71a06135c7c288311cae32044e9849f208a0ccc7578ed8980b337c6028b151bd633226e4cd231a0632046548bc71d6e483c6e49049174239e438a92651856337c76f85d51d4e336484b90dd15fe1e4c94b8c14974347645d04dc99b923adc6ae8cc3215133666f18cd919aa353c1998eaf252e4312753c5d513a63a9c62a4ba19d6e483c77f8ba1174e4a0a6e4cd2319522edc9078eb71b92395c08584d70042069c8de8f8519ee3bfc77e8cb7211d37265608d231a0632046548bb7241e3adc6e48dcf225a37544b6925f16a944b68968d031a4632a475b920f183a35bc76f92651cf144b66158d8f174e47648968eff1f72389c71c4d039a4632a45db920f1d6e340c8a48e5709ae00840d391bd1f0a33dc77e8cb7211e3f1c5cf8b1913a6320c6028ed8963334c45a68ef8a11f237c6418c051db1452675b91491582423c5a78eb71aba2c6484a8bc91582423c5a78eb717263be25e4cf4717914256654920f1582423c84a8e4d24ca3b7c6918d0319062f1c7a287931d5e058c6c79097066647a2681ceb7241e369c75b91491582340c6548eb71b9e483c90b8b549a07476477f4da7821646f477f51499f8e2e7c8a4508f9d6e423c73c4d239aba32a49078b191a4637546d38eb71b92373c5d48b33210d46f601081a72379330e9078b93174e4a0a824cb93241e2e9c9414d6f9726483c5d39282980b22d466f87931d5e0ccc6028d6f2092330c84b508f9726483c5d39282a293483c5d39282a37346e457f8bf72292423c6818d4922613ade9078d5d164a3b5458c8ca9176e3adc73c92651dbe42948df8de3241e39e49328edf1baa2f1c72a8c9318fe38145a88d87193639cc7a78c791cae34ac90792651dbe14d47028c7f1baa2edc6ae896d22fe25747648e3310aa017490891bd19ee458489c90171ba239146e690249a5734ac5d98caf13a641548f88793184a35c48488d09181d31e676f85351936381463f8de3241e35747ce8c791d32374482a910b22da373404a8c071c9a252c8124d879c0a31fc6498de3241e39e45db8e551b0e395c90b8bb3184e31fc9078e7924ca3b7c5608c5f212a1e4c7578e4d066647645e68c551dfd309e6138caf20aa1e4c8e88d0a984f309c8e58d8f1df9361e73c8e0518fe324c6f1920f24ca3b7c6ae8d87236e3f9c7e38cb31c0a31fc9078e7924ca3b7c5ef8bb71caa35744b6917f03362e8c90f8e3317b2300c6c191bd19ee40e48b089991f22405c4508dd09967301c65781ad20aa32cc3c983c317aa3abc83d90ad000e2ff467192a32232493490e8eff209e38748de8dc314d6417471a8dd113e640e44ef926e96a3381463f920f1cf2499476f8d5d21522b046c38d8f212a2d448ec896d20f23bfa8dfd1bf1f2a3a5465f8d791f6241648d991d91b1e11ac94991090cc2414c77e8f1f064a419c87250a5a41e32a475b8e7924ca3b7c6ae8b251daa2c648528e871ea2348c6398eef1f2a42545b08beb17e64764726896d232e3bfc75f8f3702c63ae444e8d92a42f483c6ea896d24be485c5608fc6980f381476f8c27180e17541998eaf1cf93ade6548bb7241e35745928ed51d6e3e0c9078c9318fe38146e092651dbe3e2c72b8f1b20363c6c7c5920f24ca3b7c7028c7f1926378c72a8c9b217633145d98d2b195e41546858792a03730ac80d8cad1a5633248cf91d10f2537065e3920f1caa34c46e08e571816) (ReplayFast.packedGroup 2 0x3adc6ae8d31174e395c26b8021237a33dc7c28c891a8e37425d3ceb7164a2e649078ba7250539e673c9287195132266448f070cfa492c0068bf7100a437276aceb715823b545608eb7164a2e646e78b4f1df1373e7e38da719122c946e78eb7241e35746988e79188635cc00681f31d5a315479e8bc71baa)) (q (ReplayFast.packedGroup 1 0x2c945cc920f1b96357473c8b711ad60c9c6544edf9dbe2004249921c9cf33adc9078e791d6e2c945cc8d73169e3be26b9d20f164a35cc6d38ed51f8e) (ReplayFast.packedGroup 0 0x35749078eb71b962c945cc8edf1d6e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2000000000001000010000000040000000000800000000000200 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000000001000010000000040000000000800000000000200 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro d mem z inj adj ends l holes seen dbl _s _n orient j0 j1 j2 j3 j4 j5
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
  have b29 : plus l z d 29 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 29 = true ↔ _s 28 0 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j2.mpr trivial)
  have b51 : plus l z d 51 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 51 = true ↔ (∃ i,(z i).2.val=50 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 50 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j0.mp) (eq.mp a))
  have b68 : plus l z d 68 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 68 = true ↔ _s 3 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 3 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j3.mp) (eq.mp a))
  have b78 : plus l z d 78 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 78 = true ↔ _s 13 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 13 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j5.mp) (eq.mp a))
  have b102 : plus l z d 102 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 102 = true ↔ _s 37 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j4.mpr trivial)
  exact peel_all [9,59,102,136,156,205] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b29,b51,b68,b78,b102]) rfl
