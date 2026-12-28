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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 4555249)) (leaf 468879565591)) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 140200551833759)) (leaf 4538755))) (.fork (.fork (.fork (leaf 673) (leaf 4555237)) (leaf 931005867666333555936184696888)) (.fork (leaf 136904298930329) (leaf 58384765)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 1049828770395719859609753681960)) (leaf 16408510665058967587)) (.fork (leaf 4473267) (leaf 47245819920))) (.fork (.fork (.fork (leaf 476933612333) (leaf 1064700371882249584611597336622)) (leaf 5218380)) (.fork (leaf 4555177) (leaf 472235418401))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 4456951)) (leaf 132507192058031)) (.fork (.fork (leaf 4358513) (leaf 140204577906811)) (leaf 1208304440598833875863278518376))) (.fork (.fork (.fork (leaf 4227393) (leaf 123708011454617)) (leaf 4555235)) (.fork (leaf 53331750035473) (leaf 767577834835439091427274178582)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 62127843434573)) (leaf 4407743)) (.fork (leaf 4571549) (leaf 478410187567))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 464584073995)) (leaf 35736342700049)) (.fork (leaf 437603017411) (leaf 467671458581))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩,(incC true 25 50 6 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) false) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (dblC h 37 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 4 (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1163737994057486516208356474966) (leaf 135805324288227)) (leaf 54494462076)) (.fork (.fork (leaf 7194383321030331514884) (leaf 106115288703129)) (leaf 742796666782183246296282071052))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 673482905652448238364382052364)) (leaf 4596271)) (.fork (leaf 70927023825015) (leaf 4342033)))) (.fork (.fork (.fork (.fork (leaf 443912020691) (leaf 911196409186092210183895384112)) (leaf 639)) (.fork (leaf 140204578660475) (leaf 66528306044981))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 4555261)) (leaf 14844816416771)) (.fork (leaf 70926889525345) (leaf 4243797))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 1030033819615609698665949691936)) (leaf 55253571)) (.fork (leaf 100617059377319) (leaf 4424141))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 1049843277800703140339202981928)) (leaf 56138415)) (.fork (leaf 53959077) (leaf 1242968575345848894931856703606)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 4489713)) (leaf 53330676293649)) (.fork (leaf 58022805) (leaf 57826173))) (.fork (.fork (.fork (leaf 85216110829595) (leaf 437468783299)) (leaf 96218744414255)) (.fork (leaf 54532587) (leaf 1143923699357457876775989264462))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 8 16 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(monoC true 7 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(monoC true 28 9 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 4292929)) (leaf 54303183)) (.fork (.fork (leaf 107211712913411) (leaf 127005338427527)) (leaf 990414902064898750246649135120))) (.fork (.fork (.fork (leaf 4506029) (leaf 67627817787491)) (leaf 55958169)) (.fork (leaf 448207512287) (leaf 97318524526737)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 55237185)) (leaf 53331750412361)) (.fork (leaf 990414902064898750246514917392) (leaf 141304224768245))) (.fork (.fork (.fork (leaf 55941783) (leaf 4366867)) (leaf 106114751766697)) (.fork (leaf 593) (leaf 47782756376))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 55974555)) (leaf 48934106603603)) (.fork (leaf 4473321) (leaf 475322802985))) (.fork (.fork (.fork (leaf 4489723) (leaf 1109271653573455062323789299776)) (leaf 4456943)) (.fork (leaf 140204578824383) (leaf 901291679798411096616602468428)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 127007486189767)) (leaf 130304007577645)) (.fork (leaf 15940171481205268579) (leaf 55990941))) (.fork (.fork (.fork (leaf 40132468775) (leaf 72020360585219)) (leaf 123709622067353)) (.fork (leaf 69826572574767) (leaf 62129722662957))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩,⟨(incC true 11 22 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 18 4 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) false) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩,⟨⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [9, 17, 65] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 138004750229731)) (leaf 138005018599603)) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 138003542139035)) (leaf 112705109794829))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 140204578889967)) (leaf 137996964552795)) (.fork (leaf 1228113899115946189564484649072) (leaf 72020360470531)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 85216110796819)) (leaf 53332555767885)) (.fork (leaf 14844279480323) (leaf 140200551833775))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 138005287166179)) (leaf 97318390243373)) (.fork (leaf 72022508199939) (leaf 116008879808643))))) (.fork (.fork (.fork (.fork (.fork (leaf 95119232770093) (leaf 1109252612881106658073752371264)) (leaf 911196408632676376074215096368)) (.fork (leaf 647) (leaf 136903761928345))) (.fork (.fork (.fork (leaf 62129454063689) (leaf 4440501)) (leaf 74225826193411)) (.fork (leaf 4424129) (leaf 55810695)))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 14844950634499)) (leaf 138004616012003)) (.fork (leaf 55761537) (leaf 4456897))) (.fork (.fork (.fork (leaf 4440533) (leaf 119311441666201)) (leaf 1183547452611514839356069757022)) (.fork (leaf 24740152582149) (leaf 455858856691))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 29, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [17, 33, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 52, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(monoC true 17 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 127, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 4407683)) (leaf 102814739554331)) (.fork (.fork (leaf 22541129293831) (leaf 1188490447982663666200514658400)) (leaf 1109271653573446052925511303232))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 767577834835439091427274276902)) (leaf 96214716899343)) (.fork (leaf 29138736029701) (leaf 64328208916533)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 139105067032699)) (leaf 87420906365063)) (.fork (leaf 464852542219) (leaf 132505178579089))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 86322064891931)) (leaf 1138976170883411369896696709196)) (.fork (leaf 4473315) (leaf 99513654517813))))) (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 131403384971407)) (leaf 129208120270947)) (.fork (leaf 851768033450251791294590943256) (leaf 123709890961617))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 141303956119769)) (leaf 4358453)) (.fork (leaf 100617059360903) (leaf 57252663)))) (.fork (.fork (.fork (.fork (leaf 132507192058063) (leaf 4489645)) (leaf 114912724066449)) (.fork (leaf 141304358969569) (leaf 85216110813211))) (.fork (.fork (.fork (leaf 4506083) (leaf 54843921)) (leaf 141304224751809)) (.fork (leaf 106114751783085) (leaf 136905775325399))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 29, 77, 93] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 29, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119307817394327) (leaf 53332555735117)) (leaf 645)) (.fork (.fork (leaf 136905775554777) (leaf 4473333)) (leaf 4424117))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 53331750395921)) (leaf 129207851311203)) (.fork (leaf 631) (leaf 792339658304644129070137147424)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 131403384938543)) (leaf 1138976170883411369896697167948)) (.fork (leaf 117111747322053) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 4440523) (leaf 643)) (leaf 4522465)) (.fork (leaf 665) (leaf 688339999733882083300511727622))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 4473305)) (leaf 965653078595662189055595044870)) (.fork (leaf 132506789404841) (leaf 40133315338245))) (.fork (.fork (.fork (leaf 4407727) (leaf 97318389293101)) (leaf 54122937)) (.fork (leaf 101716972740661) (leaf 1124119076801887445271303995462)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 1267728283084220674327277469824)) (leaf 122608365592731)) (.fork (leaf 127007083520135) (leaf 134702322065461))) (.fork (.fork (.fork (leaf 871577491081897872010833952800) (leaf 4489631)) (leaf 4522391)) (.fork (leaf 940910596906454227163330347068) (leaf 4571565))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 108] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(monoC true 8 3 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 137997233135739)) (leaf 58186665)) (.fork (.fork (leaf 120407060602907) (leaf 70926889590881)) (leaf 58384727))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 128107668906181)) (leaf 4456927)) (.fork (leaf 72020360519683) (leaf 62129856700463)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 109411541508227)) (leaf 4440573)) (.fork (leaf 1049843277800734667185862017064) (leaf 100615582834823))) (.fork (.fork (.fork (leaf 67624059232283) (leaf 140204310323383)) (leaf 1129071441495734758279361364040)) (.fork (leaf 1223161534459014884902752075886) (leaf 137997233119339))))) (.fork (.fork (.fork (.fork (.fork (leaf 16404059292234702979) (leaf 4489695)) (leaf 4489643)) (.fork (leaf 124802288099427) (leaf 55777923))) (.fork (.fork (.fork (leaf 55450203) (leaf 990414902064898750246649167888)) (leaf 70926889394241)) (.fork (leaf 136901614297269) (leaf 5014111)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 1084509830141125496230477217846)) (leaf 87421443301511)) (.fork (leaf 113809185431687) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 4407791) (leaf 70927023824991)) (leaf 54335955)) (.fork (leaf 56531679) (leaf 138001528610971))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(endC h 42 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 17, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [30, 13, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩,⟨(monoC true 21 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72022508068867) (leaf 54368727)) (leaf 4407731)) (.fork (.fork (leaf 42334217707533) (leaf 55531042086981)) (leaf 141304358969537))) (.fork (.fork (.fork (leaf 102815008776219) (leaf 649)) (leaf 1054795642494563965795006758954)) (.fork (leaf 76425118900227) (leaf 4440549)))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 45099130993)) (leaf 16480616639220310139)) (.fork (leaf 4456839) (leaf 131405532487823))) (.fork (.fork (.fork (leaf 58384741) (leaf 99509896421429)) (leaf 4506085)) (.fork (leaf 52883652708) (leaf 4407687))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 990405230067978467210733617168)) (leaf 123710025179351)) (.fork (leaf 136905641205941) (leaf 56711925))) (.fork (.fork (.fork (leaf 4587983) (leaf 53025075)) (leaf 4473301)) (.fork (leaf 4497955) (leaf 29140078338053)))) (.fork (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 123709085556937)) (leaf 1188499817268446144018875940960)) (.fork (leaf 88521223381137) (leaf 451160662759))) (.fork (.fork (.fork (leaf 55614063) (leaf 132507057823917)) (leaf 40134926016521)) (.fork (leaf 139103053652125) (leaf 66524816023605))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [9, 33, 65] (by decide)) (by decide +kernel)),(monoC true 9 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) false) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 132504104607917)) (leaf 141304358772929)) (.fork (.fork (leaf 88521357598865) (leaf 1105924)) (leaf 132507191861423))) (.fork (.fork (.fork (leaf 141302345490649) (leaf 42334217674757)) (leaf 105015105904687)) (.fork (leaf 4456905) (leaf 70925010083873)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 26)) (leaf 138001394393243)) (.fork (leaf 4530727) (leaf 133606032564323))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 141304358904033)) (leaf 53582199)) (.fork (leaf 4555201) (leaf 4440499))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 478275953455)) (leaf 46732801122309)) (.fork (.fork (leaf 469013799703) (leaf 4555257)) (leaf 138001260044443))) (.fork (.fork (.fork (leaf 54696447) (leaf 4571571)) (leaf 103915996749877)) (.fork (leaf 132505178595533) (leaf 130306960662733)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 57990033)) (leaf 4260161)) (.fork (leaf 131403384741935) (leaf 131403384971311))) (.fork (.fork (.fork (leaf 49796268086) (leaf 4374849)) (leaf 57269049)) (.fork (leaf 1228113899115955198964373258352) (leaf 141304358969585))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 25 50 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 118] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 53385567)) (leaf 457066963705)) (.fork (.fork (leaf 54663675) (leaf 53975463)) (leaf 117110136316053))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 985462537371051437238592258062)) (leaf 1109271653573455062324326301760)) (.fork (leaf 128108608643271) (leaf 124802288082979)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 4440477)) (leaf 439079592649)) (.fork (leaf 4522451) (leaf 470356140827))) (.fork (.fork (.fork (leaf 4424153) (leaf 66528037642313)) (leaf 46440415236)) (.fork (leaf 136905372803273) (leaf 95115071168557))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 39058595863)) (leaf 40669405231)) (.fork (leaf 4342103) (leaf 106113677893785))) (.fork (.fork (.fork (leaf 67627952005219) (leaf 72018481422339)) (leaf 871577492225609516479488393296)) (.fork (leaf 99517816021045) (leaf 476665144109)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 22541666164743)) (leaf 67627683438675)) (.fork (leaf 96214716899371) (leaf 134702322573365))) (.fork (.fork (.fork (leaf 56122029) (leaf 66528305913909)) (leaf 15976151900248694787)) (.fork (leaf 103915460059181) (leaf 136905775440055))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(monoC true 7 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [57, 17, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(incC true 26 52 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 19 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 54712833)) (leaf 53331750395977)) (.fork (.fork (leaf 16480603444543774819) (leaf 105015105872015)) (leaf 137997233119291))) (.fork (.fork (.fork (leaf 69827243663423) (leaf 141304224686305)) (leaf 653)) (.fork (leaf 137997098901619) (leaf 89619526868995)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 53332690001999)) (leaf 107211175518211)) (.fork (leaf 137997233119323) (leaf 4440517))) (.fork (.fork (.fork (leaf 70925010280529) (leaf 443777786579)) (leaf 136903762026697)) (.fork (leaf 138003407855771) (leaf 54893079))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 43891023967)) (leaf 58384717)) (.fork (leaf 461496689413) (leaf 4235779))) (.fork (.fork (.fork (leaf 51809779796) (leaf 46734412161093)) (leaf 96218475782191)) (.fork (leaf 16079734143533146123) (leaf 56335047)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 53286355050)) (leaf 1158785629363639204299945443412)) (.fork (leaf 138001260109979) (leaf 871577492225609515379708264480))) (.fork (.fork (.fork (leaf 109411004637315) (leaf 141304224768237)) (leaf 124801348558915)) (.fork (leaf 132507057627309) (leaf 48933703852041))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 33, 65, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 33, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 4] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522485) (leaf 140200686117023)) (leaf 57645927)) (.fork (.fork (leaf 47834058006599) (leaf 4489665)) (leaf 8246941245443))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 15971647750865510403)) (leaf 1049843277800734667185996464168)) (.fork (leaf 4227417) (leaf 4243757)))) (.fork (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 136904835670185)) (leaf 955748349207967563039883952259)) (.fork (leaf 4972718) (leaf 133))) (.fork (.fork (.fork (leaf 4424185) (leaf 57629541)) (leaf 4309293)) (.fork (leaf 4424149) (leaf 4972590))))) (.fork (.fork (.fork (.fork (.fork (leaf 65426780774423) (leaf 55531042054213)) (leaf 57088803)) (.fork (leaf 55528894341157) (leaf 18144022454295))) (.fork (.fork (.fork (leaf 56367819) (leaf 121510330736797)) (leaf 846815668756404478836625424406)) (.fork (leaf 133605897822307) (leaf 43354087511)))) (.fork (.fork (.fork (.fork (leaf 467537224469) (leaf 4538849)) (leaf 461765157637)) (.fork (leaf 439213826761) (leaf 1193447346517305449837751713954))) (.fork (.fork (.fork (leaf 53017886822) (leaf 1129071441495734758279226654792)) (leaf 123705863905425)) (.fork (leaf 615) (leaf 1084492905179650891422031331382))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (dblC h 22 1 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (dblC h 22 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 27, 43, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 56695539)) (leaf 139100905971885)) (.fork (.fork (leaf 67626206978075) (leaf 54499815)) (leaf 54431396159491))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 53328528744465)) (leaf 15971660945005240323)) (.fork (leaf 4325697) (leaf 470624609051)))) (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 4588003)) (leaf 1143928535060736335292688089166)) (.fork (leaf 64328477483107) (leaf 58384695))) (.fork (.fork (.fork (leaf 15976165094388424707) (leaf 56302275)) (leaf 470758843163)) (.fork (leaf 55204413) (leaf 1134023806189564056888371396682))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 16084238292916330507)) (leaf 132505178546321)) (.fork (leaf 62125695672361) (leaf 62128917192783))) (.fork (.fork (.fork (leaf 72020360486915) (leaf 4407755)) (leaf 911196409186092209084383756336)) (.fork (leaf 11545476112387) (leaf 141304224751857)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 1257824460501553204927940493436)) (leaf 58384685)) (.fork (leaf 4407767) (leaf 16084264681195659291))) (.fork (.fork (.fork (leaf 55220799) (leaf 836910939368709853920291733522)) (leaf 119311441764553)) (.fork (leaf 80823433846787) (leaf 85218258280459))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) true) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) false) (by decide +kernel)),(monoC true 20 4 (by decide))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(monoC true 14 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 17, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 29 13 77 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 14 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 469416502039)) (leaf 29140078370853)) (.fork (.fork (leaf 72022507954179) (leaf 103916265447477)) (leaf 4473223))) (.fork (.fork (.fork (leaf 40133852209159) (leaf 58219437)) (leaf 55056939)) (.fork (leaf 121509793800269) (leaf 54548973)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 1163730740281207899548793618518)) (leaf 40134925950983)) (.fork (leaf 99516339658901) (leaf 4571545))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 53762445)) (leaf 4301323)) (.fork (leaf 141302345244833) (leaf 50467438656))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 88521223397525)) (leaf 35736342749201)) (.fork (leaf 457201197817) (leaf 4555265))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 117110136348821)) (leaf 140204444672231)) (.fork (leaf 56908557) (leaf 132506789404873)))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 107212249784323)) (leaf 4456879)) (.fork (leaf 53823291506) (leaf 121506840682651))) (.fork (.fork (.fork (leaf 442301211343) (leaf 141303419248833)) (leaf 4555191)) (.fork (leaf 4424165) (leaf 66527500738633))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(incC true 25 50 10 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(monoC true 10 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 7 14 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 72019286777859)) (leaf 127008023044231)) (.fork (.fork (leaf 1104319288916514748262704726078) (leaf 16079760531812474907)) (leaf 4571563))) (.fork (.fork (.fork (leaf 455724622579) (leaf 4424089)) (leaf 53942691)) (.fork (leaf 4588027) (leaf 102814874558491)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 35736342749209)) (leaf 62129454227497)) (.fork (leaf 44) (leaf 53401953))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 58039191)) (leaf 139104127393965)) (.fork (leaf 105015105871919) (leaf 226))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 441898509007)) (leaf 124808194449539)) (.fork (leaf 70927023349823) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 137996964618331)) (leaf 67627280851043)) (.fork (leaf 67623924883483) (leaf 4456911)))) (.fork (.fork (.fork (.fork (leaf 4440491) (leaf 438945358537)) (leaf 4210999)) (.fork (leaf 136905775308983) (leaf 442032743119))) (.fork (.fork (.fork (leaf 57056031) (leaf 455321920243)) (leaf 96218610196615)) (.fork (leaf 80814775779332) (leaf 96216999387271))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [107, 115, 67] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 29 13 77 (by decide) true) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 1 (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 24 6 (by decide)),(incC true 16 32 4 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 931005867666333557035696324664)) (leaf 99509627953173)) (.fork (.fork (leaf 623) (leaf 4456849)) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 30239724216359)) (leaf 95115071070253)) (.fork (leaf 4538777) (leaf 4555189)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 443375084243)) (leaf 464315605771)) (.fork (leaf 53330676293663) (leaf 114912858316945))) (.fork (.fork (.fork (leaf 4571561) (leaf 4506057)) (leaf 41877512257)) (.fork (leaf 635) (leaf 911196409186092210184164016176))))) (.fork (.fork (.fork (.fork (.fork (leaf 55384659) (leaf 137996964552763)) (leaf 85216110796811)) (.fork (leaf 57662313) (leaf 4555199))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 57219891)) (leaf 455590388467)) (.fork (leaf 58384761) (leaf 139104933028021)))) (.fork (.fork (.fork (.fork (leaf 85218258280467) (leaf 4440571)) (leaf 445254361817)) (.fork (leaf 22541129293829) (leaf 4522489))) (.fork (.fork (.fork (leaf 31339772813353) (leaf 56515293)) (leaf 99513654550581)) (.fork (leaf 114912724033613) (leaf 4374817))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(incC true 22 44 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 15 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 29, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 29, 77] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(monoC true 25 5 (by decide))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 13745036271621)) (leaf 1064700371365736244199323451438)) (.fork (.fork (leaf 4424177) (leaf 124801751212099)) (leaf 114912858317003))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 454113813233)) (leaf 58383297)) (.fork (leaf 4432411) (leaf 437737251523)))) (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 58384753)) (leaf 56171187)) (.fork (leaf 575) (leaf 4358465))) (.fork (.fork (.fork (leaf 131404458746027) (leaf 53332287234073)) (leaf 31339772813337)) (.fork (leaf 140204713140347) (leaf 22541666230281))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 127004935774343)) (leaf 464718308107)) (.fork (.fork (leaf 105014032031895) (leaf 841863304062557166928214392852)) (leaf 1010224360840251973481186525208))) (.fork (.fork (.fork (leaf 4563499) (leaf 40134926082057)) (leaf 4571537)) (.fork (leaf 1188499817268455153417153937504) (leaf 53188935)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 140204444672215)) (leaf 46843117578)) (.fork (leaf 57105189) (leaf 37933755179011))) (.fork (.fork (.fork (leaf 4571585) (leaf 47380054034)) (leaf 121510062301261)) (.fork (leaf 68727329169461) (leaf 131404458745903))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 33, 113] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(incC true 4 8 5 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,(monoC true 19 7 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 119] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 42280214599)) (leaf 4407703)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 657)) (leaf 125907840344261))) (.fork (.fork (.fork (leaf 53598585) (leaf 124801348558883)) (leaf 56892171)) (.fork (leaf 52212482138) (leaf 1104319288916514748262167855166)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 112705378295821)) (leaf 35737953542169)) (.fork (leaf 95115071037453) (leaf 1228113899115955196763739390064))) (.fork (.fork (.fork (leaf 123708011454609) (leaf 135804250415303)) (leaf 125909315919971)) (.fork (leaf 85214231748619) (leaf 140204578791547))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 57809787)) (leaf 134702322458677)) (.fork (leaf 58203051) (leaf 138005152948451))) (.fork (.fork (.fork (leaf 114912723574861) (leaf 58384737)) (leaf 136901614280857)) (.fork (leaf 473577759523) (leaf 125906229502117)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 57482067)) (leaf 130306960629957)) (.fork (leaf 4489725) (leaf 18143619719177))) (.fork (.fork (.fork (leaf 136905372803241) (leaf 112713163448397)) (leaf 141304358985919)) (.fork (leaf 72019286728707) (leaf 62127843434569))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 17, 113] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87, 79, 127, 31] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 123] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(monoC true 26 10 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 118] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 127008962797667)) (leaf 4407759)) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 7129)) (leaf 55024167))) (.fork (.fork (.fork (leaf 4538837) (leaf 469148033815)) (leaf 101717107974313)) (.fork (leaf 123709085556881) (leaf 136904298930389)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 134702859460661)) (leaf 58006419)) (.fork (leaf 54909465) (leaf 1158778375661147563935220793428))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 46173003905)) (leaf 67626341195803)) (.fork (leaf 4276533) (leaf 133606166782051))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 101717107974297)) (leaf 1247920940039705215139034103928)) (.fork (leaf 1010214688548219814063071363096) (leaf 4522493))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 64328745918563)) (leaf 467402990357)) (.fork (leaf 70927023611969) (leaf 1010224359954776731096469012504)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 66528037642341)) (leaf 4522491)) (.fork (leaf 56187573) (leaf 106115288703145))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 130304812884013)) (leaf 56351433)) (.fork (leaf 16516663028425121947) (leaf 16404006515675783203))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(limitC h true)⟩,(monoC true 13 3 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨(monoC true 12 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)) (by decide +kernel))⟩,(incC true 24 49 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 125 109 77 (by decide) false) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) true) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 4522393)) (leaf 123705863938193)) (.fork (.fork (leaf 51407077454) (leaf 56924943)) (leaf 467805692693))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 96211495673871)) (leaf 4456953)) (.fork (leaf 57416523) (leaf 95119232573485)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 67627415068771)) (leaf 136904298930377)) (.fork (leaf 1079557465668652625655670014100) (leaf 124802288148579))) (.fork (.fork (.fork (leaf 137996964618299) (leaf 123705863938201)) (leaf 4407803)) (.fork (leaf 1059748007188411278803332268172) (leaf 134702322327605))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 881482221023039860632889884708)) (leaf 4522397)) (.fork (leaf 53795217) (leaf 4440451))) (.fork (.fork (.fork (leaf 4456857) (leaf 5021876)) (leaf 4440493)) (.fork (leaf 48856629288) (leaf 4473271)))) (.fork (.fork (.fork (.fork (leaf 4489629) (leaf 46574649350)) (leaf 4473241)) (.fork (leaf 641) (leaf 55530236715013))) (.fork (.fork (.fork (leaf 4587973) (leaf 89619258433539)) (leaf 136905641074869)) (.fork (leaf 4522421) (leaf 43433863553039))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 29, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 16476112489837125755)) (leaf 68726792233005)) (.fork (.fork (leaf 132503030849709) (leaf 4407695)) (leaf 48185458718))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 53221707)) (leaf 70927023743073)) (.fork (leaf 4243811) (leaf 1228113899115955198964373520496)))) (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 124807791796355)) (leaf 443509318355)) (.fork (leaf 99515801968661) (leaf 137997098901611))) (.fork (.fork (.fork (leaf 1124119076801887445821395845190) (leaf 1010224360840251973481320742936)) (leaf 4456945)) (.fork (leaf 4506001) (leaf 4505987))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 70927023743041)) (leaf 54876693)) (.fork (leaf 141304224751841) (leaf 54172095))) (.fork (.fork (.fork (leaf 58384681) (leaf 4563499)) (leaf 91819355463811)) (.fork (leaf 58399683) (leaf 1064700371882249584611865968686)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 846815668756377456688769843222)) (leaf 141303956283625)) (.fork (leaf 35737416622125) (leaf 4407751))) (.fork (.fork (.fork (leaf 4538769) (leaf 137997098901595)) (leaf 35737416605713)) (.fork (leaf 123709622493385) (leaf 70926084087873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) true) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(monoC true 3 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(monoC true 8 6 (by decide))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 1025081454921766890906921844766)) (leaf 53778831)) (.fork (.fork (leaf 58384665) (leaf 473711993635)) (leaf 5021748))) (.fork (.fork (.fork (leaf 470893077275) (leaf 127005338443943)) (leaf 990414901474535384244131266576)) (.fork (leaf 437334549187) (leaf 4456929)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 66526963769429)) (leaf 4530727)) (.fork (leaf 50601672770) (leaf 138004481728683))) (.fork (.fork (.fork (leaf 48453926946) (leaf 66524279119897)) (leaf 54680061)) (.fork (leaf 35738356211759) (leaf 124808731320451))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 140203773255855)) (leaf 52822711)) (.fork (leaf 4473239) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 125908377215173)) (leaf 53331750412365)) (.fork (leaf 88521223397517) (leaf 54628696190)))) (.fork (.fork (.fork (.fork (leaf 123709890928797) (leaf 119311307448473)) (leaf 469282267927)) (.fork (leaf 66527500738601) (leaf 4587979))) (.fork (.fork (.fork (leaf 44964896879) (leaf 57432909)) (leaf 55827081)) (.fork (leaf 4210967) (leaf 4465183))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(endC h 11 true (by decide)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩,(monoC true 17 8 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1223161534459014884902751813742) (leaf 141303956283609)) (leaf 105015105904807)) (.fork (.fork (leaf 56548065) (leaf 4456903)) (leaf 172))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 16084304263614980227)) (leaf 111610833232003)) (.fork (leaf 130303739076653) (leaf 16512158879041937563)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 52642485)) (leaf 4587989)) (.fork (leaf 58384725) (leaf 42414448713))) (.fork (.fork (.fork (leaf 4407775) (leaf 124806046703747)) (leaf 16476099295160590435)) (.fork (leaf 57039645) (leaf 4211027))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 95118293082253)) (leaf 140204578857083)) (.fork (leaf 42686259806) (leaf 43085619283))) (.fork (.fork (.fork (leaf 42145980485) (leaf 55040553)) (leaf 85218258313243)) (.fork (leaf 655) (leaf 54319569)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 140202833862863)) (leaf 629)) (.fork (leaf 443643552467) (leaf 112711552966797))) (.fork (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 118207768879239)) (leaf 62128917192781)) (.fork (leaf 1104319288879598739917588643902) (leaf 679))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 87, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 1 (by decide)) (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 125 109 77 (by decide) true) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) true) (by decide +kernel))⟩,⟨(monoC true 24 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 123709085573325)) (leaf 68725718556749)) (.fork (.fork (leaf 4571573) (leaf 4407779)) (leaf 26941189365777))) (.fork (.fork (.fork (leaf 56679153) (leaf 85221748859011)) (leaf 139105067163771)) (.fork (leaf 138004481728715) (leaf 55417431)))) (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 35738356146207)) (leaf 120407194820635)) (.fork (leaf 53008689) (leaf 54483429))) (.fork (.fork (.fork (leaf 122) (leaf 4465183)) (leaf 55433817)) (.fork (leaf 455456154355) (leaf 432904823479))))) (.fork (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 451026428647)) (leaf 70926620958785)) (.fork (leaf 106113677861009) (leaf 46732801155093))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 112707257475149)) (leaf 118211393167559)) (.fork (leaf 4424105) (leaf 4538829)))) (.fork (.fork (.fork (.fork (leaf 70926621089857) (leaf 72019286745091)) (leaf 985462536780692576485103419406)) (.fork (leaf 57613155) (leaf 139105066262651))) (.fork (.fork (.fork (leaf 42682916941) (leaf 87421711769627)) (leaf 38655893521)) (.fork (leaf 434515632827) (leaf 53614971))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 22 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 3 (by decide +kernel)),(monoC true 5 5 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 123709622395033)) (leaf 35737416605737)) (.fork (.fork (leaf 57465681) (leaf 70922862534689)) (leaf 56859399))) (.fork (.fork (.fork (leaf 54139323) (leaf 625)) (leaf 140204578889919)) (.fork (leaf 464449839883) (leaf 1138976170883411369896294056012)))) (.fork (.fork (.fork (.fork (leaf 141303419363561) (leaf 4407723)) (leaf 45501833335)) (.fork (leaf 140203907735727) (leaf 54729219))) (.fork (.fork (.fork (leaf 118211661586583) (leaf 62125695688749)) (leaf 4260129)) (.fork (leaf 55530505150469) (leaf 38521659407))))) (.fork (.fork (.fork (.fork (.fork (leaf 713101823203087120943374598160) (leaf 7147429601283)) (leaf 4391267)) (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 4473257)) (leaf 681))) (.fork (.fork (.fork (leaf 4260137) (leaf 577)) (leaf 599)) (.fork (leaf 62127843385361) (leaf 4334095)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 76424849481731)) (leaf 448073278175)) (.fork (leaf 66526426865689) (leaf 140204578693311))) (.fork (.fork (.fork (leaf 55531042021381) (leaf 125909316690019)) (leaf 1064700371882249584611865968782)) (.fork (leaf 57449295) (leaf 26941189365801))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 26 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [28, 16, 64] (by decide)) (by decide +kernel))⟩,(monoC true 23 5 (by decide))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(monoC true 11 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 99, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(incC true 11 22 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 67627683438643)) (leaf 4456887)) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 30239724199943)) (leaf 14844413698051))) (.fork (.fork (.fork (leaf 4506097) (leaf 445120127705)) (leaf 42336097181701)) (.fork (leaf 95117218521101) (leaf 734096635537178628)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 57072417)) (leaf 4342049)) (.fork (leaf 70926889607261) (leaf 141303956119745))) (.fork (.fork (.fork (leaf 4571523) (leaf 119311441272983)) (leaf 792339655980340863884071403552)) (.fork (leaf 101716973658265) (leaf 70926889607277))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 762606125262424593148619816980)) (leaf 139103322218701)) (.fork (leaf 141304358985951) (leaf 471966950177))) (.fork (.fork (.fork (leaf 57285435) (leaf 138005018534011)) (leaf 671)) (.fork (leaf 583) (leaf 96218744414351)))) (.fork (.fork (.fork (.fork (leaf 99516876496949) (leaf 97318390276241)) (leaf 822024830477183337389646970892)) (.fork (leaf 693292364427837485998026178580) (leaf 39192829977))) (.fork (.fork (.fork (leaf 136901614280873) (leaf 1228113899115955198962762645616)) (leaf 136904835915977)) (.fork (leaf 138004481663099) (leaf 475188568873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(incC true 27 55 7 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 132506252353741)) (leaf 99517413531813)) (.fork (.fork (leaf 130307497500845) (leaf 53332287348761)) (leaf 1247920940039705221737177612408))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 62126769446957)) (leaf 67624193450011)) (.fork (leaf 58384693) (leaf 1129071441200555326253214793800)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 40266702889)) (leaf 4555181)) (.fork (leaf 1247920940039705221736103870584) (leaf 128108608643239))) (.fork (.fork (.fork (leaf 43756789853) (leaf 53331750412305)) (leaf 89620063739907)) (.fork (leaf 91818818592899) (leaf 132506252353681))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 67623924949019)) (leaf 98)) (.fork (leaf 106115691372719) (leaf 57731139051561))) (.fork (.fork (.fork (leaf 4588005) (leaf 133606435217507)) (leaf 53332287332425)) (.fork (leaf 132506789388457) (leaf 124801751228515)))) (.fork (.fork (.fork (.fork (leaf 137997098901563) (leaf 55630449)) (leaf 51944013910)) (.fork (leaf 45636067449) (leaf 44025258081))) (.fork (.fork (.fork (leaf 112706183635021) (leaf 1158785629363652716749034913876)) (leaf 5218911)) (.fork (leaf 86322065793051) (leaf 460154348287))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 2698708711537573147103288501221146424141955106)) (leaf 40134925950981)) (.fork (.fork (leaf 453979579121) (leaf 49259331630)) (leaf 66526963769417))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 136904835915945)) (leaf 250)) (.fork (leaf 141303956250817) (leaf 1119166712108022117865006071876)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 56154801)) (leaf 136904835801289)) (.fork (leaf 139103322218653) (leaf 1188499817268455153417690808416))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 22541666164741)) (leaf 4268551)) (.fork (leaf 69827243729007) (leaf 123709890863261))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 133605898084451)) (leaf 105015105675311)) (.fork (leaf 4587981) (leaf 4473289))) (.fork (.fork (.fork (leaf 54352341) (leaf 4505991)) (leaf 139105067180253)) (.fork (leaf 55073325) (leaf 1183547452611514839356069363806)))) (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 4227369)) (leaf 140200686117039)) (.fork (leaf 4588017) (leaf 4424081))) (.fork (.fork (.fork (leaf 135805190037703) (leaf 16408563441617887363)) (leaf 472369652513)) (.fork (leaf 767577834835439090877182820374) (leaf 42951385169))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (leavePort h 48 (sub (by decide)) [50, 51, 53, 57, 33, 17, 114, 115, 117, 121, 97, 81] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (missingC h 22 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) false) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 4211043)) (leaf 5014110)) (.fork (.fork (leaf 123709622493337) (leaf 4555255)) (leaf 127008828055651))) (.fork (.fork (.fork (leaf 4522401) (leaf 130306155323469)) (leaf 136905372803301)) (.fork (leaf 129207986053219) (leaf 13745036271623)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 85222151577731)) (leaf 70926621139049)) (.fork (leaf 127008828317795) (leaf 72022508003331))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 106115557138605)) (leaf 40133315338247)) (.fork (leaf 101716973494325) (leaf 140203907735759))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 132506789388489)) (leaf 137997233119347)) (.fork (leaf 16516610251866202171) (leaf 124805778268291))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 56875785)) (leaf 112707257376845)) (.fork (leaf 96218744217647) (leaf 26941055115281)))) (.fork (.fork (.fork (.fork (leaf 125909316427875) (leaf 4522453)) (leaf 72022507970563)) (.fork (leaf 85218258542619) (leaf 136904835899593))) (.fork (.fork (.fork (leaf 134702591025205) (leaf 58384705)) (leaf 16512106102483017787)) (.fork (leaf 1129071441495703231432567619656) (leaf 119311039013063))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 33, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 29 61 125 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [29, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (Higher.Glued.phaseV h.ord t d 29 61 125 (by decide) true) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 4391277)) (leaf 4506061)) (.fork (.fork (leaf 130303739125805) (leaf 585)) (leaf 53002939))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 105015105904783)) (leaf 95111044505643)) (.fork (leaf 68727597867061) (leaf 58384657)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 70926621089889)) (leaf 106114751766673)) (.fork (leaf 55269957) (leaf 56498907))) (.fork (.fork (.fork (leaf 129207851573347) (leaf 4440525)) (leaf 72018749874179)) (.fork (leaf 473846227747) (leaf 128108474425541))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 466060649233)) (leaf 121509793849421)) (.fork (leaf 4522423) (leaf 99513654485043))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 23641312026627)) (leaf 473980461859)) (.fork (leaf 30238247673863) (leaf 4456855)))) (.fork (.fork (.fork (.fork (leaf 52828443) (leaf 87421577420827)) (leaf 141304224555201)) (.fork (leaf 1005271995260933923337441165334) (leaf 466194883345))) (.fork (.fork (.fork (leaf 96210421899303) (leaf 99517815234611)) (leaf 43488321625)) (.fork (leaf 55401045) (leaf 53689057392))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 2 4 1 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨(monoC true 14 7 (by decide)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 1 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 4555259)) (leaf 62129453998121)) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 136904835899561)) (leaf 140204578398331))) (.fork (.fork (.fork (leaf 42817151055) (leaf 461630923525)) (leaf 134705544077493)) (.fork (leaf 1158785629363652716749034520660) (leaf 463107498759)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 130306960629963)) (leaf 1084509830362490931464203714614)) (.fork (leaf 4555179) (leaf 130305886822477))) (.fork (.fork (.fork (leaf 53926305) (leaf 4268551)) (leaf 87421577486363)) (.fork (leaf 4432411) (leaf 4506027))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 1238016210762704572061983604852)) (leaf 98416693764227)) (.fork (leaf 113811198697607) (leaf 53746059))) (.fork (.fork (.fork (leaf 435992208065) (leaf 1247920940039705221737177874552)) (leaf 132506789159081)) (.fork (leaf 112711552868493) (leaf 62127843418185)))) (.fork (.fork (.fork (.fork (leaf 139105066770555) (leaf 1138976170440675999679115264076)) (leaf 436126442177)) (.fork (leaf 124805644050563) (leaf 4440565))) (.fork (.fork (.fork (leaf 70926889525313) (leaf 633)) (leaf 476799378221)) (.fork (leaf 792339658304644129070137081888) (leaf 54155709))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 118] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 53331750363153)) (leaf 4587977)) (.fork (.fork (leaf 53205321) (leaf 55089711)) (leaf 15935667331822084195))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 139104664461493)) (leaf 4596271)) (.fork (leaf 56482521) (leaf 41743278143)))) (.fork (.fork (.fork (.fork (leaf 40133852209157) (leaf 1143928535577249675704961974350)) (leaf 45631544647683)) (.fork (leaf 911196409186092210184164016208) (leaf 62128917192721))) (.fork (.fork (.fork (leaf 139105067229307) (leaf 140203907735783)) (leaf 435857973953)) (.fork (leaf 35737953558581) (leaf 4538781))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 4473337)) (leaf 67627146567723)) (.fork (leaf 40133852274697) (leaf 4276579))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 12644987756547)) (leaf 1084509830362490931463398277174)) (.fork (leaf 130) (leaf 123708011454621)))) (.fork (.fork (.fork (.fork (leaf 460020114175) (leaf 114912724066501)) (leaf 114912858317001)) (.fork (leaf 132503030833297) (leaf 4456873))) (.fork (.fork (.fork (leaf 53565813) (leaf 4260113)) (leaf 1168690358751333830316596461656)) (.fork (leaf 4309361) (leaf 1138976170883411369896697168012))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 3 2 (by decide)),(monoC true 13 7 (by decide))⟩,(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 4 (by decide)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc8a636c8a70b8a244c3e08c6498d7294452c8a05188e23cc031889b0f7631a61fd84c298cf059c23a863309d631961dc8bd703e9318e4b98c5e98c318ac62fc759081d317662e8a9316de270a62ecb6d0c15316e60d8c2318b31084587876a98af2c4458c8c55884230643b54c5398a62fa460d88d516261082629c2ed15d62c4446a8c1d084131464ce8c4f925a3136509834a9897115c3e9879c9893115c240879c988f1ad42d24c458d8e14da621c3510a6d31062838536987f061429b4c3d926214da61dc5e30a6d30e61338536986f15dc29b4c35807a14da619c9d50a6d30c63488536985f08c429b4c2d8a6e0f9c0dd4c2b8a6e259c0dd4c298a6e187c0dd4c278a6e0a840dd4c258a6e1e8c0dd4c238a6e116c0dd4c218a6e037c0dd4c1f8a6e22240dd4c1d8a6e14ec0dd4c1b8a6e06fc0dd4c198a6e0e0c0dd4c178a6e10c43ce4c158a6e02e43ce4c138a6e26c43ce4c118a6e198c3ce4c0f8b3a186a606c2170c35302e1ea861a9813016c30d4c0793f2186a602c79d0d5614da601c79d067614da600c79d106214da5ffc79d09e214da5fec1f70f392fee34b879c97f30c943ce4bf790421e725fac7af0f392fce37a879c97e31e741ba845697df1e7443b845697db1e74294845697d71e740d7845697d31e744ab845697cf1e74307845697cb1e74147845697c71e743c9845697c31e74224845697bf1e74067845697bb1e744e3845697b71e74342845697b31e74187845697af1e74409845697ab14dc0e980da97a714dc1ca80da97a314dc00b80da979f14dc51880da979b1e743d5837e97971e7422e837e97931e74071837e978f1e74445837e978b263c30d4bc381b6191429b4bc181b60b5429b4bbf81b61f6429b4bbd81b6121429b4bbb85fe186a5dcc8050c352ede257861a976b04bc30d4bb391ce186a5d8c5910c352ebe105861a975b1c4430d4bab8792186a5d4c0510c352e9e1d9861a974b186c01d829c9747186c4e9829c9743186c18d829c973f186c268829c973b186c0a7829c9737186c2d8829c9733186c117829c972f186c399829c972b186c1f2829c9727186c038829c97230dfc051879c971f0dfc4cd879c971b0dfc327879c97170dfc16f879c971313a406d4b878486036a5c2c01d01b52e0e37680da97030dac06d4b7f90da036a5bec0db097622125bdc0db027222125bcc0db11de22125bbc0db0b3e22125bac0db043222125b9c0db0e3a22125b8c0db07ae22125b7c0db00ba22125b6c0db13f622125b5c0db0f620dfa5b4c0db08be0dfa5b3c0db01ca0dfa5b2c0db111e0dfa5b1c6db0c352d861af861a96bf216c30d4b5d86fe146c06d4b5b86fe067406d4b5986fe24ec06d4b5781da0dfa5aac89906fd2d4e2a5837e96a307541bf4b4f872e0dfa5a6c01906fd2d2e1bf813700012d261bf88ed00012d1e1bf859700012d161bf821100012d0e1bf871500012d061bf83cd00012cfe1bf805500012cf61bf89f300012cee1bf86a900012ce61bf833900012cde08a81ba966b0edc0dd4b3393b206ea598c32103752cbe15381ba965b1e9c0dd4b2b8376290429b4b2983761bec29b4b27837621f429b4b25837614c429b4b23837606cc29b4b218376257429b4b1f8376185429b4b1d83760a5429b4b1b83761e6429b4b198376113c29b4b178376035c29b4b158376272c29b4b1383761a2c29b4b1183760c5429b4b0f8376206429b4b0d8376209c22b4b0b8376139422b4b098376059422b4b078376244422b4b0588160a72581c09505392c0631e829c95ff1f4414e4afd88ae11fc0dd4afb88ae22cc0dd4af988ae15740dd4af792a6115a57ac28d08ad2bce22b85a30f392bc610f845695df115c392879c95db115c501879c95d7115c359879c95d3115c491879c95cf115c2ea879c95cb115c12c879c95c7115c3ab879c95c306ec098888495bf06ec2c9888495bb06ec106888495b7115c306800095b322141ae81ba95af221442b81ba95ab221428b81ba95a722140cc81ba95a305b414e4acf922e0a72566c5cb05392b2e126829c95931d3c14e4ac7880e0a72562c98705392b0e31d829c95830b2c14e4abf8f8e0a7255ec29d00e6186a55dc29d12d2186a55cc62105392ade14e82a30c352ad614e87a50c352ace14e853d0c352ac614e852f0c352abe14e80d30c352ab6216829c955719d44424aa9910a102406d4aa7910a024c06d4aa5910a262406d4aa3910a0b3c06d4aa1910a1f3406d4a9f910a11f406d4a9d910a03f406d4a9b910a22c406d4a99910a156c06d4a97910a078406d4a95910a0e8c06d4a93910a009406d4a91910a1b2406d4a8f910a12fc0004a8d910a04f40004a8b910a23c40004a89910a16840004a87853a0c9c30d4a85920a0a72541c23905392a061f8829c94ff00044b7888494fb0004313888494f70004158888494f3022c0004a7792fe000253ac635000129ce00f800094e31b0c0004a6f869a0002536c847000129ae000849506fd29a600088c706fd299e000857106fd299600083b106fd298e000803906fd298600089d106fd297e000868f06fd2976000831906fd296e000881d06fd296600084cf06fd295e000814d06fd295600088fb06fd294e00085af06fd2946000822d06fd293e000873106fd293600083e306fd292e000806f06fd2926000896506fd) (q (ReplayFast.packedGroup 6 0x32962b48ca5117a067c63f4ca5994a06ac11f8cad967a2d0c6454c6f98de32b43ce821508ad32b66568537097206ea656c4570c7e06ea637cc6f195a115c16881ba995b14dc40581ba98df1e742cd84569947328c6378d87086a081c6518cad1aee07e40578851116e1d544fe880d129e2bb446a8bd917c22fac6168323162a35f464d85230cf20f642e984830da21dc408e82ab15ce314a637cc6f17d230b41768b21064531be46a8aeb164a31ba576c1f9015e214445b875513fa20344a78ae315da2c4c5928323183e10842ef8493145626d41e38c6d0a4619e41ec85d309061b443b8811d055636265ee8be518a70ee40fa891301e932b66568c25185a1dac58e8322995b235458d8b250ed6309c1914d879b0e1b842498aeb163632b417083af18a60bb42ef8c231b01361e46a8be9183a30946c38d770ed62c3c58c8d849b0f1b8424982630bbe0b841d78c529b0b10841768c4d1b070b841d74d819aee1daa651c1f9015e214445b875513fa27042918ca311aa2b8c5768c6706da110c1ec85d309061b443b8811d055635fe5ee8be518ed328e0fc80af10a222dc3aa89fd1382148c5f08beb19462f845ec8ae718ed328e155811d0ee21b4424185d307b2110c1b68ca308e935f613182e1075e10d41e3858d136a23545158c1d1af7124c2ef84209af307e40578851116e1d544fe89c10a46171464c847506da110c1ec85d309061b443b8811d05562b9c6364d7794261b02626cc4d0301313e62780a49aeb217463f4c8391ba320a62fc25b18bd35ce04e89929ae3191c16b4d6f8fb6121a6b6c101117135ae2b381ea9ad30ea40174d6794461b5a6b2c35b10a9358e28a81969ac324e42f74d5f84e21dd26aec4290165356e4d4865a9ab30bcc3fb4d578942047a6aac3bd0085354e4ef869a9aa30ca44114d4f89b6056a6a6c9070b79352e11e873e9a930fd40404d4781d2225a6a2c54703a1350e1c880129a8328bc3734d3f86ce219269ec9470bf534ee14187869a73147c6314d378342318a69ac93f18c534ce2f98c629a6309e46314d2f8efa318a696c6b50e6d34ae631840d0c3534a6631809b0c352f165e28c629a4f158c6314d2583ce318a691c3a718c534860168c629a3f28846314d1d8da6318a68dc35918c534664298c629a2f144c6314d158326318a689c2b318c5344663187b318c1343e631846318c1343663180e718c1342e631889318c13426631854518c1341e63181cf18c13416631838f18c1340e631801118c134066318a2d18c133fe63186e518c133f6631836518c133ee63187630c3533e663184170c3533de4b68c6299eb18946314cf3855a318a678c6b5096a0dfa677c70918c133b61e18c6099d7012c6304ce993ca3182673c6a118c133961978c6099c73184018829c99c3318436c829c99bf26ac6304cdd8cba318266dc7f918c133662518c6099af04846304cd58b063182669c1fd18c133461df8c60999f318c3748c60999b318c1b48c609997219c6304cc998c217f46314cc798c21e246314cc598c610f46304cc398c2030c6314cc198c226e46314cbf98c219bc6314cbd98c227bc6314cbb98c209d414e4cb998c21de414e4aad955a318265bcc610516318a65ac44518c132ce33d8c6099630c246304caf8cb214442b0875504aa22dc0aa885111d6109403c4c7191ae1fc43b882ab0da22b9c2418c7107b2174a656cc4d1426098c360818116262c6c62a4cab801e32a61bc84f298a331446268a13006e15bc17082ed04c606043608c56994b31fc28e885d135a16144f08c5c994f31445f78beb17ca2f7465386790a4632645f78be517ba163421a8ca5189a284c6288bef17ca098c0c08a990d820c8c62b844305da0db42b7847504fa04ac6514ca585c200dc1d7827d05da04ac6524ca791aa2b8c5758b25077207d417683230ade110c13e836d11c620b43194ca595ca31de1dc8c7703e9328e27581f49933229c5f28c98994309c43ba8bc9179a22b264fcc4d1426060417083af086a163464e8523101a27044a78323193e309c386876b136a1b0451585df0925327e0ee8be7048a07d264ecbe71937229c64cc91303e9325e5288a5914be298c3934a99989a284c58e8b1504c606043608c54992b2a7464a8a9916da2dc4649860a992b2dbc4e14c9399161b7411f89ad0b0a2782648c033190929e653c8226991f17142c6843515ca00dc1d7827d05da04ac5f184eb03e932364a385fb0521322e4bc8c8b1492292c47984c3010a11aa645cc47113603bc3dd808511e6294c2614c89989a284c13181810d82316a643cc7f190e14744d6858510ba31744f0823f010a2dc42614c8798fe217454a8c8596da182a63fc65f03fe320e412823f12f232046418a4b14a631fa641cc8305761d0c412832b047e270c0428b410985320e077846b1136311c52488f316722cec26189c30c5e0cac3a14c81949a295463fca05188e23cc63ec7bb113531ee17083af086931e662881f9015e214445b875513fa27042918c7107b2174c24186d10ee204741558be517de07d4176856f04fa2f7409583b918ef13ac3e04c71989a284c6288c7108860b841b682630302319c360812b18b609f42b782ec98eb088c3d64c7394a229645328727035531c633c852318da00dc13e812b0b1a319c21a836d075e110c637c2ed1856) (ReplayFast.packedGroup 6 0x2a8c64f84211832307c191876b138235dc2918d7d193931660358cc71079309e6138c1f04c631346bb8c589d4f379437b4ea589560e2a751c303141605a45c78b8d167a2dc45b6874b048e1ae469d84fa9d4336444404c2b8b0230aa74fc4531a0e257a74ecd4705f23a5274bcd4d19c23a5a74dc091181634f45a28b3f06e20024181828514160e2c093895913ce3a6c69d878f12493a6e6b68c0b050e02444f34e999ada302c143898513cd3a5e44e8cd90b4d3a5667c88811b223232749ce871b2632326d7c3851b5e323253bcd4114ee0b9a70bcd5d179a2f1c6f58a091c2e07c2632cae318c938d62668e349d23240c3d64e8f84c61942746c18f10862582745c4751c8a2f840fa4e89978a182409f88709d0f2f1c5e482129d0b0c0c51d8bf29d0705dc4ca4c71864637f410d817505a600ac2f58c709bef35345e28871075a14926bfc37910fd31c63f88c711afe0aaa638c3231bfa086c0ba82d3005617ac46b8c710ee2329c6fb4c7b9832308c612842118f60bb2740c7470619373e6e7887e9cff112c2634e7d9a9a2f1427b8091050e14944f38dcd9b9a002273dc48b1aea182a73ccca914692dae4758cf506f61bfc0018381060626ec142894b01c207c441980c71bd6025c1098d5b030e2daa739c0270c4627d2647cae518cd38ce6478e3298570ad462f4e49831e3922616cc2d11aa30ac2c68e73086938062258e0106e539de1cf80b09ce7309c7394e7599ea23ac3214e7397a62c3c588876b05da35dc709c3af04c60b825e9ce1317a539c65718c769cdf33b45214e6d892610642ef884518b136265f588d517de2f940ee86e1086a16346c482ed145607d44da8e6b8e1a0912734c75501fd399e63685229ccb229c2914d998b023662731cc01180a171a730cbc717921c5a72fc6231ba139765f384751c8a07d272dcd5d1485396651580bc9caf14840e14e559932148a729cd6f0ec139462e987d70465383670688d49c9f02ac2108c4d0ca1374669886cf1ba1393639e8d129c9736943304e4985d2015a723cc9d0a45316e281826305c21b841d7849305da10642ef884518b538ce23a8c890b8a0ee45ec8bdb1c65361e2548ba502492c2e6ae8b0a98a331442fb4c679b0e319a6fecdfd0511322664486329c8b361c2754ca39b0e328a715ce2b118936265728d889aff361c5728d7e9c8726d451582ec9c5f38bc4fa4e41855638fe2be873a982b304460a831e9c7b0de42bc4e3b9a4625045d88643110238e64198e378956000a599cd670daa2ccc0f44e3595f22bf455c4e3385da2354718c3af1c1938be21f8dd312c137ee1ec8dfa98ef361c5ef8be718ed38b642884249c571dac422876496172c1c58580049c53031c713c143070138966ad8b6a9c4711942eb81fa9c430de433b4e1396322bac60f8c27185a10843b58e1311a938463b289b5118a218a62bc5030832177c4228c569bb3124c20c85df108a31526e8ccfb1ba135f66be82ed183637642c68e110841387e3c087ee9c3b0b6c36e4e1b82aa01e427a826d09061b425e9cc2b17a60bb270cc4f50905385e3f5872a9be31b446f84e15850a26f2709cd770b1a38462ef843509261b82707c70d0e91383621a858c9c17110c6fb4e099a562332634ccf918d1381e1cf82cc9c0b0514701c0670bb138060a28dff80ce249a630cd4918c1318e4e089fc98c30fdc3a08c610266318a6feca33058632260b38d879b0e09f4628c03718a232241704dfb8ba604742418df98da21dc26fbc6d107b237d62e984829be7326c437803e9be309b403c4c4f875e313c0554def929620026f6c5210d5937ae4eb8d110d2537a63ca88149bcf112c0a280669bcb0e7c0b44bd3983e30b42108c7b91aa313463d858c96d72dac5e68bd3182a07026f1c0f5129d37863ad80d10b5628326efc7c10a45361e103812b1b0e10d26e8c07b13ea374439c4ddd98020e62643cd6d08e1329603e838d0c26272411286bb082215a46528c87149e295c2358ddb940a23ca6eccbe918de23526ebc8b710a137566b087b712ea17fa6e9c521037937463f583049b9f0de44704dcd8956049a6d9cb611b65372e67c81b69b93372421a82070b1a328a6e4cb23163e2c5c37084931b922c9c58f8b171b9635f26e4c2ed1836308c6e44dcb9aee0ebc3b582e1183231342104c9188562a5c6484dc988421dac6bb85de9b8f2244296844b028a019c2ec82db19272a6c54b8c929b8b2ca41f44ab391422acc15f4dc388c21be40e24c9396da2dbc5b8860b1926270a6e0cc7f1385368e6a68bc5147a0e2c4dd82850ae600246d14dbf9672130a6dec7dd0bba2d8467d83570d1236e40db4d919b22291a6ddcd5d055223ac67a81529b730e046d781b09b6f36ac4704c699a462202640ca5b18d2320262ec69d078216144d686dd18b936d62ee88809b671a240d84db1967e2d146454daf9296072a6d6cb61181e119c18987fe9b570de45234d9f8b02317c15a8bad16c22f2c5e389591b3e237a6d4c7eb135d369e0ed88a513761cac27c4da5873e104a6d1c8710a0a2e9a6d0c94b0709367e4d787eb1479367629085429b371a243ff4d998f6a317a6cbc7eb03e1365639588f51376252c452838503b634143044d938cee36461bc800e9b1f0e2c25580089b1b291c1bc8a349b1727844e14aed935a161263fc9e1047d))) (q (ReplayFast.packedGroup 6 0x1fd26bccbbb0d122d846464dc99a92127a6daccf91a8e36d26bacc0b11bd362e1bc87729d2f22ec5608e96994b1edc6c34c2784960b2462f4c8f89ae22dc38f87549b7f2dbc5b88c8d1d261bdc678839f10112d6e37b8a3d073e1fac4438573174e2d6c55785389bb7355c0844a5396b614e2738c62f057611ac7388a531496376a738cdbf1ce13a0e3ca881507c23a0a6fec21b1bfa032c1b68c8f05c2309c23a8ca50b893aae7558d8b039a256c06885ab141a1d6c2458d749b1707344ad80d10b5628343ad81071b1606aa6fdcdfb1b9235e2626cdfb189a0b846478e5d86da110a6fdcb7515460c8a629c64b02ee0f8440a879506ee11842dd8c531bf639746368ca3164e2c5c5e94c6d95d231b26fdc5230cf237ea629ce5d14ca0aac72e8ca3184e0b84325817707c220543ca837708c216ec0fc80af10a222dc3aa89fd101a314c4a74ecd9d9a2f841998c95080207d2766c3331d9a022471f8553192a10046324ecd9d9a1a9446a4ecd92fa3252651caa306463974551864b02ee0f8440a879506ee11842dd8ca31d9a02846398ae915de31e272ececd0142192c0bb83e1102a1e541bb84610b7639740d54e0b8d5e319e04c8c2d8ac23816288865914b329641f78eab1c093b3641c872d0d0e0a4c51f82af02b23b346168c6706da382c46b4c2d985a326459088d70ee21b4424185d307b219e42918b2718e13b366168c99194b2c841914c2d99322c9c6164c95873638fe3038e3f02761abc04c85610a2219647028b3d14b20fbc0e6895b01a216ac506875b020e325271fcb75064604ec35780990ac2144432c80410e7638fc65282f1032207944c684bd067d32964ee8ca49c0b381452c83ef039a256c06885ab141a1d6c2458d749c0b010439d8e051b8f048c52b81aa94b3010439d83bb1c7d3b2e765873b0afa2d2452c82aa9d973b2c59d8dc69d973b2c5a381aa9c7f38fc6398a51140a371a71fcc550555315e3708c57092535d654b8d74968b2d1471f8ecc968b2d1453482aa9d9b3b3459c8dc69d9b2d0c76681aa94af295c48583c11d9d295e52b83fb14ba3b342614d8b94ae3b346c54c7f9d9e295c63f897894af295c5278c7c94af295c5278dda98fb31f46234ecf94c23b2c4e14ecd94ae293c0314ecb94ae293c52e83dc94bf298c091842b06c20b6c6394a6394c629665288a5914be0f72534ca5114b2018a633cae718cd3b267648c7f14d2292c7574ec994b631ac4e14eaf940a322a62acb4b18a931ae6358eaf01b6246c1bf4eaf9d5e221442680da9d5f000449a837e98d731ac75780010bca0dfa757c88506aa036a635c0db02de0dfa531ca5f14c63abc6354c7394be298c6394e319ae20a5a640cdb1047e2d245a2869d13c2242c64089c298a72fac59388d517de2bbc6298e3105d935de67482c70a0136266a6860898bf2d2c62a873b00821964288856101321abc5ba8aa306460c1c4a78c5f164e36242498d770bbe2c5c2104c5f963e1daa6cdcbcb178e366a750cb5f16ea2dc45b78cf91a7a2efc7198ea10836285443c86f7147a0c0c4dd88090b6615cc6788ba717d62fbc6198c2e9d43351c67c8e9511023a8437f892f08ee26ec3da857318be2e9c48785809c671f74745c5dd1d41323e23a8c89191e3a2c7228c651c662352750cd4719f234f47508878983f2cf45a18c8b047e2d1c4e189e1171a381460f84a506e631a43c84b21964a2c8458e8b151af93b1e65c89ff133e1cd45698ad915713b166a4890898e30c8c6fe821b02ea0b4c01585eb18e21fc446a8beb05553b0e6a08252993733840818ac1044531de0f6860a993b23944db872698b70f442384e819582338442583d10f7a088c74083fe9cbb2d2c64b82ab1cba047458a8b1d0ee2316c64e8c9b18ed316e62d86d09d572cf40e6895b1926034475581069c17382c3b84ec196c2302c5dd868903620cc475fcdef039531763a98d051315362e1b08d8b0856130c09183fb18ba242a75ecd43008d326646b8c990ee22b9c3688c6d18b53aee5708add1602149c2734eb993c216fa6c5ca4b14b629a454a8a05190a322c2c2823f16de362a63ac99f0e6a2ae2757ceaf1215307e54b8c1e9c0b22442968c91089638143ef4c9f9696325c1558b3d152e2a6c5698ad5193e324c4fe81070eaa1d6c45b8a0d10a216ac05780d10afa256c39d81cd183e08dc1b987ad19ae31d275bc755116d3ad655682269d67082417e8726989f313c1764dd7815e1d546eb4eb19a8e31a26cdcc0b1b353abe1e089c29933171423a836d0196086c0ba82d3005617ac46b87f10ee20aac3688c9918b7120c29185d30cf20f62738c0ef08d6226c4798a49188d326e5728ae31afb35f463d8d809cbb2d2c5f38c971cba0aac1b6811d0ee21b4424185d307b219e422185230646326c7388c2c98af315c62d4ead8afa08da755c5ab1d5328343ad4de79bce176260fcb4713862d0c59e8c8b047e27842c288910a5a112c0a28067124e041c6424e1188421dac4228e10990b26b436e8c849aeb35d46424d83978a35344384a9996422a646c182ec98a72f945ee8ae918a531565a48b45167e22446e3852d0356112c5278a5714ba29840a28c4711e6130c4e18067113617643dd87df07f6242c1e08c910245313658f8b1704c631346bb8c54993f2fb459388d517e22c8c1768b1f162e) (q (ReplayFast.packedGroup 6 0x11cc77e4c5d840a350426c8c5c99bf337c6bb4e99902e2ebc74c4ebb8ebe2a1475d4db99766351c6928b6119f234f426488b51b720a62746ccf91a8e3a327f7cb671a7e0bba7f6cb671a7e046a729cc131ca53fae6098d6f02f935466a88bc903153fa66a88bc90ed129e65568d4714f12f466b28bd101692a2e69f8a8b0f513f9e6708d4d0e513f966708d4d00c93f8e6708d4d07bd3f866708d4d04453f7e6708d4d0b4d35ae6b58c0100353f766a68bc50a493f6e6a68bc512a12efe6a58bbf07b53f666a58bbf0e453f5e6a58bbf043937766b58ddc9fab35945e885f096b334ec5ac89249fa733e46a388809b97351c6e54fd199f2351c4b04fcf9a8e33e414c4d5b9a8e33e414c4bd59a8e33e429a4db3977634f46d94d55979635545ea878c95b72b6c6ad8a8f139934b603184c311e61a747964d4f9a9e2f1c6964c7d940a23cc4bc8c7c99332af44178c9895df2bcc0a1890115dd3f3657984ab0b722bba7e5caf30fd61ce45774ea995e60fb45774f2f95e6055c5774dff946e0dcc7978dfe9c0728dc7978e029cff28dc73f8ea89bd30dcc6f483e109f938760d58e1d0c1539ee73d81aa9d073a0c0d54fc983560b6c1b04fc78356122c28e4fc5838a224443d4e5985da39643f74ecd85da1fbc76683630ccd384e70982ec9f870bb41b182fa9cbb0ee401f87c110dd32261dc832319123972755c3b9007e32243774ddf9bbe0ee26f1cde30771319e19184d718ce270402f4e05864611d472e4c6398c60c8a705ce0b060e0c8a616cc2d04aa055270cc1551bfa3862734c2331cd23812756c2ab0f5a3ab47554df9855637e408e4fc18c16041c36e4c538066182a63bcc5318ed3efe21080ab0bbe1f9a715ce2b08413a3e74780aa9c5b01e47168a589cd7235473581f498a323543f78c510b19383e70788d49f7b235402780889f77244c0fa4e459c8a07d27dcc03f08ea1bba7dbc03f114e21ba55cc7470b6a2ae2578c5ad0cfe2bc2665c5ad0726332a617c143103e30ba5f9c1430a822fca726c1431c992e9e0a18497174d3ed60a1866c9f67050c5224fb18286283a7d7c1430cf93eb60a185ec9f5712ac0e48bf29f5312ac0888ba694cf12ac4bb8a6699e312ac3c58cf09f4f12ac2174fa586f20e245f94d1386f201fc6894fa386f218b45334fa186f203146784f9f86f209427cec37910d13e6e1bc826a9f3303344e24f97819a1ff27cac9910a92332a7c9c99104813e464c886829f1f14fc11d8d129f1b14fc3f48ba69f1714fc0d38cf09f130e7c2d98c2e9f0f0e7c3dc8a669f0b0e7c0ec4f83873e066a7c0c39f12993dfe1cf86ca9efb0e7c2604f7b873e108a7bcc39f14153dde32a880f15e13dd632a83ea9ee719543cd4f718caa13727b7c5b706162bc27b6c5b7002a332a7b5c5b70f413da63c8827305e93d9e3c8842b0949320e3c889ad190539c64e186810782057a75cc9c30d023ae47384f658fd623f46174f638fd600345f94f618fd625c46894f5f8fd615cc5d34f5d8fd619cc6784f5b8fd606a27acc7eb0d2937163808dc49eaf111c5784f55862e332a7a9c4cd15713d460a88c2e9e9f0c746174f4d89a630ba7a5c88d17e53d263148d129e8f0fcc6894f4591922e9a784c9e91e113d0e15c8a669e8318046784f3f90c626d279ec9eb0e913cee0ee894e9e7321440574f3788c20dda79ac8910a593cce08383609e6310ac0914f2f8f2a0c42795c4df1e553cb64858f2b87f631f26becb1f164e2c8c58b8d7c9e532c9c41b4e939aa63a4a6d1cbab1b45385e6b38e169ce7354c7394d9f9a7a367a72fcd5315e6303472f4d779ae235da73acd411ce939be6ae8e6e9abf357c4654f279abe15d2792cd5d00093c8e6b689e69e4335b43854f1f9ada1a8a78ecd6d07893c6e6b383429aaf355c2464f199aae1f8278bcd57117d3c5669e852a9e2734f44ac4f119a7a1842787cd3d10f13c366b486409e1735841244f09954e20aa783cd5f00413c166a488d89e0735242bf4f019ae2140277fcd5d09a93bf669481da9df735740a94ef99ace1ada77bcd41012d3bd66b384f89de7357c07c4ef19aa60f3a777cd5313e93bb66a982129dd7354c02b4ee99a82190a773cd530b31299e53384689dcb2e440604ee39a920572770cd710c2d3b7e6b880d89dbb350c4304edb9ac217fa76ccd4105cd3b5e6b381e89dab359c2b24ed3999e217a768cd6d01e1311e6b6854c94bb35cc4744ecf9ace1b5259ccd6d0f7929a6579887298e334f44904c9995f21d42577ccfb00f531e66a9871698e735b40264c659a7a06c2624cce1189136265e28d889c7f2f446b287769937353464d4eb59a8e3ad2730cd531cc13a1e6a98e869d1335347444c699a8e31a260acd5d182937ae6ae8dea9d3f35c474f4ce39a8231726e2cce31b8931666b88c58956735b45594eb197663ac264acdc7044131ae63583dc97a72f4c64a853707a6036a64acc950376093c29b4c95910a287406d4bd397a6325444286cd01b532560dd85cf0a6d2f4e29b871b01b5328e5e28d1f1b11312e6b683309923055448f88b698933534032825d0b4d371e6e38c491922312c000818d06fd32463ce805906fd371e6258dc70f3a27dc1bf4dc798920004286837e990b1f7c64085851696182c642803305b610ac6e34c938fbe2d2c59f8c9319220b6c6e34c6d9a92) (ReplayFast.packedGroup 6 0x317a84ad08f17ca3eec7db50939596107c6235091a11e42045f78b23202e390a847caa31c1542367c68aaf180a14fc30e8a52a1172f345e38d371dfd422658b8b1f164640b2805ccbd2015421e7ff8a3d1e1d421667c8d2916c20be47ff8d771d3a28f47d487671e1d29de53b9083817e3252840cf3b164e2f945f58e6aa0ff09845ea4fcd981a01dc7e64ef3979a2f24779505b8b8a3994573905aa0fb2f5c6ef507b940a018c6358f8aa0f319ac2ac8dc4a0ef289c771507589ee3f72678cb7116de33c280acf67202941ce4958bd498272f8c7224ccb87563f82590c5c516422b8c7228bd719113dde6fd8e90a0df311461d8f1a96fb2df45bd8f889dcb32f460b837905023b927b9cedf1b9e312a56dc6051e452cbe597843b1fc222ec6cc4f0b9c5a3adc5ba8c629e4b396c7928f0b08a20cd47b98ada9e17396c79284511e153266761907199523fc263fd02118fe2a5c657cb6d1cf5386e180902a9bfb37f40e386f31c3529666578a58a03f2d147208a9f1d5a407c8288ecb1b82322c757902118fe2dd48388c991e6a379c80f8c7f2042378454b85c1206a350c5a28a9f20a23b2c6e08eaf191641bc17e8e0099332a8c5938b23162e2b6456b8ad5152e2a0465c8f351bce33847f189cf02820c344088f99202e2ae48358c6316da38746948b631d6e2af46f08c2b1b3232e479a8ce105fa200c3348a6f1c02320c7168cf9175217746918c690dfe0dec7af8e77180a14141a78c9915fe3dda64ccc9915e62bdc6658cd11f8a1a647818f8718260ba47b15071952e2db473d506f99e634a45518ad715aa30ac65c8ce116ea3b2c67c8ba90bba348c8368c690d321bfc7e2900319a23d847f08ccf139e13147b69017196a41ac6318c2d12ea418a836cba90bba348c7e98e391d853cf65518e0b16462c7c58b8bd9183a30946f18e2b1f863cf2835cd7d164e2c8c7328fbb17c241a65f18a8aa0cf2c9c5918bd917b62a2e7218e0e9d8b3adc73481171c593dd67ba8f7115ae2b5454b8ee31d8a01d4545505b9bbe2f5c7dd4afd992238b257ccaf915fa31d280fd01f139e417a80fcf3515aa3f847f18ccd19b6334466b8cd91a8611b4270901f1bc238047e28b17163e2c8c5518d7d1c164174824905b208d419638788030e4d418e5b18ffea0c336ac7a2505f952e2c8c551901720ba382c5f88e43208d41765768f351bce2db48258e1d1e62295a77ccb011ea5416e5f88e43172233e48258f6719e6416c6c08c191c9e0c0477c87b716c63ffa77cc2c9084e1cac7a48c450f6e3be282dcd291d1e35ec15b824b1a5e39346898ffd174a3fca80bcb1f162e405a80fcaed08da407a82ccd251f9d3b9e5d68d251b6941465268a55174728146964e0b96ea382a656c8d314d130de6778a68979f35f43a28bcf1a422e0c5cf8c371b12002471b8ea5174a391c5518b6d20422bb46568c97168e2d2c6318eb71e72390454f8f3520963cc454b8a9b1f822e8c5c68fd297472e8c7004f4997222e340868dc897473acc6468e70986f34845c28b8316da2dcc61b903d17462e7c55e8bcf208a411c6b18b2717e22e445c58bed1ae60cdc35386391eca3e2437883050eba14647a48d8309c6227c0248745199e206c2658c2b08ee1f0c8288e0d1c3e391c82490571c8639b481e8ac5186e2af46b18bcf110637146bd8d81163a0f446318b391da23adc0b8864d1c5a39a47738ddb0af638fa736c5031cd9415e5f38bdf20ab2b94829cfbb1bc541463708c571b8a3614827cd7b16323602826ce451f71412e79a8de70fbe2db454b8c52a0432cf47649021149a295469650499f6e2f9c7dd50479e762c9c5f38bed1cd541165518e0aa087003c65486f71ef641066798b6d207f3b0c7f69030a07b01246cc4ea3971a2ea47e98ea306f540ee6689011075605047b88ee2a0732f6c5f48e0f1bc540de56e8adf1dae1c1476a503599062db470e503395c22b7458084e6a06333cc774502f990240847b1502d9c2640a68148d84a0573a3c7279029983236025a0c47b0f96313c70f5021968e408259dcb6d1c393ae675c8b3b0d021a740af4b3b96762d04645502797b230345ad5025891213647878cab1d853a766798bb316c631a474e86ff2047170c7ff50219b8232b280fcb6d1f81407668e8fd2a0372db46298f6719e63b0c7748fed934e3fb280ccd1d1752098412b8fd31b1a360a80bc5031bb140565b88b6f1b823aba71dcb610d7a32325b5cd531aba2daa717cd5319f238ba6d3caa51a52369a795c063098623cc4e1868104e61fec3818f2a9a8f351c67c8e3a9b2b35345e28d949d2b2ecc6a38e949ba3354c5798dd09b7b34f46a38dbc96af354c5ab84c90e2d3cb603184c311e6270c1e08f2ca027018c26188f30d0201147954e9d9766348c74e501199c235341d585a69cfb35b45d78e7c9c93354c7244e099652050c4d08e08a01f3014255879f14a53b4e608837914523b4a806cc170a7e25147724efd954a14fc1608efca017305c1cf84391dc94026602839f110e294a803cb290fd61264704500598221fac36f8ed2a007305c3f587851dc9400660287eb01ba294a7ffcaa50fd6229477e4a69997606e45344ffd96520b8c7044ffb9652029c7044ff99652194c7044ff7982200d47694ff5980a11645294ff3954a1efc77e4ff1954a03cc77e4d77954a)))) (q (q (ReplayFast.packedGroup 6 0x40de3db8b631816426413b877b1dfa37bc6888e991c12317a83fc7cb1c3d2a865ba8ef2994f02440b583372165427e2268bb71a3a389a854d0a90cf20f646fa909f194e431c847908119022fbc5ba8b6d17062e0421982f9017631545508d9918562b045d68d7d20aa42547218c9321222a5c4e7896318a6426c83f8f670b76040c66c81f91fca3ce46b987cb08f6156475b902b18c62a6481b8e1f1ab235d460586610ef636946f790c1189639441d290ca954342a484f80bb18aa0be45c08b8316ea423c8408bef1542434c2ed856b1ab2436477990db2146435c7258e02a1b7422470f50d996da2a5c6424ef39de639a286bcc81218e2db454b8c531ece336484889cf15822b547ef50d5981e317a725cd9b1c964302869cbef211e42046be90551c862a84854909f0176315485182f917022e0c5b68b75194e431c6408c9321222a5c4e7896318a62b7c7b38c6319b23adc79c81f90b76426c56a8b17163e422455d8acf158e3f9c70f8de91ae611ec3448c0b1b3640ac3bd81e31bde312a868cacf0f963f92550d09f086635f484a50a99afa3952860cbc91796027c8604d7596c22f2c5e386891ae9427e5b6909f0cca43246d890c719022a5c6298f6715362a7c7d9509f96da427c62a90a91b3243246d88ac316ea2a845c08b8316ea42a46cc909f219236c4561908f21022fbc4d98b2321222a5c7218d7d139e321484a8ad520fd2a865518c631d6e3ce40fc85bb152e426a854cb6d2151433e2588e5aa153427c8648db12152433c84f90c91b6242a44948d7d212a2b348638c8116ea26cc54b8c5321363d9c2dd81f91e723adc5508c62a19f3154494877f1afa4252854d0c91b6242a48638c810cca2a5c54d8a9f18a63ecc7b34adf95be2b7476b50a9a13e43246d88a83194e423c8408bef18aa2b3485490cf2122258c81b8b7518c5433e75b8f3903f22a8c2dd8d7d20aa390c64990910e5e31c453e8a75214d42a68648db1159a35f484a90a9213e2a8c5ba8c62a1533adc79c81f90b762a5c4d9909aa14f42444e78acd152e2a6c56a8b17163e430c7ef8fe321363c2c66d90a70ce240aa62acc551d2207e479c90a91d6d43268638f3116da2a5c629509f9afa3952865c4911be1389e2af8e619c4e3982714ce2918f12a766388a7d1f672d2459f8fb298f7336c6248fe51b02008c63d50cd9d6e16ec79c81f89c7b37bc7914ca796ea31546be8e55194e35f45b68e3d218e3204866843305f242540ca9091139e2a5c56a8c53153a3f9a653cca7219602ec7488aa3213d2a7666c8f66994f371c5a58f3116da428c7418a9718a5432e71e90cd1b6235f45c18d591ac231545e48bc71caa432c72a8b751e723adc5518c62a19707e45518e910efe425441f89291e16432c65380b6a19b431c8668f3116da2a5c6294ca79c423bb2866cdb1159a43345ba8ca707b237d45c08b831b6238f46ac8d611e723adc3ea8df11d0e0c146d48a9d02f6432472a8aa318c543360fc85bb1afa38f484889cf152e2b547f1909b032a26cc84a50cb97962f1c6c350c9964e2fac8578c50953b2f2c5e38d8695432a8454e88030e1e3252863cdc71696428c74150c59e72318c75b50c38b1e19a464a4fb390063eca860c6051aad42fe62390bd8a160e84457902aa1772f245e38e271de142e621d8ced1b8942de47289b7192942d670990ada15a3612854caa317a6318a859ce4f1d1e42b65878d80a16336046bd4e3d9ac2423c8408c551b8e32045a58bef16ea2db471e90a31d0642c421982f919263ddc84889cf1afa395482a90951c8642b479c8eb71546318a856c1f9154616ec54b8ad5162e2c7c8448c5321363d9c55d8acf158e336407b8983011e387c6f48fe7201a3c2c81584c9181634946b990aca16338f45c08b8318aa42c44d990b31b8e2d2c8518e8316da2a5c62950b39e6236c47bb8d61211e42045f78d7d1caa415484a8e4321662a0c8548c92a1672fbc84790811c862b345ba8c932122273c56a907ea1632a8c71e8b6d16ea31546e38b4b1afa39546318eb71e7207e42dd8e911e6e3a0c84e8db117423cc2857cbcb178e302c3ff50ad9a660e947b950ab8cd2163c79650a9959a424439789cf18e229f453a90a715aa3f8a853d0a3211e42045f78bc9178e1f2c23d855906a640ac6938aa31536422464a8e1f0cd20bf47858de9116a3bc45da8e279c52356a83fcde721463f7c7f18ccd19b6334466b87cb0ab20d4c6f4902b20fe3adc5518c62a0ff30ac5d4908f21022fbc5e58bc71e7207e42dd8dc32112387c60581e3040241fc713877aa14b140c2ac83531bb1428e79b90a19bf616ea84fcc631bae07e284ecacd152e426e6e38b4b1e6e3a0c5b68c8118a63d9c66c8ad52122273c7ef4a95952a2a4c5a48b3f0cd2163c796509997962f1c60588170ffd36c65a48db1167e38c67388a4d14aa296c8094ba1952e314a71ecb7f17061dfc3328d7d1c793ff67228dde9c7b395471e9094a01b30b4779caa318c53ece3878f2ca0ab423c5f28bdd20a938f65b68b731a522dd46b0908f2102371c6408b4b17de2d245e68bc7152e2b5c58b8b1f16462a8c6fd8e4318c616ec79b8e8318a63d9c07b8a17011e30b4633902b1bd634cc690849b02260ed471e8fb31c0e3bcc16e88c3201a317c7c785c917423ff2779cd211de638c461c90978b92) (q (ReplayFast.packedGroup 6 0x42046b58a951aea2fbc8444d759c3e35d46b98adb139e424254acd9915822c9c5f78beb152a30ac8548bef211240da56dcac115aa3f8a6bacd59223230ac6cc90a917962f1c6ba8baf181636c446f89970ef63bcc6f78ada9ad735ac6b98c7a9ad742446cc90a9211e42045f78d6b1aea422470f4d6b939e35ac5f7908f2102390c6cc8ac1219236c48918e1f220e2b547f14c7b9b32424456089cf15aa3f8a883c72f22322dd46cc8ac106a6156423d902b220e05241a291251de61fcc638858f0cd229ec54d8c949ad736645608b2717de2fac54a8c2b21522fbc8449036952b2a5484a8e0d1ad6315c70989cf18f540de8479081164e2fac7068e1f206e4252891cbef2111321688c8c55190a448c86b9090a2473214891911918aa429c5919091223243244948db116ea15ac779854f17de423c8408e4316be20a46ac8d732152443c5f79088a21f387c88790c11dae2b046e250a79646424488c9123190a429c5af908f210235cc5ba90a912c6437c55d8adf1c3e447434491291d9e40346b085572235437e4e7911918aa448c6b98ad51fc5446e749912495bf2fbc8444d6b964e2fbc5f58e0d18a2443c62750a7a14e3216642911918aa448c6b58adf159e446c86f875f224a2dd44608ef31ab22fbc84790811c862c046b990a9184e2cdc5af8b4b17922f2c59f8bad013e3c4c37b8da51e3204146df4b379dae075c8488dc5939e3f947f18cc719b6040c6e2902aa23735cc8478b2717ca2fac5ee8ae516222c6482a8e451c1a39743708c57184e273c88d902aa1bf35ac6428bef211e42047218b75184e0c4c3db90df21222b3c5808d73223242a48478be517ba273c4418fe51fc63b446238cc719b62cdc8158e8f1b023eec6e28c391bc610ec08c900d224a0f2c70b50df964e2fbc5f58e0d18ae384c62789cf21bd2b7e88c8c55224635ac5678d732192423c8408b2717de2fac6d88adf0a06315c7069055212a390c61390cd1d1e427466d87211f22449a6b5cd6b1afa42526b5d08f21022fbc86990891c3d2a566b9908f21022fbc61390d31c3e315c62789cf2237336c7f25123a24635f482a5123a2323154891911b21ae424288dd11918aa448c88d8a951ad635f484a511ba23231548918acf21922c9c5f58db12236383484a90cd213a1cbc84850d78f962b3c4e78ad51fc52b7e56789cf15aa3f8a893c503159e3f9462481df1bb132166be9094952b2b3c54b909b1bf616ea6b5ccf316c642a45e58bc70f6e0c4c7ff8d77147a3e9c3ff8b9f1919433688c90c91b622dd48668c54a13b05ec5418c710f6e2d8c6b691192192428c5b68b752152431c6408b3f1a8233cc7ff876f02e61bfc182909d0aa21d7469d8bc917ca2f2c71187f31de620ec78c8d5711b635aa84eced7213a449454a85f9190a37a46918ba918d2098480d509d97922f1c47c88071dd9448e847908116ea446462a90a9164e2fac8918e0d1c3e2d8c84e9095214e1a24893856b1de6430456f90d71dad449e84790812246387c84e8b2717d6383484a90a717de390c88c8c55224e366c8485127a24e424276bd0a316da32045768dc71696380c54b8e1c95bf1a245dd8c0b16c633cc7258c8d07f2072c62f8def0f1e3c8a893cb75223242a4894900d212a44743448bbb16c6428c5b68c55218e32045e48bcd0456258c89390d7152e380c62990c11ece3bcc66c8cb301ee3b6456f8ecf1dae2ccc69f855908f6359444a8c8d2056319c37b8e0719421f24783512999ee25d4725512796da32045768dc716962a5c70e511d96ea44648548d630962392c67b900c9b372db44e78a97190a2b548548cf31c960fe462f86891776302c8518d9b16c62dcc8518d2921522d2c5f58ac11c463f7c66b911d1bd1366e70182871e460bdc6ce8d789c972d8c7258d9aa14f44648648c551b6224a45418bef211e42047219091159a1cbc6388aa314ea29f488c8b7518c63adc79c81f90b76429c649509da11e42048918e1f223243245b98b7518aa42a487590dd1b6233cc866caa318c6433484e512595463c2a891cbef211140a670983530ab240a2890ccf30602369a88fce450cae397288eccf916b6323288dcbef211144666be8e54a15b384c0b580912159445e6828ffea22b095c6c151139c2618e42e490aca12f18e484b511182d6024462f510f8e9a1f1462f510d96c236642e184c91ffe33cc7b3898301ee2bf274dc0091f4e2edc5b68b611ada3a6a885cda510d6355a884cc2b17562f2c5e38c0b11be09dc3bd8e571bde3f6c3e18f22a20f2d8c6158bcb178e2ebc60588df0ef637bc791828718be34bc1fc8e08a20b3a9478751039ca238b271ecca9206135d66158baf18161a246ba8d9f0ef60b1471e5101981234bc8034e9b8d12366c74d90f4a1ff38247f950fd9dfa126a87dc66b1b8943e66d08ff2a1ef1fcc63850f587f2317a672c66b160a28646728dc4a1e73a947a650f199563232877c7b7194a43b68738276a1d72eec5af8d2916961edc81b8c0b21ba366c686908d04ed3b967728d12a1d31e5c5dd88071d2543065dd90c1013e05e46ce8f12a1c3438470950e79cae3bf46828d88a1cb2bfc08c8c86a1c72eac6c450e1880a13bc85650df959e31ea86ecb630f6e4264725cfa71aed436e7ed82b709ee317a86cc40509de317a869c915130a317a865cd1d1b11) (ReplayFast.packedGroup 6 0x37a25e8ce1f17a200247528c8c97a3428c5e890ff1dad392e6408aed1b8e2d2c54b8e1ca1f344648479081224a1d7c87c8e1ea12f2d7c6428bb7215233cc68f8aa5191a436484b8a3d03963ffc6d08fb51c952a965db8daf1945368e6428bb7215234746d18d889c973a2461a8a5ca0a7423c5f28bdd0232414a6cacd1f16be2edc23b825720863c3a842d091210a00248548cc116be36546428bb71d4a3232842d0851dae392c8518aa51106052c6428cc1176e2fbc84790811c8632045768dc716962f945ee8d7d21122a5c70f8e1d16022b145e890991ae6425c6238fbb1bc6234c57a90fb2055365688c90851dae392c66088830d7a13245509125211e42045f78d7d2112387c5808ac50e32365464350859c9633045af8aa5110632145db90a9218e423c8408c8115da371c5a58bef1afa422454b8e1f18a63874842908f21022fbc88c90891c3e2a6c6608b5f16ea220c14d822b0cf20f648548c811c46170c264890f224a30cc3788fff196e33dc679910d201a3d9c25889551cb6331c54f8a76a10b42140048ea51919421658090a316be32145db908f17ca2f748428c85176e2f148548b4b1a3a36246c18e891d4142166f48acb21fe35cc8424dad97962f1c1fc8c0f0ffd421682a8c46a1ff32148548d891fb6341468384f718be0fe460790fe98672a6c64290a9190230cc58090a3176e33cc65190851ae636b2619cf67153e420a88acd152229368e5af8c85176e42a467c8d1d1b063a2423b8c5f1e2630cc6d14e4b99822d7c5b98c85176e2f148548b4b2222392c642911119822edc8548e9b0d12330274dce9b215e3f6c68284f721e9392e74d8c0b0d123f6c6c48d031a0a423472582f707f23c8c6218c5ea1eb43d47255083825a420a5e8cac51bce3214854908f17ca2f746c48ccd1a3a34546e18de9127a415475a4ef59dea2f4478d4dada12637a26cad08f17ca2f7408c90529e3f3c4475f8f1e954b33046be9095190a43645af8aa5176e42a45e58bc706261edc8738d9504ee36b462f906f1fb600247528c8c9b8742846e150f9a1522dcc64290d921d5427675885551e1d3306660909d223243246d88929107e449435f908f21022fbc87c90891c3d42765b690c91b624274848888312c611543979119219236c45418cc1190a431c847908119022fbc5ba90a31bf635cc8888ef321122a5c54d8e1f18a6389c5688b01188e31c454e8d6914fa29d47b390c3192a449453882fd206637a46318bb12176358452c84b11d9d3bce6408aed1b8e2d2c54b8e1ca13b42448518c8518562eac6cc8ac322324324863908f210232045768dc716962fbc3978883152e314c70e90891536427488c8a9b16c6366464291111de6442453d81492186449284ece1f213a44948768d7321de446484e9125190a2eac5618c81156e29ec5408ed1188e325438c8d6915423ecc10484ff1ece37a468f8e60a1df31c47138a7d14ea1fcc2848c9515422acc17e84ff1ad239846f450ed9536428c6428bab158642a48638c81167e43b454d90a3190a2eac85490c719022cfc53d8a81192a3ecc10490ef1ecd43b66388a9d1c4e29f453a8d89192a28d417e8f9b195243b287ccb63190a44440a49108a19b3ffc37f50ed9bd2406e80c901aa13b2b0c84e8a7b218537365dc8d1d0abe37346c450bf8292157c6254dfba146220c3978a83223243245f7908f2102390c64290a9218e37ec8448a971536314c71390bf15061cbc85191191536389c7798ed721da321464090cd190a2ee45b190a91902170c13f90f8a19b42bc68f827f1ecd43b687690aea17f387c5688b0118e229f453a90c3192a449417e8de9176242fc6c44dfb99022bb46e38b4b152e387285fc0091c6e356c6b488b5217d43b60a491249c4f32146408d1d1a3e37a47b38ac9153942be6058c8517722d8c8548d891cfa002462f8fa707f242ba779cc851772446454d90a316ea32045618c71153a29f453a87f31ece430c64a8ef31a3e449417e8e271bd1426628583d11da143be68f8ca31bd228d480c8f9b1952406a713c0691c4d33066608d7d212933066608d5921de42648648db11982423c8408bef02f6422470f4e879c2a3a1a877cc8521b243ba84ccc8513da4262660cb6d1982424464290d921d933066be90949b9b3734625509d98e229f486150ef990a30ac5d58b6321522f2c5e390eea13335f484c9094a213321485491091b3143e67b38cf321f2328a876c8830e5e2fbc8479081213243246d890c719022d8c3db8a9718a635f48448e1f15a243b4541909d1ece2a6c54e50ed990a44648548c2b152a2eac8765099990a2ee48548b630f6e439c13b90989987330c6608f52a13735e475f8c4a98f742dc6f44d6b99b23f7a82ac49d20a536466c88fd297a311e45e84c85a232315464290551ad61f2c63d5055a232315464290551ab22d8c6cc8ac121522c9c5f58bcb178e426c5f79088a137383484a87b7194a09dc77e8cf3152e426c6fd85baa0ab424488c8c55190a35ac5b18d99158230ac8548b2717d6220c82a8e0d212a1edc54a82771b3a3bf467990cd175a0c4c6464d9f813e367c7898c0f0dee442c62f4dd98a06077c4258dd8952b2dd46cc908f17ca2f2c5e38bdd194a23e441d91251de61c648729052a0ab2fbc8444d6b9ad635f482a4d6b96ea2d8c6cc90c9211e))) (q (ReplayFast.packedGroup 6 0x3232821cb6319e634a45f88b9117162fb459e8bdf0dee28f400790431cee3e247ff8f610d623d247695105a20a002278bc4c90ce23c5c52e8c0b18e6246446f8c031aa92bbe606862315dd3dd665c8a491eea406c0a090d8a0770eac5608fdf2076131465f8f6b1cb53dc647b81471ee23dac7718cbf1cb52f3e7b48a631c82412e7b48a571e9e40848258f669e9f3cd46f38a9720693b5e5b68b75185642a476b8bab1e9e2aa47d44f4f94c6390476b8aa9153e30ac52b8b751d962d1463d90c71d5e322c80f82fd1cf53ea65f88b9117162fb45c78bdf1a3e2f146798b630cca3ea47448c331e9e3d4477e8f8d179e3e3a619cb6307f2303c87fcba71fe53ea65b18b9117162e3c5ef8bc500121bc451a8fa91ffe3d846078bcf979e3b4e4ba8ed29cf32eac68f82570d32360c73c8ec2a1f7405c834501f8cca2d8c6798bab1a3e2f1467c85dd18d21bfc6d58e37213e3ffc51a8c1707f23a247a650a983f216ec79b8f312096390464b8a651d0642a276bcaa91dae298c7208a9f1d5a295c6cc8ac31d962d14615901f15463c2c87d8aa31e162dd46318e0b1ae630ac59e8a0519720bf46798da71cf6348c5d485dd18d238dc41990ff1a861384503901b1dd143fe67c8d2318562ea42ee8c691c6e35cc5518f0b1ba60bdc85f88330dfe0dec5028a811b322b0c5a290fea1f7322c8638c7b20062ea46b98da716c634a45c58b8d171e2a8c7058c690dfe3d7c605907ea0072bb479a8a9f152e2a6c7e08eb31c0141fe8238bf11afa422483f9048997b32f48014c179822305c7a350ff9a522d8c84f8d731b4e2a8c7058ad921fe34a45b1909f1b523d6c6798a0519722cf46708c2b1b32273c7a98c85157a392c7af8699069e3b0c77b90991f0e2e0c6aa87cf0b1143fe80b90ff1cb142fe60590be9cb3405c62b8f3b164e3ef45918e1f1cb22f8c7354da796c626cc3db88f91b4d426608b825f1f0d43fe3e59068a0cf41a480b8b6319e620cc6bb8ee912ea349c61690671d0d3b5e54f8ecb0cd2163c5028a9b1e592f466f08fc0a1f33d7c2c54c7b952e4172552cba90bba31a273dcf351c0239ea84fcc0517fe3d7a872c9a31aa1392e7e28de11cf72a5c73d5109940a3cb26e6cc0b068a312a861cae3211d42968238b2717e22fb462b8e0d20ae41248528e42990b3344808501ba0d2405c5698ad714b219c465a90671ea93a1e5698ad7197232d47aa50dd927a3dd2847cfb70b8a3eec5eb8e5c9617315c14d86e11616396c7378ce91c9e306c62750d585d23e1a54acb07161a3d5281bc1891b01447e5938be717da2f7c8248e0d18ae052c88f8a79086e1c9a86dcfdf21b31c147f04f3d975a348c71950699f6e35f48348be11f7541a66be8b27164641a47dd5039a02e315c5938b231e76387c81c8f3d1cb23ef284acad71d7a419c7ca84a6a0cf3edc6be85c5163e2c5c6748cef2056419c72e50c7a0a23702655c20518ba32ac7874eb9a0a23ae26d7d1191a862fbc5e58bc71b5e366461590c72122220c84a8d7d1ca942568648d7d211236c45b1890d0b822b0c84a8c5521b2436c81b8277152a356465250c79b5e431c6be8e54a18f43246d88c2b2232350c8638c8115da371c5a58bef21462a5c6298e1d1ece33cc8488a9f153635f4844888321aa33cc5b18d99158644646a1908f21021edc86e8d771d0e387c7d39125068e2a5286ad09509c231545d58d1f21aa0fe462f8e89146a3e6c654901b190a37a286acc2b17562d8c88c8d4317962f1c7ff8d770de23e9c74490d50401368e1fc8ffe9b5f44646d790c90dc636c26d7d1191a86431c847908119022bb46e38b4b17de2f245e38daf219236c46d18daf219236c48638c81152e314c7b38e87218644926d1ca9718a638747b38b231c8635f48449091212a220c1a084e118aa347c5b18cf32146368c8518b6315362a7c88c8d4318162ee48888d890de23ffc2e190c3224a37346428de89b47387c5808ad11b4644247ff85c307f2317c7448009146a385465490c3206244943388c79217a35a4623501b9a3e44646a190c719022cfc80d4da3a1462a6c54f8bb11bd2082417e8c94a2131bc437f8d1f2122220c6be91191a86328c6b98c471ad244246ad8de89d0f44646a187b716c633cc6bb88f9100e3a1a86ed1191a8643726d3cd67100e33cc6d350dd99e643726d7cd7d1ca9436e86c8bab2232350c72b90db21cd32161048c84a1532a5c6294c8585fa3252861ca9f1536430a5d2cba51e39425e3f6909d960629a26cacd1f16be2edc6ca90191b06410c0048e37213944665918b6d223144268478be517ba4152842cfa9201f2abc8074cc1960630da88cd119198242145b08c2b1b32431c6408aed1b8e2d2c88490a3152e314c70e8a9b153e425c6428f67216e37a2642cc85176e42a46d78da2a23335f488c8cc1210a13248928689211e42047258e1f1b321af45508719158a35645f28bdd2122220c8728fbb1bc5392e5f79088a21332148889108a10b421472585db211e42045f7909f2112387a84fd119210a392c20a9125214633045af8d59190a42a48638c8115da371c5a59111213e2a9454b8a9b153e314c70e8c7b1ecd392e8488cc116be42146ac8c85176e42a4863908f210232045f7814b1c9635f48448a97212a314c86c90f9154a3d9c5e88a9f190a2a6c851909f216e) (q (ReplayFast.packedGroup 6 0x396460e8be91c563b32849cce1150a32e458087cb18ea13147f14f9393663e4a544ccf915123a346f94fc18dfe3f047124f2799f23f4c1bd8dd31c4a39dc7be8c0f1e4e3fea7c9c8071dad429656188bb08da3f7a793cfd919fe31b27c0cc2d14b23e027cacc7b1c8242a45314f4f9496293c5288e411e9e2a344018eb89c4b1bfc6d58e37213e305c7a84efb9df63bfc2e68e24951b29447208c7a95131bfc6d58e37213e305c7b28c0f1ebe357e5578ff496132afc6798d4120623b0c34c8e4b127a31146308ee3086e29c45378b09091e32fc7928a58951f3d945ec9004a23f1bdc8138e849bab0be46798bb718ce35ba71dcd191c7535be68f8e8898cf2d8c00486f11d4a3ffc689c5c319193e766b086711cb633a4859504fa13e28f2588cb11209d411617c8cf31aee3ffc75281731e2a3c5e5a68ec29f0325d471e4d0f96c6303c1fc8c331fe6343c70450f9a1f242fa807cb6319e6170c4878d77201e43fa619cb631a520fe4619900f1aed38ee34c8ec2a07734747e74ddb9bb63ce45328eb6988b334c62250ff9a5233cc5b190fe988b24f475a4f9b97fa3c1283bcc0b088231ca66accf51a82083c6a34de197162e3c6958fc1981e3d7a808cae5211d43661d590d920213b5e5b187b71c7935462ee8fd29c7b33cc71e8ff09b832a8c5e98c62a18f431c52d8dc09eff39dc78182dd1efe39dc7c38f0317fa3542821cbad2085297e5b88b6f218e322a724c5dd203939ce7398e49205d2cee59d8aec961b2fa47354a6595462f4c6314ddb83f216ec79b8ddb144a1f7c6f38f351c82325c5328e82960f2c1c5868f6c9b232d842648d9118c9435650890d49fd3287c7e78dd31e5d376e6ed8e4114c62db48544ddb96da376c7f4902115da2a8c7058b8d167a3cd46f38a5f153e3b5c6a08ecb185636648548a9b16c63cb454b8ad515ae35f482f8fc10d1a273c6f08cd51f8a41dc5d688e51c023e6c7568ac11ad605846a1904906261edc88b5077968a2cf46458ecb20ca39c27cdcbad1f35335666a836f20ed3fbe3db8433222d376e5b68a4d1fd240845768b8d1e6a379c52f8aa31c162a7c76b8c2b21522d8c54b8d7d1f82376c6a18fef175a31146a1902115da2a5c7e08b63171a2a8c79a89b71c02372405f8f0a988b3ab40b0904906261edc64e91171c013fbe5268b45167a322c76588031ce1376e810905f139e2bb454b8fc115aa3cd46f38a5f1b32376c7f78b63171a2a8c79a80bb136e38046e480bf1e153fbe7568cd91fdd376e5268b45167a322c76588031ce1445e6468e95222e28f27f7cac11fbd37262648dc89f3702ec7cd4dc99a3a3a527cdcb91171a2cf412b8d15222a28d47cd8d8b1b9231b40568fee9fd32db454f8ed71d962d148548c7b218e3abc7f48b451d962a7c52b8c7b218e322c7578b631e6a379c52f8c2b1bb62d147658a9f14ae31ec8638c8b18561f747578b751546318c6228b451d962a7c63d90c7136e3aba622ce7b0bba33e46cc8ac118562eb45b18d291546382c05f8f0b0992319437b8a3d001e427c6d58fd31b96341468b818f004e392c7428c1b184639ac79f8c45158233645518e0b0f6e25d46168b17163e40ec7158161139e3212622d0871a8632144e790129bb73ab405d8e8a9fd3200c75c50439a3a38ca7dfc18f0abe009c5f98c1b184639ac6c08f3f1af63efc71586e1139e387c07d8fe097cf2d8c67b89751ffd3a2e3ee8bad136e39ec68e8e8aa0272c5c58f8e2a9cd731bc5f18e6b1e7540ee6be85c520d2397480b8cef1d0d3b5e5b68bcf1dae3b2c5a290a9153e40ec59e8c8b20262aa46158bad2042298c7208b3d15462dd45f88b8b17ce2fb45c68b8f17be3b2c6cc8fa91d5a410c6918d271ed62a6c7f48b3d153e3e3a7f4cf0b1a522eb467982f918662d8c2648f490dee28f40078de51efe36947c48fff1ebe38847cf8c0b09c6227c7868eef18f227c47f4809f10d6171c6228ddaa0872b046948bad171e2e2c67982f918662d8c5518c63153e410c7a48c8d1e1e38ec6bc8d59062611dc7348f811b563c5c66b8aad1e1633845b18cf31a5241148238b9117162e345c78b3d1f3632a46c58f9d1a263b0c7748ccf1a7e269c6b08fed18ce372411a8d6f045237547f98ba7157a447c5478d5f15122a347ca4d5f84ca357a88fd11f112a3c9c30c826518ae42947c990931c3d3c5e54d8c1e9f032d8c6948ff10e8a3d1281dca631c82295c81d8aa918562eac68f8a9f16ea3b2c5a28d99154631ec6798b630cca3ae48638eaf19161f7480f90871e1e39ec3db83f90dee28f400781cb1f0236947c18da9195236846f78fb51d863ba46c18ca31d12276c5aa87c31c7e3c5c21b8f0aa077298c7208ead1b322b0454f8a5716ea3b2c5a28c2b154631ec6318cf316c63ae48638bad05f23abc6458a490fba3cf48438f0f1cf61edc0078ea519ae10dc7858a712076346472583ab1eea366468c8e4b0756335c5248ac120ce1c147f090dd0281419e66b8cb91546382c80d90669eeb3f7c86e8140a0772a8c7858b451d962a7c8638eaf16ea318c4ba8c2d196a32a466b87b71ac6322c6798e0b1b322b048188ec31ac234fc34c8e4b075624f47ba903a94ef09ec7878ea51a3e00246c1510d9af6008c7474f8f895a10dc7964f6b95da3cd47008ed3952e3f02809ce71149a29548094f498992) (ReplayFast.packedGroup 6 0x3c668638eae9e9f2a8c7a78f391d6e2f4c6314e5f8ce2397c6718f4b16aa179c7754f3f99f22ecc6195013804e40ba735d0c719153b3663290a1801e36746d58dcb031e42827b7cd1d178a33e437b800f204e36ac74288431fa53d3e5548ddb1e9e2d147658f95218e322c7b78ecd05f22d845278a511c822a8c7058b751eea34a46798bad0fba3cf48438c671e1e39ec2e187b7065a11bc1fc86f7001e3a946f28f7d1952388471d8f831fae38fc7c48e6b20263cfa71fcc05180202327c1cf851f0636946f28d1f19463b0c5a989db16aa38fc78c8e6d1f122f8c60b843717263c2c2018c79010e3772736cc051802100a766cb73149e19e41ec8df514a237e42dd8f371d0628945e78f4f1ede2d147658f95218e322c7208f751d9a39b45278b611d1539b67568b2319b23b347a78b451d963e548638c8b14a239047b78f750fba2eb45278d2916c22dd45518e0b1bb6315c6be89b71cf617747ec8e331e1e341437b800f210e36ac3db83f91b9639b47c48a8b1cd605847158acf1c3e157c05f8f0a9c572d845d687dd1fb238ac70550238fba2eb45b08cf90bba091c2768de51ebe1bdc4878c649c2334447ff4ecd9e9e2d147658f95218e322c5288e411ede3dd43ee8bad149e34a45b08ecd1fb226dc73d4ecd94a23d3c72080bb1d5a10cc6a18d291f2a3dbc7ba8aa3168a3b2c8638c8b19b2382c5278f4f1bb626dc73d8ad9162e2c7c80b90691c562b3c7668e111b793f666008c0519f2177484f84ed0805384660d8e111cd538ae58f8ad915aa424c7158ecd1b7b177467c87dd175a2d843448dbd1b66302c7fa86f71b9609a47424e2b99c22a1465c8c1b1cd63cfc7158fd9160a419c7f24a8ba1863edc5788a8a9edf2aa47a78b451d963e548638c8b1ede293c5288e411546408c7b78a4f14a239046798f4f05f22d7c5a28ecb1f2a431c6458b751546376c53e8e7b1fd62e6c5d68bb71d5a13245fb8a4f14fa39ec17c8b5f15462d348388faf149e34645248e4a97ef3c5451e800f1ffe32a43db8e3b1492392a7f5cddb1e9e293c5288e4115462d147658f95218e322c5ba8c631ede29f473d8a6f14e233cc17c8b5f20663ab466b84c916ae003c6548e3b1c960eac7b850239e163bb45d984371cf53f661a985591c553bb65288e4105f22d7c6ed8eed19e60be45af8fd905f21f748118d03201d3f662e190869ddb2d5c5adca4f19e628f47ff8d291c46012421b8e7b19f22d6a7d8ccf305f2293c68f8fb11a3e33cc17c8b5f2046170c8434fb196ae003c6548dab1d862d4c75884371cf5408e67982f916be2d34761902302e53ebe5a78b51169a132467982f916be34a47619045106605cc19e832d12ea0fe470a8fad1f5e3ec463c8eed1fb212dc4f88feb1e0632f47b08c11151d3fae5fb8fea9493335c55f8d411c16292480b906921ba050486c4f7199e628f47ff8d63001e38846548d291c4601241968975185a3dc46818b5a9ee324f455f8cf31d8640c469f8b551ac231e46b48f71188940ce67982f91a3e13245ab86f7001e072c7be8ca91b4238ec6c18e23177d29f617c8b5f1a5233e45d98f3d1a46403c8228f49153b0124713cb5b147941c66798dfb0f6e41c27b7ca4f14a23904551867907b237d46fc85bb1e6e3a0c5128bcf017e3c2c4db8e0b168a3b2c7ca90c719163d3c6ed8e7b1e763ab466c8ac11ede05846a18ad5162e2c7c80b8fbd20d13dbe5288f4f168a3b2c7ca90c71916293c7208aa30cf20f646fa8df90b763cdc7418a25179e02fc78589b71cf63cec7568ce1158232e46ed8a85161a131457c8cd919622c1c56c8c7516063dba87acd1d21e92d6e84f8b5a9feb1bfc6d58f5f001e3fd4779c7dd18c92bc65f18df29e4f2f846f94f3b96be02ec79d4b5796c232327decbb319f22d7c69480d5191a28f400781cb213e36ac7108fbd1f9e372c6828b4f16ae0cb48434fbd916a3efa7e1c17f1a2e3f4a586cac119b22b547ef4f3b976e410c68e8dc91e9205fc37b81cb1efa36845df8d82a1f72edc3ee9105222937ee4038ce29e9f3d3c79c8dc11d6d31de54b8c769e9f2aa45ba8b451d963e548638eaf149e29447208aa31c16292c75c8f4f1bb629346458d2919e637ec5a28ecb1f2a431c7578f4f14963ae45a28ecb1f2a431c7578a4f14a239045ba8aa31c16322c6ed90fb16c6388c6798d291c163cec5ba8b451d96431c7578a4f1916347c3328b17163e2c8c59382fd1cf633e45d88c331c4a38ac6348f3f16a62c347618fc302e6427c7de50fb9d5a0bf473d8d230cd23c2c7c990fb1a463e4c67c8b63158633cc6948a85197229445278ad515b2405c83490931d9a2ed42af8f271f9e0fe47124f27964e2c8c56c8ad519c2388c793830d10222ae45818af09e4f348c6428fe31c9635cc34c817f1e4d37ee5b18f7505fa19a473d8f0b19f2348c2ee901f17523e4c6348ead0dfe374c6d58e371c4a3f045668f5b1b52427c17b8c17181e0fe45578ff11a863a6c6aa8ad5202e41a48498ecd0292157c3ff8c730c46110481750a1804e3d2a837ce371d1a3f3c0138faaa1eb360c857c009146a38dc7468fcf004e3e9274dcba90bba31a46e9843f06f61bfc27f9099005239ca87ecba91fa536ee5b18cf312ea43f46dd5067861a2b6455c4f759e6a39fc63f4f8196c63e0287dc4e121f53b365918b1f162e))))) (q (q (q (ReplayFast.packedGroup 6 0x34a45518e0b150a1c847c88fe31ae63b1c55e8b01160640e45da8dd9217d396687b8e6916622b6480b8e59212641a274dcf750bba2ea46348dd305ee2b5456c901720d2424c72c8287181605242af8c729b4b3adc79c8b451d96431c64585dd175231a41bd8da516c633cc6118c251cd23b14435825f09fe3a6c6ab846f1aed3bb65518e0b09c2405c5454fb1925205ec8618fb0966313fc67c8c291816157c5da878f211a0bdc6394dd9a11a0bda62bcc571f6e2a2c6ec8e1e9f63387c7db50af9a46308c6128665176242bc6b74f3796da3cda669cd111d85305e69a8fca9e4f205c6254a8b9e4e2a2a7cacd2b181e389a812c2051a0634348124fb79e4e383c7db4b7b96c22dec5e281291c4e3c3a757cd011f9d2ae65938b2315a62b645428cb914a2293c1868f9915722c0c7ab4a8ba0222a2a79bcdc115523cda6e0cdc11d6e3ce45a28ecb1d5e3e548634b0d96063d4a7a7c90f1abf058c7af4e759582321287acbb121e93cde5328f369b772f9c0b98dbb1a0e39d2766c4c91d992d4650f89371ec530de8478b0305d630da7b7ccf909922d845e28bb71ede31945a88b4f203a0dec6e98dab087e357c7a28c0d0d3e3a140c78c789e6f2c8c75b8f39149e29447208aa31c162d147658a8d218e322c33c83d91bea37e42dd8f371d0628945ba8ddb1e9e273c6be8b0d179e33cc60b8b5f05f2334c60b8eb71e72293c33c83d91bea29446fc85bb1e6e3a0c5128b0d179e2d147658a91151a431c6458e4115463d3c6be8ddb1f623ab45988eb71e7229446ed8e41149e2a8c5a28ecb151a431c645867907b237d46fc85bb1e6e3a0c5128b0d179e305c7d88ead15820be45af8cf31a52382c65c8f4f0536273c346814b1afa2eb43ee8f3d1dda3c3c8438e7b1e1628f40078d6319ae32a45388a6f1c76392c1d5893d188a43647f08b091a06349c84f8ee31a7e37ec80d8ce296632cc45278ad5158233845518fb105f22d7c69e8cf31c163adc79c8b751d9632e44e7814b19ae29bc21b8f0b1fbe3f846b987051b4e3c9c5788a8b1a1e2e6c5cf8a711f5e341c6938d191b76392c616893d188a3184555909498c335cc3468c611dc6123c77e8ffb21653ebe26482f916be41147d783f921e63c52669cf75175a1f7479e8c671e1e421c73d86f7001e3a942e187b7065a11bc1fc8de51efa32a47108e3b1c96334c65f8cf31a523e0a65fcead1fae2b1c71f8f4d15e232fc3828ad51fc132fe5638cd315aa3f7a598ce7b176629f47768f0a9a1f2d7c7a48d0f21e53b8e6b18e0b05361a346308ee3091e2cc465f8f251b0230b474780eb15152c266798a4f1d8634fc5844fb1976e3ec48198f0a982f293c75b8f3914a2390433c83d91bea37e42dd8f371d0628945868bcf19e634a45a28ecb151a431c6458b7514963ae460b8eb71e722a345258eb9149e2944720867907b237d46fc85bb1e6e3a0c5128b0d179e2a8c7058b451d96431c6458ddb1e9e35f47c28ead20da368c3978a851a8643dc52789cf1586321472582fd1cf605fc34c8d1919e60a6c6a98ec514e229bc56a8ad91fbe330c663854f12f631c469d8f87123a3bdc6b08e5b14b1368e3348f0aa0db41b43348f0a982f3dd45b18c1705fa39ec67c8d231752177463486ff1b46389260bca4f14a239045b18cf31a522d147658a8d218e322c5518b751bb62a1465c8f4f139e1cbc6a1866517063ab46708acd05fa39ec67c8d231752177463486ff06f638dc7e08e25213e305c5cc8aaf1ea6153c63886691a762b547858fdf1fc633446b98e4b200e1a6469a90d51d0941b665c8a851586338471a8cf31a522dd452789cf0e5e41b45b182fd1cf6348c7c98d5d09c22a247938af11f6e2ed47078ad9186535766918d5315862a145278c8521ee392c76286991c7605fc4198e3714ce3a3469d8d5c986742247a98b011c3d357663889291be541b66a98ac319e632e452782fd1cf6348c8368ba90bba1a646348e4b1c6e3214668883309c240c4403901aa1ef2b0c08590f69f0b2a8c7118f8516c6199468f8cf31a523adc79c8b751d96293c6a98f811aba0bf473d8cf9176230cc7128c691ab63f0c5a988b5004e3b0c0b9833d197a40147264f858cd23c2a586ceb71e72293c5288e411546382c5a28ecb151a431c6458a4b1e9e08ac6be8cb1017e3c2c4018eb916be2c347ba84c9175a1f7463286f7147a003c6f28f7d1f0a36ac79d8b5f149e02ec7454f3b9d5a336479d8eb71e7229447568cd909922a347208f75175a2d1476590c71916293c5af87dd18ca003c6d58a3d1b2e1bdc7c28f7d1bca32c46948aa31c1608ac6a18b8316fe10cc4db8e7b0bba3f647e18dcb1fae157c0c78027130237cc7b18ddd213234fc76c8d6101ee30546164f3b97ce26dc6168e7b0bba3f0c6e591171fae157c0c787b7130237cc6ee816101ee426469f8ed8961b3adc79c8b451d962a348638c8b149e29447208aa31bb63d3c05f8f0b149635f44018eb916be34a47058a851972273c2e28e6d161a293c5288e41154602fc7858b451d962a348638c8b1e7626dc73d4b0d9d5a338466c8ac1161a058456a8ad9162e2c7c7a98b03136e39ec67c8fbd1cba3efc5d990271e913efe67c8bad0fba3c3c51e800f039636ac2ee8ee7213e3efc6e54e6d94a2350c05d8b0d1d593d3e7a78dc11d6e3ce45a28ecb1f2a) (q (ReplayFast.packedGroup 6 0x376c74e8f6b20be273c5a18c2905f233cc5328eb71e722dd47058dc120422bb464b8b8b171e376c7d48ead19ae2b1c5e78bad17763b4c64f8f931b4e34646b98ccb1f89327e563907f193d2f3e5af8d291e9228f47ff80491ebd3ea65b98bb71f51417e6e0905f204130a65b68c291bce1f7c5128bcf1b82327409680bf153e2a6c3934c9d9b82325c64e8e411e723adc5ba8c62993b32747b58eb31a4a34746668d011e162d0c6e08e0b192e299475b8f391d5a37844e78bb316be35f482b904717e22e3426490611fde41240b08b4115aa3f9a6f0cdc120be4082759cf0b1b82325c7598e411e723adc5ba8c629d6732747b58e0b1d66273c5a184c91b822e345b08e951a862ecc7e986ff1bc2299475b8f391c6e411c64b8bf117222e2c5c78ddb1a523fbc05d8b7f1e8e41847af8ead199e2af466c8d7d20ae412483c8d8521a2387a759cdc120be40826e4cb5f0176372264ecdc1153e2a6c64e50039d7e3c8a862c3131e252f3e5e78b7521892f466998f72a0c32e2c5c68b8f0abe302c8308dca9fdf2d7c5d98fee9ed737048108c971ed62dd48628e409f8b3f1454b8bd096872a8c5b68b42a0cb33446654b4395522d0c79c8a651d6d2d0e6e08b43167a322c5a38dd71c6241946a0902115da325c5c88b8b171e2f7c6ed8b751c822a7c54d900321563acc6948cf31a463c2c7518dc1192e41945ba8e412042400c5a38a9b1bae2cf454f90ab183e2ec47d44c1f9d5a376c60f89cf0e5e2b0c67090211536400c54f8f0b215234a45418e0b17162e3c5b18d7d209224a42708c7114ea1c9c65c8ad515b23f8c7a98d7320fe2af45da90f8983f370464b8e4120be4082751ced31d462d8c5d48c1f0dfe374c71b8fc11ec237847af80071876310481e890f0d3e2dac7fb8671116a3a7a766c9e31ebd42a66918f929baf2db45ba8c631bae42a2832cc291bce1f7c5128dc116ea318c6eb8bcf153e2a6c8324c299b82325c79a8e411e723adc5e98c629da73cd473f8ed29b8329946e04c7596c2132478a50af984630941438c73109e1db47b150d999a24362525cbab1add37065b68dc09e6f3cd47008c7ea097428c7418a2520953bb65af8eec9b8337045278f371d6e3ce45288e41151a292c8578eb916be2a8c7058b451d96431c6458ddb150a32e463b8c23183230946be8a7114de31d46e08a4f1e6e30a475b8f3914a239045468a4b215e3ae45af8b451d96431c6458c771bb6388c7668bcf05f239ec6e08a4f1e6e30a475b8f3914a239046ed8a8d149642bc75c8a9118ee3b345e78dd51d5a2b545608ce105f229bc5388b5f1546382c5a28ecb218e322c5428cb91656308c60c8c251afa171421b8cd71e1613246dd8c2d1ee22e7c5dd9071139e0a6c71a8a951fbe3f846b987051b4e2a2c61b8f6f1e2a2d3472f8f6d1f2e2a5c75e4e5f8b0e3af472f8d63065a3c946768cef2056374472e4e5f99e63ffc77e8173060a397c6718e4f1ac22cbc737507185f236ec61684c9149e2b545608ce116be2a8c7058a85197229448388a4f15aa2b046798aa31c1628f40078fff19521edc71d8e4b1572430a838cf15169a41c462b84c51f322be47b64f7189920be46798b5f1e923dc400791171c9539ee73d8cf9176629f48078c8d16b638b263acf750fba2eb463a8bad0fba3cdc5518dc1149e308c61289b7017e321473d4c75979e33cc17c8dd51b4a3cf47878ead0b8640f43db89751cf6072c6708c2d086e2b1c66b8def1e162b5463a84c51f322be4583906716063d5a63acc751fbe3f8414d8e35152a35cc3828fb715163dbc01180fb1b0a39b470f4c759fc2315c6b98e6d850e3c8a642cc851e1537463388dd09edf33cc51e800f1b3a3ffc6548e211cbe358c7278ced1e49315e7ef8fe10e0a315a861cac11fc2436462bd0c318ad445e6548e3a9d9b376c7118dc114de293c79b8c291d6e3ce45288e41151a292c8578eb916be34a45a28ecb218e322c5518c23184a26dc05f8e7b1e1633e45d984c91d9a2d3c88b8eb71e722d147658a8d218e322c5278a511c463dbc7568cd9158233845428cb91cda13147cc8af9160e2b6463a8b031ead445e7a48a9d222d3db65838ad71eda33bc7ab4ecd89922ecc67c8ecd18ca210c88f4c858bba3b326d2cb5f05f2421a776c2f91e79410e5af80bb208542be79b8eb71e7237045518ddb18ee35f433488031e162f3c75b8f3914a2293c6148e41168a3b2c54690c719160bf473d90af1d5a348c6798cf9100629bc53886691a522a1465c8a4d184630945b18f931dda1cbc4e7829b1b4a0a6c4e7872f159a33845518e0b190a138456c8f531606423a642cad51c462b3473d8d231d6e3ce45a28ecb218e322c5518c23184a43dc6428fdf1cd23b147258cc719b613fc598869902fe34ec6918e0b1252075c7d890111e4a313c6168a59116a0aa47174d3b98e234ec7c38f4306f63a348098fd09b4b3dd42ee8ba918d241bc37f837b106609bc6d28de502163a6c6a18f811aee40c471d8d631ac232f472d8ccf1e8d3a6e5668c711a762b547ef8cd11c961ac434c8f03187a2602776ceb71e7229447208d231f262d147658a8d218e322c8578ead159a2a8c7058c251dda3a6c6148eb71e7229445a28ecb151a431c64590af1d5a2b547118d231f262d8c5668d291546382c5428c251cb22b547118b6319f2) (ReplayFast.packedGroup 6 0x36be85b8b6d1b5e2ecc8648d7d1caa44646a18bc917ca2f1c6528df3212242dc5b68daf1766432488c8d4317922f2c6ac85db0c9a30ac6cf8aa0a12342446b49053224a13246c98f48a12342446be8e5517ca32946f98b6d1b5e220c5e683f9170a317c84090b716da36bc5d98e55153e44646a18b3d1a3a3a2454d8dc9216e2db46d78bb32232350c6334dc9985636646e49083224942068408d951baa2c0462a8acf0f96311a5e6c37d110635f472a8bcd201a2f946528df3216e2db46d78bb321922dcc5f78e432232350c64090ff1a3a2d246888cf315362a5c6298f671f4e303c8738d730b92337c6ed4fa798be3a240048fa7210e2af46c3890f1d41361e5e58bc71b32361c56286bd190e1c64550508796da36bc8648e55153e2f2c5e387ff2106132489250ffa16e2db46d78bb3219233e488c8d4319022cf462a8acf057a1f2c6298c471ece2af45808cf321fe30ac6cc834f210d36565b68daf1caa42dc88c8d4317ca2cfc6158d99158a365462a87cb188e2bfc5c6508196da32047b38a9718a5439e8738ffa969342dc68e8b6d1b5e2ecc8648b731a5233e488c8d4316962d247f98ff12102368462f90cb1b063cfc61882571dc92f365f28d7d194a37cc8648e5517de390c88c8d43179a2f1c4ba8cf721163bf462a849b0f9637ac77f8d61199e34cc8488ddb06fa336c7804ca596da36bc18987b7216e2ecc8648d7d1caa44646a18be517962f1c6468a3d001e36a45f38fff1b5632948068d051ab635a48488cc11f76378a845d0c9216e44646a1897519ee3bf4840849b2116317a6e4d0b71a3a2d7c5d491191a8637241ce8555220a360a6d8ccdb1fc143265b68b5f1b5d2c3665d8b0ca1e32d7c85b8bb32232350c69190f12061364e6c98c78a16f42dc6be8e55219236c46498b49167e082417e8a9f15363cb26e6cc0b189637340a4910297bb2db46d750b7a16e35f472a50b7a16e2f746498d531f1d2f762649124a16f324c85b8b6117ba3c3453d8c931f1e44646a18bbb191a003c7108a3d1b522f245e390e91d2631e433888eb1ad240345638cd722322fbc5f28bcb178e302c46f8b231afa390c6f990910e0a052c14d8b05153e2a6c6d68a791c9e433c64a4bdd97de2f748448e1e97bb3c3453d8c93158e335c5568ce117ca2f746be8e0b2122052c53c8f8f1f3e2eb46158b0114fe2b647a98a6d1536325253dcd7d1ca929fe53f8a7b1ea5426e5dd8c0b21353c367868e0516e64442702cc551afa39525a1cb03168544465dd91111b42381488c8d4317d635e2888d1191a86072c5af8c8c97d737bc5e28bbb2232350c5f78beb147a44446c48fdb1a0613dc6178b5f181229340c18f5e9c0b2f145dd91191a862d2c5f78beb16c2302c6bc8e270396340c6d08d891d1205ac6174f0d99263c347cf8f8f1afa39527c7cb49167e43248928a9b153e3e3a786cbb718aa35f472a4f9fa232350c5e48be5178e2f745b08f491d26003c7108f9f18f212dc7864f739a5e30247b94ae596ea2b947028c131c8a2f8485a8b20a0ab2dd45904e0ba0aa382a6f9cdf31c1540365ba900c99132dd46444e1f9c3e383a7b4cdc71ed13cae6e38f2a98a7391c62950a3a14637a2617cb75185d3d365ba8f4c9ea32dd47a84f8996ea3e227b2cb751ec93dae5ba8e049bff428c6ff4e03a146380a721ce431c1d2c467078e43194e387c8898c4ea15b42b40b580911621376e58b8b1f20552cf66408b4b18f644640b08f769927428c6f48c92a16f391c5b68c81152e2a7c54d8c53216e3d9a660ca3919812e367dd8de2968f188c7e54fcd9a723f327f4cd251a623fa2793cc0b1e4d375e12b8fdc9687339c175838714d1311655f8c449853068c6c450b999de2bfc43a8c63823229a282dcd231ab5433e65a800b219d2f4e05f8df0a19f33a445590ce94c306b484e50519fba0e745ea4e678a1e349c76f4d2d8bea2d5a656caff19ce32b252dcd210d4e3622526cc091e4541d65d590749d733b2475c4b219c0a17145908e0c9d073ee45f18e4494d72d147658c8b14d6431c7208c7a9d4344646a18b4b1762347467c8bc516da36bc5af8c8d039636847448d891b06317c7508f94a1032ec468e8fff0de23a226f1ce0b1cca37045ee8de29c1f0f1c7078be11c1642046e08fbb1cc9383e70590811b8239945938e0e9b8f2894723ce471afa371a723ce4721463a0a705caa31c1543268648dc094ab29545268a0514b634b26e3cae91b8e399a535cd7d15ce29ac733ce671b81391e6be8e4697db391c5938bed1c19391e5a58e471b813d6e6068bd916c62dc47ad8da90e0e08043018d5497473b2475c8ba31d92200c75c4ba38e1e2e8a78ccb451d963c62714c2e9203a063c7144c7798ee414454f8c77136e2814472878318d63cac5308a9317a541467b48a5717423d9c7648eb920a20bf480a4ba1a1463a0c5d0505d9b822a5c6be905d20b637e47484ef19de223fc7754bd398d628148518e8318a63cc454d8f2c9d6f3ee482f85c51c8a2b8c24e8be118a1405e80b906aa0bf3aac7dc8c9797ae39126e0caa316da3702684cd091d853a9e75385c69b83370464b905f1c823ce475b8bd318c52c1658290b89e173d4c0f78eb4a0bf417c7858dc1153630a45a18a9f1bae2d1c5c68b3d1bb63a747c78f6a9d3b0be474e505f98522d0c17c8dc1171a))) (q (ReplayFast.packedGroup 6 0x329c6514d7985f235e25f6c665206131ae6358eb898472ebc793503793662d8c7f84e6b97e239aa886d0b3206e4432837cbf11756347483780090efe438a890cc1d184a35ee6c08d7a9937405c4e78e13189e326c6c04c6f96be387c6378e13189e36046128b7520161edc1899120983330646118d8497e32fc48448bec9c8742c472150b79836390a886d10d1c852c465918b109bb7376c7214f9d9f3a390a814cb23205142ce8598e42a17b42f472151139646444a870cb2321c1329e6538e429b0b2c8c6c24e4f9c9e390a6bdcd7b1c85384e5918e12a05740ac7214c4f9646313a5eecd2f181e119c7fc4d158b922eac7ee4dd79a2a375a644cb631ebd399e67c8bb11e8930f65db8f489c872c8c3708e429b8337048268be11ec93cd668f8f16a02b0c4c6464d4192ea35da735cb451d962a347354e399c7240c2608c6651b112f061fc8b0e9aab02ec6aa4cd5976e3ae26ebcbab1bad31ae63e820905fa31aa74fc56d05923a7a6a3cc2b19f22edc5e2901d1d2a1bfc6d5890f20023d1278bccf316be2edc6c48009146a3a946548f171f7139e655e8c0b1ea62b3c70f500796e634a45b08c0b1c4e36ca74bd017139e3a5a7fecffd164e422453c4e99981a1bdc51e81cb1bde3a647c48915200d42c6048816b21613f6e27b8bab1fb5401e69a8467200d39d680b89cf1ce943365b187b7219931a668f8bab19e62dbc5b98d2919f217746348e791a8e335437f837b1c6e2f0418080091ec236246b78c311821351e6a08d46951f28145288ead1c82407c79b4c519ae62c3a7ddc3fd18952c9603b8b249b1b347483a8d8d20e52bf6259871315f935565db8d88a0132eb48044cbd88ce2c3a804c7dd16be3ee617c8f0e9c373494839506b9a4241d2741c357176a312a6afc269176a33e46258f1d08822f0c6af4dc19d063702850cbbd214129ae5de8a6aa0bf417c6e04eb79d6e370282ecbbd20b92d465de8b509b7b2ef46de4a8d977a2a3287acbbd21e941be5de906e9afb37046be85c5163e2c5c8358e1b1f7141ee5de907a99e32ef46784eab9d5637027d0cbbd1f41402e7dc8dc09bf32ef46fc4f4b977a3d2a742cbbd1d093d8e5de8f629f572ef47d54fa5977a3e925f9cbbd17e53d065de8f409bbf377c6e04f5d977a3d725cdd06b1b8139065de8e409d5b2ef47564b0f981e401a54ccc2b0fba3b0283ecb691ec12c563b68e0c9daf12cc6938ed699072bb475c87dd15da320c6d28eb8a19b33cc63489b3219935b60818d6c982f303c3118c16a05b0524605828718e52d1e6068d31168d41de0a49076a07f2db43328d1f19e6445481f4b25981a34e47974d6d95fe35b27c5cbbd1f152fa60c78e0c97c709a47064f8b96e22dbc7c54c6f98de2f8c5f48e649837308c60d8b17163e42c264bcb25192d2bae5758b1b162640b253cca791b812c966e08df3164a2c5483e4a939f922a4a58ecf6714bd41368268dc0962b1b8458a8b1d1532306c61190b09c9b2c6c70f8b1916e92f6e67d8bdb17b21bdc0e58f891a5634d47264b779676297a5bccb7916ee39aa58ccb19161e30745f48d84a04f396c6484e819ece3ae2790c8171e4129e66f9907d984241f47064e43964e390c5f48be31c19405e80b8dc09b6f36dc6e54ae195ba2b842734ec99d92295456482eb19ba29e417e91089df7233c1528efa9deb14643958ef49acf0d140648f2098132eac5f08be308823d94604816b1e3931f675c90c705fa082463e51219366359c8904d6d9a9a35b47404e2990862ec47144bdf99f62f7c8134e33975a38ca760cd3d1ada3b0262dcac51ada316a812cb9b20493cae6358a051e55425e67381ad212d436656090d8a21331ac8844bc19782402a800cb8f155e40025e1cbc3171e40225b4cb69178232f25aecc0316ba3552732ce6518a23eea706ce651c1a3eea5bacc510b89308670685c49eff346c7bf4e7394aa39ca5bdcbb716f53dce3a68f72a047408c6cc4fd997523f6284dc68921353fbe1898feea0ef2ebc83b4da599e636927cacc211f2930466088b75151d3b5e4d98ed69b232ecc6c8504596be4112655c489195529de5db8a76a03f2dcc5ba901e9e932d847a44c29976e30a2724cba91c9143de54190f6a0e72ea48394db5976636d2832cac120c942b685686e0a22b2eac88a51018e9a4402549ca93202940765d8901c9eef3ddc79a4a939526295252fcec914bd373e6058bbd0ce21f146118c251b9e30f47428d311cce14cc3118fca987b1f1410181b51e4230f474f4dcf8f8a26fc2b68f211b9e3a7a530c65714c1314e6298f30a0c733cc1fc9062992f3dac64b8c889ffb37045ed8be31ff937ce6e08bd917c23ff2732ce651b832ef46e04c9b99b6062464d4daf98a63d9a549cf671526314e5b68c52977b34a45b68bbd1b5e302c6f98bdd16c242dc5d98cf92232350c5a58b3f2222348c6bc8e950dee003c7138f7b1952098467990f11fda3b0a888cbbd222236bc5ee91191a8632045f78be521a643aa5f2cbe5167a0af46298f6697df32045a58c7b22223dda5decdaf181637cc5ee8b61216e2ecc67c91191a862f0c5de8f5f147a3232888cbc51b5e302c6f98bdd16c242dc5d98cf92232350c6bc9111147a2f0c7af4df397ba1a246d74be597ca35f46f94daf9b5e2fbc8448e1ea1930a1c7b24daf964636ba804caaf2011) (q (ReplayFast.packedGroup 6 0x3dec5f88cbb1e4229ac7358a8d1d722b0c6a88a8114a2390465c8a4f1cea392c56a8fe3202e2fc485b8d730d3233843388d71154a374c17b837b0dfe17745d48ad921122dfc6be8f5316a21f2c55e8e1f1e3a181416287c31efd40665b98eac9e432fc45358a8d1d722b0c6a88a511e4242dc5548a6b1cd632ec5528e3700121bfc6d58ba91a4633e45e2866519e6304480c8d6f186241f2790cead15aa3d867bd8fdf1fc6336c727900b06a615648154e3994d639ac65d8aa51c6e20cc6798e3a9c972fc45b68e4a9aa32fc485b8aa914d62a3475c8a511c8239ac65d8d431aa22b0c71c8ead178a2eac68f8f6117e229ac5468c6a9ec33cdc67c8aa50dfe38dc6d5901900122da46798d6f18223d84618cc3116fe3d4271cd0171a863ae45408cb919c2138471a8ad91ea62af46358f7b17e242dc5bf90891842402c56a8f3717522a9471c86ff06f6374c6be82f71b6235cc07d8e1f192e19245f18f21050e11047c48ffb1ec5325e5f18c4a9aa32fc485b901714d62a3475c8a8114a232e46cc8a8f1d5a33845668e3515b242245868a78951f2fc45358a8d1cd632ec6a68a8f17e229ac5468c6a959342dc80b8ac91b322a0456c8ad3164e42245868a78997729ac5278a511c82434a535cbf1140a29aa727d0b7189e393c85b8c4f16522c4c65d90b29c9f40ac7278b1b183a308272dc3130d12402c85e8e1e9cdf3fb47378e5b19d240aa7e5cbf1176a0d5c6068cf905ee162c6e98d5b1b96340468385dd211a3f2c4f18c2a9c73348c71c8d5095cb2b9464b4c6798ce360c5df8b571f72170c5a68c98977f1bdc0078f7d195238ec5df4cbb984a30826a0cb6319ee350266ad0e31b1243ac66a505597e242dc5b18d291fb236f2644cd292002302c6444b0b996a2c2a878cd310d9e2bba743ce13179330646c05073a16e387c5758b7495c3405c5f08d9914f22c0c6108e9f20162aa45708ba91a4a41cc6e982f71792387c2ed8e87140a2a141c390f120aa0f646fa86ff15ce32ec37e8f1917e22b445678ae91d722dcc82e4f199e322fbc5f08b03150a0e1c878905507b237d46f88ebb023234cc67b8c471ae62b7278ccad91ea633845b98eac9d3b405c6cc8b03197642746648e9c95d32fc45738df9140a2ba477690431d5a3a446f880bf20953a1e53c8ae11a4a41cc7ae86fe979342dc5f0844118162f2478e4e9da02e2b647a94f5d97e22dc45b78f5c95c32ba47018f7516ee2b9c7208ae110862ba48758bf1140a366405f8e030cd23ae474e8a9720692b866f88df5189a0f625bbcbf1152e2dda7bacbf118f63dd2878d0f115c12f263a687c51e9943ae5f88e03152e2cea74fce9f17e229e45748ae717c230846b089490e260c048758bf106021c4c53c8ae915ce2f846108bc917662ed470f8e871c8231ec8258eb910063c625e4cd250e26252453c8be1184200245e48a0520b2374c17b8f271c3e3a1c6144bc997e21c4c4a48ae717923494389894915fa3a1c70f8f2705ee374c6ad4bc98b163c9c70f8e87168a3b2c7208c8b18f6431a875d0eb1792390463d904b1e3226dc79b50eb97e22ba45738c2b21d63a1c70f8a93070e2cf470c8df1086e428c7e48f670cd23ae4219909a95272fc480b8be115ce2ba461590eb1e722a4c5f88fed1816205c79c8c2b17c22f5c83d8aa320aa0f646fa812d1be141ee551907b20aa07cc375827705ee0f646a78f271ace32445ce8b5d147233bc65987ff1ac6396a549caa31526415485183d91bea32446f88cef14c13a7e85b86fd1d3e2f845ee824b15523d325eec6fd1d3e2f845548bdc98c7405c57f86f318c534be697824b1dbd2f7685b8bdd1e993cde5f88c7b1e6d2f265f88ae917c22f5c79c8bc91bfa2fc45748387167a38646f8843721462a5c81a4dfd9bfa0f645518f6a9bfb405c5f88ae9140a3ce46fa8c911be2330432b90a3152e2dda5e4cbc91bfa38646f8843721463f245e38fed202e32d467786692172396c70f8d631846205c605858b1eb236a46a7870716c2395475c4bc7992231341ec4bc9a02e2fc479c8a05154641541ec8df5192237c485c8e1f18463e2c17b4e55817e3d9a59ec387017e38646f850eb97e2390463d904b1e3226dc79b4e879e723a1c6f89017217232441ec8aa31ed52b7685b8d2519f22f84770856d0fca3d94695907c9d0f37d41ec8aa31ed52bf65f88b451d963d72614d01717e20c044a48ae915ce2a8c72090552096434c1ec80bf18522bf47568cef19b23a1a70cce19196a2b72869cbf118f6412c4018eb89d77405c8788f391be242e475d8c9120aa0f6256ecfed1bea38641ec8cef1ed62b7472d4c6596c21f741898c6497cb0df480b4bef9106405a640c963202d3fb614d9016a1e3115480b4f7b939e405a888c14b202d2d9e397901696cb2d945b38ef6967f3d9c6354b4b899244627fdcd351ff5395e72b8d1f182144665b08ef2a16317746e54e1187f22d8c6c490e71c221bc25c0cf4918d5439e6078b6307f2439a68acd210b9236225facbf51eb52dce2ee901d216e2ec468e8b731a5233e437f8e37001241d468a8f65213e2e0485b8e3700121bfc6d58bb11a3a2dcc6948cf91b123a242e48f5116c6427a5bfcb17163e448268ace37001234a42e48d1516fe438a83ac63920e9345671b80090dfe34bc68a825720f9329e6808d5a9947) (ReplayFast.packedGroup 6 0x3a648254b95a16e2fc46348aa914d632e45478a4f1cd629447208f5920462abc6cc8a851df230145ca8b41158e3cdc6de90b72112387a5a0cf7b15aa3f7a77cd01719c22b3c77c4c499ef642dc5358e6b151e17746348a4f14a239047ac8ad51fde3f7c7f38acf18922c8c5a08e0e989341cc8054d59a0e63562632ca8f18d229ac5278e6b14a239047ac9023155e2e5c7258c6517e229ac5278a511c82392c5478c691cd63d648118b971892350c57a90fb209531267bd8ac1149e3d6456a8fde98cb36646328bf1155229ac5428b97151e39ac3ee8a511c8232e45278c69175a350c7878e99222e412a632cdb5216e3dec5f88aa914d6293c5288e4118d2319482589b71e6e36645428a8f1cd63d643ee8cb9086641546248acf20e6387c805902915aa3f9a624d0171ef642dc6708e351ea631247f28b2d16023a1c6acce1f2052402a632c2f9151d36d65f88a6b151e39ac5288e41149e392c3ee8bad1e1e003c6d58db514d639ac88b8a8e9b6b412c6da89b71e6d36d668b8db49d332fc485b8aaf180a2e546708161162e2c7c59390891d0e402c74c8acf158e387c6de8f369d33405c85b8aaf180a2c347a98ddf16023a6470f50e795822b5486d5023a0462a3c5358e6b0fba31a48738c651ab239d46a18a8f155229ac5288e411cd61f748118ca3201631946ac8c6921ce3c446a29023194638fa6a2cf7b17e242dc8328a4f209626dc79b8b17163e422470f80fb205634945af8e329c7f402c5478bad14d639ac3ee87b71b4931965f890b7151e31a45548a6b1cd62944720902321ce328c8058f11149e28442ee8b531e6e26dc82589b318ca422478b8e1e99a7341c6694c65a16e2fc43ee8bad16c2319437b800f039637946548e3f1d0a33ec6068ba71a1334046844f11a22242dc5f887dd149e2eb43cb8f111a8a28442ee8f37158e26dc75a904b1ad234b44d986f71bca398c7bd8bad20ca22a46b98f1e9cc738fc74c8e849e233dec85b8bf122221e5c3ee8bad1ab239d48328d431ae63c4437b81cb1bca37bc2e38e6308823a146038c4b1d0635a46228f369ab32eb41238de50dee4312651d0e7151e29ac73587dd14a239046348bad194641cc6ac8a6b1cd62e945088e44974b405c63490e71cea350c5608a8f14d639ac5288e41194641cc81187dd197233845d68ba515c638d482f8e45150e1e5c2208ea719192e967bd911121ce31a48328d731cea350c5478a6b1cd629447208ca320e61f745d290b7151e2aa45358e6b0fba31a45d68b1f1d0e2ca40118e4f1dce1bfc1bd8de50b8e398c8644ba59e6e31146b48ba5088239126accd59142239126acc2471bca1bdc6d94ba5975a171c6f286f704062e947874e87a16e44847434ca39ef6405c85b8cb919c22b3c6518e7520ca350c0ef884b01f644848158f171e6e34947198a871c6a3a1a651d017159e32e46708d99150a2c0456c8f529d0f3a1c6104f17a222311424e8ffca1cf408c5478a6b1cd61f745288e41149e2eb4725834921ce3dec5f88a6b149e29447208e4b1cd631a45478ac115aa3f7c6a18af520962d7c87d50e7848e379437b90c4a0e741cc61290e6a18b42dc5b08b2721122dfc610900b0866431287dc9b71e6e345c7194af5951e29ac7359117a01233cc88b800e9e17405c8888af715ea3c2a811ca6b14a239047358a4f18d22a3c8118ac11eb22b5486d502397e229ac5288e411cd6293c6348a8f2046336466b904b1dda3cda811ca8f18d229ac5288e411cd634a48118f37158e2b5486d4f5997e2336466b904b1dda3cda86dcf7b21b531a65548bf1216e44445478bad14d6293c5288e6b1c823ab43ee8c691eb22d7c82180bb1e6e3c3c87d81cb1c9636844db8c452096347c78b8ca3215a2c9c1758a789eb329ac5288ead18d22a3c5358e6b14a239047ac8a8f16c229ac73587dd175a356426483130d7a02ec55180091d4a3c3a551cbf1190229ac5278a511c822a3c73590431e6e02ec3ee8bad154626dc21b904b1e1e38b468f8da51e2e292c51e800f0396358c61a8d7319523ed45728a5d20620f646e08d6100a6394476a8895191d3d665f890b71c462d843ee8a4f175a410c05d8f371e2628f400781cb1d4a3d646d48be7195236847da911516d226dc8258d1f1b4a33cc78b8a4b20c62fb45ed87b71e9a29746018bff0ce2353c46f4c6997e22a3c5358e6b14a2390452790431e6e31a44db904aa1cf42dc70f8e4d1b02384a66ad0b7001233547ed8d0721ce3d32634d0b7017636643ee8bad2012347c6d28dd51e2e3a9461a8b7f1e992a3e5358a51151e2fc45358a8d14a239046348f7b17e235445358a8d1d722b3480c8ad517e229ac7358cbb151a3ae46a88e39159a19a47908d61175217748668f610ce204d471690171fda33146638d9915022b646268cc307b229c44bd9026a0332b547ef4c6998d63cda547ca8f1d593c865f88a6b1cd632ec5528e371066348c5468eb9159a35447bd8a6b14a239047358a4f19e63bdc34c8e4b19a22b547ef4e399aa229ac5288e411cd6293c65d8e391e6e348c5528f211c6e20cc6348a6b1cd632ec5288e411c723cdc5528e3710663c846918bec98d33ab473a8e4b0d3233cc77b4e3997e229ac5468c6a9e433c846a88a6b14a239047358a4f1976174471c8e4b1cea31a47564f2194d639ac5288f212032)))) (q (q (ReplayFast.packedGroup 6 0x2b9c7fe4a8d97e239ac5468cd905f2412a546cf7b1eea2b047358d4315aa3f7a735cbf11eea2a3c5358a4f14a239ac5468e4117363ae45b08c1b204a3ab4842901717e23dec5358a51204a3ab46708a8d17363ae45478c2b150a32e47ba8abf19ae38d46a28bbb15aa3f8486d8eb7202e2fc47bd90b714d629448128ead19ae3dd455f8e41149e33f456a8fe11ae6436c60d8cf320c62a345cd8eb91a8a2eec5cf8a8f18562a1465c8ce11c6a39ac5b083130f6e3c548228fff1fe60b646838d191dea38247258b2b1e2e387c63780231b093ade82f900b20e63adc6b68e84a10b3cdc67c8bb3210a1bdc51e800f178632a46d58eb1108605fc5a98e4b1a12334484f901521cd3a160ef8e8699fb2dfc85b8bf114d62a345cd8eb91a8a2eec7ba8a511c82293c67e9017216e29ac5478c2b150a3dd455f8cb914a240947568ce11c6a3a14579908914f133f67258f172112387a814d0b720521f2c70f4e8597e23dec85b8c1b1a322aa45358e6b09b22a345cd8eb909122a3c6158f75157e29448128ead19ae2d847428f150b860c4c873806d19fa20cc0b9833d1952299c7d68bfd18da3c0c67f8d4b14023f846288f5099fb2fc485b8a6b1cd62a345cd8eb91836122426c8d191c7633f467a90b717e2362c7d2806d1f363e8a67accf519a631745b08e851e2a1af463a8f4317e23dec42c8a6b151a2e6c75c8e6b18362d842448f1506261af463a8d1909b229448128ead19ae3dd455f8c6d04de39dc53381a5036a2fe45fe841d1db63b846b98fe11a963c2461c8fd49e873d8c2138a1b1e86439478250e7a1ce4132636cbf1202e42dc7bd8c1b1a322a3c6158a6b150a3dd455f8cb914a240947568ce11c6a335c5468b9b1d723c1463689990fca352c64d8fe11842396a742d0b717e2346437b800f1cee3a14654806d1c763e8c67e8f9a9a8b4214831d01717e23dec888800f195228f45478c2b155229ac5428f75157e32e452890251d5a338471a8cd71cd62a345cd8eb918362d847208a4f15aa33cc8318fe121b63ffc71d8d730f6e392c6a2900b1e2e31146128b751ad2426a842cbf1155229ac7358a8d17363ae460d8a8f16c230ac6468f0f0b86243c5a68d2919e63ffc6bb8173210a340c761502597e229ac7358a8d17363ae460d8a8f16c230ac5db8d1f204a33cc6ea8c66a04b2fc485b8bb716c212248128a771e1e2dec41a86f71f2a2ffc5be4c1b97e229ac5278a511c82306c8254eaf97e2003c6d58cf91c3e302c5f18eaf1c4d306e7bd8bf1216e405c5358a8d17363ae45288e41151e30ac5428cb91eea2b4c60d8bf11a522aa45358a8d17363ae45288e41151e39ac6a389b71e6d306e7568ac115aa336471a8fe11ae62b648448b7f136e3be479b8e1f17c6426a6a3d0b717e22edc5b08cf91a3a351c4218b4f1e1e1bdc51e8bdf213e3a12625cbb91816312c72b82f69737405c5478c2b14d62a145698f7515862b645868b271736306c8448a789a7b34f45358a511c82293c8695015a16e2fc41898cf91766348c80a8e950dee28f44218f5f181a3a127baca8f14d629447208f74951f2a3c5b08db51ef642dc5cb90231a962a3c6348aa914d6293c7358a511c823d643ee8d431fbe3f9c5588acf158e10cc79b90551ab136d66da8f7b17e242dc5478b9716c2408c6a58c69155229ac5278e6b14a239047ac87dd1fb235245f88f7b202e2a3c5cb8b61155229ac6cc8a852046352c6348a4f1cd629447208f590fba32e46708d4d175a3c3c37b81cb1efa37bc7eb8bf1202e42dc5b08bad0fba3c3c0e58a3d150a293c7ac8cb919c201846178f7b202e2e1c5c4806116c22eb43ee8f0f1d4a16a40e58def001e32a451e8d4b1eb2338479e8cab19a6409479b8ac71fc2436c71a8d731a5635cc18983011e36119c8864d2ba01635146958b29181e2c3c7af8e870306212c72685c31e4530be8258cb102c22b5c56c8b17163e2c9c8448b7f1eaa3be47438c2f199e387c805891519793f5e7eb8c25165630ec6218c490dee37946cc8a850fba32e45d68e99080617744db8f369893412c79e8da51e6e40f43db85c3158e3c8c7f090db1c6a402c74381df16e93f667ef8ab1158e3cdc7198d011a4a3f646de8c489a8b370451e4b979ef6408c6a58a8f18d229ac5278e6b14a239047ac8ac1073a3f7c6a18b971e6e35147bd8a6b149e29447208b971e6e408c6a58a8f18d239ac7ac8ac11fbe350c68b8b5f1c6535167258b6119f21f745d68e331e1e3514680904e972f3dec5f890231a962a3c6348a6b149e39ac5288e411eb22b047ef8d43172e3dec8888a8f18d229ac5278e6b14a239047ac90231a962b047f08d730fba31146b48ec1216e3c5c8448e1e972f392c88b89b72095408e7bd911117e2405c85b8a8f18d229ac5278e6b14a239047ac87dd197233845d69023172e2e646028aaf18ca2e5456090d91cea41942f086c51a8635cc6a28f37188a3c5c4db8a6d1ad2412c7878f53001e072c5968d7f1bde3c7470f90731b0a30648058c9b1a4e0c046974b95a02e2fc45478c69155229ac5278e6b14a239047ac9023155e1f7465c8ce1175a36645428b9516823cdc5638b0d136e412c56a8da50f6e383a6a2d0b71cea350c3ee8bad1e7a3c3c0078dab1b962c9c8448be31a89383e56390db20bd2d065f88d43172e1f745d68f3d1e1e) (q (ReplayFast.packedGroup 6 0x1bfc3789050953f433c6484b5595a62b645aa50ab8292312a580caad150a2c0282eccc71ff92c5658a8a989beb0e9454c4ae394c637e479b8e911bb635ee56c8b17163e422477c8e1f0e9a1f146bd504da0be2b8c8264b1b97e22c6c78e5101981644025bcc0bf1be1321e57f87e30e32321a553ca57163a2e845538daf16f12dde52b8e0316ed313647289b722112d8645a8b60961731345854f7b989a3dea5e9cdf517a52fc66fa8bf120b931de5f88c7695372a6c54f90aa992331346484f2b953e2a6c7954e71953639c26fccdf51bf138067008f329ca331347284df19bea37c2884ca9f1536442273fce7f1e6537fe6ff8f3296c333e45b084c91b72356c37f837b1ba63b345a3909f1ef210fc63c8f6311a22d62610ca5721462dda6c0ce1f1b02399270dcd311eba1bfc70d8dd6a09b41348058be11841307660e8c2521653eae0048fab0de136067098c2516323602741cb11093a3b7c8898b2714f140ae58b8b1f20553b36615869f1d993c7656c8ad3161a3ff2580cacb16023d4a6d5cb2714f13b7e6278b1314f1438653c90e120bd3fa667c8c2b181a287c7f48fcf1d9a1bfa58dcac31d712c4e5898b1b205541ae58b8ddb163e18e42e48d7a9beb37d4626cc4d07b12f7e6948bb701762f7c6464d898efe36226ebc6f11a42375c8358edea233446475c4f1f889a3c7a86cd0d91eed301e603835719f61bfc71b8dd31b560bdc78e8e831ea234d42e18ff89ea33d448008f2f02c6342c7af4e87963e2c9c58b8e869f8f2c042ed8c469b872d3c6e550d9a1b2370a680cd731b6144065d786ff1ba636ac88082f71a012fee6ad8bfb1fa52d565808ac51ea52d965b28f4116aa33cc77b4faba13e3eaa799cf331e62295c7e38aed18fd35866b08f9c9d132d843448c8c9a2b27b48708e1e94b7296c7554d0d8396368451e8b61176e2f143db8fff1a0a34346aa909f1cdd3aae8058eab195a393a52dcd2114b634547448dc09cdf13bc2028f649d9f176c76750378f6e40da850c6231eb53ba66798d270ce23ba269ccd3912d63bea84ecce7213936463ee8d909a033d4478e4d918bba2d846c88d010bba2ea48508b4a9f3b3e745958e6ea14333e451e909f21413fb61c38cac9617358433888eb161544462ed90bd1602311a585cb0b19213eee70f8c4f1b0a2d0c60e8fbb1bbd405e67d8c0d174d3dee70f8c4f20e6402c6c290cf01063242832cddf1be63eee5eb8e649af335e45dd8c8914792b9e814900b15ce41ca6c2d0731c3e402c6278ce51b09394e6468ea51a8137b666e8cdb1bd930266e982f718113b7e42085331dbe3b843e48e529e5f301c17b8fbb1e5d344e5b08d129d5f19a405f8e8098fb31f44db880321463aba63ed0351b5e31f485150a59d1234547c44caf995e428c700903518963dda84ec3872139345e50285dd1752372c80e8fd3154a345c6fa8c4d07b1345e527904b1a2e34946668a511be237e42af8e91214a40d46f38ddb20ca422407d8e1ea0df3ae474b8b3aa0ef1db483b4bd584d22f52573c1df10963a1a757cb3b1d7141967bb90651b852ce657f8d99158a32e46158cad11a629cc59c82e51ea52aa65548eae99ab2aa466a4bd397a62b9a644caa9191142de85b906e9b633dec6d84dc19552370273cce79202d401e5f8900698132aa460450659ef641927c5cbf11f1532be5f88cae9d9344447644b0d961a405a6e7cbf11b9d433e7f690cea13b427480b4b439686405a660ccc1202d425e84b9016995b32b480b50b9a172405a850d0b717e24282588d0b7162142be5f88bbd215d2e865f88ba0a15b42dc856504b97e2412a5a8d0b717e22d427cecfed1f3943667bd90d89c6b38d480b4dbda16e2aa45f88dbca1eb42dc5f890f49feb2aa45f88ff4a14b3dec8524b3b97e22cea6b5cf7b1ad5444e85b9112a1c342dc8704ce599ca405a846cbf115524232844d0b7211133c65f88cf0971f2aa45c78aaf180a050c14f8a529b0b42dc6c24fa197e23e82534ca69202d32466488f3897bf2aa45ef4f4d955242dc7a64f89a16e2aa47c44f65a16e2aa47b24a55a16e29548174f4ba16e2fc47a54f63a16e2fc47b14faba16e2fc47d54f4197e23d02728ce511e7137c66f88ae69c4f2aa45f88e26a0032aa48004e1d97e238727e3cbf11f8d40d65f890349c2742dc7094f559eaa405a7a9cf53202d313e85b8c4e97df2fbc62d4fe79ef63f9a7f1cf7b1fc53f867bd8fe09fbf3dec7ef4be597ca3162623cbef188d3b3e6408ece95672fbc5594b3997de2ce2643cbef190d2d9e5b38c7096472fc485b8b23177a3ca2732d0b71cca2bac70f4ebf97e242dc5ff8c071ec53d4655490b718020a1c7a84ecd955240047665119829241dc75f9118998f405c57f8d99158a32e4615849d14e229a45368cc719923c2a5a3c6cf168d37b67488f369dd70ba42268eeb087e37b46ce8ef7169a36ca5f9cbf1216e179c3678bf29ce742dc47c8e729e733ce4573caa917e22b9c7208c7b151a3ae47358a6b1d5a199469e4a6b97e22d9c7bd90b7202e39ac6a18a6b151e30ac7ba8ae71c8231ec5468eb9158619a487b8b451d96431c6458a851972338471a8ad51fbe3f8c66b8d731e6e2b6458b8b1f189a42245bf8ef9161a3a1c1ec8e1f17c6377c5da8fcb1b992a365358a4f15ce390454680bb1cd52a365468eac95cf) (ReplayFast.packedGroup 6 0x402c5c08f671a3e3e4a606cc0d1bbd2e063bf8c6b1a1a2e027edcd2916c62eac5a58fdb147a072c6ea909e96f32de45028f8b155a34c454c8a7117c22c4466e82eb19ce29a45378ab515ae3d525f0ca0516f234c45388be116c62eac7ed8f650cca33cc68f8e5718220bdc3788a3520ee3ffc6548e1f1ac62c2c8184f6596da31dc7c54fdb975602ec5a58a3d039636846aa8fdb1a0e2f047b24a9996da3e2c83281490eda36ac54c4d31940a3e2c6638ffc96f328147c58b791c8a3e2c5028aad1a6236045ec8b6d1a6236040a48f8b066e0e946fa8c4b18ed2f6660e8cdd17b20bac5388ce714d229bc55a8ad71ea92f665b68149140a293c5d08f311f16377c5ec8a5715312de621b8df095332a645bc4d31940a3e2c6638ffc981b188c6068d21168e34c436786f11bae3aa483a85c91f112de66258c769f172dbc5b88f8b140a293c5bc8c2b1e6e2c5c6948cf9140a30ac5428b6319722c6c6158bb11a3a43d46f88b131086313c5028a8519722d52627cc4f16da28145278ba1207602ec3328eae989f313c67c8c890dfe2f52627d0651c3e425c6274b139a5243d46f88d1d176233e46158a051c8a2c4c7f48ddf16e62c0c593875f18c604646758bef22422f247064b739b0232240f18b7296372c6c56c8b2721122dfc5318bb30d12401c7068c0b04d23fd46e14b179cfe380c5938b7f1eee2a5c8448ffd21ea38346f880bf212e40d4815866520753cde6948a0516f230ac5428b6314a237e465c8a4f1e6e428c6ff8e9114c62a5c58b8b1f1e3a302c5dc8b3b1c862b0c75c80bb1d12072c6ea8e269f173d747c58f411f421bfc61090a51a3a339468e8f5d0dfe2ea45fd8b6f16e240747ae86ff19e200247d08f411f16399c6028f4b15e643f46028f4b15e639145d48d1d21e23f4c0138c1d08362c946fb8d831fba32448058d431ae62f6425888ab1d9d43f66f890fd1a3a33c40049075143e3d342e48e1aa1fb307487e8bd91ae61d7c4d28ab315f6438470650fd975234747ae86ff19e200247ee841b21f933965d88b8f17f6399a870d0e10c6e33945f28b35179142965f88a5ea03b2dbc5b88d9917523d7437f8fa11e823e2c68e901d17f6399a610cc21152e314a81dcbe11a3a2ec449b903b06f638dc00490a4a1eb34a468e8bb119f22d8c61590f51d1a1bfc8008ecd1ebe243c71450f59a5243d468e8bb119f22d8c6158a051c8a3eac6ef838720b232b45e28d151b12402a82ccbb120b230747b188b516e71bfc81d4dd59b42340c6aa4b79940a29446fc8a4f16f237545b98dd5140a3d6c5428cb9164e2dfc58b8b1f2112298c7218d8d1c193d6e6ea8f5b1be2407c8218a0516da293c5d080bf1ece19a475c4b739b322db45028b731be2410c5278ba1203e02fc7b386691d712de67bb8e9117e23804593908916fe3ff45d48e0d16f22dfc59390891c1a3ff45698ad917e234a45028d911be2434c5028cb9158a2bfc5368f52a1a7387c6de86691d712de66cc8b79150a3c7475c90d315a22a9470f8db71c6e09a46f88ae1212e40aa6c8cba9140a32e46c88db71d72387c5618a8115fe3d4a5b9cd2916c62dcc67c8bab140a392437f8e371ba6427c17b90b71ef641dc8398ddb1fda3ff27bdce45183a3d8c8058027164a2a7a839ce1f20e63dec6c28c4f2016433c6488cf7055234dc77d4b13983a425c7fe4c1d983a2c4c6278e0c9eb742247ad8be1216e2eac6db8b73140a387c82690bd164e376c53c8ad3167142de72486ff1cde42da6eacb6d140a293c8518b2716fe2a5c8448e1d167638346ea8b2716fe28148448e0d149e428c54b8b3b163e2c5c5d58cb920062a1478e8a631586390c2208eb901761f745e9876d1e3d2f4e5e98f352069400e5938b7f140a42247068a4f21462a5c59d8ffd163e2c5c5698ad91756400c5938b7f140a42247068a4f21462a5c59d8ffd163e2c5c58a8a0515a62b645d58cb915fe2b147a98a8114e63ae465680bb169640ac83581cb1a4236848714b159c3e0524721876d162a2e8c65750039be2400c5b18a051972046457f8ac521723d4c6438c911502394475c86bd0176394a801ce1f1816390c22090030cd22812801ceb901761a248018e889bab36645428f1d1baa36645028a4f152e2cec8448b7f17563bcc5028a4f15a2200c70f903508821db468f8c0b029239f46058bb918e6312c2c5816b1ec93bce75c80bb16963bcc752906b19a937566f880bf206a19a46ea501d9eba1bfc2f0901c9ccf34a45b18bb1202e399c5ff8f4a9bab2eac75c8c83201237541fc8ea51e993bce5d58b63140a132405d8ef3147a34345f38a9f209943d66948b6319f22ec4606802720761bfc8008f5e9eb734a472486ff19f22ec45b1909f1ec630343118f5f1eb614145c190f494c742245aa8e1ea0b334a467c8c1d213e22d437f905896032b6456990891602387a52bcdf314ae298c3b6884f164541968399064980333e46028c0118e60bdc6e98ca71f1936de2af892b1b6e41da84ecd431d112f1684b8df117622f1467c8a05213a433c6b48c9120760aa437f8dd320020bdc75f8f4f1c513afe5798d811ec63afc0a48c0118e5345668a900b209a42b48394bc99792384a5eccbd917ae39946d5d0ad1b552de65028eed1b222de48254d8d9a3a2ec41348d8d1e6630248284f3392562f52828cd1d1762))) (q (q (ReplayFast.packedGroup 6 0x2fd47704f5d9eba3d046108a3d0b16348c7b48cd915aa2c9c8448b7f191a34a473f8cf9175a2d7c605868917c62e9c6398c97109235cc7898d431fcd323670f8acf1ad6436c6a1904d06263232691cf5d0dfe33c441985e91a463ac417c826120812ea65d48ce11a9a39fc5028a4f14a232e46fc8e351bce36645428a9715aa2b648448e871df2387c5538a971bce28146cc8e35149e36dc6708e7f2112281465c8a8515b23be470f8baf1cf23a1c5bf8b270bba2a948668be31ba641346af8d7b2056425c8678ddf164a32426dbd0a3167619a475c4aa79be22a9c2ee8db6954f428c59d8eb9159a2c348788dde975330845d48a5e9ed33da45534a5f96e22dbc73f8c8b14be2a5c56a8c531b5e38c466c8acd0b823f7a5d4d08916e22dbc5d48f5d0dfe322c54b8b2716fe314c7188be9153637c2679ccf3206d2fa65f4905aa1e343c48158ded1b62436c6b98da72099357e6948dd305ee0dec37f8d5f180e3d2a6f3cd4d1cfe2b0471a8cf3140a293c54b8ad521122dfc6f38e7f164e2b545608e3515022ea42ee8aa5219a36dc71b8ae710663f8c6d88d431dd240aa540ce7f16fe422456a8a97158238d45028a4f1c02428c59d8eb915023b5c6d38d011bb52a066a68e7f140a2a045608cf3209a2d9c27090d9175e05247b08d1b0d3219c41d28ef71ee6373c7c4891c9bcf37c43348eb91676379c8518ba90bba2a9486686ff1c6e413441990db21b2336c71d902b1a862e0c5a88fe31ae644048144ae795ce39fa5b3ce7f1582413470f84e120521afc7f1893316cd38d65b68b6f1cfe28145278ba1197238d46cc8a85152e2b648448c7d1df2177470f8db71be202fc3348e809b6f2ea45b18c0b1b6e157c0a48dcb18021bfc1bd8dd31e960bdc60b902d1f1138d673f8a05158238d45428f1c9c6b2dbc73f8d4d16da2b045028a4f174238d47b38eb90cd237c45f38d43152e2b545bf8c7d1fbe345c66d86ff1c6e374c6ed810f087e3b742598e7297cf2db45b78e7f19c228145278ba11c6a3d9c75c86691be229bc5608b7f152e2b648448e8718fa345c37f8dd317ce10fc6488e9719b6376c5a38f4b1b22377a74bce7f19c228148448ad715aa2dfc65c90db1eaa41346748e730966376a71acb6f1cfe33845608a05197229b471a8a6f149e336474b80bf18fa37c45d48b7f15aa2b5c56c90891d0e436c7aa8f5317d2413457b90b10f6e377c85086fea0df39fc527880320dd33866708e7e9a9b353473fce7f19e23d748528a3d207e2eac3328cf316c635dc7c58bb71a253e2e7c58a9718a53e2e5b88b6f1cfe322c7c58e3122120bf47c55109841244225bbcb77152e314a5d5ce7f1eba28f48528f8b17563da458e80bb176e3d2258ecf8b163a2eac7958f6897572c7473f8f8b221223945534f4992863d246f84f2b8f0623947954b1d96da39fc7c58a4f174226dc58e503f9cfe33c400488330bd24294615903f16de2dc45b68d2916c639fc8528c2b175636647ae8a3d19e200247d08f8b18ee02ec6468f0f08ee0d3c6c18d031a0a3d143a28d769cff3e2c5028e7f16da28145278a511bf23e2c7bb8a051f162de45eb84371be12de67c58a0516f210dc6f84f779eee3a445f88de7152e387482e8a0516022ebc5bf8a4f1c46302c5648eb90d12412c4db8a04a097412c641900907f228f40e58ea51e9a37bc85784371be141765b68b7f21122c9c5028a4f17423cc421b8df120ba2db45028a4f17423cc4626904b1a4e33cc7438b7f21122c9c33890f11bbe383466385e71c3e3bac635505da05641747fe8e0d1c3e3b243b68baf223139fe6158a851cfe28145698d710cca36ec6488d1f1f2630ac502905f16c630ac3388ee91c7a20cc19e85c3065a38547778d6917e633046f9505fa0be2d0c6608e4f1ad212747dd8e832155417e82f90cf1dbd2b4e21b8df09cff3ddc73f8ad915a62c9c8448abf161a29e26b8ca051ae22d8c6158a05149e348459f80bb176e132461e8bdf0dee28f40e58d0d17862f9c6d08c91136e363c6158d031a0a2f3a6c7cd8f1c06002c55f90652222296a701ce03152e40d26b8c4371be134866158a051a4235c459f8d8f8176363c61e4d719ae2444c58850f196e219c46938b4721e21b3c0b9830516ca3bc2832cb11168636ac8324d8f9b1e35525ebcbab140a2f5c54f8cb517ae37541748bab1ae2179c5888e44996b32d459f8a0497af37545eb8a0517562b2c72b8a6f14e23f6c3328d1f1b763e4c6488eab222230427edcb6d140a375472b8a71136e2b2c5eb8bab149e2e8459f8f671fb62e046b98eab1f8e02a47415111a19e3a0c8884e579baa0ba45d585e72226391672286711cae10fc7784e45940a3f6c59f51139ae22b2c6b991130d4e3a0c7e3904c9bab2eac5028dd5153e39146c0814918962db40a48c0b1c8a293c5d08f3112ea33dc60e8d21066e0e942ca8bd0983b30745a18ddf14ae3f32625cc91167e347c7c9900b219e307458883a5189532d63328dbb192232d40058c111622433c68a4c119a3e33cc3328b6318223ffc3328e109fff1bc451a8fff1952358c6b09030953f2eac50280bb16963f6c51e8b111a2a2f9c54f4fcd9f9a34e259fcb6d149e2e844db8b3e9bab388c5028a8517562b2c6ea8c0d14e2127474e4c0d9c8a37cc6064dd596da39145658a4f174230740549111136e) (ReplayFast.packedGroup 4 0x28145428cb916c633e473c8bb315b22c9c8448b7f1df22aa470f8db319122f8c5a786ff1b95428e8518dff1582298c54b8ad515b23a1c5868c0b1bbe33ec6a68d79177640d4713909d1ad535366a68e7f140a293c54b8b3b21122b545608a511bf241bc75c90350cd243c46f84e7999c234a473f8cf9140a30ac5428cb9149e2d8c56a8ad9164e42245bf8e871df239e470f8bb519122f8c84686ff1f9e341c6668fe115822b348758eb89fc3338473f8c2b161a3f846ef8d731e5d2ea673f8b7116de2ea45af8bad1eba338473f8ba9175a2d7c50287dd149e32e466c8d4d140a2ea43ee8bad1dda402417c8da51c021bdc0e58ea5222e37bc8448d9916da39fc6a6908915b22dfc5278ba11e6232e45d48bad150a3be470f903d1cfe2b0478e503da07a35041fc87b70b8632447c4904d219e0a1c5718f229b33366486c87b72099336666c8d291cfe2d7c2ee8ad515b22c9c8448b7f1fde36f470f8ae7159e3f8c7f08d43199a38ca66cd0a316fe2a5c56a8ad715b242247439035167633646588f55199e431473f8a0519722eb454280bf1df237c470f8b4b147a072c6f7907714aa213c57750c59b322b0486d8d6b1fc243148268d431ae61bdc51e800f1d4a0c4c3db8d41161e35fc2d48d7719223e2478d8d0519de33a461f8ddf2056)) (q (ReplayFast.packedGroup 3 0x2d7c7438b6f15b2297a6a1cd4315aa335c73f8b6d1fbd3a1e743900b15aa39fc66b8b6d21b52dbe5b78cf29fe33fc45b7cad916de2dc47d04cf199e22b665568ce119ae2db456c8ad7140a29b45378f531eaa2bdc7fe4b6d96da2b1c73f4cd796da335c73f4aad955a2db65b88e7f16de33845b68d29175230ac5b18a4f19e2322c7a08c2116ee2e3c67c8ac1152e2b64593908916fe3a1c6298e711cfe2ea45278b77158230ac5418f1c9ce339c45d98ba7202e2af46058e0d1bbe387c5868631114632b48158d2516c224dc6f88e9f02322b9c6234a4f99c234a473f8ba916c630ac5028a4f19722a148518e7f1856) (ReplayFast.packedGroup 1 0x3ff456b8cef1922350c6788d4095af2b5c65b8b5f0f6e3a1a5afcd4316be3fc256bcad719c22ab466b8f5496bf))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2000000000002000010000000040000000000800000000000200 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000000002000010000000040000000000800000000000200 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have b78 : plus l z d 78 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 78 = true ↔ _s 13 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 13 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j5.mpr trivial)
  have b102 : plus l z d 102 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 102 = true ↔ _s 37 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j4.mpr trivial)
  exact peel_all [9,59,102,136,157,205] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b4,b29,b51,b68,b78,b102]) rfl
