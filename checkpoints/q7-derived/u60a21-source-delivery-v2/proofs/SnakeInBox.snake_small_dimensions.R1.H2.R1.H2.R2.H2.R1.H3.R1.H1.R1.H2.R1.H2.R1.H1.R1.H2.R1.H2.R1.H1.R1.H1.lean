import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 141304358985967)) (leaf 72022508199939)) (.fork (.fork (leaf 40132468775) (leaf 85221748859011)) (leaf 470758843163))) (.fork (.fork (.fork (leaf 123709890928797) (leaf 85214097530899)) (leaf 4407783)) (.fork (.fork (leaf 141304358969569) (leaf 473711993635)) (leaf 4473289)))) (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 475188568873)) (leaf 58186665)) (.fork (.fork (leaf 851768033450251791294590943256) (leaf 99509896421429)) (leaf 472369652513))) (.fork (.fork (.fork (leaf 42145980485) (leaf 1257824460501553204927940493436)) (leaf 67624193450011)) (.fork (leaf 138004481728715) (leaf 1193447346517305449837751713954))))) (.fork (.fork (.fork (.fork (.fork (leaf 123709890961621) (leaf 95115071168557)) (leaf 134705007239381)) (.fork (.fork (leaf 123709622493337) (leaf 57219891)) (leaf 57269049))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 139105067032699)) (leaf 51944013910)) (.fork (leaf 4432411) (leaf 124802288148579)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 137997233135739)) (leaf 1247920940039705215139034103928)) (.fork (.fork (leaf 4530727) (leaf 1129071441495734758279226654792)) (leaf 26941189365777))) (.fork (.fork (.fork (leaf 43756789853) (leaf 42334217674757)) (leaf 96218475782191)) (.fork (leaf 4497955) (leaf 136905775554793))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [17, 33, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 122] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(monoC true 25 5 (by decide))⟩,(monoC true 25 8 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1163737994057486516208356474966) (leaf 4440499)) (leaf 123709622493385)) (.fork (.fork (leaf 139105067245789) (leaf 990414902064898750246649167888)) (leaf 132505178595473))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 140203773255855)) (leaf 16480616639220310139)) (.fork (.fork (leaf 693292364427837485998026178580) (leaf 4473257)) (leaf 4440517)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 4555249)) (leaf 40134925950981)) (.fork (.fork (leaf 141304358985951) (leaf 1158785629363652716749034913876)) (leaf 137997233119291))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 119311307448473)) (leaf 137996964552795)) (.fork (leaf 458543538941) (leaf 89619526868995))))) (.fork (.fork (.fork (.fork (.fork (leaf 16404059292234702979) (leaf 141304358969585)) (leaf 39033266823171)) (.fork (.fork (leaf 58384665) (leaf 53331750412305)) (leaf 476799378221))) (.fork (.fork (.fork (leaf 56679153) (leaf 1163730740281207899548793618518)) (leaf 461765157637)) (.fork (leaf 52212482138) (leaf 871577492225609515379708264480)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 136904298930391)) (leaf 85216110796811)) (.fork (.fork (leaf 58384725) (leaf 53332287348761)) (leaf 57731139051561))) (.fork (.fork (.fork (leaf 137996964618299) (leaf 124801348558883)) (leaf 53331750412365)) (.fork (leaf 70926084153425) (leaf 822053845287203942044074016780))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 110] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) false) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)) (by decide +kernel))⟩,⟨(incC true 18 37 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 11 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 22 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 29, 77] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 29, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 17, 113] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [52, 64, 40] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 1183547452611514839356069363806)) (leaf 35737953558581)) (.fork (.fork (leaf 56122029) (leaf 141303956119769)) (leaf 87421577486363))) (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 441898509007)) (leaf 4530727)) (.fork (.fork (leaf 45636067449) (leaf 55531042086981)) (leaf 54729219)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 455858856691)) (leaf 645)) (.fork (.fork (leaf 124802288099427) (leaf 54843921)) (leaf 56859399))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 438945358537)) (leaf 4571547)) (.fork (leaf 96218744217647) (leaf 70925010083873))))) (.fork (.fork (.fork (.fork (.fork (leaf 713101823203087120943374598160) (leaf 69825498701903)) (leaf 767577834835439090877182820374)) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 1010224360840251973481320742936)) (leaf 56351433))) (.fork (.fork (.fork (leaf 40133852209159) (leaf 109411541508227)) (leaf 141303419347153)) (.fork (leaf 129207986053219) (leaf 478410187567)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 100615985504407)) (leaf 52822711)) (.fork (.fork (leaf 54430859288579) (leaf 1188490447982663666200514658400)) (leaf 681))) (.fork (.fork (.fork (leaf 4571523) (leaf 141303419347177)) (leaf 119309428007063)) (.fork (leaf 55530505150469) (leaf 4440469))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 19 4 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩,(monoC true 11 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(monoC true 23 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [118, 128, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 92, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 54893079)) (leaf 80814775779332)) (.fork (.fork (leaf 53565813) (leaf 138005018534011)) (leaf 4506085))) (.fork (.fork (.fork (leaf 4506029) (leaf 451026428647)) (leaf 4260161)) (.fork (leaf 4588017) (leaf 470356140827)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 16476112489837125755)) (leaf 464718308107)) (.fork (.fork (leaf 53795217) (leaf 1228113899115955198962762645616)) (leaf 5021748))) (.fork (.fork (.fork (leaf 96214717030447) (leaf 4538849)) (leaf 4596271)) (.fork (leaf 101716972740661) (leaf 4342033))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 1208304440340565946931072008296)) (leaf 139100905971885)) (.fork (.fork (leaf 42334217707533) (leaf 140202699514015)) (leaf 43488321625))) (.fork (.fork (.fork (leaf 72020360486915) (leaf 123710025179345)) (leaf 105015105904687)) (.fork (leaf 1228113899115946189564484649072) (leaf 39192829977)))) (.fork (.fork (.fork (.fork (leaf 58384713) (leaf 985452865374135659451705769998)) (leaf 1143928535060736335292688089166)) (.fork (.fork (leaf 55269957) (leaf 871577492225609516479219892256)) (leaf 471966950177))) (.fork (.fork (.fork (leaf 4571585) (leaf 58219437)) (leaf 25839664226311)) (.fork (leaf 4506055) (leaf 56335047))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩,(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(incC true 26 52 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) true) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨⟨(monoC true 6 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 17, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(endC h 35 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 14 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(incC true 27 55 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 3 (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 132506789404873)) (leaf 52883652708)) (.fork (.fork (leaf 57056031) (leaf 123708011454617)) (leaf 136903762026697))) (.fork (.fork (.fork (leaf 4506095) (leaf 101717107974297)) (leaf 35737953542169)) (.fork (.fork (leaf 68727060930605) (leaf 86322065875085)) (leaf 46732801155093)))) (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 118210990497927)) (leaf 54494462076)) (.fork (.fork (leaf 4473321) (leaf 464584073995)) (leaf 99513654550581))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 55630449)) (leaf 99513654485013)) (.fork (leaf 4473335) (leaf 4522489))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 50467438656)) (leaf 55401045)) (.fork (.fork (leaf 16480603444543774819) (leaf 62125695688749)) (leaf 16512106102483017787))) (.fork (.fork (.fork (leaf 53598585) (leaf 55237185)) (leaf 436126442177)) (.fork (leaf 29138736029701) (leaf 131405532487823)))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 95118829920301)) (leaf 124808194449539)) (.fork (.fork (leaf 464852542219) (leaf 56515293)) (leaf 1208304440598833875863278518376))) (.fork (.fork (.fork (leaf 53926305) (leaf 53221707)) (leaf 70926889394241)) (.fork (leaf 4555177) (leaf 138004481400955))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (missingC h 49 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 70] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,(monoC true 15 4 (by decide))⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 29 61 125 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(monoC true 14 5 (by decide))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 22 44 9 (by decide +kernel)),(monoC true 21 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(monoC true 3 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 4505987)) (leaf 16516663028425121947)) (.fork (.fork (leaf 135805190037703) (leaf 1247920940039705221737177874552)) (leaf 4407803))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 881482221023039860632889884708)) (leaf 464315605771)) (.fork (leaf 1005271995260933923337441165334) (leaf 4522461)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 132504104607917)) (leaf 4497955)) (.fork (.fork (leaf 457201197817) (leaf 633)) (leaf 140204578398331))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 1218209169838954549289179250796)) (leaf 841863303177095435342177665044)) (.fork (leaf 53959077) (leaf 817101480593356630685620125706))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 119311039013063)) (leaf 950815326183454880137596502080)) (.fork (.fork (leaf 1119166711812874212685653246020) (leaf 118211393151111)) (leaf 1124119076506712518494186946630))) (.fork (.fork (.fork (leaf 54696447) (leaf 136904835670185)) (leaf 445254361817)) (.fork (leaf 631) (leaf 4440565)))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 4522393)) (leaf 45501833335)) (.fork (.fork (leaf 70926889607261) (leaf 16079760531812474907)) (leaf 140202699579551))) (.fork (.fork (.fork (leaf 4571561) (leaf 4538831)) (leaf 4440493)) (.fork (leaf 4432411) (leaf 4587991))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 125 109 77 (by decide) false) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(incC true 22 44 5 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 17 35 7 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 32, 128] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 29 13 77 (by decide) true) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 139104933028021)) (leaf 1228113899115955198964373258352)) (.fork (.fork (leaf 44964896879) (leaf 1109271653573455062323789299776)) (leaf 792339655980340863884071403552))) (.fork (.fork (.fork (leaf 67627146567755) (leaf 762606125262424593148619816980)) (leaf 53332555767885)) (.fork (.fork (leaf 124805644050563) (leaf 4506065)) (leaf 72022508003331)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 42951385169)) (leaf 827006209981051255601953816590)) (.fork (.fork (leaf 44535388905489) (leaf 58384705)) (leaf 54431396159491))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 22541666164743)) (leaf 129207851311203)) (.fork (leaf 70926621089897) (leaf 470624609051))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 53328528793617)) (leaf 822053845287203943693542785036)) (.fork (.fork (leaf 54663675) (leaf 46173003905)) (leaf 4506063))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 57072417)) (leaf 4358529)) (.fork (leaf 72020360519683) (leaf 4407751)))) (.fork (.fork (.fork (.fork (leaf 34636831121435) (leaf 67627683438643)) (leaf 57088803)) (.fork (.fork (leaf 1148880900271092482364478193744) (leaf 931005867666333557036501762104)) (leaf 124805778268291))) (.fork (.fork (.fork (leaf 48453926946) (leaf 4292993)) (leaf 671)) (.fork (leaf 57729259741193) (leaf 1178595087880760525202285363292))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 33, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 17, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112, 120, 72, 40] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 2 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 58384719)) (leaf 114912858284177)) (.fork (.fork (leaf 57465681) (leaf 5021876)) (leaf 767577834835439091427274276886))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 1049828770395719859609753681960)) (leaf 72022507970563)) (.fork (leaf 132503030833297) (leaf 4571545)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 29139004497941)) (leaf 54876693)) (.fork (.fork (leaf 57662313) (leaf 99517815234611)) (leaf 88521357615255))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 4440571)) (leaf 599)) (.fork (leaf 4424129) (leaf 4456929))))) (.fork (.fork (.fork (.fork (.fork (leaf 138005018271867) (leaf 96216999387271)) (leaf 54303183)) (.fork (.fork (leaf 53205321) (leaf 123705863938201)) (leaf 122609573945543))) (.fork (.fork (.fork (leaf 119311307448517) (leaf 140204444672215)) (leaf 15971660945005240323)) (.fork (leaf 4227417) (leaf 121506840682651)))) (.fork (.fork (.fork (.fork (leaf 124807926014083) (leaf 478275953455)) (leaf 107211175518211)) (.fork (.fork (leaf 53008689) (leaf 53975463)) (leaf 99513654485043))) (.fork (.fork (.fork (leaf 4506083) (leaf 1124114240803434059977488121926)) (leaf 123710025162911)) (.fork (leaf 35738356211759) (leaf 62127843418185))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(endC h 38 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 26 9 (by decide)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨⟨(monoC true 27 10 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) true) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 33, 65, 97] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 2 1 (by decide)),(monoC true 7 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 67, 35] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 66527500509225)) (leaf 139105067245805)) (.fork (.fork (leaf 4407791) (leaf 131405666967751)) (leaf 106114751766697))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 132506789388489)) (leaf 1084509830362490931464203714614)) (.fork (.fork (leaf 4407767) (leaf 585)) (leaf 102814740209691)))) (.fork (.fork (.fork (.fork (leaf 55384659) (leaf 96210421899279)) (leaf 141304358985975)) (.fork (.fork (leaf 62125695672361) (leaf 4506057)) (leaf 68725718491165))) (.fork (.fork (.fork (leaf 1178595087991454503742496931932) (leaf 66528037642341)) (leaf 53942691)) (.fork (leaf 105015642808479) (leaf 451160662759))))) (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 688339999733882083300511727622)) (leaf 4210967)) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 53332287234073)) (leaf 141304224751809))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 4588003)) (leaf 629)) (.fork (leaf 120406926319643) (leaf 70922862583841)))) (.fork (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 58384687)) (leaf 98)) (.fork (.fork (leaf 140203907735727) (leaf 132507057823917)) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 4407775) (leaf 767577834835439091427274276902)) (leaf 4489727)) (.fork (leaf 58384761) (leaf 72020360470531))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 118] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 93, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 15 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 126, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(endC h 22 true (by decide))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 2 (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 38521659407)) (leaf 1129071441495703231432567619656)) (.fork (.fork (leaf 4440533) (leaf 1148880900271092483464258256976)) (leaf 58384669))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 466060649233)) (leaf 4440557)) (.fork (leaf 66527500738601) (leaf 100615582834823)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 57596769)) (leaf 68725718556749)) (.fork (.fork (leaf 132506789404841) (leaf 118207768879239)) (leaf 1247920940039705221737177612408))) (.fork (.fork (.fork (leaf 4587983) (leaf 123709622460617)) (leaf 1049843277800734667185996464168)) (.fork (leaf 655) (leaf 62129856700463))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 70926084087873)) (leaf 35737416605737)) (.fork (.fork (leaf 130303739125805) (leaf 58039191)) (leaf 141304358985919))) (.fork (.fork (.fork (leaf 4227393) (leaf 85216110796819)) (leaf 1188499817268446144018875940960)) (.fork (leaf 95117218521101) (leaf 35738221977645)))) (.fork (.fork (.fork (.fork (leaf 125909316427875) (leaf 128107668971721)) (leaf 16408510665058967587)) (.fork (.fork (leaf 140204578660475) (leaf 70926889590881)) (leaf 43085619283))) (.fork (.fork (.fork (leaf 58384741) (leaf 123709622460577)) (leaf 473980461859)) (.fork (leaf 57039645) (leaf 57252663))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112, 120, 72, 40] (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(monoC true 27 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 108, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 29, 77] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [104, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) false) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [108, 104, 80] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(monoC true 24 5 (by decide)),(monoC true 25 7 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 29140078338053)) (leaf 713101822022495500225963294736)) (.fork (.fork (leaf 136901614280873) (leaf 4522395)) (leaf 125909315919971))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 57809787)) (leaf 40134925950983)) (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 4456849)) (leaf 141303956185305)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 1084492905179650891422031331382)) (leaf 53778831)) (.fork (.fork (leaf 70927023349823) (leaf 137997098901595)) (leaf 57731139264581))) (.fork (.fork (.fork (leaf 4407727) (leaf 123705863954585)) (leaf 1109271653573455062324326301760)) (.fork (leaf 70927023611969) (leaf 1228113899115955198964373520496))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 4407687)) (leaf 35736342732817)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 106115557138605)) (leaf 113811198828687))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 35736342749209)) (leaf 469282267927)) (.fork (leaf 137997098901619) (leaf 131403384971311)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 4440541)) (leaf 911196408632676376074215096368)) (.fork (.fork (leaf 990414902064898750246514917392) (leaf 54499815)) (leaf 96217938927759))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 141304224686305)) (leaf 136901614280857)) (.fork (leaf 4506001) (leaf 41743278143))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 32, 80] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [128, 116, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131406606491847) (leaf 137997233119339)) (leaf 4424161)) (.fork (.fork (leaf 4424177) (leaf 117110136348821)) (leaf 55433817))) (.fork (.fork (.fork (leaf 69827243663423) (leaf 137996964552763)) (leaf 141303956283625)) (.fork (leaf 57613155) (leaf 80823165411331)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 102814740275227)) (leaf 4391267)) (.fork (.fork (leaf 136905641205941) (leaf 57432909)) (leaf 53002939))) (.fork (.fork (.fork (leaf 1124119076801887445821395845190) (leaf 58384671)) (leaf 4571537)) (.fork (leaf 56908557) (leaf 734096635537178628))))) (.fork (.fork (.fork (.fork (.fork (leaf 831958574674898568059919335440) (leaf 138001528610971)) (leaf 141302345474257)) (.fork (.fork (leaf 623) (leaf 69827109511223)) (leaf 85221614641283))) (.fork (.fork (.fork (leaf 4489723) (leaf 70926621139061)) (leaf 70927023743073)) (.fork (leaf 57416523) (leaf 4587993)))) (.fork (.fork (.fork (.fork (leaf 139105066770555) (leaf 931005867666333557035696324664)) (leaf 136905775440087)) (.fork (.fork (leaf 4972718) (leaf 33538661785629)) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 49796268086) (leaf 96211495673871)) (leaf 5218380)) (.fork (leaf 101716973658265) (leaf 5014111))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [99, 111, 119] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 29, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 93, 13] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩,(incC true 2 4 1 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide)) (by decide +kernel)),(endC h 14 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48, 56, 8, 104] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 104, 128] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (dblC h 22 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (dblC h 37 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 4473271)) (leaf 455456154355)) (.fork (.fork (leaf 85216110829595) (leaf 4571571)) (leaf 16476099295160590435))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 67623924949019)) (leaf 439079592649)) (.fork (.fork (leaf 56187573) (leaf 4489665)) (leaf 4358465)))) (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 53689057392)) (leaf 4407703)) (.fork (.fork (leaf 461496689413) (leaf 4374849)) (leaf 4538755))) (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 66524279136309)) (leaf 52231030431771)) (.fork (leaf 58399683) (leaf 58384765))))) (.fork (.fork (.fork (.fork (.fork (leaf 4587997) (leaf 116008879808643)) (leaf 4522421)) (.fork (.fork (leaf 56548065) (leaf 128107668906183)) (leaf 4506089))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 53332690001999)) (leaf 67627683438675)) (.fork (leaf 4243811) (leaf 931005867666333557036501631032)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 1158785629216065251710269030484)) (leaf 55253571)) (.fork (.fork (leaf 64328477483107) (leaf 124801751212099)) (leaf 138001260044443))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 67627817787491)) (leaf 67627280851043)) (.fork (leaf 4587985) (leaf 51272843340))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩,(incC true 16 32 5 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)) (by decide +kernel))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨⟨(monoC true 19 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(endC h 61 true (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 33, 113] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 47782756376)) (leaf 56531679)) (.fork (.fork (leaf 55614063) (leaf 58384737)) (leaf 4268551))) (.fork (.fork (.fork (leaf 475054334761) (leaf 133605898084451)) (leaf 4407743)) (.fork (leaf 641) (leaf 66528306044981)))) (.fork (.fork (.fork (.fork (leaf 443912020691) (leaf 4407683)) (leaf 132507192058031)) (.fork (.fork (leaf 647) (leaf 437468783299)) (leaf 117110136316053))) (.fork (.fork (.fork (leaf 131404458746027) (leaf 14844950634499)) (leaf 95115071070253)) (.fork (leaf 99517816021045) (leaf 102814874558491))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 16404006515675783203)) (leaf 68726792233005)) (.fork (.fork (leaf 47834058006599) (leaf 43433863536647)) (leaf 4522391))) (.fork (.fork (.fork (leaf 4227409) (leaf 45099130993)) (leaf 4407799)) (.fork (leaf 437334549187) (leaf 18143619719177)))) (.fork (.fork (.fork (.fork (leaf 137997098901563) (leaf 2698708711537573147103288501221146424141955106)) (leaf 87420906365063)) (.fork (.fork (leaf 134706081079523) (leaf 458677773053)) (leaf 138005152948451))) (.fork (.fork (.fork (leaf 139105067229307) (leaf 1242968575382764907675556167798)) (leaf 4473301)) (.fork (leaf 70926889525345) (leaf 119311039013061))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩,(monoC true 21 7 (by decide))⟩,⟨⟨(monoC true 16 6 (by decide)),(endC h 47 true (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 29 59 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 8 16 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 119] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) true) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 0 (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)) (by decide +kernel)),(carry (leavePort h 48 (sub (by decide)) [50, 51, 53, 57, 33, 17, 114, 115, 117, 121, 97, 81] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 122] (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 91, 59] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 472235418401)) (leaf 57449295)) (.fork (.fork (leaf 44535523156041) (leaf 46734412161093)) (leaf 4571535))) (.fork (.fork (.fork (leaf 4227425) (leaf 708149458509379421723259224078)) (leaf 955748349207967563039883952259)) (.fork (.fork (leaf 4489725) (leaf 841863304062557166928214392852)) (leaf 141304224768245)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 53614971)) (leaf 123705863938193)) (.fork (.fork (leaf 100617059377319) (leaf 130304812884013)) (leaf 990414902064898750246649135120))) (.fork (.fork (.fork (leaf 4456857) (leaf 67626072694811)) (leaf 55056939)) (.fork (leaf 132506789388457) (leaf 97318524526737))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 467671458581)) (leaf 122606352326811)) (.fork (.fork (leaf 123709085573265) (leaf 113810124972175)) (leaf 1242968575382764907674482425974))) (.fork (.fork (.fork (leaf 4424173) (leaf 66526963769429)) (leaf 138004616012003)) (.fork (leaf 4588027) (leaf 55990941)))) (.fork (.fork (.fork (.fork (leaf 120409073868827) (leaf 469416502039)) (leaf 4588031)) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 7129)) (leaf 4522493))) (.fork (.fork (.fork (leaf 129207851573347) (leaf 461630923525)) (leaf 54122937)) (.fork (leaf 593) (leaf 53328528777233))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩,(monoC true 26 8 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(monoC true 5 5 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel)),(incC true 25 50 10 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(limitC h true)⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(monoC true 8 3 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 4243797)) (leaf 72019286728707)) (.fork (.fork (leaf 132503030849709) (leaf 53025075)) (leaf 35736342700049))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 26)) (leaf 4522491)) (.fork (leaf 99509359501333) (leaf 4227345)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 127008962797667)) (leaf 137997233119347)) (.fork (.fork (leaf 4473267) (leaf 89619258433539)) (leaf 8246941245443))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 43435608825863)) (leaf 911196409186092209084383756336)) (.fork (leaf 133605897822307) (leaf 54548973))))) (.fork (.fork (.fork (.fork (.fork (leaf 65426780774423) (leaf 1143923699357457876775989264462)) (leaf 53331750395977)) (.fork (.fork (leaf 105014032031895) (leaf 22541666164741)) (leaf 136905641074869))) (.fork (.fork (.fork (leaf 55450203) (leaf 76424849481731)) (leaf 101717107974313)) (.fork (leaf 123709622509721) (leaf 4456897)))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 140204578824415)) (leaf 69827243532351)) (.fork (.fork (leaf 57105189) (leaf 4473333)) (leaf 4440451))) (.fork (.fork (.fork (leaf 55220799) (leaf 136904835915945)) (leaf 4456945)) (.fork (leaf 141302345244833) (leaf 125906229502117))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)) (by decide +kernel)),(monoC true 10 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 27, 43, 59] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 24 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 14 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 1124119076801887445271303995462)) (leaf 1059748007188411278803332268172)) (.fork (.fork (leaf 138003407790235) (leaf 30239724216359)) (leaf 40133315338247))) (.fork (.fork (.fork (leaf 52828443) (leaf 16084238292916330507)) (leaf 1005271996146377638875499642902)) (.fork (.fork (leaf 35737416622125) (leaf 103916265447477)) (leaf 4588013)))) (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 4465183)) (leaf 105015105904807)) (.fork (.fork (leaf 141304224751841) (leaf 4465183)) (leaf 4522419))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 127007486189767)) (leaf 111610833232003)) (.fork (leaf 56482521) (leaf 4424081))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506053) (leaf 70926889607277)) (leaf 940910596906454227163330347068)) (.fork (.fork (leaf 107211712913411) (leaf 12644987756547)) (leaf 1064700371882249584611865968782))) (.fork (.fork (.fork (leaf 42817151055) (leaf 124807791796355)) (leaf 87421443301511)) (.fork (leaf 4506093) (leaf 133)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 141303956283609)) (leaf 58384717)) (.fork (.fork (leaf 1134023806189555049689116655690) (leaf 16408563441617887363)) (leaf 4456919))) (.fork (.fork (.fork (leaf 67624059232283) (leaf 625)) (leaf 53332287332425)) (.fork (leaf 4424105) (leaf 58384657))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 1 1 (by decide)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 67, 91, 107, 11] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 3 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 108] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) false) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [30, 13, 61] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 51132995575837)) (leaf 80823433846787)) (.fork (.fork (leaf 96210421899303) (leaf 55040553)) (leaf 4301323))) (.fork (.fork (.fork (leaf 54139323) (leaf 88521223397525)) (leaf 4292939)) (.fork (leaf 127007083520135) (leaf 128108608643239)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 123708011454623)) (leaf 4407731)) (.fork (.fork (leaf 1124119076801860423673539772486) (leaf 135805726941411)) (leaf 4276563))) (.fork (.fork (.fork (leaf 54352341) (leaf 107212249784323)) (leaf 4456953)) (.fork (leaf 136901614297269) (leaf 1129071441200555326253214793800))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 26941189365801)) (leaf 141304358772929)) (.fork (.fork (leaf 72022507954179) (leaf 124806046703747)) (leaf 96218744414255))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 70926621089889)) (leaf 140200686117039)) (.fork (leaf 118208171548823) (leaf 44025258081)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 4391297)) (leaf 67627146567723)) (.fork (.fork (leaf 44) (leaf 1262776220732490710621275799678)) (leaf 55777923))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 2163392811492445440261135065858036871672676356)) (leaf 140204444672231)) (.fork (leaf 1223161534459014884902752075886) (leaf 141303419363537))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 107, 115, 67, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩,(monoC true 17 5 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 128, 104] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 440556167885)) (leaf 437603017411)) (.fork (.fork (leaf 18143082831881) (leaf 4563499)) (leaf 14844816416771))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 1238016210762704572061983604852)) (leaf 123705863954577)) (.fork (.fork (leaf 443643552467) (leaf 4407779)) (leaf 137997098901611)))) (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 43433863553039)) (leaf 1183547452611514839355532492894)) (.fork (.fork (leaf 42686259806) (leaf 132506252353737)) (leaf 1109271653573446052925511303232))) (.fork (.fork (.fork (leaf 57285435) (leaf 4489713)) (leaf 56892171)) (.fork (leaf 122609976533143) (leaf 64328208916533))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 4972590)) (leaf 434515632827)) (.fork (.fork (leaf 7194383321030331514884) (leaf 56302275)) (leaf 124801348558915))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 52642485)) (leaf 122608365592731)) (.fork (leaf 448207512287) (leaf 37933755179011)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 42280214599)) (leaf 35736342749201)) (.fork (.fork (leaf 127008828317795) (leaf 4407695)) (leaf 123709890961617))) (.fork (.fork (.fork (leaf 4440523) (leaf 469148033815)) (leaf 56138415)) (.fork (leaf 4473315) (leaf 55417431))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩,(incC true 4 8 4 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 8 16 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103, 127, 79, 47] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (dblC h 22 0 (by decide)) (by decide +kernel))⟩,(incC true 2 4 3 (by decide +kernel))⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(monoC true 20 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 33, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩,⟨(incC true 11 22 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 132506252353681)) (leaf 792339658304644129070137081888)) (.fork (.fork (leaf 4227361) (leaf 97318389293101)) (leaf 4522389))) (.fork (.fork (.fork (leaf 4538837) (leaf 1148880900271092483464258715728)) (leaf 4588001)) (.fork (leaf 88521223381137) (leaf 141303956119745)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 4489709)) (leaf 46732801122309)) (.fork (.fork (leaf 55528894341157) (leaf 4489631)) (leaf 4473223))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 4227369)) (leaf 4555235)) (.fork (leaf 88521223397517) (leaf 124802288082979))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 460154348287)) (leaf 5014110)) (.fork (.fork (leaf 4571573) (leaf 53762445)) (leaf 1183547452611514839356069757022))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 443375084243)) (leaf 96214716899343)) (.fork (leaf 4407711) (leaf 134702322065461)))) (.fork (.fork (.fork (.fork (leaf 154) (leaf 54368727)) (leaf 70926621139049)) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 657)) (leaf 40133315338245))) (.fork (.fork (.fork (leaf 4391269) (leaf 53332287348821)) (leaf 1084509830362490931463398277174)) (.fork (leaf 136905372803273) (leaf 124801751228515))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 120, 40] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [57, 17, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 127, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(monoC true 9 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 55810695)) (leaf 100615985488007)) (.fork (.fork (leaf 70926889525313) (leaf 40134926082057)) (leaf 89620063739907))) (.fork (.fork (.fork (leaf 467537224469) (leaf 43891023967)) (leaf 140202833862815)) (.fork (.fork (leaf 15940171481205268579) (leaf 56924943)) (leaf 47245819920)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 66527500738633)) (leaf 136905372803303)) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 47380054034)) (leaf 1168690358751333830316596461656))) (.fork (.fork (.fork (leaf 67627952005219) (leaf 5218508)) (leaf 4596271)) (.fork (leaf 100617059360903) (leaf 4456873))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 128108474425541)) (leaf 24740152582149)) (.fork (.fork (leaf 120407060602907) (leaf 86322064891931)) (leaf 812149115899509319876720771140))) (.fork (.fork (.fork (leaf 4506097) (leaf 134702859460661)) (leaf 53330676293649)) (.fork (leaf 4522431) (leaf 54483429)))) (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 4555259)) (leaf 98416693764227)) (.fork (.fork (leaf 99515801968661) (leaf 4260113)) (leaf 1010224360840251973481186525208))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 53328528744465)) (leaf 85218258313243)) (.fork (leaf 140204713140347) (leaf 4243757))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) false) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)) (by decide +kernel)),(carry (dblC h 37 1 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 3 (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 4407707)) (leaf 86322065793051)) (.fork (.fork (leaf 118208171532423) (leaf 1049843277800703140339202981928)) (leaf 4309293))) (.fork (.fork (.fork (leaf 4522401) (leaf 55531042054213)) (leaf 45631544647683)) (.fork (leaf 55761537) (leaf 53401953)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 123709622395033)) (leaf 4587977)) (.fork (.fork (leaf 4522423) (leaf 4538845)) (leaf 742796666782183246296282071052))) (.fork (.fork (.fork (leaf 476933612333) (leaf 87421577420827)) (leaf 139105067163771)) (.fork (leaf 473577759523) (leaf 139104127590573))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 62129722662957)) (leaf 102814739554331)) (.fork (.fork (leaf 51407077454) (leaf 119311441272983)) (leaf 15976151900248694787))) (.fork (.fork (.fork (leaf 4260137) (leaf 56154801)) (leaf 931005867666333555936184696888)) (.fork (leaf 4489693) (leaf 57826173)))) (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 140200686117023)) (leaf 69823350956063)) (.fork (.fork (leaf 50601672770) (leaf 136904835899561)) (leaf 53746059))) (.fork (.fork (.fork (leaf 841863304062557166928214507540) (leaf 53331750395921)) (leaf 139105067180253)) (.fork (leaf 747768374289135386171611070478) (leaf 950815326183454880137596502112))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 107] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(monoC true 17 4 (by decide)),(monoC true 4 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 29, 77, 93] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 2 (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(monoC true 6 2 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 466329117457) (leaf 123708011454621)) (leaf 4538783)) (.fork (.fork (leaf 442301211343) (leaf 64328745918563)) (leaf 4522465))) (.fork (.fork (.fork (leaf 460020114175) (leaf 4473305)) (leaf 136904298930377)) (.fork (.fork (leaf 58022805) (leaf 140204577906811)) (leaf 103915459813421)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 66524816023605)) (leaf 138005018599603)) (.fork (.fork (leaf 1242966761957119472988094644342) (leaf 72020360585219)) (leaf 127008828055651))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 97318390276241)) (leaf 990414901474535384244131266576)) (.fork (leaf 16079734143533146123) (leaf 13745036271623))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 911196409186092210184164016176)) (leaf 132507192074449)) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 141302345474265)) (leaf 62128917192781))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 131403384938543)) (leaf 66527500640329)) (.fork (leaf 130303739076653) (leaf 16084264681195659291)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 1025081454921766890906921844766)) (leaf 105015105675311)) (.fork (.fork (leaf 137997233119323) (leaf 127005338427527)) (leaf 475322802985))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 16084304263614980227)) (leaf 4505997)) (.fork (leaf 101716973494325) (leaf 53188935))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 7 14 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 29 10 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 115, 107, 91, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [9, 17, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 128] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 29 13 77 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72022508068867) (leaf 226)) (leaf 141303956300021)) (.fork (.fork (leaf 22541129293831) (leaf 4505991)) (leaf 435857973953))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 58384753)) (leaf 130304007577645)) (.fork (leaf 4522497) (leaf 56498907)))) (.fork (.fork (.fork (.fork (leaf 4588007) (leaf 4211043)) (leaf 132505178546321)) (.fork (.fork (leaf 40133852274697) (leaf 119311441666201)) (leaf 467805692693))) (.fork (.fork (.fork (leaf 55941783) (leaf 4358445)) (leaf 91819355463811)) (.fork (leaf 48856629288) (leaf 4505999))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 54155709)) (leaf 4407759)) (.fork (.fork (leaf 53330676293661) (leaf 57629541)) (leaf 827006209390692394298373619726))) (.fork (.fork (.fork (leaf 51809779796) (leaf 57990033)) (leaf 55958169)) (.fork (leaf 141303956250817) (leaf 466194883345)))) (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 7147429601283)) (leaf 4587989)) (.fork (.fork (leaf 53330676293663) (leaf 30239724199943)) (leaf 136903761928345))) (.fork (.fork (.fork (leaf 4538769) (leaf 15971647750865510403)) (leaf 53582199)) (.fork (leaf 4440461) (leaf 1242968575345848894931856703606))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [9, 33, 65] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 18 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 54628696190)) (leaf 4424149)) (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 139104664461493)) (leaf 67626341195803))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 55974555)) (leaf 639)) (.fork (.fork (leaf 85218258542619) (leaf 138003542139035)) (leaf 56711925)))) (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 122610110881991)) (leaf 135804250415255)) (.fork (.fork (leaf 16516610251866202171) (leaf 120406926254107)) (leaf 38655893521))) (.fork (.fork (.fork (leaf 435992208065) (leaf 53286355050)) (leaf 473443525411)) (.fork (leaf 1188499817268455153417153937504) (leaf 139105066262651))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 124808731320451)) (leaf 1119166712108040132263515553860)) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 141304358904033)) (leaf 35737416605713))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 85222151577731)) (leaf 4210999)) (.fork (leaf 464449839883) (leaf 1188499817268455153417690808416)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 72019286777859)) (leaf 140204578857083)) (.fork (.fork (leaf 4440475) (leaf 87421711769627)) (leaf 15935667331822084195))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 1178586625400023222798062420060)) (leaf 1163737994057491022557568221270)) (.fork (leaf 130) (leaf 95119232573485))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [29, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(monoC true 22 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 123, 75] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 29 61 125 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(incC true 28 56 7 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 99513654517813)) (leaf 69826572574767)) (.fork (.fork (leaf 53017886822) (leaf 137996964618331)) (leaf 72018749874179))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 1109252612881106658073752371264)) (leaf 120407194820635)) (.fork (leaf 53823291506) (leaf 42414448713)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 13745036271621)) (leaf 99509627953173)) (.fork (.fork (leaf 4473239) (leaf 455321920243)) (leaf 172))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 4211019)) (leaf 250)) (.fork (leaf 67623924883483) (leaf 16512158879041937563))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 85218258280459)) (leaf 4538839)) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 4268551)) (leaf 70927023808625))) (.fork (.fork (.fork (leaf 4563499) (leaf 67627415068771)) (leaf 985462536780692576485103419406)) (.fork (leaf 135801968418967) (leaf 442032743119)))) (.fork (.fork (.fork (.fork (leaf 54860307) (leaf 138004750229731)) (leaf 56171187)) (.fork (.fork (leaf 95115071037453) (leaf 85218258296859)) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 122) (leaf 445120127705)) (leaf 74225826193411)) (.fork (leaf 105015105871919) (leaf 141304224751857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(incC true 16 32 4 (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 125 109 77 (by decide) true) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 75, 123] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 827006209981051255601953849358)) (leaf 68727329169461)) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 56875785)) (leaf 46440415236))) (.fork (.fork (.fork (leaf 119310502125765) (leaf 39058595863)) (leaf 106114751766673)) (.fork (.fork (leaf 136905775308983) (leaf 55089711)) (leaf 58384695)))) (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 70925010329689)) (leaf 29140078370853)) (.fork (.fork (leaf 113811198697607) (leaf 836910939368709853920291733522)) (leaf 48185458718))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 57482067)) (leaf 42336097181701)) (.fork (leaf 85214097530891) (leaf 4571551))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 432904823479)) (leaf 4309361)) (.fork (.fork (leaf 4489697) (leaf 4366867)) (leaf 54335955))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 4440477)) (leaf 141304224555201)) (.fork (leaf 58384693) (leaf 85216110813211)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 53385567)) (leaf 4522397)) (.fork (.fork (leaf 54909465) (leaf 123709085573321)) (leaf 54172095))) (.fork (.fork (.fork (leaf 4538779) (leaf 62126769446957)) (leaf 871577492225609516479488393296)) (.fork (leaf 55204413) (leaf 767577834835439091427274178582))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(monoC true 13 7 (by decide))⟩,(endC h 26 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(monoC true 26 10 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 29, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 12 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩,(monoC true 8 6 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(monoC true 14 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1030024147065341137164166103072) (leaf 4211027)) (leaf 54532587)) (.fork (.fork (leaf 88521357598865) (leaf 4440501)) (leaf 41877512257))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 4473337)) (leaf 58384685)) (.fork (leaf 22541129293829) (leaf 138004481728683)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 56695539)) (leaf 129208120270947)) (.fork (.fork (leaf 106113677861009) (leaf 141303419248833)) (leaf 18143888220177))) (.fork (.fork (.fork (leaf 15976165094388424707) (leaf 72019286745091)) (leaf 103915996749877)) (.fork (leaf 30238247673863) (leaf 792339658304644129070137147424))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 679)) (leaf 96217938911367)) (.fork (.fork (leaf 1178595087991454503741959667804) (leaf 138005287166179)) (leaf 440690401997))) (.fork (.fork (.fork (leaf 4374829) (leaf 62127843434573)) (leaf 85214231765019)) (.fork (leaf 4506031) (leaf 4587979)))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 127004935774343)) (leaf 58006419)) (.fork (.fork (leaf 139103322218653) (leaf 980510172086854270676569718796)) (leaf 4555265))) (.fork (.fork (.fork (leaf 55531042021381) (leaf 70927023808609)) (leaf 31339772813337)) (.fork (leaf 665) (leaf 54319569))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 96, 16] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩,(monoC true 10 6 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102, 126, 78, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 43354087511)) (leaf 635)) (.fork (.fork (leaf 136905372803241) (leaf 577)) (leaf 44535523156043))) (.fork (.fork (.fork (leaf 4555263) (leaf 95118293082253)) (leaf 4342049)) (.fork (.fork (leaf 138001260109979) (leaf 49259331630)) (leaf 133606032564323)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 1005271996146404661023355322390)) (leaf 457066963705)) (.fork (.fork (leaf 106115691372719) (leaf 125909316690019)) (leaf 132507191861423))) (.fork (.fork (.fork (leaf 132507057856721) (leaf 140202833862863)) (leaf 131407143362735)) (.fork (leaf 11545476112387) (leaf 437737251523))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 134702322327605)) (leaf 615)) (.fork (.fork (leaf 1104319288916514748262704726078) (leaf 1208304440598833875863278780520)) (leaf 123709622067353))) (.fork (.fork (.fork (leaf 470893077275) (leaf 40266702889)) (leaf 822024830477183337389646970892)) (.fork (leaf 4325697) (leaf 127005875364007)))) (.fork (.fork (.fork (.fork (leaf 40133852209157) (leaf 135805324288227)) (leaf 965653078595662189055595044870)) (.fork (.fork (leaf 48051224604) (leaf 1105924)) (leaf 4342113))) (.fork (.fork (.fork (leaf 123708011454609) (leaf 822053844696854088489839919116)) (leaf 132506789159081)) (.fork (leaf 4555201) (leaf 4440549))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel)),(carry (missingC h 22 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 91, 107, 11] (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 104] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel)),(incC true 4 8 5 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 133606166782051)) (leaf 4309265)) (.fork (.fork (leaf 31339772813353) (leaf 72018481422339)) (leaf 1119161876109595754168954421316))) (.fork (.fork (.fork (leaf 89618989211651) (leaf 990405230067978467210733617168)) (leaf 46843117578)) (.fork (leaf 439213826761) (leaf 1228113899115955196763739390064)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 4424137)) (leaf 1015176725534081272640691126410)) (.fork (.fork (leaf 1183538385630951721292142985310) (leaf 66528305913909)) (leaf 14844413698051))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 46574649350)) (leaf 1153833264669796396540917596242)) (.fork (leaf 583) (leaf 463107498759))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 48933703852041)) (leaf 1010224360840251973481320841240)) (.fork (.fork (leaf 453979579121) (leaf 643)) (leaf 55827081))) (.fork (.fork (.fork (leaf 58384681) (leaf 35738356146207)) (leaf 58383297)) (.fork (leaf 68727597867061) (leaf 134702322573365)))) (.fork (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 1188499817268455151218130681952)) (leaf 443509318355)) (.fork (.fork (leaf 99516339658901) (leaf 106115288703129)) (leaf 106113677893785))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 127005338443943)) (leaf 455590388467)) (.fork (leaf 85214231748619) (leaf 1010224359954776731096469012504))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 17, 65, 81] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(incC true 5 11 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 79, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 4] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 22541666230281)) (leaf 106114751783085)) (.fork (.fork (leaf 4588021) (leaf 133606435217507)) (leaf 54680061))) (.fork (.fork (.fork (leaf 673) (leaf 51132727140421)) (leaf 136904835801289)) (.fork (.fork (leaf 96214716899371) (leaf 4555257)) (leaf 1158778375661147563935220793428)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 4374817)) (leaf 57645927)) (.fork (.fork (leaf 58203051) (leaf 141304224768237)) (leaf 55024167))) (.fork (.fork (.fork (leaf 56367819) (leaf 1267728283084220674327277469824)) (leaf 1148876064014398190837610709072)) (.fork (leaf 119307280507029) (leaf 136904298930389))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 131404458745903)) (leaf 468879565591)) (.fork (.fork (leaf 136905775554777) (leaf 443777786579)) (leaf 96218610196615))) (.fork (.fork (.fork (leaf 102815008776219) (leaf 4522495)) (leaf 4473241)) (.fork (leaf 70927023825015) (leaf 106115288703145)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 141303956250849)) (leaf 70926620958785)) (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 105015105872015)) (leaf 4235779))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 673482905652448238364382052364)) (leaf 1143928535577245169356555534414)) (.fork (leaf 138003407855771) (leaf 4334095))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 5 (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 72, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩,(incC true 25 50 6 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 108] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 140204578791547)) (leaf 138004481663099)) (.fork (.fork (leaf 67626206978075) (leaf 35736342732825)) (leaf 122606218076311))) (.fork (.fork (.fork (leaf 455724622579) (leaf 841863304062557166928214507588)) (leaf 18143619768329)) (.fork (leaf 136904298930329) (leaf 140200551833775)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 54712833)) (leaf 48934106603603)) (.fork (.fork (leaf 575) (leaf 51129505521691)) (leaf 141304358969537))) (.fork (.fork (.fork (leaf 70925010280529) (leaf 454113813233)) (leaf 467402990357)) (.fork (leaf 55073325) (leaf 132506252353743))))) (.fork (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 136905775440055)) (leaf 99517413531813)) (.fork (.fork (leaf 469013799703) (leaf 53332555702301)) (leaf 123705863905425))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 4489645)) (leaf 653)) (.fork (leaf 76425118900227) (leaf 55530236715013)))) (.fork (.fork (.fork (.fork (leaf 601) (leaf 70927023743041)) (leaf 62129454227497)) (.fork (.fork (leaf 131403384741935) (leaf 1030033818471898054197563752480)) (leaf 18144022454295))) (.fork (.fork (.fork (leaf 134702591025205) (leaf 649)) (leaf 106113677910169)) (.fork (leaf 473846227747) (leaf 476665144109))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(monoC true 11 6 (by decide))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(incC true 24 49 6 (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 25 50 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x354e4f88d5195ba0e326a7c4c510da20ea6a6c4c509ca20ea6a5c7430c2d352647e85a69a8f06bc2d34d458cca169a6a1c2a10b4d350640085a69a7f12142d34d3d8bd6169a69dc2210b4d34e620285a69a6f00fc2d34d35953e169a699c71d0b4d34c613385a69a5f169c3e481e69a5b169c21f81e69a57169c03c81e69a53169c51881e69a4f169c35481e69a4b169c17281e69a47169c41f81e69a43169c26381e69a3f169c07a81e69a3b169c4a081e69a37169c2d581e69a33169c0f681e69a2f169c1e581e69a2b169c24d883a9a27169c064883a9a23169c53b883a9a1f169c376883a9a1b1eac3534d0b80c61a9a684cac50d4d341e41d87370b4d341641d83810b4d340e41d88e70b4d340641d855d0b4d33fe114883a99fb011c41d4cfb954620ea67cc723107533de467883a99eb0bb441d4cf3909620ea678c0fb107533be3c0883a99db20ec1de84c499d720ec49684c499d320ec2cc84c499cf20ec0ee84c499cb20ec50f84c499c720ec34d84c499c320ec16984c499bf20ec41784c499bb20ec25b84c499b720ec07284c499b320ec54784c499af20ec38784c499ab20ec1a884c499a720ec45e84c499a3169c10180f2999f169c1ef80f2999b169c00a80f29997169c58380f2999320ec42383c6998f20ec26483c6998b20ec07c83c6998720ec4a183c6998329543534cbf81e61b342d34cbd81e60c3c2d34cbb81e621d42d34cb986721a9a65bc8a90d4d32d628b86a69967054c3534cb193361a9a657c6050d4d32b611e86a699571e743534ca9883e1a9a653c0590d4d329620186a699471a9c01e82e299431a9c54e82e2993f1a9c38d82e2993b1a9c1ad82e299371a9c46482e299331a9c29d82e2992f1a9c0b982e2992b1a9c13282e299271a9c3e382e299230f1c057883a991f0f1c531883a991b0f1c36c883a99170f1c18c883a9913154c0794c87832203ca642c63f01e5320e13e80f2990311740794c7f812603ca63ec6b901e531ee00c80f298f32c240794c778ef203ca63ac3b301e531ce49180f298e312bc0794c6f81e6037449e4c6d81e62a1c49e4c6b81e61c1449e4c6981e60d1449e4c6781e622d449e4c6581e6149c49e4c6381e6057c49e4c6181e626ac49e4c5f81e6184449e4c5d81e6092c49e4c5b81e61eb449e4c5981e610ac49e4c5781e6019449e4c5581e62b1c49e4c5381e621341e34c5181e6132c1e34c4f81e603f41e34c4d81e6251c1e34c4b921e1a9a624c3c70b0603ca623c3c7038e03ca622c3c7140203ca621c3c70cea03ca620c951078d30fe2dd83c6987b005c1e34c3b878e056c0004c39878e268c0004c37878e182c0004c35878e090c0004c33878e1e840004c31878e108c0004c2f878e01740004c2d878e2af40004c2b878e1cd40004c29878e0dfc0004c2789fa079a612c13503cd308e1af81e698430ba40f34c1f9086079a60ec1e71636169a60dc1e70f0e169a60cc1e7126a169a60bc1e70b42169a60ac1e703c2169a609c1e7144e169a608c1e70d42169a607c1e705b6169a606c1e7106a169a605c1e7097a169a604c1e701da169a603c1e7152a169a602c1e70e26169a601c1e706aa169a600c1e71182169a5ffc1e711b213125fec1e70a9a13125fdc1e7031613125fcc1e7139a13125fbc46d05c52fd605082e297e71b141714bf186120b8a5f7c86b05c52fb626284e303cd2fae262811903cd2fa6262896703cd2f9e26285cd03cd2f9650d84c497c71a542624be1859a13125efc4c50c2a20ea5eec25109892f6e26287b310752f662628acd10752f5e262874110752f5626289e110752f4e262865310752f46262829110752f3e26287f310752f360f3815512792f2e0f3899d12792f260f3860712792f1e0f3823f12792f16262869900012f0e26282d100012f0657a82e2977f24f41d381e6977b24f448681e6977724f42c081e6977324f40e181e6976f06641714bb593ae0b8a5d9c64705c52ec614282e2975f11941714bad94920b8a5d5c6c105c52ea618182e2974f218c1714ba585c601ec3534ba385c628cc3534ba18d560b8a5cfc2e305ce1a9a5cec2e310821a9a5cdc2e30b5a1a9a5ccc2e303de1a9a5cbc2e301d21a9a5cac49705c52e4e2c6893c9723036449e4b8f8dfe24f25c6cabf12792e2e49e846b01e52e2649e809f01e52e1e49e8a4b01e52e1649e830701e52e0e49e886701e52e0649e84e101e52dfe49e811501e52df649e896501e52dee49e85cb01e52de649e820d01e52dde49e83ef01e52dd649e802501e52dce49e8ae701e52dc649e875701e52dbe49e839701e52db649e890101e52dae49e857701e52da649e852b00012d9e49e89ad00012d9649e861300012d8e17183650d4d2d860bf82e296bf27041714b5d84e20b8a5adc44b05c52d6600086af12792d5e230800096ab025c0004b53948600025a8c6bd00012d3e00e8000969b1d4c0004b4b871e00025a4c8fb00012d1e00084f9078d2d16000812f078d2d0e000897d078d2d0600085e7078d2cfe0008401078d2cf6000803b078d2cee0008a9b078d2ce60008719078d2cde0008359078d2cd600088c7078d2cce0008539078d2cc60008171078d2cbe00089b7078d2cb60008627078d2cae0008263078d2ca600087c5078d2c9e000843d078d2c960008077078d2c8e0008a2f078d) (q (ReplayFast.packedGroup 6 0xc6c1ff8d569d5312241938d5106360ffa753ce9d100d36e611680bf120e25ac3f88ac91512164c6dc8987179e2f646b683b5096210b432884e70eba202c09f82eb1d4b33646708d7e9b7308b405f890712d61fc45648a890b2633746738db919ba33545e98d7e9b730bac09f880b0eba139c328842d09620ed46dc84d89d470a7c18d83ff093e10743008a7b130e2c0468d8ea189ee19842444e9f845a02fc483896b0fe22b2454485930c8236bc26c83b5096210b432884e70eba202c09f82eb17a635d274ecadd0ea135466a881aa9aa7354c0584e9b9222363a6c4c0c71b1136364c88d8c9d331d0c4f14d638526358a74bc0a914b13a5636883109d2721dc2744e91823e25b2747c5d904313a361fb802e9d172bcc3b14e89874a242a743c57f03813a164ff86709d070ab44074e818922030a73fca6f0dc939f619688989cf7141c0a14e79881e012a73bcaa90e4d39d61b488d29ce715140c04e71938618da737c2750fa939b6227808a9cd703fc4a74e698b720802733c3dd0021399658287709cc70ebc48b4e61941e1a1a72fc2bf104939760e68d669cb7281c6b34e598cfa359a72bc2b51acd395640c8d669ca71d0c3174e518e8609a2727c743088d39366b384710d4d392e6b380a70d4d33066608d669c9317546b34e47842a359a722c3f51acd390e0158d669c832bbc6b34e3f8ebe359a71ec3a31acd38ee4848d669c7315f46b34e37837a359a71ac2f31acd38ce6b3884f1ac938c66b3894b1ac938be6b385b71ac938b66b381ff1ac938ae6b383db1ac938a66b3800f1ac9389e6b38b031ac938966b3876f1ac9388e6b383ad1ac938866b387fd0d4d387e6b3847f0d4d38763a180829c3728d46b34e198d5a359a70bc2ef1acd38563a18af69c271d0c28e83c69c231e4c6b24e0f882e3592706c0531ac9382e5578d649c131cb46b24e0786de3592702cd6500620b8a5e0cbc11ac9380e6b2876505c538063738d649bff226c6b24dfd8a1235926fdc1451ac937e64c68d649bef17dc6b24df5845e35926f9c4111ac937c66b387731ac937be6b383b11ac937b648c8d649bd735942c48d669bd335943448d669bcf35944138d669bcb359c2538d649bc7359406a8d669bc335945408d669bbf359437c8d669bbb359419e8d669bb7359455c8d669bb3359415982e29baf359440a82e2972b2e546b24dd59aca0b2c6b34dd3896635926e8c0e11ac9373e3848d649b9b0d246b24dcb917235926e4cbd51ad5371e371857b0ba61fc4146896b02f6241c4d0848f00fd35e64c4889110160bac3ae8bd309ce35e421686509b8b354456e829f0ea206ac6028c0d1ab1370e6b383f5125e1b2c6e0c00d1b7f0f042af4d559aaa354456e80390bca0c6c193829f03561d446ad4dbb9b1e36242c2891114e6031c2fd8aad1ac136f66aa8ceb19ce338466c8dbd0e0e164c6d78ceb19c23364300849f1b76354456e8d5519d6338414f81ab1b521d441b08d5b09620c9c1da85e509b20ae40a78db89b770c6c01c83ff05720c9c0a78dba9b7b261c5e78bd7182e1024113832706c2179425882b9076a265c46e86ba9b772f446bfc4091afe089a6dcc555044d36be4ac8ce11b5d36de156880f198a33244b04db59aa22b740d5831b07fe127c3008db30b2622dc5448a1706c236d46928799100e29ec3a88b010cc213da6dac20919c609fc1134db399c636c64ac8daf93a6089a6d6cb2b16662ce459e87b49b572fd40ed89289b53354456e8c0f180e0a7c0d587511ab12dce6c48b7f16f62dcc6d48b7b16e636741678c5518b2369c34b4da99516315c62f82cf0d2e1d9c0634da79b2a1d9c13c8da594e6368e2fd8aac9b4319dc0198d909b3f2d5412d4d9d9b120ea406388130ece17ec34b8aad18c2366e13c8d949b331904300849f17a200e41ff82b9064e053c66f8555044d365e507868705a9365651e8d9516462c944d7852f011e13426cacd4b12a6040c42b808f135e2cb42974d699aa22b7414f81ab0ea2357a6c9cd8f1b12364c2c28a730bf624440638d61155a09e40478d690a5e2dac62c82ce9ad31bac2c28a730bf6031c4888d689b2736246c789110b0a031c5b78b771b230b3c62a86969b1f1bac6c4c2311b1b235c13c8a3d1b1636345928b2d1b1136366c682f90fb6235c1b682791516023c618852e9b1b040c26889531a962c8c4d78c29185614bc54586b506da1f6a6c5cb27165e36265678d879a9626bc6c2c85712a5360e18d83ff093d36066aa822d017e241c4b587f115922a242c98d79085a1944273875d101604fc1758ce119d6089c19385e5057233640a784091aff155442e4d799aa22b746aa8d7909620c6c1da829f035635b43a8814f1abe0ae42f283269afb09544244d7b96562ccc59f87b503b135e638385931aea00e415c814f0c0235b424f83b507fe12c46bbc3271a520d826bac9590c82274c42e8d6a9ae71a5c5b582ce9ae32cac5998acf1a9626bc035895310ae35be229852e9adb064c26c86bb0aaa35ae2048cd3044d35a634b8d6118c22ab42978279011d359e51c8d629acb1ac46b1c7f508e535866b08b6b16ea0b3c62b8a8a9ac31a5c62a8c5f059e2db45454d5f9a3234846aec4891802201a6adcc03181635662448d17100d355e6ab8ce51a32261c60284889aaf0c9c5eb8c03130e346c2444d5594ca) (ReplayFast.packedGroup 6 0x198447c8d5a9e8713dc7a0c4810cc223e46ac4f359cf21ea270acc431c293a8e75183271a3237243008f3509113cfe40e888c9e7b0c4c3b34e519a5239441934f3b8ac2139a789c75d1e253ce61608a849e6f3a743008f358cc2127c27b876a9e671e643f24f31893e1802797c4b11e313cb672689809adf387c6b74f2b87d20c12794c1691e4f01bc32b4f2582d23c8e03789e69acb39b46b24d6795122b226b2c4510fae35940ab8d669e432c2c78fc2fd1ad3064c755ceab0572355601c8d551ad20c6a78ec651027e139c78dc75d10153c663ae842d1e2f19442734f159b6224940224f13855201fa6a9c3ff1aa602e2788ca1311413c3e2c587389e1b2a84719871e9e1720c445f4f09897205a40374f0787d20652728cd1d1a5a12246c1c9871aa2360c3004dab8216285a77bcdbf04ad3be63fb80e70c3e2b52782c85d0b253aae11c814f1d56127a76ec19507d20ee277ecd0307c5364e74884d49b7702141eb869f152209643a584790bba36ec6c98b29166213446c3cacf135d37266728d77130d3b9e4b589069deb2de434b8ef50c6a13341df8831117e10dc0d18c19182a30446048b8517022dc462e8c6d199e34746928d291a5a0b3c2978489100e0c9c4c38d890cee1ad474e8ee70ece0524330842d082613dc32889c91602139c6b8845314f61d743cc87e512b237246178c3b1da209e455685fb102600cc52f8d869b930bac6e48033102617ec6c68aad04f218ec6ca8c2d159e2ca40ec83130cae15a40378169097216744a487d3137e17bc05f82a9120e2bb44b587f113ba2b2445b8a17124a0824085809504fe015c19a80cd075625ec44087ff11f214dc26181e51dfa334c1134f038b1607a277ec409044e3bf47818bab10a6262c6b14f03959e2d6c6eb8bbf17722e845fa87cc9dfb2b3c3858efd159e3c0c76e8f0510f20bd44c58d629e0b3c145678adb196a375c5df8bb91df23bdc5d38dd7177e2ee45a48ba09def0eec70f89391dee1e2c5908a8309521c84112800d161a264c6d58bad16922e826d5ccb51ce233046eb888d095a36ac5af87cc9b571f3477d8e7d097620cc03f8045019e20b46d58be308b2394428c888b02f602e472c8e1902b223326d5cdab056e3824349837b01713c1617a898b1ac53c0e429898b1ac53bf64248dd7177e2ee477c8efd17422d7c3e64f018782264a77fc51102953bf65d488531316358a77dc0551946077a77ccbf50f993bde7468dd703720a944fe807f111a02e43bf8bef1c1224a2779ce1f03c537263f28c11170a21ec52f865700de05a425c859d12921f4c2f780bf120e25ac3f88ac9116e36d450b81d90412042c13f8dc89b0f07645948b311b0d3bd65c28b7d1de23a7c1b08ef5045a02fc483896b0fe22b2445b8a1718322e147788e9f06c234b44c38c151a520c9c6048d1d0912304469288071d3a198427b8b0114f61e64104827f1dce10b432884e70eba202c09f8b7118ba0b3c33b81491702104c4e48d711de60baa77acc6915153bce67082269de33bb424f82390c0236e2776cc15182230243b584f71dda30646088c091de23a8a776c3271a3234847764ef19d3a0ffc403831b1a2e35442444da1892a2de45b88af91b413bbe68f8d271ddb12244038e9d0cc13bae4a4859d097205a403786570626369e5be8b7916e2369a774cc1b08853b9e383859312b21f943cc8a7b160213dc77388071d3a3a8c33086410912136468e83b509620d82773cd171a4a12241b08d5109620c6c1da83ff09b2127c30086409dcb13343c281f49b4f36741678c5518ae316434b8da7151536766c48d9d0ece2a2c62f86969dc7363c5454ec59ce2330458a83d515060b042f480091d893b86614852e9dbf17ec40982ce9d733ae45904edd9c7e39041dd8a7d10593b6e76689929db33a444ea868f156135be72289389b172cd46b78d8a9ac30ea439584130bf629cc40987671ac13b2e7388cab029a3b2a76bc65f12713b5617a8ed39316358a768cc2f186a3652767ca1303f53b361e08b209d9706844934ec9840e255c54187b90ac93b1e1f4847a9d8b249c2b88ca49d87284c1e74ec18b1616d275fc8531ac53af644182249d771c0475cc3c100193ade1ea851100113ad65908eb387822c32758caad151536965b58b6d0d2e2a2c3b38da49d5f29cc2fd4bd982460ea46c488130b0a1d9c2fd84ef0d2e07645ba8c2d151636546c7caad04f136ee2ee8dbb12e607246c74dbb9b76076413c8dc5985a30cc6ca4d779aee371441d8249098937166e285a70a42079a6e2c4c50d8e079a6bbcd771b8a131418581e69b8b169c45881e69aef20ec30684c49b7336e46bb8eab093e08e46dc8dc51d3a08b405f890712d61fc456488b7142e2f644c38cd519ba339c6968361180e3a8c6d885930e0e10b432884e70eba202c09f82eb17a6355a6bbcd7719ca34b41938c1306c135de4c38bd7182e35da5ecc22d017e241c4b587f1159222dc50b8bcf17b2301460b83611a3a122433084f7160229ec20e8d750b261c1c216865109ce1d74405813f05d63ab666c8ce11aaf102411389d3021537166e28d231a5a201c60783609b8b261c6068c17100e34941b04eab9d561dac27b8bd7181a371418d83ff1aae0c9c3308d211d4d3aae4c38ce51a36348c7558e9d100e30046058ea89d571dac27b829f0cc2))) (q (q (ReplayFast.packedGroup 6 0x36266c482ce9af30d84790824d033e0c34014866f1af222444c38ce705d52f66732828a9b4b380c0908ba904a931b609183a9092a05246368da5185a2b3c59481d918da31a46328c5d09de2f6474d8d729b4b36946cd4ef598ca2de477a8db384361a5a7f8c99914fa1ed27dccfb908ad3e2661d8dad05d63e2409f8c07181e202c7f88db31abe35fa7f8cff10eb93d0661681fd1446369c0738f4102453cbe797880aa00b3c440fd5003970e0912695cc05180630046954d618fde38ac5284d9d8752367424a852f0292114c6b089c8a003399c0284daf931236bc4058bd30eba35d47f84fff979a2f1c5f985970a9d3ac6556863a9b3b2c9459a8b4316de2ddc5678d911b2a36742fd827918ae3ac26cecb6f16ee36741674ffd94ce1f2c5d04ffb9cda18e27f9cff3139135f64ca88d108dd3f9e5bc8fe69e5325242ce8da109723ca443d4db5987636b41758c2d16f22df45dc8bbb1b6a369c56481230fe21fdc4b58ad5120e187c05f80e70bde288c3e981fd1fce09bc1dd88491bf635f27fcc7f112d53dae5ca825a9ddb30ec6d682eb185a2e146d38eed06c2048c7b587f7142e2b541a3861f0e76039c0528a230ba607f42bd84490dc610327fbc23b066e1ed26a9cd53064d3b9e05f87f11dcd3fd67358d6e9fe7104c5454daf8c8213641da80df049a067c18680290cde2624448880b05d61d746d78ff189ce164c328870708593fbe6ec81e5169a24a27f6c10309a2254c4d78b231a953fae74a88df09ea3f5a6afcbd1179e3e7e7518db19b063a9a7c4cc3b19c636b47c482eb076a04fc405875d09ce194421687070962164c1b08db11f3e34b26adcd5b1abd3fa62f7826e9e83187c56a87f69b5313dc5e38bcb180e303c6d48f410db60b8405c8e0b03d53c2678486569fcf30dc5458c33185a365413c8aad0bf625242ce84b902d201bc4f38b71024636427a2c489100e23e47a24d91875229cc40987671b213f962c28e9b1b1236427f1ccc11ce2249a6abcce119b22f546ab4da3987230d461789491dd616740ec84b916522cc459b8b3b02d2352c4d7852f151601bc4a9865710ae21ec22989c9082636840a44d59998239c40a68a189aa33044604829f1aa23a746ac4eed8c023bb424f4db599d230644c38ced182a0c9c6088c09170a36d42448d171a3a0d844038a891d3a164c7518db29b4b31b46348c6518ba0ea46b08da513920b3c6c588131b462a2a7f0c0731bce23d26aecd251a3a0a7c6a88e9d1ab93f7e78387829fbb14441ea4fdb9cc23234645869d1fb33ae449c4d298bea34a27ebc4c11c5a28a27eace6b06663f427e9ce711c0625546fe86189fa3387c49c8eb91b2d3f3e7e18ebb1b2d3b3e1e78ecf1b2d3b4e4298ed29ad72f3c6b54f5b8a6e3d6a7e6c9bf10913f2e14f86da9f9306e447b8a2a9f8f13647b78cdd044d3f16660869302c6249a7e1ccc3198a091a7e0c341162633ba7dfce63111d3ef60d18a5e9af30d84790824d033e0c34014866f1af13c667388cc1124e0ff42ca4ea5878224da6bcc8911af23a941754d7986c23c84126819f061a00a433789891af2202c6de8f189b07345c6908d230912360c1934fbb885e3ee63ef834e9e033c0449b4fb787d20dca7dacf3911d13ece65481a11f153ec67388cc10ac6026c162859515623ebe77f80089f5b13bc74d86969f570a2c7d4cdbf161936665e88eaa9eb336647ac4dc99b9230047514fa3995e317c63081a11f160ee45868341095222b45908e130cbe35ba694c2f51ac53dde0dc8f769a5b34b44c38d290c023e8c24f4f2589723c941dd4f8d9cda3e327d3c3e901813e8e6928fa29f4b38644d086ca9f473cdc6008c031f43201c1938e9d1ca30ffc14f831a9e6f3cdc7284f9f979e35fa7cec4f70902198447c8d5c9d5b339c4c38ceb19c208243b5849f0c023ab27cdc99511562942756cead064e2c041138a7b1f231e6413f4d2b9a4e3e446954f998fe2046a7cbcd750b253e5616286429f2725642c94eef9dde13da75fc5f51d7d3e4618d88071d3a0a7a7bccd1f1ef234aa7c5ccc11f153e3e6818d070c853e3646888949f1739c42ff89269ee7330c66287a29edb01c47b64dc99abe127c20e860114f637244c38f73064d3e2667184d91ede089a7c3ce8116393e1658080cc9f07162c0f84f6d994e387c34785cf1eda01527c0cdaf0b253dfe74987fa9efb1944439826a9e633cc44c34f7b817212246a886da9ef312246a8831a9eef0c8c02f4f759b66164a7b9cb011a463dc627b88071adb23e42404d5f8ade0a7c18d876b07fe13dc19384810cc223e46af4f5989b235a4320840919aa335c7ac4f4d9d023d3278fcf1f003535566aa86809d573aac6b64f219e420b226b4cd690d753dbe75585549b733aac6dc4f6d9db60b7a7b5ccdb19c6355a7a0c56f1e813d467a8897a9d5b2f447564ea59d562f447524f6994f62c041934f559eaa2b027b3c2eb1ecb17bc3e94d2b9a5634bc7ac4f63878217b27b0ce45141232bc36589391ebf23a47aec51100053d6e5f38bed17413d6619389871eaf0ffc7984f5589563c0c5154f1d885a3c726bfceab19b6338c6bf4f53920e123a7a8c8071e9f23e43ff4f4d97f22ff40024f4b81b63d260b383c89e8f0f043804f3798162f5c68e8d251a5a12244038f37130d3d163ff8a7b12f624526adc56f0902) (ReplayFast.packedGroup 6 0x3a2c3a3505f9d1623ba82ece6508dd416e73280a2a0b33a2c2b250579d162b4282ace830b8d414e7418110a0a339dc212504f9cee091a826ce7700bd412e73286ca96832d0426750499d2a2b62823cc9101a141167368182a0873a5c23450419d2a1a9281fce9501dd40f67338afea0773a1434550399d162bc281bce65064140d67458216a0673a2c2eb50319d2a1d32817cdf1122540b673d8498a0573a4408350299d2216f2813ce97133d40967458760a0473a2c01650219cfa0b6280fce7d0b3d407673b864aa0373a4442d501997be24a280bce6113bd40565c4891ca02739f449950119cf6205a807ce210101352e73b87a2966f3a4402a4bdb9cc2077a6c0cc1d15c536867018da09af7332c74389c69ad7311472f88f09f6f2e242a18e4108ee06842ff8fb311b63edc1dc4ead99823ab25e0cccd1d1220426d2ce711b49356665a8d58a0072f048014da99d0236a27b5ce6b1ed53e2e7208f8a9ee739dc7b94fc39cee3f0a7e2ce711f8935be7358d6e9e1b3a047864fd79d2a3f5a702ce651ac138766268e1c9dd338147744fe19d2a3f827b2ce81127e37ac2d44ecb99823b2a7faccb11fe92dce7208fb29e6f3bac1294f799a563de27f9cff3086136e66dc8f370b4e10a40794f379e6e079c14385a69e6f24f457480f29b7336e479b893d0eb603ca79bc1e70c92169a6dcc5a70f4e03ca6baccc11c823ab2778ce9106e13a7e73d8a6d137a087433d4fe582f627744b54d9d8a2219626a7ce650d3a00341ea83c10a22157c30d8a51190a23ba6d0ce7100da0a5430c4d4d9d1a21c277ace191de93bae7758d4d1b42353c00081b7078d368641d8061078d3bae6a78eeb10762b0c1e34eeb9a9a00042bc83c69b2321ec6c585fb18761a5c6c88033062612547754da790f630ec6178da71b420c4c775500d9cda22526aece6d0a09366665c8e6108b60bfc34e4ed79c3e39ac76b4eb39d6624da7f6c3c110193f4e4b78ba91fa5361e2a0896b0f5e1fc2596ce7b02493b8635a82f909a23b845968b251b0d3b867708fec9f7b20c445f84371f793c861268f2101be0ed46cc831b1aba136480686409e833d046ce81fd1446039c30f8ad50fee13bc7f24d9d83fa288c073861f15aa1fdc0918d9d03b131a66348ef11d3d35466348d51063636646bcc3b5096131a66ab8c69170a0d8278ecc691aaf1b5c0d18437117e20c41df84cd0c6a355c78e8d791aea36e460c8c091e6d35d65ea8d749e3b164c3838f1c9aaf35e459f82eb1af236e46ae831b0dae068c21b88bf10620efc2668635045a02fc483896b0fe22b2445b8d57142d2cee59d8cdd06ea2dcc22f822696770dd459d80951eca16fc5b9845f1ad52cee59d8731130d2cee5208b729b732e141b08d79170a1b5c0d18437117e20c41df84cd0c6a36e459d80ad1af62f545ed8d809af32cec05686d7034610dc45f8831077e133431a8f8903b136be39d8f2f814a3aae2e98dbb8af63ca63718b33966611247a08f28967723cc3de871105ae2c5c178817d167636ec75583b51e5e26226ddcdbb1b5e305c4c4880b0eba139c328842d0e0e164c60c8d78967736ec6d7900d982e0d826ddcdaf183234b25b9c3e51ecb1a447b281610e7602942e9857b0dc63ca46168b33089207f451180e70c3e2b543fb812316e53d960b0873b014a174c2bd86e3166611240fe8a2301ce187c56a87f718da0d840b0873b014a174c2bd86e300921f4c7b28dbb065606ec1088a530a520e0a6ddcaa71b753ca67948b33089207f451180e70c3e2b543fb84ef1fc93ca602487d31e523bae0a48b3103b12cce02487d3081a3d9259ccb390fa617bc61c8b3305d52ce659c8c2b1dd52ce659c8c3703b13d967b28d7b16562b3c7754f659b460baa6adc76b1ab613da7f2cb7916e23f925a1cb431eca40325a1cc3516860baa806d00d18523baa806cc33201a0762598cb311392104c59d4b319662114c59b900d0a5d3676598900d1b39363e59d8b311b1e28f2598cb3116523612598cb311652361a6c2cd851a952cee59d8b39151540365988b2900d52ce65988b29166e10c259ecb3d16672cac5998b3908612d0e5958b3300d53aae5e98eaaa017402c6c78b43164a4022805cb351fe62a2a804cacf1b2935c66748c19130d368e61d8da29fe73fcc6b880f313b60f1a6b8cd71127a240c0794d71800227ec1e34ff39fe635c4000866b078d35c649e839b01e53fce079819b078d2cf659c8b3d1fe635c26bdcb39167a35ea7abce9505b9362e7688279187230d43958aad1392362c5454d5799ce30644c38ceb17b6355c7ab83269d3b3a345274ead9ce21a4a803cc3b1b461f4c02486e30af6174c052873b18ba2e141b08347142e401c60c8ead09ee3a743308c090911401e60888069aff39ec2ef4ef59d02332466181591cb223327accc4b18ba316462b8e1f1cc232ec7e38f5909062b7c4978783162a0d0454188ad0c5217a47098ca519ce33ac69a8d309eb33f6426d88531316358a7e3c8790cbe3f626ccc4d91ad236647e38f6f1ad63d644c34c6998d22df477a8a8a9fb339ac70f8e611fb224ba7f3cc2d1866365413c8c3715162ab46468f291fce14341dd8d6f1059304e65c8e61001a264c34e82ff00a9305e60b8c13181e301c7cf4d9b9bae2b2c53387cb17722efc5d04d739cda271274dce970fd5)) (q (ReplayFast.packedGroup 6 0x342c6568ed8a0f33404288834320f140be68783c115fa40ba8dbcd150b62283482351b59a2a0fa42519046a367343c4418769205d46c668088830a4a41e28d7cd15110620848235065970e220c4ab9064a03337640f99018a35b37640f290189e5b306c18e8f2ca357306c0598f2ca353306c36e8f2ca34f343c10f902ea34b34040ae9078a34734044599078a34334043819078a33f34543419046a33b2e1c26b90649ac308dc73285431ac13fae24588e11fd53ffe3fc8b5f1ffd3f2670f8e6b1f91466e6278e6306513efe6278fbea333313c731813ca32f3444749865ca32b3444749829a9eff34447bf51939cea331415151919cea33140da518f998a39d44fc518d9cea33144014d9f972a39ac6cf518b9d1233340624f35979a3cd28c4ce6316ce21128c3ce031ce21eda8c2ce031ce201b28c1ce031ce210ca8c0ce031ce209528bfce031ce218628becd111d2627b2667cc4f1cc6140a73fce7f199e16ba8bdccc51cea19a28bcce71198216528bbce71198228628bace6f1976093a77ece8f1df945ce7448ccd0ce545c67448ccd055d45be7448ccd092545b672f8c450acd45ae70f8e6b12713bce7358ef2a2d339ac70f82dea2cf39ac70f82dea2cb39ac70f85a4a2c73a1c6658276a2c33a1c665818496d3332c74387d89cf3331c73c8cd105852f165e28e7f16d22a5a70acb630a22176c70a515f80d614bc4d7872b1fdd38766ea88830fa238728aecb6311060fec70a4d719baa18cc70e4e539ce6330c7294e4f9ce6330c7274eed9b723bb46b84d85959e26bc51e8d84a01f2f7c2888631201d42465ef88830f9e403a791cb0f077642447914f27961e42447934f0b87763c2c21b85689e7b076479e86969f5b3eb40ec4fbd9f7a07628adc1d906260ea28acc1d909de16128abc1f5129224c28aac2cf105a19dc2864d8d859e20b44098d8c96770b3c33b81489e9f0c9c24480b9100e3d3c59d812d0b0d2cee4528b3a9f0b0c9c7c2888ca2a70c9c4468b3b07561bc2728ce51064d454619383ab066935a6204804510ba24926bcc40906c235a46bc4fe9881201146b4877a9e0b3c142044dab9b561022797c3610a823cbc54480669e3f0d840228f1f09613c861b084d91af1359e6b383609b5f36bc1a383609d573aac146817a9e7705ec7908f3a9f3309ac7cc8dba9e830bac4248fe91e813c6e1758f1b027d453e34b81230ecd355e01986969b67355c6d9514d891202e433088809ea33d442444d6d8172201c6b688809f973f2c05c514b8f5e15028a4c7cd00fe2ccc576848ea28f1f3457680be9e533ca41d087cc9ea701fc7a98b329f23261c7c882269aab261c4468d550c013cce7998986a28b261c02b8094a287274c1134f6f9ede089a8a0c04509b21dea89fc04512b224925d0c7df0c562e8289ec6230d4536060b3810f1b0134c60b388cb1a6133be0b385b319dd44ee0b386f6a273059c58f51378a2207e46774ca58a2204c46524b418a2228ec5a04e138a2220a470951358a220422899c5110c9944c62888b18a25f14441f8512d8a22010a895c51106ed44a628887baa24f0f041e98cee9c6b0f040438e34a24b0f043598b40a2470f0406b8e12a2430f041c4511f87820a2288ec3c11235446e1e082a6a233038c0bb8ba0a22f038c546511581c6227a889ca5713762e82888ca570ab1443e52b870ca21b16c41398e34a0db16c43cb906c98e316c42c88c70a21716c40e88e12a21316c430e510787d2007c6c0510587d218a4698510387d2140409d510187d20dcc83650ff87d220ac63850fd87d221545a050fb87d215b287cc3e9040943de1f481c4a1eb0fa407b50f387d21d62878c3e90a5943be1f4848ca1db0fa45694bdd8dbe22ec5ee50eb8dbe269a874c6df0889439e36f8836a1cb1b7c2a350e38c5a0d345ee4ded8c5a004c6f650e18c5a20f286fc82d05620cba86ec82d092a143286dc82d14e63632770ca8b0e16104c0c34eb195161c2c7588ee0a1b3220c4dc8d30a1af220c0058ceea1ab220c51b8e34a1a7220c2f48ca4a1a3220c1638c70a19f220c37e8e12a19b220c46a50cb9106074a864c8830e413ba63c68ee8a18f12d45ee50c586ae37b2861c537174140564da9014a007189480150c18b8a360285fc4dd1b0142f64af8d80a17705d469850b986ba34c285bc53d1a6142d605d813aa167251467750b1889a38d2857c97f194942b620d906ca1572acc83650a983ae31c2853ca1518e142960468b40a1471a3470950a1922a29ea84fcab50fc942761048a16a137241c05f5099899a0efa84bc9490b39425609183a8a12712540a4509190620d4a706c5491c193fbe4e48e0d88a636127cfcc11183230546048f9e9f5730644764c139d22304a7e7ce771f9d3db67358f6c9d8b32a47624efb8c4232e47308e910d1e02ac77d4f9b9cca3e6a7d9ce651c6638b47d985ff1f552fc65f88bdf09fe38347f74fa59cca3e92740ce810009423e7488ab0a11b3a443ca508b9d221cba844ce910831421e74583869cf739ec18a50859cf613c2841ce7b10f94206730859aa0ff3984510507d9cc21a7283dce61125d41e65d289a8a0ef39f451250759d1a1b22839ce7d00e941c67338414a0df3a14140506d9712236a835ce67006d3a0e7418020a0d339b42f950679d2a15aa832ce4b040d418e74088cca0c3) (ReplayFast.packedGroup 6 0x2de45de8c09182230545c28c691ed2359c31a90991f7a355c86e810d15c202647558f2f23a63c3472c8e4309f604cc2038f6322723cac69c831712f246dc803910d0c8a32747964d399c8634e47ab8d430c8a401a914d1b119c2450c89f4d11a36245f46758c15237e3da28d8cb851b5d45ee6048c11182a30c28dacddb23693dfe8328b1520f53a0e0678f36a2fb427460c8ce119ce3e42823c29d22c934e66648cc520a532866308c5f219d48563208f9317a648528e5ccd31e09489660b8640a44f1bd42e48ee89fd7391c4f791a107863c0c8799103000e3fac8c74dc395f641128c5c56322f13a7662c8c571c2546864f79164a3330fe48c04d798c82305c5e78f6f19a635e2689cc691f9933c66518c991c8a365c0068dbf180e32647228ca31b2e0034766916719e23b04299911f162a433476a8fc71fa20a748f28fdd0f063b4c4ad83e713de17046468d011a26331c61a8ceb233246846788d3d1a6a342c82c833f11563a728d0d1a113a2173c8c58e6116d238640208dc2a317421c666918b1a4e142c87f518ba1ee3b1c87991c12315466661a8c991c8a3b348b38cf1223a36fc87d91991a4a349c68b90ff2342274410785cf244e38141b19224a333331c7638cc5210a33ac6648c35198632647228ecd22ce33c4752911f223a3d1c6df90fb21ee3cac87990ef2332472c678911f21ee328464e8d0118ca318c8828d391a16411c71a839f220245cc02d8abb1d39472e8e58bd923264684107917d1992331c10785cf1d054666763908519e243ec87b8f2b21e643bc7228d011c0a412c8278e33233231946318363220a3dfc69a8d0b1eae3a728ccccf122de46648bd917d041e464c8d84d1399323914766916719e214cc88e8dbf219a43dc7958ec721e643bc6508c9d1a02433c7e08c4918c2344c6878d111a32348468a8e35234238644e8820f0b9e2da48c58e831c0a46648bd916f072642128e0cc6518c64412913d0fb244e38641cf91c12075489e5ec8a6b244b32148ca90bea3831ba488050479bb634541e082bd208d464e68e8d1f214d45ee596917b20a53a0e70c839f20763a0c443908522dd3a0e596917b1d05462e82c908706fa462c8c990849e0340fc7808ef0a1cf425487391d11d5e43748a78a3f2381439e84a9093166245647d690db18aa28fc6c44db191fe082c6d84f539ea63fe478e8d66a0df3e1c740906f097e0de48738bc4a0df3e1c74084bf20dd488e62d8c6324433cf46c44d8fa3a2363c5bc8b7122b23eb462a8d889b8f0cfc8e94dbb9b76174c3f8828d023605ec135895d0a3221442eb4b339b8e2cca90fc72503523914653921d070a35bc71183c31f4e403290ecca70cbe39148b58f5f17b1476e8ad91daa427484c6b7509f970a36bc60a8c111812335468d8d231b563d448a8909ea4373e7c60c8c151f26450c66e921999be462290bcc19182a335466b91899ed23cca6b9cff91f3204dc7a950e9a1d243945de8bbb16f241146b9807d231148567828cd322852fb67f28f5297cf2f9c5f68ffca42743f41e152118f36229c3da520f96e22de460a8b85237e48346d78ced1ed2479a906ceaf212e3c249058c5523da3cf48498b30a41721ec57c8edf16762cc48ad520997e6430a8dfcc11181246fa695cd271a3e34ac8f88f78a40f355c76f52059a4e347c7ce51fda2b636348fe90daa40732ac7238ed6a403424c57c8d5716d62cea8ffcb27165e2b3c8af51fd96d63cf26d7cf1d1b5d47ee4c291aca0f338448d6512990462d8422c51a5a20e10d482f4c7b98f631dc69e8ca1193232446458e43234a3ab43be90cd21aa39648b08e431a7a31ec63b8c9918aa316c7258c5d19da32446458ce9191a323c6168cdb0e6644a47218d3d18ee328c64c8cdb0e663ab40048fdd20f220cc6cb51299d5a3b54004877d1f063bfc894912b20f2436486a82c50ac6190c8b687bf131e422c3e090bea3f32df477051a598b634f46658ced19d2336c1bd86bf220a46927cec56f1f3947de6718cdb23eb2f448f9d1431b5547c67508c0b1d4d47be7b79140a3db425c784887b18aa2de46ab51d1985a402c8e88b27165e457a8f5d13f19c6450a8f4cc1919da33a46c18f310046354a8f3d09d1832338c6748f90a3cb00346df878321de478e70b8c5523c32f648e591d8a3bf37cc8dc83f902ca43948224e7f9a2639fa8e4cbcd178e47248a351dd978e2f2481a87912065476e86d8d8d18aa3cf28ecce172095475e6c591d121ad475679f8c319ca230c47544c07989a313c5ec4c0f981e301c8e9cfcb1ef630c668b8ea6a3a330dc8e851c3a3863cf2758ceb118621c2c3958186986330ac6188d94a3a33b8c6e251cf9c7e45aa8e6cc551aae437470b8bd92096472e5359198a39306345cf89cea38f38fc653829d051e47168b58eb51fc5470e8ad91c198aa3b7a74ccf371d3146fe2b78f429a9f3a2c4ca8d4e9eab39dc70f8f549d932e1c7258ec89c1b01ac29789af15161c2c158889d0f1e38327b0ce6b1c3e3d8274ccacf00d63a626e1ccb11cca370a7edccb11cd63f6a7e8ccb11cd63f428dece911ed93e8e7358e3f1f45358e32f82f51316358a7f7c06b0a5e26bc54584131fdd46ee035852f135e1c2c0278e0c9afb399471d8d7c9fab32c47228fd4a373380c73883f90c313ec67488cad1f613dde73b8f769db3)))) (q (q (q (ReplayFast.packedGroup 6 0x27280acbb3202a2e4a91ec995247936c660c8d2d1b7a10b478b8ceb19ce3cc47288bb31a222a646fe82bb103e36848c28f131e163a9c6d88d831aaa008c65985cf1aa6391c92a523d983234b46de842d1e2e355c91e922ca4df3bac61d92491f7948be84d923b9ace3fe27bccb7118ee400c60a8f79045a18d47cf8f811dd630ec84c8fbd246a48dc6d18fcd19d646c48be8f691b163b7c933923b24513c9e6948f2716ba46da6f2c6030de63cda91dceeb187608b431a90991f7a2be45c28f1d1d0a362c6048c1120c631fc63e8c810bfe4554570809924763cbc8e98db71c861fa43618f831bc948d657c8b7116753de684d8ff924c2426c6888da31a263de45b89003246e3bac61d8c1918ee30547c092491f7a2be46968ce71e62426c6c58ceb1dbe499c91892351dd630ec9248fbd183234b46de842d245e355a933cd8b187230bc4518a091aae2e6c5ba8b77221b229c88652358bfe48d48aa8e430132354a91aceeb187649247de8af91b7a10b47fc8e851b1633246618c7f18fa32042ff9155021a2b847f2914b1b6e1fa43618f831d7a3c346f2cde51a6e45e46548ed49bcb43348b14dcb8d1e42127bcceeb1876306463b8c151f023de49248fbd15f234b46de842d19ce3cc47fc8e8519d63324661909316762dac6ab8c7f18fa32042ff88a321be48c46e5810d15c202646f28fe52296354c6948db71c86396465492350fd21b0c7c18ebd21b245e469b8f0ca4a715d41f6896323a549566628cc31e964142936c7a52055332e68e8d251f3949967228e8509f63c3c82d50039f3e400a5b0c68516c1400e63b8eeb1b1630ec8018f8118ee3bac6c58c3b24ca332c9369265199631dc6d18eeb1b1630ec63e8237190205349248fbd15f249547c09260a4ab3fe484d822d1f9a49545c291f51f023a146fe810d148a2b8404c922b1ea63cbc6db809d0d86119c79c8ebd2272344467591b122fa3da454c925324ce17241ca91d2a4db2e146b38ff9213608b431a90991f7a418a801d2290a2649247de90629c1f12947078ee89bd7349c68f8deaa4d733ac8d8917d24d63da25b0cdcb16c2400a935d1851b423a9c7288ea104163cfa934cbf71dd13e864cc8a7d1e6d418e5b88b79240d494e9298cc9198639641f990631c56499c8d8917d19d63a5c43283951eae3cfc4bc8fa0a4cf2eec8c35265a4ca08b484d8ff91f0249825cfcd251a3a37ae9138e50a4cb33ac8bd8eeb187618d484c8fbd19d646c48be91f51ed23e0463b8e851b1630e46648c3519863c745c29265029a0adc5cd810d24563c3427d8c71240a3bac61d90991f7a37ac5bc8d56a4cb3bac61d863521323ef467591b122fa47d47b48c771b46362c7e6926518c6347c6939205153249645cf8ceb236245f48fa8f6924b22a6492d8ed2973f355c5cf8edea4cb3bac61d90991f7a2be47c08c771b16499463e8237190248ec92a52659e3a3e045c28d671ff246c48be8c771d0a331461c8cc9186a330c85390ff1e72101c786922b0b863d4c929904f1d1a12ec7698f291e7e2ea44328bf3205224ec6885227a44e3aa2931cd8b1d5e3bac61d925ea4c32e146dc8d66a4bf3cf45b5920aa4bb3dec7e5922798023a9a5cdcaf922aa4374613cb6b1aad37ae6b38ff91b16437476f8dcb1e5237965b08a7f20052e7e5cf9183230e2e645d48de5200629fc75f4b9fa4b22a645cf9259145a2a645b08a7f2006408c6f58de5184e46147538b9b244e3a825cfcebf175204848c28ea71bce379475080d320062e7c774525b975225bc8c152598b920e5492bcea71d4149565b89154a4772e1478e8e851992330c0868ae124563cbc7868db71e56101a63bcda318ba31dc91d83331a263e7c7c0925521363fe45c28d66a4ab08b431a8b7924722ea4769523b98ee368c91d8a7924aa3bac61d92491f7a31545bc8d56a4ab424c91b8d131d0a46c48be8ceb1f3e3e048fa92291ed249545ae924d1b4d495662e8d5ea4772e1463b8c5518ba368c7758c3b1f3e3e046b38ff9213608b431a8fcd21323ef491d92371a72424a929ccc519864142928cbf30f4a364a927c6f30c063fba926cbb31a221f0c54c901716b22d449258bbb2305492e92491b122fa33ac6628cc310ca137c2e4839523a639245c28b7d22f63cdc79f86f3066e3d4c785896920a232cc7a5cf4b22cd357e7948ff9170a359a80aca990f862ecc61c8c2f16ea2ddc8db896f02822d6c8c18fef112e2d4c80a4b93a48a3e045168a991d7e338466c918309d62e4c81186f51abe3dbc78252459f02338466c9244a4934264923cc690c6949162e483951abe3dbc78252439b46344c7698ba918d218d45bc9238a48346dc6ab523f9ace3b9c116523d96ba451a91dcbb316f248e67758c3b21323ef462a8d8b1aae43746fe8bbb1a222a648bf4c9d96ee2dd461c8c2f193a3afc5ae9017114e2d447f7523798723b4461791bb9dc22c9c5978b35237534e65bc8d5698ef31cc63b881b0dde3e7c69c52359952390c4bc86bf1eae3acc8c552339ede3c12918cce123dd48be78b922d16ba451a916cc1919ce3cc46ad87c3236e3b4a69ccf811a7248a2915ceab1a872e146b34c9d96ee2dd461c8c2f236e2d6c886c79b1fdd46de5d58141202d47d68d88ce119b247d269ccc5518b6392c62e8e85236245f47758d8b187633ac61c8cc91986) (ReplayFast.packedGroup 6 0x32c47028dc11b2d491675b9176a47b20cc65c8e610daa353a6d8c2ff20fd34b66a3905ea4f3386c0808ec8993b20cc65c88ab1f9d3c9e65c8dcb24b702ac0d28ec120fd37ae6f58e509ad72fbc09c8d92a4d732a47564deb88c6155c9134f73996e3dca938cb7516ee49c27b9c81f1e1638fc7b95275a4ea412a638d17f1bc6430a73dc563200d44262318557200d499e71f8eac96cb22ac8ec52318b9e22ac92a4d5f96e2357a8eacc1919ce21948ea8d5523e949864328f3e9ef33c746a14d5f9abe49bc6c58f7924c248c46d1814d20c540de2ba83ed24ad49de04d819706f649725b3c4bb196a38fc7b95231a4623b4a8ead1b122fa33ac1ca88650b924752918cd8b24c249bc57c8d5f1dbe2de46ab823722aa37f46888a9917522eec8bf510da2b64372930cf791abe032c6d1833324c23b4a6a1cd431f3149866c5926f18aa2de46ab90dd1bfa344454c8ba9177645fa7bccf9f1f01372e6628cc70156372a6decdbd13d1357e6af8f7918ca49845c28d671ff23ca26afd26f1b16418c62e8f791abe49865b89260a27339640999139207d49867bc926f15f2362c91f923724c231548868d8b24c231546888a991ef23e7c91f923724de2be45d9923113d648a44ca91551bfa2eec8bf52319766362c62a8ceb236245f460a8f691a2228b41708a9904c21f0c7cf924918ca2d7491f923124de2be480b8b5916a22d9c8aa8995245247746b38b7d177649dc6f28f3722fe2ccc5a58b4d1bce40da886cda30bfe45545be8b81221940de28c8f8696cf2ecc6fe900316ce2d9481b52619ef248fc91b926f1b1649844f592671ef248fc91b92610532069c09389eb1cfa49bc57c91b122fa362c61d8ceb198a30e461a8cc3176630547cf8d1124522a648848bb324de362c62e8a7916f2355c91c90dd0c6a08b484d8ff924e6359a884d20b1dbe2e146ab8f5316ea2ddc886922d22aa193c82784ab115e3ce48848ec7232639ec84d822d1e3a18d463890991a4e37ac7858f3f1c8a32cc93552679b46499c4f5881b1f3e48a2933cedf1f3e499c9144e7b8e0e10b46628cc7185e3fe47be8d67199a420c73d87491ad549667228cb31ee5498691f923724de362c930906324de362c3778b7916fa2e046ab910d21b9492e5e48bc7206949867bc923f246e2d7491891b122fa33ac6d18bb324c2492c93791b122fa362c60c8ceb182e47d47b48d11153228b48ee8d6718ba34746928edf24b2355c92d8ed2a4973fe484d822d170a18d47cf91f51ed2369c68887c3202e2d645a8924aa4c348fc91b8bb324de362c9248c151a221f0c7cf922924c23de491f9237176649bc6c58f27170a359c62e8edf173632746ab52619ff2426c116863516f2418c53c9238a497344454c8bb324de362c5bc8b7d1776302460890631bca45fc8c192391ea637fc92586fb23a5368e6d18fcd045a426c9308ff89e4f29e43278f26a47f49bc57c9093167631545bc8d569ef33e7c7c05187a2f23ad48234f738b9e3d2e7a58f72a007405c5ac910d987230bc886523196e248c263bd26f246936f6788908ea46348c49378af9167636f46c58c771b46400c7cf8f8124c1400e7fc909b045a3f340a6906298ef3e7c6c592311a222a649378af918ee400c91481bf230e31dc0df926f15f248c459d8dbd1b163b7c11b8d5724b63b4a8c3d1551bfa2eec8c35003a4de2be49188b3b1b7a362c2899062a46331746d18f9f1f0248c47cf8c5518ee49bc6c59003093a0ccc91481bf1a222a645bc8bbb1aae3de48c35231a46236f40658fcd170a48fa7bccdfd21b948c67758c3b212631549248fbd16f2355a6decd8b18ee400c91b8dbd1dbe368c7cf8f8124623e7c7c0909b24c23fe2918c22d1e3a2e147e68d671ff23ca4937923718ee27ac93392289b7b3e7c62e8da31f0236f47c08c5d21363fe45c28d669b7b08b45c28fcd1ace206c7fc922913d63ca2801d26f15f2400c8498b3b18aa2de46ab5003a4de2be463b8d8b246e2ecc8018d1115323e7c6de8bbb22fe460c6fe81bf22aa26549144dbda4de418c6c55003a46e2ecc8018c5d1b7a10b478b923718ee39f4742909b1ff221bc7898fc301b622bc7888ec7228e069c4f581271efa48c47c08b851acd400e11686351f3e31dc6888a9916f22eec8c19239037e29e49145231983233146738cc7182e35549188ed50d1e3b6473d898f200d31de5b88c77200630549378af91ef233ac8d8917d1ed23a1459d923724f2426c7fc9261249231dc7bc9003182a49bc6758d8b1876482c6888a9915f22cec91b909b1ff22ecc76f8e85183233146738cc31f0234b47988dbd085a3c5c6d89155247a48c492291851bfe37ec6a98f0b202a355c63e8c81229638649328ef4a2973f942e189f31e26452c4b48db71726414293cc22d170a18d484c8f9f24ef3e045d98d8b1876482c6888a9915f246c48be8ceb16fa2e045dd8c09182245ec831917f230637bc6ff8dfb1bfa474c7859155132a48a44328f3f041e32cc6f292551ea549d6719903ea4e72e0c5bf9271914e1e6c79b4f27976649bc57c8b3b1b1630ec9058d1115321f0c76f8b851aae359c5ba8b77193a34746928de522aa3d4c9168f0b1e4e3914653926aa45b2ddc5ba8c39185e08ec19b8feea4d733ac8d8917d1ed249542e7896924d637fc92e4c17982e34b46b34b939e72)) (q (ReplayFast.packedGroup 6 0x2f6292cd26f15f22cec6c58c3b24164a3c5ae901720062d6444985f11bca45546a18f3717060cdc03892591e1537566c5929324de418a6d4cd111b5239f467591b122fa3da46ea8bf3034e369c7cf922916e23c24949926f15f22cec91b8c69252649bc8318d8aa47b3e848aa52319abe3b54655907ca02b3e847854c69a51e368c5da8a991c062eec5df8c6922fe18d46f1901516c6430a6eaced31b5233ac8d8917d1baa3e7c8bd92291e7e2dc49184dd5a526362c61d8b71241548c673e929324de2be459d9231246e37546318c65251e368c5d48a991abe3b5436a923d249232e49378af91b1633ac6738def1bf637f4785915519e241f452389d520b948f65dd917e9bab4a4c93790631b1533c665c8ed519e2490c6ea916aa4634a4c9478da317522a6414c8b83249248c45dd917ea4733cdc6eb90c2a46349bc57c8d8b1bde37ec6fe8f0b22aa32cc9184da99a2236a47695015a51e369c6d18bb52526357c9378af91b1640545dd9155239337f48bf4da99b5247245b88ceb236245f47b48f9f251e48e46328da3176a24ec9498c77247a48dc5e48a9917e649bc57c8d8b20463a5c105811311fe474c60791551bfa2eec8bf51c99f3e48a2808cd9f24e713fc8f95015a4922ed45dd8c091822460c8bf81131be637ec8e98ee51e160cfc80a4c0f9daa1b54655833f1c92353a91ed28f1b462ed45f98b5d18e148e6949926f20c6362a6d4cd111b523b4a6deca4713aa3e726d4cda919d646c48be8f691b7a3e7c914917b1e7e2dc46c59293251e368c5d48a9924de2be491c8ed517522eec91e8e97230548f65dd8c09182245fc6f78dff1b8e48f291cd1551bfa2eec8bf4dbda51e368c9498da918ee48dc7cf92291daa2ea46328a990f8646c48be8ceb16ba405c4fa91831d2e36f48bd8f3e96ff1c1c2168f1716fe426a5c9ccc519862e4a6d4d29324de418c6c54e1b9c8a48c26eac95b0b82423c802907ca48732b47818ecd066200346098d99211d4a4e94992429e8715bc10588ff1e85490e9478c5d24773ca45c2923aa5274a3c6d192931a223b4c5d48e9715322eec8c15293a5263e7c8fa5293a51e368c9219292a52321945da8a991776460a5c9c8ab209d490e5da8ceb236245f47b4928f170e48fc62e8d5f183233146738cc71daa490c91b8c4b19562e4c73e865b12ee1fe49488d4317063cc4055922920fe1e0c58a8ec11d8e14cc8428921200e0bdc83290591baa386c70b8e850a3648ac6d48d671ff2426c116863516f248e25c9cbf3172621946074b939a222ed45c9893b1daa4a3c5c3923f248648dc6558ed3176a33ac8d8917d1ed2317460c8ce724e633ac8bd52739e6248a45e4927297272de491c8c690c69303e68890239daa3b4c5da8a991276460c0d8902a979346c46708cd904ba03ac6a18b8316f71e9493ecd6b23e52f367af8d6ea4872ed45f98b5d034e3444638ced51da6380c3e18a99202e27d44428c70a52746c48be92931e7e30646738f3118ba4a3c6d18d5f1da63b549218c4b179a39f47938d430bc208749148b83193a49f25e6d2431da646c48be92931e7e30646738f3119d63da49478da3179a2dec67591b122fa3da45e48d1096f72ea45bc923918d218d25e6d229179a344293ecba916f248e4634863497072e147a94bc998963b546568c5518ba4a3c383842d1e2e357c9378a2d179220e42618ed318ba4a3c383842d1e2e188425d8d43170649f25e4d27d0c6a08b484d8ff91ace2f245bd8bc723ba365c8118d571d0a2c5426f8fcf1d7a303c5c98f12a4fb2a6470b8e8b18963b546568ed3175249246af8da71e122eec6048c1122fe37bc6ff8df31bf6474c7728f0b053a083c6b78fd90f163c0c17f8ebd219a4194198927d21112f369478c5d1abe3b5462588331e4e350c7698ba918aa49bc6c58a9910722f3476a8833195a49ca5e6cb792472355c31a90dd045a37f484d917f1ff206c44fa8d6717922f348084b838c6a08b484d8f1316ff3fe46b38bc916fe2e0c5e691c91d3e165c79b52739c2e2a646258ed31752357c5dd8c091822365c8bf800d1bde37fc6df91d3067e412a921d1b122fa4a4c79f8c1919ce3cc49478b87247e368c91b924313d60a649148d11251e2e1c91f92371da62ea462a8c5d24de362c9398a9918aa2e1c5bc8d91170a3b546568ed3175249249478f53177645fc6f78dfb249549ce5bc92391aae18d486e822d21363fe49398d66a4874a3c5c3923f246e2d748d8917d25263cfc60c8ce71e6233ac7b48da32486493462e8dbd1a214936914924d1a21492e9188f0aa49b3b4c5d48ed5251e2e1c62a87c3153228b48db90171b222d644fa924d22fe460c7428dff072a172492591d30df62df46f28f529b7b3b546568ed31752380c9478cc5198e1f0c54c90171cbe27d4442889322fe350c6f187bf0d1e430c8428ba51b794a4e675917aa52333ac8bd527d9dea49f2947cf9f1f01489e72881970136489a946ce2b20c94a2e1478fe2a513394435f8645244d4a1e6c58b711dbd4a160cb809b200d4a0e4288ea69b633bc48458ca31b614a067ee907a9727362c52285c31726437293fd101077149f66859160a4f744f42914b939dea3f926dbc893202d499637a8bf715ca381c774505d9fba42da640cc811ca135f66be905d22970d8c8ca4c8193aa291c913501591a2) (ReplayFast.packedGroup 6 0x32d47b48d8b1da63b1474b9253236e00245868fdd1eba44c46df8f9d1b52390c6258d5f1eca1bec8ec4f659b5232d46af9013015641ea7ced0dd1f3a3c2c5c08fa0a00f3b4c5f98c4b1b5232d46af900700123f746cb5007975a492449d816f1b5232d48d88ce119b246dc74b9007205249cc7855025a4e63c2a91cd247251738dc9454f9d9b5233ac8d8917d1ed245ec79f92531c8649f465a8f9d1b523a2c93e8cb51abe404c055907a9f3b25a48b34ec5975a46c46708cd9205640a43d291431ef236ac21c81391705401e6258da9196a357c70f8e3f1fc63f1426d900720fe34d47624e2b9daa49f47158eeb1876362c757928f24fa2f245bc8f3d24de355c5be8da9250a3a449248c4b18ba28b4170816f196a33ac8d8917d1ed239c46af862109763b4c7bc8b83170a2e046048c111f3a3c2c5d38fa121ba385c6ba877d1d7a4194743923923a63bd491585c3143a40d48128f65129a410c5e2913d13b138ae6af8c4b1dd630ec6c58eaf16f23cf46d49285249205bc65a8ed31c5600247ee8d96a47338044028d9f09423cda7ced28f170649bc5bc8d5716fa36a49428c4b196a357c6c58e3f1d5a00247ee8f5d184e4374741c1511d052f265e48f9ca36f2eb47848da91abe46c46708cd91d5a37bc71f8e37248e3c2c50192731ed53e766c5926f20c549666628cc71d1e1e947bc80ab21092d465d691b119c2336474b873308c6155c814925d130a47ca6b5ced3175a46c46708cd901d609745c18f790f4a35ac8f94b599cb240fa715cf09196a45dc756828f09b6217c6f78e3f248e3c2c5018ba71ed63a34802d07d200a422a5e4d1b122fa33ac7cf917b24522f246d48f9f245249f46258cb51abe20cc8d480091fba365a5e4cf3f1daa4a3c7cf927d1896317449d8da9196a357c7698bad179238ac0048fdd1b2d38ae6d49109189632d46af91771d5a158c26d8e2b200e41fc17b8b58a48f491c7724b59a0ca2c528d4cd5f1b52442476a8ed31066312c65a91771d5a158c26d8e2d200e41fc68582f71fba46a263bc4a10a2a3cda613cff50b8241ea93ed28f247e49f4613923713d648ea91fcb71247d309e613928f2475309e61387c31a21309e6888c2718ca315463b923716ba492467591b122fa3b4c76a8bab16e2405c5ac8b51110a45ec5be8f3724b2375c79f8bf31772430a613cc27251e48ea613cc27246e2d746d48ed31daa3e748db8e97250a34445d58b5d236245f467587c31276405c2b9917b247146de613923716ba46dc3e18d10a36f49246d48ed519523b4c5d58c271abe49bc6c58eaf1dd630ec61791b7202e355c79e8b5916a22df48018f3721ba0cdc8e64f9d984e48dc9378d8b1a221f0c5b891b7240d47367208d751e162c348e3911b1b7e473293ed27d251e3e7462a8c77246e397c91d8da9236245f467581a724e2350a93ecf9f24513e7672f8f9d251e309c91b923b034e36a48d8917d19d649c493e4f9d9f3e48a2938cdeb156e3cfa72fce5f24e234449478c6518aa31dc91b923b16ba3b4c5d58ed5249246c48be8ceb0f8624ec5b890170ae645ec5be925924733cfc5f9902a9cbf397c9478c27246e48ec5ae8ed319d646c48be8f691b5249bc91c910908c6155c7ce87c324824a1a91cd2391a21397e7cf9228a4e33a5c9388c5518ee48dc6a18e5f1a21350e73e8c651b524a3c6af8c19198a339c6638ed5247632a40d081a7024e45dc6a180090caa367484290830d1e051c6aa92289cbf1f0c72f4faf9f5e3bc272fd28f24e2319462a8c77246e3a5c6d48d5f198a331c7698ed524762eac65481a116ba405c8bb8e5f16b2224c7cf8b7d0012350c9148de51b3a051c5c18ad7210549c674b927124fa3e7c91452719d2e48e4688527d984e48dc93e8b711cfa4a3c91d923f246e0a640938b8324e231746a18ed31b523b546548d5f24de362c73d8b792492136c6ab8d9122ee3dcc00490dd1e722e4a938d23f1b523b54654926f15f2362c9318edf2492355c938922ca4fb4a3c91d91b122fa33ac0d3917b1e7d309e9379093184e48fa925cf39001148b68aa922d1c82492a91cc7c3251e48ec76a8ed324de46c48be8d8b19d62dc491f923716ba2eac80b91b71cbe2d6444985f1110a355c76f8c5d1f3e45ec6a19229247224ec3e1928f24763b54769926f236245f46c58ceb19c2336491f923716ba2eac80b91b7112615cc6ab8edf18ba3e7c8bd8d430f7e2b5c79f927d170548e673d8f3f17e62df45dc92389bc3378c6f090c29cf736a46548d5f198a331c3479085034a27a47c18f1122ee3b6473d4da9a51e36a491dcf1d24754a4646891009b5330546888da9251e368c9488ed316e24a3c6d48ceb236245f4949926f15f22cec8bd8f3f1baa31948118e7d13d6178491b8d4314ba3b546e581a51d8248c2811d28f252637545be924918ca49bc57c8b3b1b462ea43e19259246e408c9378af925262cec3e1928f1b462ea467591b122fa3da46d48a991baa31949248d8b1876482c7848b7d24b248dc65c88390986357c31084bb1daa350c5c18b7f045a18d45dd8c091822460c8bf84df1bde37cc6fd8dfd23a63b947859155041e0e1414e88d122ce0f0c7ae8fa711d24172811d24915322eec6c592931876482c9478da31752357c9378af9230645fc74b8def1bf637f47858cf122a941768068c699c46))) (q (q (ReplayFast.packedGroup 6 0x34548584f85a37e356c84e8c19228a305479f8f8519be3e425bfc137052e43f2918d0971e1236245bc8f3ca0473be48a74dd5a12e3c2443d9062a5272de49064ed9994e48b632f8d6e9f5b425c7928fac9ee7341c68090d29b23455c77c8fad96f23eb273dcacf1fdd49065e79042a50f0e147c64d439be646e2938c38b20193e366488c8d1f193e8e6168fa29f77152c530917f1f76405a90bcde5237e2ee45de8b330df6374c90b90c49cbf3e7c5dd920d241e47ac54c854b22fd47365dc8bbd1bae374c8625003994e391470f8bb9177e2df45c08b8916722d0c5e68d9523fe48349078c8f1fce430c3c58f5d174a23a48698e2f20952f3665385430cbe2f34702513d940643a2821d13f0c82450c6698d689ecb0c8c87e4fb5a36643527cecbf917fe43128f4cc1919d23cc46768e511aa647a40d98ea6a49745548e891da96a3362484a91591dbe47426afce451fb136a68bf8f378f2246028dbccab1c8a3f1a6f2d13f1f3e486690c8cdd228548667cf8c19182a48648a15217a27e3e7c3208c111812382c70891d3242e35a28ffd1ff1dc546c662a8b71167547e65b88b3d1ece2e047588b8916722d0c9068c2d23f23652758d1ff1d6137e67948ff91e3a2e146b34d7b809a38cc70c8d7b235549be937923b1f3e3e028d4c6b7246d44263be878b1c82344449d8f9f1d8a399c6ba8e9720523a3481291671e153b2674588ab1c2e3b22937cec524de48fc3b69236a4df49bc6c591091da646a491f923717562d746fc8ed51d8a399c93791b122fa362c7578eeb187633ac6f28b83236e46a46f28b83247e48dc6fc8ed51d8a362c7578eeb187632b47cf8b791e7a3cdc7758c3b1b163abc76a8cad16f23cf470d8da89e6f48a42a58da31c822e045be927d24923c2c11d83371e6d46de8db8c1522f63da47cf8f3f1a222fcc0d38717127649246af8ed31daa3b14733885909a648a46d18b5119522e4c9258d749abf355c79e8d5f034e33ac8d8917d182a3da46888bf312763e7c7698ed51d8a399c7ce88ab1d8a399c6c584551b523b7c72291d91f6a2e4a7cecda319522d446ba80091e722e4a8dbcf091b4d36a69248b8116fa3c2c11d8da89bcb48fc6f29236a3533e7c7c0527d8b9e3d2a6fcd26f1b1637e47cf8f809bf348fc91b91091da62eac5ae8ed51d8a399c93791b122fa362c7578eeb187633ac6f28b8316f2355c79e8f0922f63e7c68887171bf23e7c76a8ec51cce362c6568a932452152c3ee8da31dbe39045c0928516fa4924756927d1e1608ec6d44df99e7e2fcc9248d5f1a2224ec7cf8ed3175639f476a89a515ae3de43d28d931d1a40947858ca71c8a4952884d0dd1d6f2de46ab4d5fa452152c5be8b8117762ef45df8bb91b4637848618dd7172a3cdc7858b5516a6471c82292469b530cdc79b527d80122c347ae8dbf22ce23948ec4de597022df46f24e2b994642225abcb5720394a3e4458c2797ea46b28f2ce41189632d45e491c71fc647940048f5d184d3b1660a8ed51d8a4a3c715924918aa49f46d48d5f24de2be46c58da716fa2e045b891551d6e3e847854eb78daa32d471f8ecb1d6e41f2812d1b119c233649394ec5a51e38ac6d4927d196a357c76a86d516e600247ee907c98ef388c806528fa51e48ec63b8e7d1c5649246d4927d196a33ac8d8917d1ed24a3c6af8ce119b22fcc7628b8301d610e47698ed51ef22eb40d087a51b4e3e7c68892291276364c8158e8d1d2e494c8bb8e4300123d748b39024a0f339045b98fa91f493b167158c5524de2be46c58b7d17023b147418b7122a93b169478f9f24fa31dc67591b122fa3da4688893b1ad648a48f98bf31cfa38ac6328da919c233647698ed51d8a2dcc929877d1d7a450c77a8dab2456076c83c4d6b9cfa35aa63bd27d251e46c48be8ceb18ee4a3c91d8e2b18aa49bc57c8d8b22122df45c08b711d06455263bcb83097645ec79f5109a49233ac8d8917d1f3e3b54884917b1b4e2df45c08f3f17762ef46048c1118ee33ac8d8917d1ed2344438b928f1c562e045be8da916e62c346df80091eba3904632927d196a357c6708cd9238e3fd48b392471cd23a3410791d31bf241147318b5317b23cdc8a18e190b2e36ac80a922a98ef31dc78551099e12369a80acbf520f138ae715928f247538ae7158d8b24de418a803c8ab1f8612ac7608ed5015641f2715ce2b200e196c8d8917d19d640548bd8f3ea02b4a3c715900708fa2e0c924927d189639f46d48d5f24de362c7578eeb18764a145b38ecf16f22df45c08d571e7a405486e50079a2249f46258e2b1cfa36a465a8d5f24de46c48be8d8b19d605bc8038f9f22f62de49148d57221246a476790dd236e2e046d48b7d24922d9c7d08f0aa36f3cfc8db80091fba365a8dbd249236e3b4a803cd8b1d5e3bac61d8b791e7946a673e928f236245f45c187f923523cfa767ccb51d9e35d27accfe31f8a3d628f9d1b119c2336409c91f2979339046258cb509b60a3c8f2907a9c5738ac68851a9a35200246d48cb51abe312c7ee8d969c5749bc6c58e2b20c5458e7458e850b863c748668ebd1872332461a8cc3245643447868d1f22c538ae76a8e2b24fa2f2493791b122fa362c7578eeb187633ac7cf917b16f23cfc6ab8f3d200e46c48be8ceb251e45ec79f8bf316fa3e7c924927d18963a2c49d816f1b52) (ReplayFast.packedGroup 6 0x39945c28daf164603ac25d84391daa3e6443c907b1efe2c540068e871b7e37246c88a0316d638a47b98f711e6e43a40b24b6b87f239dc70b8e651b5e2f648ec8e631d0a2ccc5b591de9a77358c3c18b15001a3f7486490cd20ca36fc7a38dc91b2246bc1fc90e51c523dcc69d88ab21e2040417b8c41220a413c66b8e4e9ffb46f47a94bf997e6196c81551bd96522cac7b392310666312c76a91b709423eb2710c33318962ca476a84a1229a3eb269dcdfb174e39946d78b23237e379489e81651e6d43967438e771c2e392c8ec8fa5166622ac8b090e51a76393c71090b0a1cb280c5d38e1717b247647318c411d0a352c74690e5255d4aa61998c4b1c824aa47208e170666312c0758ed510f241ec7bf8b15001a07ec8668dbf1d863e946ba8d3722c14aa67678d63255234dc58a800d219a36fc8ec8fa5115645827dcc333189646dc76a4f719ab644fc821924122a23ccc7b48f3f1ee22fcc7a189770f4a36947dc902a97cf2ca45958f67170a1c1c2168f171e3618d484c8fbd15f2436c0678f5314fa36bc5a18b39258247fc6ca929524623eb468a8f411bfa2ea45f381891cce2eec6048c11237e46f46f24be796564a545a18b39258247fc6ca8b291ece1c1c2168f171e3618d484c8fbd15f2436c9188a7d1f5a34547a08e031752375c6fc8b5f187a14c45f38dfd1b9a2fe45df8ffd17ea438a6b6ce8515c235b28cbc87917b535b679788892099454666f8f14a28b337478a4d159896032c68a4d63a0fa21e476a51bd9962387c6258e4b01d6365c58a800d03f63dcc76691bd1ac63bca8dec96919dd30f65d48dfd177645fa68ad14d1da943ee65a887925024a2a94acb71252943c64558e04a52b4a5484d8ee31ff136ce5bc8db2a52b2e2c7698b4316724b048ff9009252a2ca45958f672462385c7258f1d170a359c6d78b251d622c9c6ca8df91daa3d447a083370de63eb47a98e1f1c8a197c653916b0f160f0c7818f5d21923c1c87890fb09560f344748d15187a3914653865f22d63d744748e1f16522e147a98e03175648c470b8d671b5e2d7c6eb87b11596443c5f391bd221e48c470b8e4b1eba3454474878b170a3d4c5d58daf213a399c63a8d431ee636448a2872520b61bec5dd8c11182a45fc8a88dff1ad946f690e91d90e4a22ac6c88df31e6e485a61ecc3d1c8a3b54653865f22d6387c5d58e171c962d7c7338a7918ea4af45dd8bbf237e37944f592c3202e454c4498d0b237930f690e91d91f4a2a943928c3d18821bec45591af22ea465c86a8f8f2366396c72791d7037242d46a584ad0b1e41da826c4ab209a3ddc963c02721653f267ae8fc922d2009c89b512780122c347ae8fc922d2009c89352c5994e45aa7a8ced5165248c470b8e4b170a390465486ef066e1bcc74f8fad1ea6387c950878b1d9a3d748d78b0d11d234548588d7523b23e944618d332365454e60a8c1118123e1468d8ce51ea2454a961ce0316be375c5f988651ffa14c48c152c1a57e2cfc7b3920ea57f08b431a90991f7a4a4c57c8f671d6e2cf294acb2516522cac7b392952576229c75852bd8f163b347ae8f731a2a42ea95dcb2b1ece4a4a95cc2370a8632ac03484771c8a46dc32f8ed719260f0c78391011a92190a5fdcba71c2e39948ec8bd90e4a364450192af1aca41142508b4d16962fec2798ddf20de2cca8d9d0d919aa46ca6e4ce3b1b914ade7208fc49a57348c95a8d170ade3a8c6028ea0a37b46f47cc4c039ee62c528f8cc0323e14aa61998e17233a41947ee819d2102347e61e8bd89b931c945ec52b1883a4ac4751cea318063722958cc0d1ee24ac2697cd2f1a3e4ad49548d2aa56b10743b592b11e614ace71f9168a5632f5c6bb8f68a55f37d495751119d36444428752af94063daa956c4ad166d4aae70c8e6504823d82954cc05181a495a637cc6f170a359a806d0ef1f4e4032953c1050122481a5e8cd57147e3b7a821cbd120853cde1fc8f3723714a9632f916a9f53150c5b98fa91c093b8e5c28db91acd47fe8ff8b351dc533fe7d39069062e43cc7d390fd20d233fc8c8514d99564532951cc5918ae47fc6ca52a18cbe473a8e1d1c31d5d2ffe11585f9220149fe451927f1e3137b65c28db91acd2fe65fc8bff1bd9370e63e8fe2a1432c347f150598a26421c82c8c85149a43f27b2cadb1ec93a8e6ad856f083a3cc475190a11a36348c6058f509b9315bc6e44df79bee0edc6e1528d9b2e3f449468b14a33730646748bfb17fe47dc7fd8f310e2e356a806cd5d201a02f48cd514d9c7e3f1a677c1b90b9e009c6778d191a424a7c75390a11d4245347a8876b15323cfc0899180a53f35dc66f8f9121394a7615b907b1fba39040048fe2a5373a840118fcaa53314542508feea29f3abc84b8f2516f2453a940d28100114a5e2e88c4120992dae6eb8b2321d2485c0b28f36a3bf0fe45d4917f23be14c46ef90e11f0d43964d9816b21ca43848228ddf1f0d436e86f90db167a2cc47b390971e1221ec8f68b6b170e3cf45cd91d0a3db437c598929523a243748f69154a52b425c7848b7923b549367838642a4e31c949384e9f9952390414787251fc6303e7d48bd89d6f08b431a909921262cec8f68f671b5a2cfc7de8eb6a0bb3abc84b8b8116f22df48a78ff71e4949868f38ced1f3e45ec93091eaa35f376c8d74d159a1e)) (q (ReplayFast.packedGroup 6 0x4b0c5d086cf22a62e942e784bb1de60f0c7818f0721fa0cc47c78d7311123bc47a285e11e5e3a5c6b6894d2071427e84f8de503124b0c8a985cf09762f9a6b4d1ed046e39c47a08ba91ad22ca462a8b511df246fc5d48cab177613b47308b851b5e2c8c5c48dfb09423d4c6a782370a8632ac5dc8bbf170a36bc5af8dd7164605941a7913d1742455c5f98e3b070a454c25d8d630f0600347d38dbf18d249c26a7d17f23023a5c3c890011bca08cc6a7913d1ea135a6792865f1ade487c7669157001a37cc6b1911722fe3cdc8008de50a1e20cc8898bf322a533be5958b291bf645fc8c0879120022f7411952a991ca4aa282cca99195637e45958f67182230245dc8bbf1776318462f92bb23fe36542768b851b5e425c5af8dd718aa3e7c0678f5320b2425c0d0814d238a29f479250599e8237f45d4917f2302430c73381891d2e2e945f98bf514fa3c9432f915101d6416432f8cab182230245dd84ed01d610846b18783001a07ec7608f071d9a14cc9018ef320be33bc6448f8ea0b3358c3c18b15001a07ec76090cd1d9a14cc9018ef319de416468d8b68a2a332ac60c8641227e45446b491451e6645ec0138f3f1de612ec9215117983230545dc8bbf16be375c5958b29069e445c8638ba09a9f398407588ab1a9d431e5fa90c69ce308dc2a18cab1df239845c28daf212e2e247388e411f462dcc0d08fb71f523c940048b0d1d123a147ee8dbf1fda358c5ec8e7d12e2388c70c8de524e23aac8ab85191bea44f4119811d20e240d284fc65f195630546088c0917722efc5dd8b5f1bae03ac6b1800d03f63b349018ef31d1a173c67791531a3633945f9909f1e9e44641e88e092031410e8219188a3bf42646308c5f257647fc6ca91df1da547e67928fa31e814aee5b892baa3bf2dc48ef87c3213249245948fbd15f246c48fc8bab16563d9c5c28daf1bda425c6fc8b5f1bae31547cf864116a22efc5dc90c3174a2fd476a8477114e47b42a183370de63c947a98fa31c8a197c6538f411a2a35bc7cc878b07863d746db915d21fa23a4733854b200629347cd921d1ad2045c848509d9832305484e92191b56334c66a8cd71ed23e428efcb2b1ece426462f8c6123be2dc484c924916523ef457c91b123f23b545d58b2b1ece2e146d78ded212e37e45af8c5516a23be45dd91bf114e47b42a18fbb0a86318c5958f67165231545a891bf183230545df8bbb1daa11dc5d58b851b5e425c5af8c651cce17fc4ca8c7f1e82379419b92c31e4a454c70f8e450cbe329c8b5878b07863c0c766915d1e0e43f41988f8f1e8a43647b48e4d1a163ccc85787551b361bcc6db8d729f773eec5958f67165231545a88ed5170a425c19b86f31e4a3d4c4558bcc9f7737947dd90971f460cdc7924fbb9e820cdc3798f251ea6487c32f91571a2a37cc7cc88931f75477e6ca920f23fd366e6d78b5f0f62366c8878bf5230636ac74b839d21113d166088c091e89426695f8b8b21314afe6d98ee31ff2426c5a18b3916e23adc8048b31257e47fa7b8cbf718421162816c26d20594aa67028f6517b21fb489b90919c6642428dec7251a294b065fa90c29c432ea46a14f519c76455a911ca3f244542666f690989f6b0e7c7da4fb995d627f486b526d97e62eb4936504d895612ec2e7904d02f2352a84ccc151da63b547fc909b16563d9c5b88b29170a48c45a18b39257647fc6ca8707085a3c5c78d863521323ef457c8fb921b63d447108f4117520ccc6258e171c9636bc6eb92c105c22a6438b816f1f3e32ac43c91b7237a41ec7bf8fad1ea62c540068e871bf636fc5a68b4b1b9236441fc8a03255e3cdc8c08bfb1c5239247b992a91cc643c490b8e04a5533a1c6d782e10e2e359482284f31846377c8378ea71d563f2c080918897f7385c5948bd91cc62fea710ccb51c424aa47a94f519da63fe484d8b7125762c947588b2916563d9c9188707085a3c5c78d863521323ef457c8fb921b62e146d78b43167247fc6ca8df925823d447a08f7123be1f0c5af8e671b6e3e645948a991756350c6c883371f5a06a43928d151da9477e3798f529ee33dc43798f529ee32a6469d8ed496d72fcc79f4d3b9cee2eac70b8dd716520cdc7d68e45243a329c32f87251ade36447ae8d431be623a42a591d91156485a68acca716fe0f0c6b74db79756049c6db4f519ff2426c78e8b391ea13ee67698ff921362d0c59c8b71257647fc6ca8b2916563d9c5c292c1019e3d4c59288a71d6248c46258e4b1b5e2a6461e8fb916e22ca45958f6716862ce495d91ff1b2a48c468a8a7d1f593ee67a08dfd17522eec6048c1114fa3eb476a92959c3e32ac43c907b162a00340fd8ecd0cbe480c7b98cef1de530f65948b7116563d9c9188e67019630f47a052c1a5822dc494a52c19dc63fe484d8b7116862ce49608ffda3fe40225f3cd631d723bca8e2ccab0cbe38fc8e25295970a4a5484d8ff91b72359a729ce5321214a7e8ff8d94a58f00347608ecd1de606e49635295a52a3b4a7a2cd191e8a4a7a8c4d241227e45448c4529597164a545a18b39258247fc6ca8be7170a3ff494a8fb919563b527dccdf91f3e4a545948b2b1ece2e145a18b39258247fc6ca8f1d1ace2f9c9188fb91f5a2d2c5a68e170666312c72592a91e8237ec69d8b2924623ee47d68dfb174e385c1998c4b1c96) (ReplayFast.packedGroup 6 0x425c7b3909b1ff236e46b34ea3983a36bc8f391d1183236b46768ea323ee3da46658d671ff2426c7b38dd4a3af425c784887b15f22dc48aa4f6d9c8a3db276ecedd0c8548d684b8b451e4a2cfe5b88b50983b37b460e50999be63cda7e4cca9256d30769248ff921362d0c59c8c1d18aa2e247e490991da53f2680491ff1f923d9c59f8b3d1f7a48d27e4cb712419426684c8ff921362cac7b38b4316724aec8ff8d95165237e45928c1d1f3e3f2475891d71e8234547fc909b1656307484c92bb1ece2d0c59c91ff1b2a2c947e48eb123ae3d045c28df91f3e033c7a98ff921364aec5958f6714fa4afc5a18b3923fe36546918d2109da3b5432f8cb11752380c5c28daf16be375c5dd8bbf22a2399c28991c915320d3c94a8ee31742173c1628ba5253a3bca68ad1ed1a2a4afc5b88ba9170a36bc5c48bbb177e305460c8cef237e444a677cba91c062d7c6eb8a9919de430a94ecedb166d475e2769099170a2ca46908d23196a23ac0a691d7257e128453e8f5323da150c72092b7253a00243be8b0d07723b546518fdd1b7e3ea4954907ca3af471476a4d15a5723b527c2c51301d641f28a8ccb1177e2eec6fe8ba91c062d7c6eb8ed50cbe4b1c83d907d194603ac25d8ee31532430c8e4918117e62fd40c48e9722a13b8e8df8ee31f093f2684c8ff921362cac7b38b851b5e2d0c59c92bb23fe36545948dd7164e307462a8d211a4637e476a8477066e1bcc4538b71257e3d4c8f68b511f46197c6538e451f92150c77c8f411ade23a468a8f9b0f160f0c7cc8c1518323d948eb8bdf2586399c2a5921f179a455c6f99216a5872d7c5958b291b6e2f7439e4f85977e2eec8df8f8525864512855cdbf21554afe84b8f251b1d47b69248fbd15f22dc48f64c1d9ff2426c59c8b43213230746908d231f3e37e495f8db316e22c945948b2b25763d9c8ff8b85246236548938eb118963b4c76a8879195637d47d6865f229a3d045dd8d3b21b637f40678f53187a4b1c83d8bdb1cce127494acba9153236bc25d9295177e4b0c7c252959b5e46fc8a24d3b989634ea61ecb2916563d9c5b8923116862ce495d91ff1b2a45347a08bbb1752312c7258b851b5e30f460492949beb42646938ff921364afc95d8b25224e3ac476a8cab16862ce48ff8d9510f23b4c5948b7116563d9c9188c4b170a36bc6fc8b5f1bae36cc6908d171f3e2e9c6fa8a7d257d37d686d8e1706663dfc83d8e87162a00340fd90cd1b7e3d1c7618dc9256e36448d78f411bea0fe47018b4d169612847a9911723023cdc6ad816f0e2e130c1708f5b1f3a4abc5fd8e8d252e39f407584bb1ee2116489f8ea916d54a5e94b8d691c0a26848b04d5b8ade3b4c1fc8df51daa21e46258cab066641ec0068f471b7e2c5486690c91fba385c7bf8ba723023cdc74b8d5b21ca392494d914521e222ac93c8c41252e413c6798e4e9ab70fe407584bb1752460479b92411ab546f66df8dc89eff312c1998f7e9a770ccc8db4ee3831245128a6cc4b01964532893d0991ff2426c95f8b2b1ece2e146d78b4316724aec8ff8d9516522dc49188df916be36cc6908d231f3e0cdc3798b4d1696229c7d68f5321b6449c7228f4117663b4c76a865f194e3f2447482ab1dc61f0c54c8d3b1cce36dc6a18f99237a3642771c65f17663914594923116be15bc7718e6716ca3d0a771cee3159643843d8910f1776385c5c28daf1a8645fc6c88de71bfe1cfc3928dc920d2416c53c81291d0a2ccc7e58f870a324512771cdb71f3234543928d91222e350a7a1cb851b5e152c8df91449ab7356c89f91451e863cfa893ce451a42348c3778caf224e4ada84cd09921363b8c7fc5099a132317c63091df201247fc5c49043167e3d9c5b8920ca087426462f8c6123be40248ff92491f7a2be48d88b3d1ece3bde5b89292a3bf477c84d8ded1ff1415e7028ef720ad303e7198bd89f1706847c58e41181d477e5b891dea28b45148214d6981d643c46e08d62a38b06840a691c4a27f4514799913ea3bf477c769509d846e46da8efd1df1da9444e60c8c1517722efc5dd8b5f1bae37ec53e911317722efc5af8dd7069e2e845fa909ca22745fc8c087912002143c8898cef97ea33ba8efd09916563d9c5948c5516a2304475391df18c2317c95d91ff1b2a425c9248fbd15f235a482c91ed23722ea45d391f8a37349245948fbd15f22cac7b38c5516a241648f6823718c2317c95d91ff1b2a150c54c8ef9183230546088c0917722efc5dd8e611bda425c6fc8b5f1bae2e248618ba517e62fd48dc924916523ef457c91ed046e150c6558c5516a230242768ded170a425c6fc8b231c823e8c5b98fa91ce23c94004877d161a0ee47508fdd1b7e346c68c8d6309424aa47a951b99e8233bc792921d243e38648ab8eab1be63cdc8dc91cd2302400470591109ad3477c655909916563d9c5948c5516a23be45dc8bbf177639846308c5f257647fc6ca8b851b5e37b484b92491f7a2be46fc8b5f1bae2c8c5c491bf1ad242645958f67237e477c6558bbf1776318462f92bb23fe36545c28daf212e37e484f9097034205348e28a7d1e49427e7a08dfd175229f4792865f019e3d4c84f9099170a3d4c6308c5f257647fc6ca91df0cbe46fc6558bb9177e2eec2768daf1bda37e45af8dd718ca399c2898c7d18fe47246f2834f221e))))) (q (q (q (ReplayFast.packedGroup 6 0x44c1058d9323a63a3493a4b7b9ea63e7c8f5917b16f549d637d9274967f01a47ca5011a3ee2ebc6fd816f16fa2e048f38c1919da338c66d8bbb177e45ec6778f3f20221ed28abd1571df22cfa8e8cc1d1b5a37b46328d671ff2426c7b3920f23a13f7e7ef86429b73423c7b58e97016a46026f6cc1d1b5a37b47b3909b1ff236e46b34ded983a37b47fc909b18f63fda903c2fb04f6481a707cbf71c1d34f65ca816f17e649cc8a7d0c304463daa63dcccb2362417460e8c91191632346478e4b1c2e312c1998c7b1ea63b54655914f16fa2e0461b8c2d2531453e8a78e451fea3f543c58f5d219a419486990d511d234f482584410da6458263dcccb20ba0ccc6258e171c9630746458c8d191e336c63d8cb11fea3e947ea4c7b970e37b47fc909b199639946d7905d1cc230748e88eaf1b5a453c63d816f0e2e2a641708ed31daa2f245d38cab1e8237ec6e08e491c76408c1fc8a03255e3cdc6a1918123362e3c5a9900121d208ca8cdce971cee0ccc6258e651b5e479c6768ce319b6466c8228d651ed247a46ef8ddd184613cc8f591d3228603ac7648101184236ac7558be320dd37066fd8ba71b822eec7cf8db522fe1e448f54fa58f163b3425d906521a634f48d14dc18666312c70b8dc098f7307490791d09b8303ac4558d971b82412a5e4ced519563b4c1998c4b1c2e392c6488c8b191e30b466d8e4117923f8c004877d161a329483290d51b7e34f463d8fa5205d332e60e91d11b5a332c6328c551ace3fe484d8f671702475c5be8e8f183a36b46658c651ace3fe484d8f6718aa47448eb8b8116fa3fc491a8b891b5e479c82e8ced191a37e49178f411bfa3e2438b8a991da63b545d48c331c72391c5fc853f21ce3be48ab8bbb177a30246088c151ff646046fb8f690f6a474c7768b4d12ea13cc6134c338daa2a648e88c5523ae436c7cf91eb03122fe27c4d20f23a13a3e7a98151019e1ed286dc51301d63f6a917d22f1da9332e6658f0910f62be460e91d121b630747478151019e2e045be87b49d1f3a3c8a78ccb1e1221ec60e8daf23ce474460c8f891b5a33b46fc8c331c7e33347b38fcd21363fe460b8d6723ee317468e8d251ed23a8c7e98ed2999b3a3c8a78c331c8e38e471f8def1ea6417460e8daf1b5a37b47fc909b1e8233346ea8a990e2e2e0465891e723a23abc6768c8d18962df48118f9f23ee3da47698ba917f20fe479b8e670a7e46048f580eb177a3024608928d1bee3fec8e981010f6a25d48e68eaa999b307490791d098673d4c82e8e8f229e32c46658f0910f630746d791e723a230647c48dad19da32346fc8707085a45ac1e18f031d9a3b1c1988007001a2c346198f6721363fe460b8d6723ee31746668cd11a3a34945cf8f691d4624ec7698ed51fa63f3478c91eb254e40dc79f84bb0b9e3bec7be92831d0a043404c8fe524ee2d6492e5283a0724a0a619d05d1d1e453c6588c1d191a45ac3c58daf186e30cc78e8ed316c22a646d08ded1ff2426c82e8c1d1b5a32346258fd91e8237f47cf8ba9177645fc73381891fa203ac8f54da1971643425b0cc1d241e4742941d17910be422a81cc5e1145a3a5c81c92769fb3312c0658fd89d1f30745c08b7d1fe12fe65d48bbb239148be6588e3f239e3ad476550db9736436c62e922e9e33323465891cf1d9a2c3471f81cf01d63c6426d8fdaa06f2eb432d903717f249b47478f7d087202ac5965039a4ca40e49418ea09fa737f454c8ba91fa6355c76f8a3f16c2368492b4bd192aa2f42850ca991bfa2ea47e98d571dbe28fc5b08da11ddd2dee73e825d10663e645bd8f3e9fb338fc65891cf1fb23b4c76a8ecd09b642828a7cccb183a47446d68f25229e31b49178f669fef36b47b38dd4a047455c5bc9022a0bb2e147698c1d186e36b482e8c651ace3fe484d8f67170246c46168c331b2a46ec62a8b7d249e3d4c7fb92351a2a37e45ae8daf23ce33b45d58f4d118a2a647f38c8d195e473c7668b0d16e63b527f3cf411c063f9c6538cb317762efc8bd8f3f17e63784861917f1bae084c3da8b5507d53f9e54c8bab18aa48d47228b4516fa2e2473291e723a233b46458c8f1fce1e2c1e18f031eba43347d3853311d22dc45dd8c09182230545a88f691df2397c6f98dff22ae474c4688f8d0df631fc7024e5f9cbe46044ca88ab1f363a5c7d2904b190a41847178b6922ba3ada7a6cc1d1b5a31946b38ff921363d9c90791d0a33337cc8cc4eb79a7a434a82ecb8b20ba426c6f68ff8a0bb30746198c2d1b2a30dc8d891bb1da630746d68d151e3a3d9c6ea91d120ba30dc5be91b1185a2e049278f531d6e391470b8e4b19da32446458ce9191a1bbc65791cf0f163b3476a90d5161a3f246ba8d3321b13ade7a08ff71d6e359c6fc8b5d1b5e2eac7a687c315323b547cf91eb13d6152c63890171b6e2e945f989f51f323db493091829e9b30746d68f67241e4742837cf4d20dd3ade7228e6514f222ac76a91d9194e23a47ae8fe6a363332c784887b15f246c46658f0910f62be49008c5d170e359c7738eb69a2b30748e88dad1a2a319462a8d671ff2426c7b38b8116fa48448eb4d1599963c2443d8af9183a345462e8d671dce436c5c08b7d242134568e88b9b114e1e6c68a4dd59baa474268ad1d11a2a355c76f8b6d16de1ed268acb7516ee1ed2665cc1d1b5a) (q (ReplayFast.packedGroup 6 0x3e846b391d1175e37ec701907516c648ec7698ed519c233647cf8d111a7a36ba6b3cf9f1f013e868e88fa11ace3b547628e67197248e465d8c5b18c6349c93980091fba3b4c5d38f812476365c651907d2266367479c8eff077231bc7fc909b045a18d49318f0919d647d47b48d11145a05bc65e8e9119c230bc66c8dcb1ef20bfc2e08b37211e3a3474b837b156e47c49578d4d1e2a49947728fc30bc23bbc71b900d134236ea6b3cda31f3e3e02632cbf518c949ce7628e671b1633847f191771c822adc5cd92a71e2948e665c8ed516de3b0c76a8cb91d8a399c6758ce7247241f476984db1a5a45da5b7cec51cce30e461a81fb1b2e41f462586d5215134b60cb809b1a6148e67888cc119723b147338ceb1872339c61a8783162a3f749428ead22ee38a40d08563214e34c46258d0b1a5e06b4869528599d630e46738c35250a065c04d91c121fd3e866758fa123a248e46968ed517623b147338ce119b22dbc62d8c631a4e2e149318f8124e6359c7848ff91a22426c0b7893b045a18d4769923b255e2fcc772928b00123f746ce907d24b202ac6c989771ef12dbe5b78f091a2224ec0b78cd919c22db47cf927317623b147338ed324764abc5f9911f248e2e0c94587f90012364c6ce92589a5b368c7cf8f809f4345ec7995299987230bc91f8b8316fa2e0494c4b6d9f3e3e025b7cec51cce3bac6c58c3b19d6339c8ad8b6f16da3e8486e8e411a5a07ec7ee8ec31d9635d47e492631a62312c70b8d37233934b67628e671b2e41f46258d2ca47332d46d18f9f1f01447e83a8c4b1daa3b147338c39186a447c83e86d524c643fc78483b92471447e83a8c4b1daa331461c8ce1186a330c66c8783001a07ec87f8f47223e3b0c0d08d4b1f863e5c6ac50759d8a399c6628ce1198633646cb8fcf001a3d1c88f8d4b0a3e41d27cbc71520e934b636a9262a273392489c8ef49e0333ac7288ec51cce3c047548c011d4e34b484582c51da934b64c98eff1d4a186c6968fd69e0339546858f009af33c746bc52079eea481a953cf75254d4af678e92bca4033dd49005273a4e636ba925cf9724953c5678a8daea4934924884522b9e3a48aa5cdcf751735418e7ba90629e3f3c743838f1f244a4502799cf3f1e65437e7cb90de9c1b3e5c70650a79e3a429a87fcf1d21fd355e7ba8d569e1749247854d319e3a34c285bcf1d216d42ee78e90baa1733c7485c51059e3a441286ccf1d21b142a678e90a896773e5c59d4f2f9e3a3cba868cf1d21a13c8678e8f20a2ab3e5c8aa4f23a4923c8a7b4cf691e65359e78e8d6696db3bac6c58c3b16da2dd48e14b6f9dd6362c61d8b6f16ee470a8f8cf331ed249dc79f92891aa5489e9138197013647c2886cc912219323e6c590dd1dd630ec69c4c8b981230448e94b8d9dd22e3476f4c919dd63b146c58c3b012204148e14fdb9b1630ec77b8ec50312344a8e8d2491e16369a91ecf75247a362c5bc8b8116fa355c7d090dca47b3e5c6c58c5516e22e045be923c97a33dd47628bd11b15405658890149f7b3d747de4c659c120c941e891ac9bdb2e9c95752ada37640225edccb917b63b5465192ac9997073c75651e79c222fbc4958139235946c61e88dd30a3238447c34e53a192394a6fcce4522cd336e0678f1299ef199c213901a9eaf3d5c67b903e991b076c6134fe193ee3f82671ccb5056e41f25a2d17907ce459259accab0cbe3bca8fdcbef1c1247ea936c97724d9457e5d38325255d2c9e72187331d5934be685908e9f7b1e2481f518b9952462a758d00b1d6135e679086411af23cc28beccaf1c7e3b748bc5293a282337c7b74dad9eea48046d68b71167a3d9c91852b196862ce45b88d95256247fc7b392929b5736bc7c9905d19b236aa799c41d1e6633746d7917d20ba450c7c94f339b5e45f482e8f9318323cca7cbcaf91eeb3dd47cf8f969eeb3dd49248fbc9b5f2e146d7523fa47e4172693cd271a5d2cbe5978b27159e2cd48af4dad9f3e3e5e5ea8eeb1f2d4ac67cf8bd3168e3e5e7cb905c9eeb3e7c7ba4ce99eea30646748f309eeb30ec7ba905ca42b2d0c59c8ffc9a7349247de8d38a41b41745b88b791f3e483490a8f1b1f9934ae69592b0a37f46fc90d4c1da0ba425c7b38f9f24293fa67f4914119a63dba82ecb8520ba30746d68b4519da338c6468cdb1bf236bc8d891e7199637b46328c55046e359c7fc909b1ece47440b78a9912763b4c76a86d51fb63b5436a8cab1da62d1462a8b7d170208dc6488c371916338c6468c8f185a336c6608e4103422dcc004877d161a0ee47ee8f5d225644b48978f39226a3fb47fa8643250e48d48ab8ba7255e4a64746907d1ea610e425d90791dfa393c68b8d4922020d8c8c690510df63ed27edcf4117523f6c5be8b811b5e30dc6168f37046e2e247328e6119da33a46468c8f16f61b546558237171239947308f9f23ee404425d8d0b20fa07ec7888b711bf639ac5d48a9902de2df45c08c1917762efc6da8cef1d2e1ed47788e8d1b3d40467cf8b891cca39845b8901096f72dec36a8cab18c6319425d907d0f063c1c59f910496f73e7c5b890109e6f4a647a94fdba46a39147fa8fdb07863e9c94391571be60fe479b918116f63a5c6468ff51eba23a478180071c8a08dc7ed8e7d1752306467490db087212ec8f58f991aaa4ad43d28bf311fe) (ReplayFast.packedGroup 6 0x2e245b88e8d041e322c8388fef17ba08ca8f2cec51cce33846a3914b215932767bc8d8b18763bdc91e90ff1c8a3b546538ed31c3e3b147338ceb19ce30bc7258c55193a385c8f28d1317521e448cc9247053a3f547fa8d5f0c421e2c1e18f5d1d9a136c17f8391219a419487b88e9215e47645ec8d0b0aa229ac882916122e242f4220836721a943fe91e90ff221a3c2484b8f791736344c5b3900716fa323c5c08e82a21b43fc8868f78a50b425c76a8c631a264a141dc8eba97373b146c582fb04f606248aad15521b943fe7698c1919d6339c87f8c151ed22e6c6de8c81148e275446f8a991e6249747c08da3175237fc8414b9ba1fe2e6c419923d1daa329c5b78f111d8233ac6738c1917a23e047988d11247648f46708cd91d1a173c10790071aa63fbc7b78f049d8348e47608db0a2ab4554850cc551aad2f4687f8b9b106648f476a8ca717023b147338da3191e2f4491e8ed5194e2e047628e670daa2df4850907c97a32f4464e8b7d1b2e42867418ec11706173c91c4c8f9b16323c5b88c5522a92e6e6c58c5b18c6349c5cd8bd11f02368a6d8d23d1daa329c7698ec51cce36c2823d23d1daa329c71c9046a47348f476a8ca719d6339c1988ef12116342c16290b898df349c7c08c6ea1ff48f45b38b8121fe2e0c91c8c8f16fa3a0a91cc83318c648e287fc8331f02349c91c523ba4763e7c7c0500797063e7c7c0522ba4563e7c7c04f7999c23de2768cec518723b446179006a1073a5c5dd91809e0333ac640923d1c8a3c02803d00708aa28fc86f91baa00f49bc62a8ec51b162cec8aa863d246d3de67cf8f149e973d2c675917b1e65364e16290d89e03083c19f8f009e9730547a54ebba47a329c7628e671c7e06847f14f4b9f3e3d2c9148ebb1f0248fc6758f69247a3b147338d8b198a30e461a8cc71da230bc76a8ed32476329c6c98e7d034e1fe44bb91bb17063de4055900720fa1e0c0068ec71d9a4214841895b028e473c87f8b9b2142368a6c9cf9f1f0248ec7698bad247a3b546538f4b245248fc7628e67187233847688c2f1b260c7c3d28f79228636ac6888f7516c62d748dd825d24b649627bacbb9258142869028f752141364e7cf8f8124762fcc7698bad247a3b546538f4b245233ac7b48d111276364c8158e8d23e60e645c18c8b1c8e146c92a4f4b9f3e3e0491f8ce11e9648dc5db8d1124762d745df8bb92582450c6d54f4b9da6344449d8bad247a32c475d8f9f1f023b146c5923b17e6196c7a58f9f1f0248ec32d8bf31daa33ac7b48d111276369c5d6923d19623a2c67092a724923af47488ef4a54f48f471f8ed51a2232c475d8f9f1b164a9c5b88b7d1d9645540048f5d1b3a47447469166a3a33e0491d865b17e63b5449d8bad1702364c74187a524b22e0c21c8f789e97368c13d818910ca4554814926d1c8a3a348f98f79170610e47a54ef5a052494c77a91d09d2348f471f8ebb1f3e3e047488ec51cce30e461a8e8d23e637e45c18f5d24aa002419d86fb16e63f249339193204d3aee7cf8f811d2231549378ed51da648ec5d68bf31d763d6432d8d11127640a48ea8fd91b453d667cf8f8118aa49bc9148f591ad624ec6884f599f3e48a475d8f9f1f0248ec5f98ed3175a3b5491e8c5524de32c464e8c5b1d8a399c6cb8b6f0f063b0c7638f5924b2368c7ed8ebb18aa49bc64e8f9f1f0233ac7b48fcf1d0a108428d8e0b24553f6e5c187f91b2624ec6884e0b991634446ff8e0b02260f148334ebba47a31549378cb1193a3e7c7c08ec51cce33146618e8d23e62e0c75d8f9f1f023b547698c5524de47cc5c18fd91b4648f4746923b19623f6c43292991c8a34447a5893b087249b47bc4ebba45203ac75d529998aa362c86e8b791aad409694c9024a54f3b146c592a717353d6691e8e3f18aa49bc7258ca71d8a399c61d8f5924cd44367758d8b187644327ecd23d1c7e312c6538ec51cce3f641f385c125023f8a65ccdff2301327662a8c4b24dd4b066ec92c09f9f48f46588ec51cce3f3a75dcd971d76352a7f7ce09191949f691e8e45196212ec93e51d1a456450c80a8daaa47b48f47cf8f81247e48dc8e88c39185e08ec19b8b8116fa3fba94cd26f18aa3b1461c8ed1185e4a626b3c1a720514a6604889cb25313e869378c551d8a30e47688c2f0a9609ec94ccb3b237546a69378c551dd63b146c58c3b22b6482c84991a921b939de9378c551dd63b146c58c3b22b6482c8498455246d41d69378c551dd63b146c58c3b22b6482c8499074a04b49bc62a8ec51b16455486f90758fba48da91ed23d1f3e3e0291ed23d23a241d473e902523a239dc94c5025970610e47bc8ed324762e9c7cf90251f4233ac8bd4fa19e661e945f98d9312763442812cceb204a45ec799507589764a6291ed1d1247a41d47d08d6723a2327494c8cb91d8a399c76a923b0daa41f43c1800d1d8e3d1c6e58b931f863de474289a1157647749154c9da0ea32e47d08d6723a22ebc6fd8ec51cce362c6708c9d1946312c76a8ed3240e3e7c94c8f151a222e4c0b78a990956036c7a38ec11e22304c7468d991b71327683a8fa11ace474494c8ec51cce32e464e8fcf1d0a268455d922b1daa48ec7938f7923bb3b146708f9f1e2a34443c885190bc228b48ee9033129a3cba83acceb20ea45ec79950759ace474494c8ed51956))) (q (q (ReplayFast.packedGroup 6 0x49bc6318ef71a5646a48128ed11e12344c9428f79198238fc75d81a100121df458683b91d863d7488d89b1220e43fc9378ed51a56362c61d8ef71da2344c75d80091eba1df4660923d194e3b4c6858b6f0cc6473a883d0d9058a142c8839075053a1704331927f16de333c243905f031e459a83ad0ff24de3b546958d8b18763bdc7688d131d7600247ae923d194e473a695d0ff24de34ac83a8f091ef23e8494290ff24de3b546c58c3b1dee34ac7bc8fa11a263aec0048f5d0efa330491e8ca71da636746858b6f0cc635ba6ced23d1b3a083c87f926f1daa318c6c58c3b1dee34ac7bc8fa11a263aec3be80091eba0ee40d08ec51cce33ac67390d9058a4a4476a82c5247a3674107922921fe49bc6318d8b18763bdc6958f791f42344c75d8b0d223a44846df800922623e0c76181a11c8a321c538901f1f6232548be829d1c6a42fa948d291247a3b546538ed30b8235ba6ced22921fe49bc76a8c631b1630ec77b8d2b1ef23e846898ebb001244c46ce8eff1eba3e0c3be923d1c8a329c7698ceb198a339c663923922ca407c4ad85c1211235fc6858a7121b148a687f926f1daa362c61d8ef71a563de47d08d131d7600247ae923d194e3e0283acd2b21fe41d47cf92289f03173c6fc4d2ba1fe34ac7c0923f246e30e45be923d1daa329c70d8b83170230bc9274d2ba47a3b546538e1b182a43fc9378ed31d8a399c60c8ceb19ce34ac79883c51ca232047808ce11d4e0b1428580691b0644e46a990471c0e43fc9378ed500d2142c16283c31eba441c0048e931d7649f46ff8023209240c42ad9006a08f411c746818f23ca381c91d8bf724de3b5403483c51992330c6ff80231c1e3ba4824906724563a1c7498e851e1a3d8c86051e5a4fa330475d877d07722dbc1c89290a08f30546738c191e6233ac89c8d531ca233847538d8321fe49bc2858ed5058a32046958a99247a329c7228ed3208e45942e091e51d7649f473b8ba900463c248cc9246a5234a448f2ced500d22c341dc8ec3224247948835139a476305460c8ceb19ce3cc47288ce11d4e360c5fb90ff24de3b54034850b058a345c6408d2b0e2e48f46538e4518aa3b4c7628e67041e0cfc89c906121fe49bc76a80690a160b1491e8ca71da63b14733861b0a6626c47ae8f831b02411c8b28ebb1d2639a42e0927d20da39dc7318f09248e0fe46b25061a0c23a1c5b48729009a0dac5558f5d1f063a946c0904722ca3aec81f8e931cd2170493e8df120da39dc7748e631e121d146b2924699c330546758ce718323cc4640923d1c8a43fc76a8ca71da630047548e4d1a16338460a8ce718323cc46758c011d52342c7268d2b153248f476a8ca721fe49bc7698cbb24fa3aec004877d1eba2dbc3318d6e99c3354c107833f1caa40fc3c485a31eba2dbc3319164a4fb362c61d8d131ded3c0660a8ceb19ce30647988c811ca234ac54c923d1daa329c6c58c3b21fe49bc77b8ed31e02354c93e923d1daa329c60a8ce718323cc47808ceb1902394472290ff24de3b147338ce11a5e3aa46008ea7058a142c03490571c32090482f91a50a66095c78791211af9415e87f923d1daa329c60a8ceb19ce30647988c811e023d746978ea924de39446008ea7058a415c9378ed500d2142c7628e6706d62aac86691211b021ee48ca905ea0af31545b4923d1daa329c60a8ceb19ce30647988c811ca234bc7548c011d4e0b1487f926f00d2142c7ae8f011d8a399c8438257136244846c09195247a3b546538ec51cce33846b79057053a452a93ec0091d7649f468b8ea71a2632ee6ff81b31b492dbe9378c55247a3b546538e1f194b4574869527d8c361ca462a8c631d8a399c6758ce724fa42da8cad23d1daa329c670837d232a0a746b74d2fa1fe49bc62a8e151dfe48f476a8ca71da6387c7268d0b1a5e1d54652527d8a16417c843824116d143fe60a923d21fe49f491d8ed5194e3b147338d8b19d633847b48b6f1976316c6318d2718de48149318f811ff20f147848b83213608b431a8f1516de316c6318ceb1ed2481454c8d271f0248f487f8e4524763b4c7628e671b1620cc6788e97156e237c6d18c8b175237fc6d291811dde2e445fb8e071aae2e3278acf15240e368c8e392731dca00243be8f5d22c637e4746820f191649947778a751fc12dbe91e90ff1c8a3b546538ed31d8a399c6758ce716de30d47848da696df20cc6788b6f148e275469850bf9d8a399c8f290bf190a1ba481d8e049c6b3b54769923d194e3b14733926700123d746b7895b161a44843be8c39238e46bc7c181a11982391470f8ceb19c2339c70c8f8b1c6a32141b18e5d232a42fc86c4c359b1630ec77b8ceb1872339c61a8f791a222a6464e8eeb1a5a3a5c91e90ff1daa329c7698ec51cce362c5d4920723321b549238385053a3fd46af83c31e92324c7838b6f0fc6190a696d2851a2634b48544eeb9a222a6464e8f79247a43fc7228ed31daa3b147338d8b1dd62ea43c892071f2a46646859247053a23447fa8f5d1e0623a46bd8bd89f2b43fc91e8ed5194e3b4c7628e671b1633ac6738ba90f22481c8cc86d5248e0e1414e8ff51abe1e2c1e18c9321b23c1c7ca4eeb9d8a399c91e90ff19d63da4688927d200e362c61d8eeb1dee3994730923b1daa329c60c8b47187230d4689926700121df47ae90d11bf2) (ReplayFast.packedGroup 6 0xa3c75c5085a1ee3b1c8428b2d14d22f02735c3cd095639ac828813720ed31866768c6100123b2a8cbccb1166a465a804d1c51801359e0758e6a9aeb49dc6ba508d9c8242325dbcbb717e6359a8ecc6ef23b147fe8ff8eb0a53f33b494f525f959e3ac49568f3524be46ec62c90089c27384c626904a9c2733b47ee8e131887310c622907a9aab26546aa503b99da43dc7ee847718aa40ec7b28b7f22e6348c6909137201e1fb408b8c3724ae32925bfced3026e2dfc92b895b21a6421421c8e14a557346c6918ea19d4e3a8292bced31daa0e4433190fca15742ac22c4cbba37e2a647288d5319763a9a855c60f0fc135de6768f331aee39446a98ea7067e01a428590aa99d3345c6908ea8a4a346fc49d925099db33b48bd8ce89ed3495c7b44d199a323da28f8cc1523e1322e6458f68a4bb49747b44eef9dde3da2929d2531ed14a2660a92889bd730546f55277a4ee3da2754cc151d513dee7bd8f689d433a847b44e51982a39428e9d1d31ed1354e60a8d529ec345b43214e078c8a32a48bc52699c0e49a274fc49d20fd41ce70f8caf215d43ae76991bf09862d7c6eb8b25218611643f082230c1e3dac5f583e121d605b48394f69982a1dac7b4505da0ba47bc66e90d896a339045e2529f96862ce495d929e9ebf3d7c5a8522da45a34ec7ae90a6a58b1bbc7564b91972246128a1ce4902b240fa5c8cb912301338e8bc8c7f1d594916304903ea30f0a3c8c3508d856e42328ffd1ff04760cdc7f94d1f8bc60c047eb4bc59c2e312c65a8ead00122c347ee8dbf1a3e2f1266bccd7183245ec8e54cb79a023cc2616cc2d159e3bdc76a8cb7181230449228d5119c6491468c917b18322ee45df8ed3174e2b3c8df8b5f2582472a671d257085a3c5c8a38ce31c8230b477b8c2b1daa1bbc75680091fba450c8ff4ce39b5a11dc5b980091fba338c19b8ace99c73ac467184bb0942452292bc09b032e495a62fce3d02524102630cc6118be384a623cc471886434a8e7ce3f239e0f9c8bc4c3f920a3bc2853cc291856429a624cc49188a2cb2956cacf18c2317c9564e21a37e2a647104b51959e2ca46158c2923b238145a88543187e3c94868878b258935be7208ca91c2e315c62d8e4b1c3e197c6b78e9f1ec24aac3c583c31eba46d419f800921aa3ab495b8d331a1d3d867328f609d6b38fc8c58eb523414506685914097db146c3cf8beca11b32d4756508ba11632648464f1d9956450a6aac67f14f2497a6b0cf5d17f942ae8558ca1033a3812855c4ed21563582938c783001a3e9c6df9270a28721e46258bc5866641ea5fece47234139fe721918a9b8f0e746598ef0a2833c0c198914099ef2eb467b5141854a32cc84484ad1da9486e63f92939c2e36b282ed29320b94b1e7a592c69b5b3d2c6d652b19e964ac260ecf4b18393fa67f4905ca41b3d2c9064fb99e963ee2826cf4b20994aee7a592ba9f473d2c7d14f9fa0ba3e7c3208c111812486c6e3914099433d2c6504e9d9e963a72891cf4b224537168a0905c9e373d2c78d50b39e9642ca7e0cf4b1f81435e7a590d6a26f3d2c89b50a39e96428a782cf0520b9384e7a58e12a19f3d2c8675245a43641727b3cf4b1ecd3d067a58f4099133edc4b88fa89d7346bc86a5213994e484a59aceb91669388e41985131ac549c61c28dc91c4649c2628cc4d18a24352643cf4b19421df45b951e198aa1bbc7208e1725164782885cf4b221530c60dc8f3099cb0a947984cdf98c246ec6ca510b98b2315c8854f8b8a863e2a6bbcd7719be33947c94d199a4234646048c1124ad2f5e5eb8c0d180a30c28e5d1cb20b9363659d8d8d1dbe266453e900b1cf548c633f88ab01d632d47678d752462310c3be8b0d21a236fc6278e04a0bf363486e92a2a46332d4918905f190e3224922907ca463186c3dc8fdd186d48067a5920116622cf478d8b711f9a48c261bcf4b194213b48408c971ac547be8f7905ca4bf3ac492f9201185a30dc8dd8dc49e6b317c62b9062a10b1ddc0d28e7921093cf66068f33181646ca6c4d1c32546362479e8c0198c2317c94f4c0b9816300468d8ce51d51488656791c31ffa4a8c9104bc3a11232b476a4ddb85063954724833f1ead3ff66308c5f1ff9472e7628f5523963cc27b4cc191ed2339466f8f30a37f46fc82e4dd1904637447c34d859952337466f84ad21b2342c0cb9088a3ff3ac48ff8337047636126b4c67f1ad13e2e65485ff1f153f1e6558fc69c1b3fcc5678e0ca51f38240ed928ea1332ea484c519f9c8a32c48b34e7b9fe639ea65eccbd1bb6467a8daccbd23692fae5f58bc31e69314e6298f4b1cfd46be6288cbd235d39e66828c491cf12f2e5e58bfd17893e4e7c98d5522853cc67c98f31228546ce6aa86409eab3cc43204cff9c7a33fa735ce6b1ea935ee70b8d7a9eff385c7bf4d0f9a1e3c748d94fa98bfe3ea2938ce3b24e141e62ff90789d9f0adc7674ccb996a332a950cca72541468665391a09daf32c476b519997524662913d2270ed5499e6579266a39f32bc8e7528b99524a2a919ccaf239d344e6899096a547402c95150a1a126428459d4c7798ee416a92fd2011662497c7574cd7a0ba335c66f92329d8b417466a8cdd246548f65b88f0b1b122de479e4f939f26417682e8f4b9e9648f476a8ca71da63b147338d8b187633ac6738c2f21fe)) (q (ReplayFast.packedGroup 6 0x47fa5e1d2bf1c3e3b647d1878b1eba3b348e38dad001246bc70b92b7258a435468dcd3320ee42ea7afd1bf1cce3ac45ad8dd71c0611542a58f5b177e430c5d291ff1e5633b468c907722f63d546e28bbb257e329c76c8f5f0f160f0c7818f9f066232e474b81131e66346c3698ce517860b1425691051cb6435a68dcce51de134169588b2916563d9c68252b199da2b3c958525d9ef63712805d1bf183a451c5df8bb924113dee68c8d531ef634646a98c1b180a402c92e4f7ba3a63dec6068d1b1ea943d687a859720394a962568ed49ebf39147af92a4a017348c7aa50b79ca2381e6748ea6a36734647998bd72365462e68c80092316068470390b6991b46fc94590f5027232346f881db20162cbc32d8bf517322d7c8148e7b1d2e3d5c7428b5697a733b462c8c57219d2f566768b7116f2362268fcd19239633743c48d1f19da472c5ea8bd319ba3d54742879f067e31ac8658ed498d731ac7b38ef723da485453e92be9a3f347c6ed8e471d322e2c85b4ddb9a321e2468f8cdd1bb60a0c5c590b69bb734646ed8acf0f12347c5ea8cdd1fae33ec9108d7917aa48843c48d1f19ba1b845c58dee9af32e2c85b8def09fe3b547998b85195a342c6bc9089085a17f478b8f131685357643f8d5c9d333954141903e9bdf34648d58ced17aa48845e98789216e395481f8ed31bde2e9c6cf8b7d17023fcc74c522199da3c2c5b88b792441376e3c48bd311d2376c7568f0b257e35442168f171e363c4c3bf8c251c922fc47ab8e330de635548254c259a3246fc7958ced1bb61e2468f8ead1aa210b478b8f130efe2f4c78d8bd5257e3c2c66e8c251d2e237c39982831e663f3485b8bef02722ed462d8c63235a47f46f38b9124464612612cced1bb61e2468f8ead1aa210b478b8f1317aa4afc7858cdd184a316c63180cf23f9309668c91bf17a63c6c3c490b71caa40fc76991471c862d7c7e68e0317522efc9604bf1a37e4a2c7958e9711be1ccc7998fcd17de04e45da91ad2052406c6f387f9230234a40d88ebe9d5b12847898f171aa210b26edcced17aa2f4c7b392bf1bb63ab4795928b237e2f4c74b88df0e663ccc7a08bef176213fc6fd918120362fc46128eee9d5b3ab453e91ec9bb7346467687891a3e2f5466e8a7d216e376c8f64ead9c92425c784878911d23d5c71983371aaa412a95fcced1dee4afa635ccdd18d63ab47e28ced21362f541e88ec71e763c4c2508f0b170a35e42168fe51c2237445bc91da9d5b3ab42168b851e413ab68df8fc519da2f54567909b1e2e3f947899015162238446e886e11e162de46c44c6b970a35e42168f17228d3b1e1e880cf1e763c4a865cd191c8e0cfc470879f142233743c491a113de1e2c1e18f03219643cc7638c6b1c8e46847818331194e472c66e8f5500122b3c7698ead1e521dfc0fb8bed170a49da794d1bf159e391c8d08ecd001a3c0c198833f0f3e3a145ea8bd319ba3cec8a38b851ece35e4682842d10f23ca48a48fe523ce3ccc4198bda98d731ac70e8c671caa097c85b81d5216a463c4c78c490156097473c8b2c9893346467687891422391c8d0878b18d61e7c19f8e1d18ce097c66e8e55216e07541e190f311c23c0c4f790b5231e263c75a8ca11d8e186c394812b189234646768e4723421e2c6358ca107863c1c76689ef194e387c5088cdd0f1200244f286d3164e45d4676897122da391c8d08ecd0f16329c70f8a1119a61e2468b81d50bc642f48208e311da6468c2b88c47215e433c62b915ca2eb43648ba8e4d1caa311482090cf10fe313475c4c499892433c62b906b16d2421a633cd191c8e387c66e90410bc621fc86c8e4d1d7138766768c4d1c3a316486751759a3233743c4834b22ea436472a904098d733b46358c67219d45d668c8cdd10fe33ec12f91750c86325465f8f2d21b145b66768e4723421e2c6508f0306620f0c78390ed13de329c5088009069612b4844908b192a20cc4f287bf164e45b47f586430bc621fc8ba4feb995a27f47f54b4399da2d0c59c90ce9d5b33b48df90ef1d5a0cfc470879f14223a148e58bd517a633747aa8bf516be0f4479d8f1b239a426c7ff8f131e66033c25691ed211639f441989e50f7e2e145938d791f9a10b46c38e0317523f947be92c10de644a418f88851d624554044902ca39b46fc676833f14222f545e98b851ece35e48f68d05085a033c6658bed1e8238446fe91cc9e773cec6e98bc69a0b33b477b91ed114e3ac27ffd1bf21de426c78991e71ffe3f9493bcd7908592f1e7e28f171e7610b47088f21178e3e1a945c93b237d3f1617091be9d5b20e48df50ef898646fa87ac0f1237d3cae54c91bea1ef1c5c8df51ab82de46fa627cc4d189e416a765d14d1d95437686e91fe98ff499c63f91789cb7396c8d550518cbe3bca765c65f1d96197c9198d19195e38fc62d8e4b1c3e1e2c7ae80092316414486c8f7318ea346478183cd1eba0024474878b21923b3487b8f2b21ea43bc74a865f195e38fc62a8c5b1c96387c5938ead1fc63f14945864524ee42ec8d78cd51a06341466e8f7318f23b4c86a84db1cb214d421d88c318a6393c8258e6b204242148b790531e5643cc62090552321414e8298fbf21f93b2e1e19232a0ef302460892aaa0a33d740048e4b0c8a2f04639926aa3171afc8c54bc19eba00243c58e551c0e) (ReplayFast.packedGroup 6 0x43ec79e90f91b8a3e3c43c8cab1ad2334c782915f1db2484c1e18cfd2499457e95f8e2322be3ccc6a9833f1c0a23a48958b4119fa190a6b4d0fb21f237147af8cab17164ac494f8d69181e3d0460e8f0916563d9c79e8f8f10f22e1495f8ed9245a2f3490983c306fa3c1c8799101232200d43214e6d9e5646fc6768d1923323a5c7368dd71652380c8f68dcd14fa4afc70f8bbd181230448bd9077218a3ccc6f8811323a6480c723878b1eba3f1c8d78fb90f12327c62590d5207e1e7c6b84f219aa60cfc7eb4b859e5646fc6768d1923563d048cc8ba91b8a3d7c65592b1253e35a45c28f21085a3c5c43c8dd71c0639845018f6b16922d342508f5b1c463dfc74391ab09fe457c7998f93181635da743cf0519aa3e4a7bfcf331b5a3dfc74382f722923aa460f90ea981f34647af8f4125623074784929f16563d9c87d8f3d21f237147c7865f257e3b4c8bd8e231e6538b67168c0e9f1f46ac6768879165239844198f8f1cd2197c95f8baf14fa3dac8f68e8d1aaa3b4c7958cab2332256c74b90049f1f3cac68c8ced235620cc43c8cab1da638848cc8e671d2e41f43c181fb1e0e3c443218f8f095a3f046848ef11b8e3a346f692bea1f33b4c958929f21f22b6c7b750f9a37e3d0479e8e211cce2ea47af92b1253e2cac7b390f9236643ec43c8dd71c0632ac7158bcf1eb63fa47b78b63106612b47ef8d969c573cac8d58f3d1e82466474b8e211cce3d7c958929f16563d9c87c91b310f238ac68c8f5f17164ac494f88791e8232ac60890b71836008c7bd92030f160f0c78386431f1e364a715d2bf1bda3a3471584ad1edd38ae65586431e0e1e0c11a8e2b20f542de68c92ab216d43e679591bf1a32375c7018bb521f238848cc8e67041623fc08992ab23a6388c95f8e471f8e2d8c7ad90b6a1f346fc5da8dd71c063afc5af8bf3177e430a85bd0b71ea9388e8d58ded09fe335a79eced31e56346467692b116522cac7b3915721f64a7c7a08f5f17522eec8c0917f1cce2efc6048c11183235448bd9077085a3d5478b8dc524e247b479e8d1919da102c74b838b10f232ac711878303f63c1c87990f921fa44045ff8f110c8600d42858cfd1dfa3f048c88833196e30fa711d1bf08160e2c43c8dd71c0632ac83e907b1c4603ac12e8b631e66430c0898bf323a6452471e8cff09420f0c76b92be9e7b36b4625921ea36746cc6918f3ca43f29f495f8e391f8d49c667691bf1ebe4ac494f887916563d9c6eb8f411c0632ac3928d691c2e36b4938921f20f6388c95f8b631e66430c5f984a12291385e78e8e17237a00328a7d1bf23562f945f0914ea1f73cac5c592b116563d9c94f8b291e823d7c7698ba92132455c95d8bbb1b514aee6768cab1bfa37ec8f692bf245a08dc90f4da99e5636a27a0cced1a3246ac7af8cab25622ca4595929f1ece3d0443c8ed3257643ec6768b29238a4afc76191c5185a4afa761ca7d23d943ee6d68c4b229a032c95f907b21f607ec8ab8ec314fa37b48f68e41178a35d49138c19064a472a95dd1ab19da34649588b2b1e823b4c7af929f10f23d9c5948cab25763f240a691c5257e3414004877d161a3e0c7ee91311f524ac45958f671f923d7c0a6929f238a4afc6828b0d1fda002489a912b1d86068495d887919560e2c2058e3720d242b46a38c891926190c69b8b4099134ac494f8fc916563d9c7af814d238a4afc68280091fba21e4655907a9f53455c53e8ded23da3a3483d8fa919123edc2a18fb31f16328c64d8e19224a19e44349012a24b449456d8b731ca641dc8594b7399821bec76a87750a862dcc83c8fa91f6e3ecc004877d07722aec472903a9a6f33f45028efc9f9333b495d8f5f25624a7c43c8b2b1ece32ac6d68c4b01963f240048fdd20f53f266768b29229a4afc0658c4b10f232ac53e91ed20f639047bf8bc51f922c5400681fb08ea34dc8668dbf22764584813815923b14aee6768f5f25624a7c43c8b2b1ece2ca465592bb1b5a312c8a680cb20fe4afc58a800d03f643346df8ec3227629f48f68e411efe2f147e491d914b634dc8b08159204d4aee655814d238a4afc68280091fba358a682cced16522dcc53e91ec9e7b34647998f3d1d4e39427afced319da3d7c9588b2b1ece4a7c5948d0525764afc7228ed90cbe4a4c1e18f5d1f4e23a46e48ced25624a7c6828b2b1ece4aec95f8ed91eba23a49498e451f4647646d64dc99e8238848ab87251b9231dc90d905aa57733b495892bb23fd4a4e9498ced1ebe4ac45958f67253e2ca4682864f1b92455c7108f411f4635bc6d6529399da4ac494f8b2b1a0a4a4c7658f2b19da341494992b1253e4aec7588bab1ebe2d6c5958f671bae2ca471091571776460c8df8ced1a323a5c3928e030df63a5476c8f0306620f0c3c5865f194e2efc8bd90771f3e430c7dc8865174a3ccc844868f05fe217c67f4ecb9e823e8c7658daca52733b495892bb1d622eac7af8b2b252633b468c8b8b25624a7c6828ed91eba00243c58ecd194e391470f8cc11f4636b43778e17258a471c95b8d1b1d714a4e7a08bbb1e5645fc8c18dff1ef637141ca85c923a5372667692b1253e341476c8f5d11d2487c9498dc8a2af33b48ab8c551b213d7e6768d1917164ac495d8eb116563d9c94f8c1d1a0a399c7698bab1ebe3d046608ca91c822f0c67692b12576)))) (q (q (q (ReplayFast.packedGroup 6 0x34a48208f22a0173c5c7698bad201541067858b71177e2ee466b920b258230365d58eb0a38b197c71f8ca9238a46fc7ae916a980b301460691d2965f302459751c58cbe38fc65481a122f200247ae916aa01340248e29062965f322c60886bf0c8a3a8278bcf171aa3354421651ab9c02072c8d54d59834235626c6cd8d1dbe2cba8e7c79b1cf5338e650877d19c531465e98c4718a24342759ce431cfe178c75951038b1e260c8814f839f063c0c76991cf1da942665d38e0103964262759ceb32081362625d9004a48f491c68950b79822306460490b6a12f425c7848b7916e236245bc90a09b132cc46c450a196e2428259dcb71167538f65f9865b2051426619291aaa48f42649234c5f8e9e317c71e873f1c4a35726d2c8ff1b4933e68b38cf922d5363e5f98bad218545666548e3f13de45aa849d0631d612f067b99136a57b33045e092bca12b42548498b3122b23abc6c74c97956e37ac7995081a102325c83e4ed79c12309a5e6c237179a3b52929c65b24a649765f99028a4a325dc928926d0732494c92e4cd39e0a3b146698f929d5325dc9285265a3663ccc6e28d5324ca3aa28a6cf0306623612804cc2b185238fc804914d1dae3d248544c2787a2309a853c19701364362726ce4d1c3e391c72a8eb89f7b39647de5165854a45928cccd132332491a5a7cbef1d7e2eb46eb8d2923f626145a7901b063e430a5c5cb8b214e08dc6b14cdb99b63cf28c5cb8b23154a2e9458bb699733cac65c505d971641728dfcb8b214d49a693491be99ef4a2c67b4d859716361291ecced247948c66768b8b246146667959198990f33b4643510b99da442a6c4cced1b1148066769200a5834b048df4c27984e46fa632cc65237d405680a91bea51f4a3c8df51fba3f646fa8f3d1e7237d346668c8ced258d47c668c91f09a7333b469c52279a32489a8f6cced23d93ee668c8ced1f7149b6945926ca1333cac84c504d9a3233b482652bd97164af28e1cced2385472679591c8a51334649444deb9a3237aa650cced1941499693291bea2f734648bd4e9d99da3a72754cd191d51448e6769122a35b46b48df509b9fca426a6d2cf2b1b49451e8a38f3ca1732e2c68c90b8a1b334645c590d8a167346467690b2a1af346467690d6a26f34646769136a1532e2c85450a399da428a7becf7d21353c4e7898f3ca1a32e2c86850cf99da433a8accced22b1456e676915aa41733b490551db99da476a728cd191ca1431686291bea187430c8df4d539a32354a8d5d1ab1ed5367e8d58d9ea3073cac8c151819e5646028bfcf2b22fd3f167e28f86a0534a2c814501ba516406a60acced1a3230547a58faa9dbb158c76e8e7ea5732e2c95c922c9f7b27f45fe8e470f3e3ef25ebd28b175a109c47f901a9f2734647c98bd71e6534266768d191a02342486b50a58a8642928e0cd191a02342c8e04de9a37e2fbc75f8bad1bae34a427f8b4d235a2d246f3cde71bd2453a877cfc521de374c5af8b251c222c445fa851923621f8474090ab13e62fac93d8bcaa137426c79eced51da63cac67691bf1a323cf47378f5f1e822e2c9588b29253e2cac7b38df310f2375c7018cab17520f9c8bf91811b52399c74b8e17257e455c7958ced17164ac45948b2b1ece385c95f8f3d1cde3d7c7a0929f1be62ea48bf8e67070a38e46d68c4b1f8d455e8ab8c831c3e21e46558e4b189641ec60191b6990736b40348c831c4e328c5b18f5b19760f0c7ae8f031d9a43cc87e88e9001a41f485d8e67195621e4006907d183639b45e6921d1c5a35ec3698f2c9cdb399c5948df3182242dc6e288331cd942ee85d8cdd23de20cc075825d1cda46441be8bcc997746fc68c8ba91c06375c7338e2716c63d6c5948df31956480c7798ed91976302460890772575389e70f887919563f1c83d91b71c4e300a70bcf2b19da3cf47378f5f1e822e2c9588b29253e2cac7b38df3175245fc7338e171e5646ac8df90ef1ebe3d045c592b116524a7c5958f671be63cf47378ba923023a5c8bf8e671b52217c43c8dd71c0632ac6f68e8d16922d342508f5b1c46401473e88330976371478f842d1e2e45247b88c11216d388e68c8e2322f63cca70bd157070a36b470b8a7d23d93cf679591ab19da46fc68c8f5f1e822e2c9588b29253e2cac7b38df310f2375c7018cab1e7a324c64a8d07172e30747698ba9213238848cc86630eaa399c74b91b7257e37b47118a7d16923a348f6907b218600340fd8c1f1d4a3c448448f3323663aa46748dc51976392419f8e98a36f3cac68c8e211cce42645948df310f232ac8db907b001a3b347798c09182230648bd92bba16e33947368dc4a41346fc7018bb5241130767698d1919da2e2c9588b2916563d9c8ab8f5f1e824a7c6f98f3d172e324c5d48c1d1cce4aec6048c11183235448bd90b7085a371478b9271243e47b260ecf2b17522ca46f98bbb22fd4aee5d48bbb1b5137ce6f992bb22ad3cf67a08f3d1da638847338f5f183a3c249588b2b1ece4a7c87d90f91b8a3b4c7a08f3d1f1e39b47958ced235643dc68c8f3d1e823d7c5c58c1d1e124ac45958f67253e43ec87c8dc51da6466474b83f917523e3c6558c0f1cc6150c6d6922d1e3a4afc0068a031ed6388c7528d651d1a3ccc74984f31e41303e8d58d19181e3d7c7a092b1183a3c2494f8b2b1ece) (ReplayFast.packedGroup 6 0x1e248318df121ae3c144f792c11f7a37144329247191a49b443f8f1322063df27d3cf331daa41dc60c8f55239637c43c583c31eba435c8648fa70f1245047de90d91b8a317c9234d1f96762cc45ea4bfda0ee30645fe8f309f7b27bc7238fbd1a3e393c28d8d669be32f7c6f851cba0ee30645fe8f309c4b3fa45e78e24a12745ec8df8b3b21263afc9568b3d1e36322c84b8fcd19be2ecc5dc8c19177e4b048e54cdf96763ac48318f3519bd424e645914722f64ab459d8b3d1e36425c7e68ba91772424c5df92c0a12730648e552ad96762d7c5ae92ad212537c660c91caa37f46fc76a4bd79e623ccc5eb92aa971323fc5c44c0da41a303475951bf9e4646fc66b8e8d159e30ac6148b3b16622cf478d8c8b1be2482c901878b21a23b4c8a38b5f22b62b3c8a38b5f17be2f3c6148c2b24061e2c8688ed31d9a00347818cab10f23e148bd90771d66389486b8bad21de0c8c799904d1aa1456e78b915b228e480c7ae87891e061e2c6558acf179a08dc95c909d0a86395419f921d194635446bd90ef20b9456e8f68fcd17523aca905d20b1da537c65678ed3228e2d7c7598ba91756483475851bfa37e37c476951bf9e463b4c6458cd7237e456c76c878b1eba1e2483b8fb91caa451c80a8d50a2b746fc5e78acf1bae2cec5988b3d1e362ee495f8f0b247a3f3483b915b08ee150c5d48b71177e45ec76f8f311d622d6c8618ba517de3ccc656848b095a422411a86f31eca3c4a8e9c20b23a537c67918acf16762cc459e8f1b1916482c9018f5d0f1237c49018ecd001a30a4615878b21a23d247ae865f195621e45678bcd214a2e2c8a38e850df639d473e90f51e2537c666b914716be40546138d511be2491478b91ed1f9a2ea475952459c8e25a4922520b959e2cec59e8f1b19164afc7e68ba9228e2d7c7594b8984164aaa8dfcb3b166246fc5e78acf171211dc9058ca71c8e197c5df917b20ee3cc44fe91a107863c0c7838331167e12b48e04b3f9bae2ee47998bad17de2d2486151c1a112325459f91c0a4172dc45dd920aa37f46fc91e8f5d194e391c32f916aa4172cec59e8f1b16624afc7858fcd2416492c5d48eb10c7a4722645cc8b165e3b526aecb311aba34e45c48c0116e24552597cb2f19aa379c59d91ff1e26128428a8e7aa3ff47fc59d8b311c8632a46718d391c262dc46c64e139c86423415b86fb00122c346df8e12a3ff390c6548ce320c647fa66dcbad24a5335666a8ed49e2f3c5c66d52019e2e4802906cf1719da4832927cb7d1702493a6a8cd51213538365c08b7d1c19451e78b91469dc32df47704f1b9e2e3c6a84acf2521293df66a88f7c9e273c5c7894e7b97022df473d4be196623c2c5ea4cd5991633546f38b2f1e2e390c7468ca919822cec5988ce3247a387c66b8bdf17c22f8c60591e71e2e35448a38ca91c86461c5988ce31a72330481f8f8322ce426c003878b1eba002473f908d1996357470e8dcf1c9a417428c91431f89479e78991e70012358472c4c0b9d1a302a753cd51084e1e947538f7d1a7e440a8f3cf1716fa2e047898b311952338c69c908d1aba336c8f34e5997be00243be8e591dfe44dc6848d0321113e4e7998d231f2533565978de719163c5c5be8b811952330459d8b311c86338c91e8d391c3e335470c896913fa083c7898e591cae42346ae80cf23cd395e5be8b811676418c75886030de639ea70ccd511e2e2df45c08cd517be387c59d8b311952390c6718d391982461c8a390152136386481f8d5d1e26336c0a88e7a9edf34d46998c509c4b47bc6e28cdd1ea9479e0a88e7a9cb335445ef80090efa2f0489b8ca31a4631447998e5923ce426a81fce1f1cb2182481f87890b463d746288bfd1c49335666a89fd15d63dbc7824cd59952390c70f8ce319823e0c8b3878b1eba002473f8cd5216e3c128a1cd511d0a04348a14cd599aa395c85c8d0d18a1302e78b8b7d170232a47218b3b19c6418c7588c0b1952390c8c38ed31c3e338c6608f83000e499c70f80090efa3d7470a8f7317fa37e489b8fd71cae182470e8eb8a4cf499c73f917907ce45ac3c58f5d22ba04ac95e8e33207e1bec28d903c98173c4c37986031cf52f060048bc10ef9450e81f8e592135386672c8e1922863ae42d14d5d96e2417a6f3cde71ab9348e7288d2318163a9a6a9cd5323e1379e6f38ed29aa713fc6a94e559cb2450a6f3cacf1bce2d7c5d38eb29faf40fc7eb8e551cae43642f191369bcf3c5c8a34d539aa64a2460c91ca9e47302460891d29abb35747918ed5212a3c5c7468cb51bce13b45678dd720123c9460c907719162cbc8bd8e431ab2462c3be8eff228e2d7c8058f331e622b6c2568d852112326464a8edc9e473b4c6ae8e8d159e3c8c567916916be410459791c4a2d33c5c8a34f239a522d7c7918caf1c7e45a47ae8c7f23e22eb47594de796762cc48df923d1eba4aca6aecd5d1da93ace5df8bb92582335a6aecd5d1da63acc5678de719ad3ace78b91469bcf2e9c5af8dd71bce309a602cc192395354e6a98c052395357676a8f17212a2b3c6eb8b3b1662451c5af8d5d20123c9491e8c1920ee322c5978d5922f600243be8eff20163ccc66b8f31184e122c6f88eb31b09357678b8acf228e2d7c7699041165e4712712cd01226d37ae8e58deb1fd131fe00491bf1c7e32bc63f4f23a12a)) (q (ReplayFast.packedGroup 6 0x2e1c5e74c5798ae2f3a725ce4b179d316662c8bcf979e3afc5d791bf1c022cec6328e7b1b3e0c9466b4c65979e3afc5d7914716be3aca75fcbcf16763afc73d8c6516763afc73d8c151c122cf478d90971f9a2d3484c8ed298cb14547894ebf979e3afc59d8b3d1e36305470490971f9a2d348a38bcf237e31946698e971d8a32d48464ebf89423c4a5a6cb3b237e2f3c7008b4d182a382459d8b3d1e36425c7e68ebf19a63a5c8df8bcf1d2a319466f91b3176212849298a7d1e263fa49188d5c969b39ec66f8d9f176245ec7994e09a37e2f3c567914718ca335a60acc15159e46fc5e78e01172a335c7048325169a46b45ce8b4b177a4312669cbcf16762cf478d8cd31d9e2b3c5e791bf228e319466b4ecfa12e3f347678e7b180a2cec7678e7b203642647694c058a2a3c4a84ccbcf237e2cec84c8999180a3b1465a8d5c9d9f3b3c769508d94fa3572767d147179e2d7c5d38eb2996b12ec65a8ecf211a328c7d7501b9676406c73d91bf179e380466f8d9f176245ec799501b9d7e46fc5e78e951676319466f91b3176212845f9925314fa3c4c80d8fe91aba2fa46f592309d7f2f3c8df8b3b1d7e2e9c66f91ab179e45ec6f48f32a35746ac73d4cdf979e46fc05b83252365334e6698b3119bd305666f8b31979e2cec11d83371cf53b167628b31167a20244828c1499a72b3c8df8bcf1c022e5466b8e09064a2d348d68b4b173a2ef486251b3a366334a5e7ced519ae2f3c8df92bf1972381c01181b325563cc40898f33244233946ec84df1c4a20cc74b8cb113de12b484583311e063bca65cd2bf19723b4a6ecd2bf237e335c9108dd925163a5c70384df1c4a06cc01192ab179e3cc46728cb319be2ecc8a392ad1d6532ce76a8cb3095a451c9478f131526414476d908aa5174afc9458ed29bb34afc8df8dd9257e48045678dff19ae4afc70191bf184e2d3a6ffd17b1e6537660898e071e65480666f8bb32401488659d8cd7237e2cc49108e091bb24afc6ff8e03177a2d2c8624e07804606cc7034cb9975246fc5dd8cb8a40346fc5dd8cb8a5172ea48df8bbb19714afe95f8ed2984f46fc7048985184e4a2c5678cdea57f335c5e791bf16762cf478d92bf2402451c76a8bdf18fe46fc9478f131c7e32bc6608e1f1d2a402463091fb192e3e4c66e9159214e1e2a900cfcd2402483484b917b20ee3ff479888f7228e4a3c76b8b5f1e263a344c28eb3181a3ccc5d184ed097634647798edb17b54afe66b8bcf1bb246fc59d8b3d1e362cc495f923d24422f847e69077177e2ee46048c1122f63cc48a38ed717ea4a3c5af8d8f1d1a430c78990411e662e8c25d84ed029a3da495250a7a14e3dbc9324f939c7e32bc5e78f93244e173c25d8cb71e62459c681929ca3f73a5c9478f1317ea26148fd8bad19ee336c80d90291ca2247c9348ea097bf3b5463f8e97237e4a3c7898e3f195e330470f8bdf1d2a2cec64392ad237e38246ec8b3b130a402c613928b1e12497a643cc871eba38fc6578cc11c3e30a461592a10f160f0c8ae8f7321a2435c0d084771b863d92643ccdf190e2df45c088a7239d321e6ae8c871f02065c04d878b1e0642e48ae8f7298ff3b5463f91bf179e42049478f13195e3e0c2558e3f1d2a26148fd8bad1d52494c7398f7d015610e48f781b91306352a8f7d1ef1996073c7ee5081a2f641dc8408f3099b73a544c28cdaa1033ad47994fdd80123f748404c7f98fe4ab466f8bab1d653e067c08cf91f253d766578cc11c3e00247ae8e1522b22f0263fccaf237e2b3c63f8ed71eba3a349594c87990e325c71f8caf1982387c5ef8f9313de06e48ac878b07863d7478190ed1e0e23a419d8c47192a34d48138d411a7e35148818f609ca347bc71289ef037245647288ea70785381e7038e50980b489c6024c47988e31448678d33189e26848d34eb59c7e32bc1528eb522ca45345a2516593de45925a2ce3f195e1e2c3be8b449b1f2ee45df8d8e9d43155c2318ea0a37f46fc59d8b3d1e36322c5dc8c07212e3f346fd8baf16e22de45dd8bbf181230446d4918122fe451c66b92c116be2d7473d8d9f09fe3a6c471911513324002952d2a5200937a66f48cd69b4b36948e94c07a37e451c7698acf16be2e9c75951bf96762cf478d8c8b237e3a5c603909717c23f34694920919622eec60c917b20ee3c8c68f90a31c8e3ccc5da9181230637f4733919f1ab948266948b3b167a3c6c6458c07212e3f348df8e9719be4ab45d98bbb1e4648246f19180a33f3b348cf50a39d1a33946188f331e262ed48514d299676322c6038be1237e3c8c59d8b3d1e36425c7e68ebf175234a46538e971662391c5ea8ebf17523a5c5dd8c09182245ec849918297ab337c5dd8bd5230646047848e671bfa46646ae829d1fea3b367ae8ecd1e9223a40068c42980f46fc8a38c071e45428e5f987f92051301e5678b5f1bae2ee45df917b1a3e3ccc5f990c3175a3b4a68fcc111812347a904cbbf181230448bd92091e66347e3f388611d41424e2a58e2505060c0475051bf967646fc5f09093228e3c8c8bd8d1e9887310c60390a29a3f2cec59e8f1b1916425c7e68d1f1d1a25a44fe820f1e2630647988f330ff22e245da925c9a3f3b4c6458d1f1e123e9c76a8b3b167a3c6c5df907718323d5484b8fcd1752391c5dc91cb0f160f0c7ae90c91942) (ReplayFast.packedGroup 4 0x392c74e866d001223a48f04e4b9daa315c62c8bcf1c96451c8f88bd3162a3a74004920d224638fc6548ed3174e437462580cb1c8649ac62a8b8723e238fc5948d3914fa417a935d26b21be282c6cb907b1e2612ec21c80eb09b60e447be8fe322ee494471492651a6a42ba86ece3f21ba38fc9358e0d21bd49ae8f88e3f1cf626646ae4e0d903e26647064e43979e451c8f88e9d0012483471f8e431d2a49aa8f8cacf1c7e451c5af8ed3174e3aca74ace9523e23a545d88e9725121ccc6a98e3d1c49437662a8b291a7229f486e4e3f9c7e344c76a4e3f97c2483476a8bcf1c7e2f4c3c58ca719f23b4c62b8c59179e329c71f8bd30f16448c8858e9d246632bc8b5520d979e48349514be197c22de48504d139a263b4c7858acf228e2d7c6eb8c1920ee3024608917b1b1e3da475a8f309a27344c84a8ed3179e41dc60c917b1e622b3c5948b2b1e363f346eb914716be30346c78c4b1a760a948f68f170976465a785ced3170e2f3c60c9077159e45ec7988b291e162de48e18c11181232a46eb914716be3acc6c78bab1ed212b475880cb10f2476c4048d88a3b73c5c5a891da995f315c5e78e4b1c7e32bc70f8009053a0f9c65e8fe318e631d485890731a0233d48595233979e2f4c3c586632465363e8bd8d8f1e65315662a8bce970f))) (q (q (ReplayFast.packedGroup 3 0x483676a91f1179e48345f08acf228e2d7c76991f117523aca5f0cbd317c22c543c585fd1d3a35746fe91f120ee45ec60c8c0917763b4c8a38ba91b5246047128e971e662f3c6558c4b19ca20cc84582ff1d3d3cce7998da517e62ff474689fd17ad3a765e78bd30f163a74474866d1c8a3fd4199829d23c548369068be1194e2e1a6aed0df1ab92e1e5e78c59170e315c8f88d9525462de45dd90a122aa46ec6fe8bb30c7a45fa653d17b18b22f3c62b8ca717a61e2c6ca8b79183241dc85091bb1862493c7894c31986237e26d2d1f102263692906ced323e22b3c5d4914716be3aca701ce0323e33b545e791f1241a) (ReplayFast.packedGroup 2 0x367c6cb83d92419389676a8cab189638946cb84a12419365e6cb80eb1e25315e62b8ee11729367e9068baf1bf6367a625cc4b179d365e6cb8bd316292e565ca8c591b292f4e5ca8bd3179d2e565ca8e031bf62ebc5df8bbd159e2d245a590c3218a2f9466b4bafa41a2ebc8f84dfba41a37ec8f84b95972a)) (q (ReplayFast.packedGroup 1 0x32ac73d4c4b9896315e8508c57228e2d745d78eb29ccf399c5dd8dfb23e22ebc8bf50b7a16e37146d4cbbb23e237ec5d78da8a1432de48504e7b9cf6) (ReplayFast.packedGroup 0 0x22f636a48508c4b1cce42dc62b8ed51c4a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x1000000000000000010000000040000000000800000000000200 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1000000000000000010000000040000000000800000000000200 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro d mem z inj adj ends l holes seen dbl _s _n orient j0 j1 j2 j3 j4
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
  have b102 : plus l z d 102 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 102 = true ↔ _s 37 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact Bool.eq_false_iff.mpr (fun a => (j4.mp) (eq.mp a))
  exact peel_all [9,59,102,136,204] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl <;> simp [b4,b29,b51,b68,b102]) rfl
