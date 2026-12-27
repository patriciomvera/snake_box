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
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 100615582834823)) (.fork (leaf 70927023611969) (leaf 141303419248833))) (.fork (.fork (leaf 52228882915343) (leaf 478275953455)) (leaf 1188499817268446144018875940960))) (.fork (.fork (.fork (leaf 54860307) (leaf 4473271)) (leaf 136905372803303)) (.fork (.fork (leaf 136905641205941) (leaf 673482905652448238364382052364)) (leaf 16512106102483017787)))) (.fork (.fork (.fork (.fork (leaf 95119232770093) (leaf 1228113899115955198964373520496)) (leaf 437603017411)) (.fork (.fork (leaf 107211712913411) (leaf 136904835670185)) (leaf 136901614280857))) (.fork (.fork (.fork (leaf 102815008776219) (leaf 54155709)) (leaf 4538785)) (.fork (.fork (leaf 96214716899371) (leaf 86322064891931)) (leaf 18143888220177))))) (.fork (.fork (.fork (.fork (.fork (leaf 57842559) (leaf 136904835899593)) (.fork (leaf 55530505150469) (leaf 33538661785629))) (.fork (.fork (leaf 57056031) (leaf 137996964552763)) (leaf 990414901474535384244131266576))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 70926889607277)) (leaf 4489643)) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 56875785)) (leaf 68725718491165)))) (.fork (.fork (.fork (.fork (leaf 443912020691) (leaf 767577834835439091427274178582)) (leaf 4522421)) (.fork (.fork (leaf 469013799703) (leaf 119311307448473)) (leaf 1129071441495734758279361364040))) (.fork (.fork (.fork (leaf 62129454063689) (leaf 54712833)) (leaf 46843117578)) (.fork (.fork (leaf 130303739076653) (leaf 53332555702301)) (leaf 53746059))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 12 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 29 61 125 (by decide) true) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩,(incC true 4 8 4 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 29, 125] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 8 16 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 25 50 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 52, 56] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,(monoC true 6 2 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 1188499817268455153417690808416)) (.fork (leaf 1223161534422098876556561989742) (leaf 54499815))) (.fork (.fork (leaf 139105067229307) (leaf 1030033819615609698665949691936)) (leaf 101717107974313))) (.fork (.fork (.fork (leaf 109412615250051) (leaf 140203907735759)) (leaf 1168690358493065901385463300184)) (.fork (.fork (leaf 54909465) (leaf 4538775)) (leaf 70927023808625)))) (.fork (.fork (.fork (.fork (leaf 141303419363561) (leaf 792339658304644129070137147424)) (leaf 1104319288879598739917588643902)) (.fork (.fork (leaf 58384665) (leaf 66528037642341)) (leaf 25839664226311))) (.fork (.fork (.fork (leaf 51809779796) (leaf 53614971)) (leaf 439079592649)) (.fork (.fork (leaf 136904298930329) (leaf 4268551)) (leaf 681))))) (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 4587979)) (.fork (leaf 85214231748619) (leaf 4456849))) (.fork (.fork (leaf 135805190037703) (leaf 109411541508227)) (leaf 4358453))) (.fork (.fork (.fork (leaf 455724622579) (leaf 131404458745903)) (leaf 4588031)) (.fork (.fork (leaf 4407767) (leaf 117110136348821)) (leaf 1247920940039705221737177612408)))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 5014111)) (leaf 102814739554331)) (.fork (.fork (leaf 4489679) (leaf 42334217674757)) (leaf 4309293))) (.fork (.fork (.fork (leaf 1124119076801887445821395845190) (leaf 469416502039)) (leaf 629)) (.fork (.fork (leaf 141303956250817) (leaf 72020360585219)) (leaf 4276579))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100, 124, 76, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 12 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 11 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(monoC true 5 5 (by decide))⟩,(incC true 5 11 4 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 29, 77, 93] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide)) (by decide +kernel)),(incC true 25 50 10 (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [9, 17, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 101716973625397) (leaf 80823165411331)) (.fork (leaf 112711552868493) (leaf 56515293))) (.fork (.fork (leaf 129207851573347) (leaf 55974555)) (leaf 105015105904687))) (.fork (.fork (.fork (leaf 53332555800661) (leaf 472235418401)) (leaf 827006209981051255601953816590)) (.fork (.fork (leaf 140203907735727) (leaf 58219437)) (leaf 113811198828687)))) (.fork (.fork (.fork (.fork (leaf 55384659) (leaf 16512158879041937563)) (leaf 80823433846787)) (.fork (.fork (leaf 1104319288916514748262704726078) (leaf 4489633)) (leaf 74225826193411))) (.fork (.fork (.fork (leaf 132505178579145) (leaf 66527500738633)) (leaf 62129454227497)) (.fork (.fork (leaf 439213826761) (leaf 46173003905)) (leaf 26941189365777))))) (.fork (.fork (.fork (.fork (.fork (leaf 42548682827) (leaf 4440565)) (.fork (leaf 138003407855771) (leaf 138003542139035))) (.fork (.fork (leaf 44964896879) (leaf 119311441764563)) (leaf 841863303177095435342177665044))) (.fork (.fork (.fork (leaf 4506029) (leaf 123709890863261)) (leaf 965653078595662189055595044870)) (.fork (.fork (leaf 911196409186092210184164016208) (leaf 1247920940039705221737177874552)) (leaf 56859399)))) (.fork (.fork (.fork (.fork (leaf 54225993848) (leaf 141304224751857)) (leaf 122606352326811)) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 58384671)) (leaf 4522465))) (.fork (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 135805324288227)) (leaf 72022507970563)) (.fork (.fork (leaf 437334549187) (leaf 47380054034)) (leaf 99513654485043))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 15 3 (by decide)),(carry (Higher.Glued.phaseV h.ord t d 125 109 77 (by decide) true) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 5 11 5 (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,(monoC true 23 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(endC h 14 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 4 8 2 (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 37933755179011)) (.fork (leaf 55073325) (leaf 70926889590881))) (.fork (.fork (leaf 55220799) (leaf 88521223397525)) (leaf 4596271))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 4211027)) (leaf 129208120270947)) (.fork (.fork (leaf 95115071037453) (leaf 40134926082057)) (leaf 85221614641283)))) (.fork (.fork (.fork (.fork (leaf 87421576536091) (leaf 4243757)) (leaf 138004481663099)) (.fork (.fork (leaf 453979579121) (leaf 1138976170440675999679115264076)) (leaf 4456945))) (.fork (.fork (.fork (leaf 114912723574861) (leaf 4407683)) (leaf 136904298930377)) (.fork (.fork (leaf 4243811) (leaf 140202699514015)) (leaf 4235779))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200551768223) (leaf 139105066262651)) (leaf 1059748007188411278803332268172)) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 57072417)) (leaf 96218475782191))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 16404006515675783203)) (leaf 138001394393243)) (.fork (.fork (leaf 45636067449) (leaf 112707257475149)) (leaf 117110136316053)))) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 96218744414351)) (leaf 53331750395977)) (.fork (.fork (leaf 132506789404841) (leaf 469148033815)) (leaf 35736342700049))) (.fork (.fork (.fork (leaf 4407775) (leaf 1188499817268455151218130681952)) (leaf 469282267927)) (.fork (.fork (leaf 1188499817268455153417153937504) (leaf 455321920243)) (leaf 58384695))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 14 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) true) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)),(incC true 25 50 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(incC true 25 50 9 (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(incC true 16 32 4 (by decide +kernel))⟩,(endC h 26 true (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 66528306044981)) (.fork (leaf 132506789388457) (leaf 1129071441495734758279226654792))) (.fork (.fork (leaf 4538779) (leaf 70927023743041)) (leaf 931005867666333555936184696888))) (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 29140078338053)) (leaf 645)) (.fork (.fork (leaf 4473267) (leaf 4538831)) (leaf 56351433)))) (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 136904298930389)) (leaf 1228113899115955198964373258352)) (.fork (.fork (leaf 130307497500845) (leaf 443375084243)) (leaf 54122937))) (.fork (.fork (.fork (leaf 4227393) (leaf 475188568873)) (leaf 4440573)) (.fork (.fork (leaf 53823291506) (leaf 1010224360840251973481320742936)) (leaf 8246941245443))))) (.fork (.fork (.fork (.fork (.fork (leaf 123709890961621) (leaf 44025258081)) (.fork (leaf 57729259741193) (leaf 1030033818471898054197563752480))) (.fork (.fork (leaf 56122029) (leaf 26)) (leaf 4456953))) (.fork (.fork (.fork (leaf 44535523155985) (leaf 128108474425541)) (leaf 55253571)) (.fork (.fork (leaf 4456839) (leaf 133606435217507)) (leaf 4538755)))) (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 4334095)) (leaf 434515632827)) (.fork (.fork (leaf 62125695672361) (leaf 46574649350)) (leaf 14844816416771))) (.fork (.fork (.fork (leaf 141302345441441) (leaf 58384687)) (leaf 114912724066449)) (.fork (.fork (leaf 52212482138) (leaf 140203907735783)) (leaf 471966950177))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 20 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,(monoC true 8 3 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 19 4 (by decide)),(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩,(monoC true 14 6 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩,(incC true 2 4 3 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [108, 128, 80] (by decide)) (by decide +kernel)),(endC h 22 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,(incC true 27 55 7 (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85214231748627) (leaf 931005867666333557036501631032)) (.fork (leaf 4424129) (leaf 11545744547843))) (.fork (.fork (leaf 49796268086) (leaf 4473305)) (leaf 111610833232003))) (.fork (.fork (.fork (leaf 4506095) (leaf 133606166782051)) (leaf 1015176725534081272640691126410)) (.fork (.fork (leaf 58384725) (leaf 30239724216359)) (leaf 55827081)))) (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 58384657)) (leaf 114912858284177)) (.fork (.fork (leaf 4292909) (leaf 1084509830141125496230477217846)) (leaf 123710025162911))) (.fork (.fork (.fork (leaf 42145980485) (leaf 123708011454623)) (leaf 123705863954577)) (.fork (.fork (leaf 4342091) (leaf 119311441272983)) (leaf 62128917192783))))) (.fork (.fork (.fork (.fork (.fork (leaf 16404059292234702979) (leaf 55530236715013)) (.fork (leaf 35738356211759) (leaf 4555257))) (.fork (.fork (leaf 42682916941) (leaf 911196409186092210183895384112)) (leaf 911196409186092209084383756336))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 70926084087873)) (leaf 128106595147973)) (.fork (.fork (leaf 15940171481205268579) (leaf 121510330736797)) (leaf 4571563)))) (.fork (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 62127843418185)) (leaf 5014110)) (.fork (.fork (leaf 131403384971431) (leaf 53328528744465)) (leaf 55433817))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 138004750229731)) (leaf 130306960629957)) (.fork (.fork (leaf 4538777) (leaf 1158785629363652716749034913876)) (leaf 114909770817679))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 10] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,(monoC true 17 8 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 116] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 119] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)) (by decide +kernel))⟩,(monoC true 15 6 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 118] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 104] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 140200551833775)) (.fork (leaf 99517816021045) (leaf 1105924))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 4489695)) (leaf 85214231765019))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 38521659407)) (leaf 40134925950981)) (.fork (.fork (leaf 64328477483107) (leaf 96211495673871)) (leaf 96218610196615)))) (.fork (.fork (.fork (.fork (leaf 4538759) (leaf 4342033)) (leaf 132507057627309)) (.fork (.fork (leaf 54663675) (leaf 846815668756377456688769843222)) (leaf 4473301))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 1084492905179650891422031331382)) (leaf 1084509830362490931464203714614)) (.fork (.fork (leaf 57613155) (leaf 53331750412305)) (leaf 1208304440598833875863278518376))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 134702322573365)) (.fork (leaf 105015105871919) (leaf 4276581))) (.fork (.fork (leaf 96210421899303) (leaf 55237185)) (leaf 4555235))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 911196409186092210184164016176)) (leaf 911196408632676376074215096368)) (.fork (.fork (leaf 131403384741935) (leaf 97318390292525)) (leaf 127008828055651)))) (.fork (.fork (.fork (.fork (leaf 43219853397) (leaf 901291679798411096616602468428)) (leaf 66526426767385)) (.fork (.fork (leaf 42686259806) (leaf 114912724066501)) (leaf 58384669))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 53385567)) (leaf 18143619768329)) (.fork (.fork (leaf 4407711) (leaf 137997098901595)) (leaf 4473289))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123710025212121) (leaf 70926889590897)) (.fork (leaf 130) (leaf 136904835899561))) (.fork (.fork (leaf 109411004637315) (leaf 55531042054213)) (leaf 56892171))) (.fork (.fork (.fork (leaf 119310502125765) (leaf 4506027)) (leaf 48934106603603)) (.fork (.fork (leaf 50601672770) (leaf 4563499)) (leaf 123705863905425)))) (.fork (.fork (.fork (.fork (leaf 103915996946589) (leaf 55417431)) (leaf 4210967)) (.fork (.fork (leaf 53205321) (leaf 22541666164743)) (leaf 106114751766697))) (.fork (.fork (.fork (leaf 4407727) (leaf 29139004497941)) (leaf 120407194820635)) (.fork (.fork (leaf 123709085556881) (leaf 138005287166179)) (leaf 55777923))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595529) (leaf 437737251523)) (leaf 100615985488007)) (.fork (.fork (leaf 22541129293831) (leaf 1163730740281207899548793618518)) (leaf 85218258313243))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 18143082815497)) (leaf 443509318355)) (.fork (.fork (leaf 136905775308983) (leaf 1064700371882249584611597336622)) (leaf 5021748)))) (.fork (.fork (.fork (.fork (leaf 56728311) (leaf 54628696190)) (leaf 141304358985975)) (.fork (.fork (leaf 647) (leaf 16084304263614980227)) (leaf 1064700371882249584611865968782))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 931005867666333557035696324664)) (leaf 138004616012003)) (.fork (.fork (leaf 58399683) (leaf 66528305913909)) (leaf 1158778375661147563935220793428))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(monoC true 17 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(incC true 4 8 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (dblC h 25 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 22 8 (by decide)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 53401953)) (.fork (leaf 70926621089897) (leaf 119311441666201))) (.fork (.fork (leaf 112707257344075) (leaf 131403384971407)) (leaf 445254361817))) (.fork (.fork (.fork (leaf 123709085524113) (leaf 1183547452611514839356069363806)) (leaf 457066963705)) (.fork (.fork (leaf 57662313) (leaf 985462537371051437238592258062)) (leaf 4506089)))) (.fork (.fork (.fork (.fork (leaf 130303738617901) (leaf 13745036271623)) (leaf 68727329169461)) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 45099130993)) (leaf 671))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 62127843434569)) (leaf 107211175518211)) (.fork (.fork (leaf 127007083520135) (leaf 68726792429613)) (leaf 88521357615255))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303738880045) (leaf 106115288703145)) (.fork (leaf 4506001) (leaf 30239724199943))) (.fork (.fork (leaf 85216110829595) (leaf 1049828770395719859609753681960)) (leaf 95111044505643))) (.fork (.fork (.fork (leaf 54139323) (leaf 124808731320451)) (leaf 124808194449539)) (.fork (.fork (leaf 4972718) (leaf 64328745918563)) (leaf 99513654550581)))) (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 53328528777233)) (leaf 767577834835439090877182820374)) (.fork (.fork (leaf 851768033450251791294590943256) (leaf 87421577420827)) (leaf 139104127393965))) (.fork (.fork (.fork (leaf 56367819) (leaf 137997233135739)) (leaf 4588001)) (.fork (.fork (leaf 1158785629363652716749034520660) (leaf 4465183)) (leaf 138005152948451))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 54, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 119] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨⟨(monoC true 27 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 33, 65, 97] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 8 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (dblC h 22 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1163737994057486516208356474966) (leaf 54483429)) (.fork (leaf 56908557) (leaf 127005338427527))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 39058595863)) (leaf 67624193450011))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 59930430972003)) (leaf 4587977)) (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 649)) (leaf 136904835915977)))) (.fork (.fork (.fork (.fork (leaf 57236277) (leaf 54548973)) (leaf 792339658304644129070137081888)) (.fork (.fork (leaf 130303739125805) (leaf 127008828350631)) (leaf 5218380))) (.fork (.fork (.fork (leaf 55450203) (leaf 1138976170883411369896697168012)) (leaf 1138976170883411369896697167948)) (.fork (.fork (leaf 4456905) (leaf 135804250415303)) (leaf 96217938927759))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 466194883345)) (.fork (leaf 101716973658265) (leaf 140204577906811))) (.fork (.fork (leaf 55614063) (leaf 35736342749209)) (leaf 91819355463811))) (.fork (.fork (.fork (leaf 42817151055) (leaf 26941189365801)) (leaf 70926620958785)) (.fork (.fork (leaf 128107132035271) (leaf 4440501)) (leaf 58384727)))) (.fork (.fork (.fork (.fork (leaf 472101184289) (leaf 54319569)) (leaf 1010224360840251973481320841240)) (.fork (.fork (leaf 100617059377319) (leaf 767577834835439091427274276902)) (leaf 4506085))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 4391297)) (leaf 436126442177)) (.fork (.fork (leaf 76425118900227) (leaf 141304224768237)) (leaf 4358465))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 25 6 (by decide)),(monoC true 10 7 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)) (by decide +kernel))⟩,(carry (dblC h 37 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 15 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 116] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,(endC h 42 true (by decide))⟩⟩⟩,⟨⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(monoC true 9 4 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 5 (by decide)) (by decide +kernel))⟩,(incC true 3 7 4 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 4571545)) (.fork (leaf 1030033819615609698666218127392) (leaf 140200551833759))) (.fork (.fork (leaf 137996964618299) (leaf 43891023967)) (leaf 96214716899343))) (.fork (.fork (.fork (leaf 4407763) (leaf 4440499)) (leaf 123705863938193)) (.fork (.fork (leaf 464852542219) (leaf 53332287348821)) (leaf 4506063)))) (.fork (.fork (.fork (.fork (leaf 41206341687) (leaf 102814874558491)) (leaf 69826572574767)) (.fork (.fork (leaf 7194383321030331514884) (leaf 76424849481731)) (leaf 846815668756404478836625424406))) (.fork (.fork (.fork (leaf 58384681) (leaf 455858856691)) (leaf 1005271996146377638875499642902)) (.fork (.fork (leaf 4588017) (leaf 113810124972175)) (leaf 62129722466349))))) (.fork (.fork (.fork (.fork (.fork (leaf 713101823203087120943374598160) (leaf 57826173)) (.fork (leaf 1223161534459014884902752075886) (leaf 56924943))) (.fork (.fork (leaf 442301211343) (leaf 4588003)) (leaf 95115071070253))) (.fork (.fork (.fork (leaf 4538837) (leaf 432904823479)) (leaf 35736342749201)) (.fork (.fork (leaf 4571549) (leaf 58384737)) (leaf 48185458718)))) (.fork (.fork (.fork (.fork (leaf 55794309) (leaf 4587991)) (leaf 39033266823171)) (.fork (.fork (leaf 106115691372719) (leaf 4440571)) (leaf 54680061))) (.fork (.fork (.fork (leaf 476933612333) (leaf 42280214599)) (leaf 4522491)) (.fork (.fork (leaf 68727597867061) (leaf 125909316690019)) (leaf 4440451))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 29, 125] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 22 44 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 19 true (by decide)),(incC true 16 32 8 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 67, 91, 107, 11] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩⟩,⟨⟨(incC true 7 14 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 17 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,(monoC true 11 4 (by decide))⟩⟩,⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44562194537) (leaf 140204578693311)) (.fork (leaf 4424105) (leaf 4456903))) (.fork (.fork (leaf 40132468775) (leaf 1109252612881106658073752371264)) (leaf 131407143362735))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 58384719)) (leaf 132505178546321)) (.fork (.fork (leaf 70926889607261) (leaf 577)) (leaf 827006209390692394298373619726)))) (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 1119166712108022117865006071876)) (leaf 134705007239381)) (.fork (.fork (leaf 4571573) (leaf 123705863954585)) (leaf 470758843163))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 16476112489837125755)) (leaf 136904835801289)) (.fork (.fork (leaf 129207986053219) (leaf 4440525)) (leaf 4506087))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644127970357018656) (leaf 4456873)) (leaf 69827243729007)) (.fork (.fork (leaf 88521357598865) (leaf 66526963769429)) (leaf 1163737994057491022557568221270))) (.fork (.fork (.fork (leaf 40133852209159) (leaf 1208304440340565946931072008296)) (leaf 69823350956063)) (.fork (.fork (leaf 443643552467) (leaf 57219891)) (leaf 4424117)))) (.fork (.fork (.fork (.fork (leaf 132507192058063) (leaf 1124119076801887445271303995462)) (leaf 58186665)) (.fork (.fork (leaf 457201197817) (leaf 62126769446957)) (leaf 122606218076311))) (.fork (.fork (.fork (leaf 53926305) (leaf 54368727)) (leaf 141304224555201)) (.fork (.fork (leaf 62127843385361) (leaf 437468783299)) (leaf 103915459813421))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 122] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) true) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 8 16 5 (by decide +kernel)),(monoC true 25 5 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(incC true 17 35 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 7 2 (by decide)),(monoC true 9 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (leaf 470356140827)) (.fork (leaf 655) (leaf 132507057823917))) (.fork (.fork (leaf 48453926946) (leaf 16084238292916330507)) (leaf 4407799))) (.fork (.fork (.fork (leaf 154) (leaf 139104933028021)) (leaf 29140078370853)) (.fork (.fork (leaf 1168683104938148213610415063128) (leaf 1242968575382764907675556167798)) (leaf 124801348558915)))) (.fork (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 1129071441200555326253214793800)) (leaf 106114751783085)) (.fork (.fork (leaf 56548065) (leaf 62127843434573)) (leaf 140204444672231))) (.fork (.fork (.fork (leaf 54696447) (leaf 4465183)) (leaf 69827243532351)) (.fork (.fork (leaf 55761537) (leaf 106115557138605)) (leaf 66526963769417))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 112711552966797)) (.fork (leaf 593) (leaf 103916265447477))) (.fork (.fork (leaf 136901614280873) (leaf 841863304062557166928214507588)) (leaf 250))) (.fork (.fork (.fork (leaf 4522401) (leaf 134702322327605)) (leaf 40669405231)) (.fork (.fork (leaf 53330676293663) (leaf 55040553)) (leaf 132507191861423)))) (.fork (.fork (.fork (.fork (leaf 96211495673895) (leaf 57252663)) (leaf 114912724033613)) (.fork (.fork (leaf 16516610251866202171) (leaf 4227369)) (leaf 46440415236))) (.fork (.fork (.fork (leaf 4587983) (leaf 4555259)) (leaf 4407719)) (.fork (.fork (leaf 95117218521101) (leaf 464584073995)) (leaf 68725987057741))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(incC true 26 52 6 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 76, 44] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 91, 59] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 33, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 11 5 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 17 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 29 61 125 (by decide) false) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119307817394327) (leaf 127005875364007)) (.fork (leaf 133605897822307) (leaf 53332287348761))) (.fork (.fork (leaf 4506083) (leaf 51132727140421)) (leaf 134705544077493))) (.fork (.fork (.fork (leaf 467537224469) (leaf 132506252353681)) (leaf 46732801122309)) (.fork (.fork (leaf 4555179) (leaf 139104664461493)) (leaf 43488321625)))) (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 95119232573485)) (leaf 72019286728707)) (.fork (.fork (leaf 47834058006599) (leaf 140202833862863)) (leaf 4260129))) (.fork (.fork (.fork (leaf 435992208065) (leaf 132504104607917)) (leaf 106114751766673)) (.fork (.fork (leaf 464449839883) (leaf 643)) (leaf 475322802985))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065858587) (leaf 4424081)) (leaf 473846227747)) (.fork (.fork (leaf 53565813) (leaf 4489711)) (leaf 4456943))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 119311039013063)) (leaf 16408510665058967587)) (.fork (.fork (leaf 44531361882121) (leaf 53025075)) (leaf 742796666782183246296282071052)))) (.fork (.fork (.fork (.fork (leaf 99509627953189) (leaf 125906229502117)) (leaf 54303183)) (.fork (.fork (leaf 141304358985951) (leaf 67627817787491)) (leaf 1178595087991454503742496538716))) (.fork (.fork (.fork (leaf 43756789853) (leaf 140200686117023)) (leaf 822024830477183337389646970892)) (.fork (.fork (leaf 53331750035473) (leaf 135805726941411)) (leaf 132505178579089))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 22 44 6 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,(incC true 29 59 10 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩,(incC true 28 56 10 (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) false) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 40] (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩,(monoC true 9 3 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 133)) (.fork (leaf 101716972740661) (leaf 1188490447982663666200514658400))) (.fork (.fork (leaf 122) (leaf 441898509007)) (leaf 136905372803301))) (.fork (.fork (.fork (leaf 601) (leaf 4505987)) (leaf 68725718556749)) (.fork (.fork (leaf 127008828317795) (leaf 15971647750865510403)) (leaf 96218744414255)))) (.fork (.fork (.fork (.fork (leaf 53328528777241) (leaf 124802288082979)) (leaf 56531679)) (.fork (.fork (leaf 123709085573265) (leaf 4522453)) (leaf 118209782210711))) (.fork (.fork (.fork (leaf 4374829) (leaf 42951385169)) (leaf 35737953542169)) (.fork (.fork (leaf 132503030833297) (leaf 124806046703747)) (leaf 138001260044443))))) (.fork (.fork (.fork (.fork (.fork (leaf 470490374939) (leaf 134702322065461)) (.fork (leaf 747768374289135386171611070478) (leaf 55531042086981))) (.fork (.fork (leaf 4587973) (leaf 53332690001999)) (leaf 103915996749877))) (.fork (.fork (.fork (leaf 1203352075904991068102371623014) (leaf 4538781)) (leaf 57088803)) (.fork (.fork (leaf 141304358969569) (leaf 97318389293101)) (leaf 55024167)))) (.fork (.fork (.fork (.fork (leaf 440421933773) (leaf 56335047)) (leaf 35737416605737)) (.fork (.fork (leaf 113811198697607) (leaf 4555237)) (leaf 97318390243373))) (.fork (.fork (.fork (leaf 118211661586583) (leaf 53332555735117)) (leaf 131407277777123)) (.fork (.fork (leaf 4506031) (leaf 4571559)) (leaf 46732801155093))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [57, 17, 113] (by decide)) (by decide +kernel))⟩,(monoC true 21 7 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 91, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 26 52 7 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩,(monoC true 13 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),(monoC true 20 6 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 99, 75] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131406606491847) (leaf 4407751)) (.fork (leaf 140204713140347) (leaf 871577492225609516479219892256))) (.fork (.fork (leaf 4407791) (leaf 990405230067978467210733617168)) (leaf 42336097181701))) (.fork (.fork (.fork (leaf 460020114175) (leaf 140204578791547)) (leaf 58384717)) (.fork (.fork (leaf 55269957) (leaf 4407755)) (leaf 40134926016521)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 4555189)) (leaf 55401045)) (.fork (.fork (leaf 4358513) (leaf 67626072694811)) (leaf 136903762026697))) (.fork (.fork (.fork (leaf 62125695672337) (leaf 4292929)) (leaf 45631544647683)) (.fork (.fork (leaf 58384693) (leaf 57629541)) (leaf 66524279119913))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005875298439) (leaf 1138976170883411369896294056012)) (leaf 635)) (.fork (.fork (leaf 67626206978075) (leaf 85216110796819)) (leaf 132506789159081))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 679)) (leaf 70926621139049)) (.fork (.fork (leaf 58022805) (leaf 141304358904033)) (leaf 4473223)))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 4456855)) (leaf 62129453998121)) (.fork (.fork (leaf 55528894341157) (leaf 4424089)) (leaf 35737416605713))) (.fork (.fork (.fork (leaf 4424153) (leaf 4456951)) (leaf 461765157637)) (.fork (.fork (leaf 96218744217647) (leaf 4489631)) (leaf 4440517))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [99, 111, 119] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨⟨(monoC true 14 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 15 4 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨⟨(endC h 25 true (by decide)),(monoC true 27 8 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 29, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 42414448713)) (.fork (leaf 85214097530891) (leaf 99517815234611))) (.fork (.fork (leaf 4440523) (leaf 7147429601283)) (leaf 985462536780692576485103419406))) (.fork (.fork (.fork (leaf 95119231787051) (leaf 43354087511)) (leaf 4407703)) (.fork (.fork (leaf 106113677861009) (leaf 124801348558883)) (leaf 812149115899509319876720771140)))) (.fork (.fork (.fork (.fork (leaf 138005018271867) (leaf 470624609051)) (leaf 121509793341517)) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 56154801)) (leaf 871577492225609516479488393296))) (.fork (.fork (.fork (leaf 56679153) (leaf 1143923699357457876775989264462)) (leaf 58006419)) (.fork (.fork (leaf 693292364427837485998026178580) (leaf 128107668906183)) (leaf 112705109794829))))) (.fork (.fork (.fork (.fork (.fork (leaf 72022508068867) (leaf 55990941)) (.fork (leaf 4473315) (leaf 53975463))) (.fork (.fork (leaf 70926889525313) (leaf 4473337)) (leaf 55056939))) (.fork (.fork (.fork (leaf 141302345490649) (leaf 688339999733882083300511727622)) (leaf 140204578857083)) (.fork (.fork (leaf 53332689936415) (leaf 1109271653573455062323789299776)) (leaf 38655893521)))) (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 53188935)) (leaf 615)) (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 107212249784323)) (leaf 16476099295160590435))) (.fork (.fork (.fork (leaf 4456857) (leaf 132506252353741)) (leaf 4260161)) (.fork (.fork (leaf 4588027) (leaf 99509896421429)) (leaf 4424141))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 17, 113] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 70, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 22 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 116] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 6, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [9, 33, 65] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,(monoC true 13 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 128] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 747768376060085868192602603558) (leaf 131405532487823)) (.fork (leaf 88521223397517) (leaf 4555255))) (.fork (.fork (leaf 95111044505613) (leaf 57809787)) (leaf 653))) (.fork (.fork (.fork (leaf 52828443) (leaf 4407707)) (leaf 4497955)) (.fork (.fork (leaf 137997233119323) (leaf 457335431929)) (leaf 15976151900248694787)))) (.fork (.fork (.fork (.fork (leaf 105014166282395) (leaf 4456929)) (leaf 80814775779332)) (.fork (.fork (leaf 72022507954179) (leaf 53286355050)) (leaf 1084509830362490931463398277174))) (.fork (.fork (.fork (leaf 4588005) (leaf 4374817)) (leaf 4342049)) (.fork (.fork (leaf 4432411) (leaf 4555261)) (leaf 123709890961617))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 121506840682651)) (.fork (leaf 136905372803273) (leaf 55089711))) (.fork (.fork (leaf 118208171532423) (leaf 52642485)) (leaf 123709890928845))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 141304358969585)) (leaf 123710025179351)) (.fork (.fork (leaf 85218258542619) (leaf 23641312026627)) (leaf 1049843277800734667185996234792)))) (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 113810124955783)) (leaf 68726792233005)) (.fork (.fork (leaf 44535388905489) (leaf 625)) (leaf 4268551))) (.fork (.fork (.fork (leaf 15976165094388424707) (leaf 141303956250849)) (leaf 4210999)) (.fork (.fork (leaf 123709622509721) (leaf 130304812884013)) (leaf 47245819920))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩,(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 1 1 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩,(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(monoC true 13 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 107] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [29, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel))⟩,(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39729766433) (leaf 138004481728683)) (.fork (leaf 53959077) (leaf 4260113))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 101717107974297)) (leaf 140204578889919))) (.fork (.fork (.fork (leaf 139105066770555) (leaf 22541666230281)) (leaf 138005018599603)) (.fork (.fork (leaf 4440475) (leaf 105015105904783)) (leaf 54335955)))) (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 817101480593356630685620125706)) (leaf 1129071441495703231432567619656)) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 57990033)) (leaf 4440493))) (.fork (.fork (.fork (leaf 136905775456473) (leaf 53689057392)) (leaf 4407783)) (.fork (.fork (leaf 123709890896077) (leaf 141302345474265)) (leaf 4456919))))) (.fork (.fork (.fork (.fork (.fork (leaf 53418339) (leaf 1030033819615609698666218192928)) (.fork (leaf 91818818592899) (leaf 112705378295877))) (.fork (.fork (leaf 141302345490653) (leaf 124807791796355)) (leaf 139105067163771))) (.fork (.fork (.fork (leaf 4424189) (leaf 4407687)) (leaf 52822711)) (.fork (.fork (leaf 112707257344069) (leaf 1049843277800703140339202981928)) (leaf 1109271653573446052925511303232)))) (.fork (.fork (.fork (.fork (leaf 135804115935383) (leaf 26941055115281)) (leaf 468879565591)) (.fork (.fork (leaf 461496689413) (leaf 72019286745091)) (leaf 4571535))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 100615985504407)) (leaf 130304007577645)) (.fork (.fork (leaf 121509793800269) (leaf 4374849)) (leaf 136903761928345))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 71] (by decide)) (by decide +kernel))⟩,(monoC true 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 108] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 128] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 4 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩,(incC true 1 2 1 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 54, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel))⟩,(incC true 25 50 6 (by decide +kernel))⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488327712) (leaf 131403384971311)) (.fork (leaf 4497955) (leaf 85218258296859))) (.fork (.fork (leaf 134702591025205) (leaf 466060649233)) (leaf 52231030431771))) (.fork (.fork (.fork (leaf 1163737994057491022557568614486) (leaf 1247918824308831417896466317432)) (leaf 54876693)) (.fork (.fork (leaf 4522451) (leaf 4571571)) (leaf 440690401997)))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 121510599237781)) (leaf 4227373)) (.fork (.fork (leaf 42334217707533) (leaf 4489713)) (leaf 106113677910169))) (.fork (.fork (.fork (leaf 67627952005219) (leaf 4424137)) (leaf 955748349207967563039883952259)) (.fork (.fork (leaf 4325697) (leaf 53762445)) (leaf 57731139051561))))) (.fork (.fork (.fork (.fork (.fork (leaf 9328181252) (leaf 4522489)) (leaf 4424149)) (.fork (.fork (leaf 4424177) (leaf 131403384938543)) (leaf 53332287332425))) (.fork (.fork (.fork (leaf 470893077275) (leaf 48933703852041)) (leaf 45501833335)) (.fork (.fork (leaf 113809185431687) (leaf 88521357615247)) (leaf 14844413698051)))) (.fork (.fork (.fork (.fork (leaf 4260207) (leaf 141304358985967)) (leaf 99517413531813)) (.fork (.fork (leaf 4473239) (leaf 141304224686305)) (leaf 121510062301261))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 985452865374135659451705769998)) (leaf 4456879)) (.fork (.fork (leaf 132505178595533) (leaf 633)) (leaf 72022508003331))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(monoC true 12 5 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 74] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 4] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 33, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46734412128261) (leaf 1228113899115955196763739390064)) (.fork (leaf 136901614297269) (leaf 16408563441617887363))) (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 85214097530899)) (leaf 62128917192777))) (.fork (.fork (.fork (leaf 58384713) (leaf 4538829)) (leaf 53778831)) (.fork (.fork (leaf 575) (leaf 53331750395921)) (leaf 106115691372703)))) (.fork (.fork (.fork (.fork (leaf 51004375112) (leaf 89619526868995)) (leaf 57449295)) (.fork (.fork (leaf 120407060602907) (leaf 1143928535577249675704961974350)) (leaf 53331750412365))) (.fork (.fork (.fork (leaf 4563499) (leaf 4571565)) (leaf 4587989)) (.fork (.fork (leaf 1005271995260933923337441165334) (leaf 56302275)) (leaf 1064700371882245078263190896686))))) (.fork (.fork (.fork (.fork (.fork (leaf 52615184480) (leaf 35738221977645)) (.fork (leaf 101716973494325) (leaf 473711993635))) (.fork (.fork (leaf 18143082831881) (leaf 4407723)) (leaf 1049843277800734667185996464168))) (.fork (.fork (.fork (leaf 140204444672183) (leaf 116008879808643)) (leaf 134702322458677)) (.fork (.fork (leaf 53008689) (leaf 990414902064898750246649167888)) (leaf 114912858317003)))) (.fork (.fork (.fork (.fork (leaf 4588029) (leaf 87421577519247)) (leaf 35736342732817)) (.fork (.fork (leaf 4227457) (leaf 4538849)) (leaf 125909315919971))) (.fork (.fork (.fork (leaf 54352341) (leaf 72019286777859)) (leaf 141303956283625)) (.fork (.fork (leaf 128108608643271) (leaf 120406926254107)) (leaf 40133315338245))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(endC h 35 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩,(monoC true 6 4 (by decide))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩,(monoC true 26 8 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(monoC true 20 4 (by decide))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 2 1 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 62128917192721)) (.fork (leaf 48856629288) (leaf 105015105872015))) (.fork (.fork (leaf 55531042021381) (leaf 708149458509379421723259224078)) (leaf 53942691))) (.fork (.fork (.fork (leaf 4489629) (leaf 54893079)) (leaf 464718308107)) (.fork (.fork (leaf 44) (leaf 827006209981051255601953849414)) (leaf 4555191)))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 72020360470531)) (leaf 1044890913106887354177939357734)) (.fork (.fork (leaf 51407077454) (leaf 66524279136309)) (leaf 53582199))) (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 13745036271621)) (leaf 40134925950983)) (.fork (.fork (leaf 120406926319643) (leaf 43433863536647)) (leaf 124805778268291))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091565) (leaf 1193447346517305449837751713954)) (.fork (leaf 141302345244833) (leaf 4473257))) (.fork (.fork (leaf 31339772813353) (leaf 112705378295821)) (leaf 112707257376845))) (.fork (.fork (.fork (leaf 53598585) (leaf 85218258280459)) (leaf 67627146567723)) (.fork (.fork (leaf 56187573) (leaf 4505991)) (leaf 140204578398331)))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 1242968575345848894931856703606)) (leaf 96217938911367)) (.fork (.fork (leaf 4342103) (leaf 130306155323469)) (leaf 41877512257))) (.fork (.fork (.fork (leaf 70925010280529) (leaf 4522393)) (leaf 67627683438675)) (.fork (.fork (leaf 56482521) (leaf 70927023824991)) (leaf 54729219))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(monoC true 7 3 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,(monoC true 5 3 (by decide))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 19 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 21 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(monoC true 11 7 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1223161534459014884902751813742) (leaf 124802288148579)) (.fork (leaf 583) (leaf 70922862534689))) (.fork (.fork (leaf 58384741) (leaf 95118293082253)) (leaf 15971660945005240323))) (.fork (.fork (.fork (leaf 99516876496949) (leaf 99513654517813)) (leaf 4407731)) (.fork (.fork (leaf 48051224604) (leaf 70927023808609)) (leaf 476799378221)))) (.fork (.fork (.fork (.fork (leaf 434381398715) (leaf 1104319288916514748262167855166)) (leaf 86322065793051)) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 1257824460501553204927940493436)) (leaf 118211393167559))) (.fork (.fork (.fork (leaf 4489723) (leaf 70925010329689)) (leaf 639)) (.fork (.fork (leaf 22541129293829) (leaf 140204310323383)) (leaf 1010224360840251973481186525208))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 39192829977)) (.fork (leaf 4432411) (leaf 49259331630))) (.fork (.fork (leaf 4440533) (leaf 134702859460661)) (leaf 4571537))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 112706183602245)) (leaf 4522397)) (.fork (.fork (leaf 66526426865689) (leaf 138005018534011)) (leaf 990414902064898750246649135120)))) (.fork (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 1010224359954776731096469012504)) (leaf 141304358772929)) (.fork (.fork (leaf 70927023349823) (leaf 43435608825863)) (leaf 72018749874179))) (.fork (.fork (.fork (leaf 96214717030447) (leaf 67627683438643)) (leaf 51944013910)) (.fork (.fork (leaf 57416523) (leaf 836910939368709853920291733522)) (leaf 56711925))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 87, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [28, 16, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 49 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(incC true 2 4 2 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87, 79, 127, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 64] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (missingC h 22 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 26 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(monoC true 22 7 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 442166977231) (leaf 85216110813211)) (.fork (leaf 4555177) (leaf 106115288703129))) (.fork (.fork (leaf 112706183635021) (leaf 133605898084451)) (leaf 1109271653573455062324326301760))) (.fork (.fork (.fork (leaf 67627146567755) (leaf 4243797)) (leaf 1247920940039705215139034103928)) (.fork (.fork (leaf 99516339658901) (leaf 34636696870927)) (leaf 472369652513)))) (.fork (.fork (.fork (.fork (leaf 4391265) (leaf 24740957921293)) (leaf 4424165)) (.fork (.fork (leaf 53330676293661) (leaf 97318390276241)) (leaf 67626341195803))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 4211043)) (leaf 464315605771)) (.fork (.fork (leaf 137997098901619) (leaf 123705863938201)) (leaf 43085619283))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 70925010083873)) (leaf 455456154355)) (.fork (.fork (leaf 132503030849709) (leaf 70926621089889)) (leaf 67627280851043))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 138001528610971)) (leaf 1143928535060736335292688089166)) (.fork (.fork (leaf 124805644050563) (leaf 53332287234073)) (leaf 139103053717709)))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 132506789404873)) (leaf 127008023044231)) (.fork (.fork (leaf 53795217) (leaf 53332287299657)) (leaf 141304224751809))) (.fork (.fork (.fork (leaf 123708011454609) (leaf 53331750363153)) (leaf 4473241)) (.fork (.fork (leaf 11545476112387) (leaf 1228113899115955198962762645616)) (leaf 70927023825007))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 29, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel))⟩,(incC true 22 44 5 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩,(incC true 16 32 5 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [107, 115, 67] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 6 5 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (leaf 130305886822477)) (.fork (leaf 16079734143533146123) (leaf 89619258433539))) (.fork (.fork (leaf 140203773452463) (leaf 140204578824415)) (leaf 114912858317001))) (.fork (.fork (.fork (leaf 137997098901563) (leaf 440556167885)) (leaf 4456887)) (.fork (.fork (leaf 40133852274697) (leaf 445120127705)) (leaf 123709622067353)))) (.fork (.fork (.fork (.fork (leaf 65426780774423) (leaf 97318524526737)) (leaf 4342093)) (.fork (.fork (leaf 16480603444543774819) (leaf 35738356146207)) (leaf 69823350956087))) (.fork (.fork (.fork (leaf 141304358510783) (leaf 136905775440055)) (leaf 4555181)) (.fork (.fork (leaf 66527500738601) (leaf 1208304440598833875863278780520)) (leaf 467805692693))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 871577492225609515379708264480)) (.fork (leaf 55204413) (leaf 4473333))) (.fork (.fork (leaf 136905372803241) (leaf 58384753)) (leaf 137996964552795))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 50467438656)) (leaf 98416693764227)) (.fork (.fork (leaf 139103322218653) (leaf 46734412161093)) (leaf 1168690358751333830316596461656)))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 130306960662733)) (leaf 139103053652125)) (.fork (.fork (leaf 141304224751841) (leaf 14844950634499)) (leaf 87421577486363))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 141303956283609)) (leaf 448073278175)) (.fork (.fork (leaf 70927023825015) (leaf 4506057)) (leaf 106113677893785))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 27, 43, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,⟨(monoC true 14 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 108] (by decide)) (by decide +kernel))⟩,(incC true 11 22 5 (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 114912858316945)) (.fork (leaf 30238247673863) (leaf 7129))) (.fork (.fork (leaf 4571585) (leaf 762606125262424593148619816980)) (leaf 4456927))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 47782756376)) (leaf 132507192058031)) (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 85221748859011)) (leaf 4522391)))) (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 1044890913106860332580175134758)) (leaf 54532587)) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 55630449)) (leaf 31339772813337))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 4555249)) (leaf 4530727)) (.fork (.fork (leaf 906244044492249402425136169038) (leaf 66528037642313)) (leaf 54172095))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 4456897)) (.fork (leaf 665) (leaf 841863304062557166928214392852))) (.fork (.fork (leaf 17043571204103) (leaf 130306960629963)) (leaf 18144022437905))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 136905775325399)) (leaf 85216110796811)) (.fork (.fork (leaf 68727060930605) (leaf 5021876)) (leaf 172)))) (.fork (.fork (.fork (.fork (leaf 40133852209157) (leaf 4456911)) (leaf 139100905971885)) (.fork (.fork (leaf 58203051) (leaf 53221707)) (leaf 4522389))) (.fork (.fork (.fork (leaf 55941783) (leaf 4391277)) (leaf 53330676293649)) (.fork (.fork (leaf 138004481728715) (leaf 34637770743847)) (leaf 133606032564323))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)),(limitC h true)⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide)) (by decide +kernel))⟩,(monoC true 10 6 (by decide))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 51, 63, 39, 119] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,(monoC true 8 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 29, 77] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (dblC h 25 1 (by decide)) (by decide +kernel))⟩,(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 30 10 (by decide)),(monoC true 3 3 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 18 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 5 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 56498907)) (.fork (leaf 473577759523) (leaf 124801751212099))) (.fork (.fork (leaf 4424185) (leaf 67623924949019)) (leaf 70927023743073))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 51132995575837)) (leaf 57645927)) (.fork (.fork (leaf 99515801968661) (leaf 140204578889967)) (leaf 62128917192781)))) (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 463107498759)) (leaf 16516663028425121947)) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 4489645)) (leaf 139105067180253))) (.fork (.fork (.fork (leaf 72020360486915) (leaf 43433863553039)) (leaf 43432789811215)) (.fork (.fork (leaf 88521223381137) (leaf 443777786579)) (leaf 15935667331822084195))))) (.fork (.fork (.fork (.fork (.fork (leaf 130306960629837) (leaf 18143619719177)) (.fork (leaf 57039645) (leaf 4489665))) (.fork (.fork (leaf 44535523156041) (leaf 85222151577731)) (leaf 4596271))) (.fork (.fork (.fork (leaf 69827243663423) (leaf 53328528793617)) (leaf 121509793849421)) (.fork (.fork (leaf 57105189) (leaf 72018481422339)) (leaf 54431396159491)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 950815326183454880137596502112)) (leaf 1064700371365736244199323451438)) (.fork (.fork (leaf 124802288099427) (leaf 4358445)) (leaf 4301323))) (.fork (.fork (.fork (leaf 131404458746027) (leaf 4440541)) (leaf 1158785629363639204299945443412)) (.fork (.fork (leaf 1228113899115946189564484649072) (leaf 54843921)) (leaf 18144022454295))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 33, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 125 109 77 (by decide) false) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 17, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) true) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩,(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 119] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 747768376060085868192602603534)) (.fork (leaf 58384761) (leaf 16079760531812474907))) (.fork (.fork (leaf 138003407790235) (leaf 881482221023039860632889884708)) (leaf 4571547))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 226)) (leaf 137997233119347)) (.fork (.fork (leaf 117111747322053) (leaf 141303956119769)) (leaf 136905641074869)))) (.fork (.fork (.fork (.fork (leaf 56318661) (leaf 4440549)) (leaf 940910596906454227163330347068)) (.fork (.fork (leaf 623) (leaf 57482067)) (leaf 40133315338247))) (.fork (.fork (.fork (leaf 57285435) (leaf 56695539)) (leaf 16480616639220310139)) (.fork (.fork (leaf 448207512287) (leaf 69827109511223)) (leaf 1005262323854377006304043515926))))) (.fork (.fork (.fork (.fork (.fork (leaf 54516201) (leaf 58384765)) (leaf 52883652708)) (.fork (.fork (leaf 57465681) (leaf 4260143)) (leaf 70926889394241))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 460154348287)) (leaf 87420906365063)) (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 12644987756547)) (leaf 69825498701855)))) (.fork (.fork (.fork (.fork (leaf 120409073868827) (leaf 66527500509225)) (leaf 105015105904807)) (.fork (.fork (leaf 4522423) (leaf 128107668906181)) (leaf 57269049))) (.fork (.fork (.fork (leaf 25841275035655) (leaf 123709085573325)) (leaf 123709622509769)) (.fork (.fork (leaf 100617059360903) (leaf 112713163448397)) (leaf 141304224768245))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (Higher.Glued.phaseV h.ord t d 29 13 77 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(monoC true 20 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(monoC true 26 10 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(monoC true 22 6 (by decide))⟩,(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) false) (by decide +kernel))⟩,⟨⟨(incC true 11 22 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 10 5 (by decide)),(endC h 61 true (by decide))⟩,(carry (missingC h 49 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 26 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 1 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 141303956119745)) (.fork (leaf 67623924883483) (leaf 87421711769627))) (.fork (.fork (leaf 55530505183301) (leaf 132506789388489)) (leaf 58383297))) (.fork (.fork (.fork (leaf 4440491) (leaf 123708011454621)) (leaf 4506061)) (.fork (.fork (leaf 4530727) (leaf 127005338443943)) (leaf 5218911)))) (.fork (.fork (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 62129856700463)) (leaf 123709622493385)) (.fork (.fork (leaf 4374801) (leaf 140204444672215)) (leaf 473980461859))) (.fork (.fork (.fork (leaf 4260137) (leaf 118210990497927)) (leaf 127008023060679)) (.fork (.fork (leaf 641) (leaf 4366867)) (leaf 141304358969537))))) (.fork (.fork (.fork (.fork (.fork (leaf 55597677) (leaf 442032743119)) (.fork (leaf 4276533) (leaf 585))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 139105067032699)) (leaf 1054795642494563965795006758954))) (.fork (.fork (.fork (leaf 89618989211651) (leaf 4972590)) (leaf 139103322218701)) (.fork (.fork (leaf 112713566101581) (leaf 137996964618331)) (leaf 4489627)))) (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 1064700371882249584611865968686)) (leaf 4309361)) (.fork (.fork (leaf 4473321) (leaf 123709085556937)) (leaf 792339655980340863884071403552))) (.fork (.fork (.fork (leaf 62127843418129) (leaf 1158785629216065251710269030484)) (leaf 58384685)) (.fork (.fork (leaf 631) (leaf 29139004465157)) (leaf 4555265))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(monoC true 16 5 (by decide)),(incC true 7 14 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 17, 65, 81] (by decide)) (by decide +kernel)),(carry (dblC h 22 0 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56007327) (leaf 478410187567)) (.fork (leaf 123709085196433) (leaf 1262776220732490710621275799678))) (.fork (.fork (leaf 4538769) (leaf 140203773255855)) (leaf 99513654485013))) (.fork (.fork (.fork (leaf 131404458745999) (leaf 137997233119339)) (leaf 4391267)) (.fork (.fork (leaf 140204578660475) (leaf 123708011454617)) (leaf 1183547452611514839356069757022)))) (.fork (.fork (.fork (.fork (leaf 4522455) (leaf 138004481400955)) (leaf 103915460059181)) (.fork (.fork (leaf 4473237) (leaf 438945358537)) (leaf 1138976170883411369896696709196))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 123709622395033)) (leaf 53332555767885)) (.fork (.fork (leaf 29138736029701) (leaf 66524279119897)) (leaf 4522493))))) (.fork (.fork (.fork (.fork (.fork (leaf 462973264647) (leaf 451160662759)) (leaf 72022508199939)) (.fork (.fork (leaf 4227361) (leaf 4440477)) (leaf 467402990357))) (.fork (.fork (.fork (leaf 4506097) (leaf 62129722662957)) (leaf 56171187)) (.fork (.fork (leaf 138001260109979) (leaf 35736342732825)) (leaf 125907840344261)))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 476665144109)) (leaf 4407759)) (.fork (.fork (leaf 96214716899367) (leaf 105014032031887)) (leaf 435857973953))) (.fork (.fork (.fork (leaf 67624059232283) (leaf 2698708711537573147103288501221146424141955106)) (leaf 122608365592731)) (.fork (.fork (leaf 105015642808479) (leaf 118207768879239)) (leaf 137997098901611))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(monoC true 18 8 (by decide)),(incC true 31 62 11 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 119] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 127, 47] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩,(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(incC true 21 42 6 (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [17, 33, 65] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩,(incC true 24 49 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩,(monoC true 19 7 (by decide))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [30, 13, 61] (by decide)) (by decide +kernel)),(carry (leavePort h 48 (sub (by decide)) [50, 51, 53, 57, 33, 17, 114, 115, 117, 121, 97, 81] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 70922862583841)) (.fork (leaf 4522457) (leaf 4407695))) (.fork (.fork (leaf 4571561) (leaf 1238016210762704572061983604852)) (leaf 55958169))) (.fork (.fork (.fork (leaf 123709890928797) (leaf 1134023806189564056888371396682)) (leaf 99509627953173)) (.fork (.fork (leaf 990414902064898750246514917392) (leaf 136904835915945)) (leaf 141304358985919)))) (.fork (.fork (.fork (.fork (leaf 112706183602189) (leaf 734096635537178628)) (leaf 4309265)) (.fork (.fork (leaf 136905775554777) (leaf 127007486189767)) (leaf 455590388467))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 66524816023605)) (leaf 140202833862815)) (.fork (.fork (leaf 4522497) (leaf 58039191)) (leaf 4342113))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 4587993)) (.fork (leaf 70926889525345) (leaf 4407779))) (.fork (.fork (leaf 53017886822) (leaf 40266702889)) (leaf 599))) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 467671458581)) (leaf 105015105675311)) (.fork (.fork (leaf 35737416622125) (leaf 125908377215173)) (leaf 137997233119291)))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 124801751228515)) (leaf 4538839)) (.fork (.fork (leaf 26940786663433) (leaf 454113813233)) (leaf 4407803))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 1025081454921766890906921844766)) (leaf 87421443301511)) (.fork (.fork (leaf 4227417) (leaf 58384705)) (leaf 4555199))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩,(monoC true 18 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 50 (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 4] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522485) (leaf 16084264681195659291)) (.fork (leaf 4555201) (leaf 657))) (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 451026428647)) (leaf 129207851311203))) (.fork (.fork (.fork (leaf 673) (leaf 95115071168557)) (leaf 98)) (.fork (.fork (leaf 14844279480323) (leaf 4522395)) (leaf 4522419)))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 41743278143)) (leaf 24740152582149)) (.fork (.fork (leaf 105014032031895) (leaf 1267728283084220674327277469824)) (leaf 89620063739907))) (.fork (.fork (.fork (leaf 16079800114231795843) (leaf 127008962797667)) (leaf 4407743)) (.fork (.fork (leaf 72020360519683) (leaf 22541666164741)) (leaf 140202699579551))))) (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 64328208916533)) (leaf 35737953558581)) (.fork (.fork (leaf 123709622493337) (leaf 67627415068771)) (leaf 56138415))) (.fork (.fork (.fork (leaf 107213323526147) (leaf 96216999387271)) (leaf 53331750412361)) (.fork (.fork (leaf 4489725) (leaf 62125695688749)) (leaf 53002939)))) (.fork (.fork (.fork (.fork (leaf 125909316427875) (leaf 55810695)) (leaf 54494462076)) (.fork (.fork (leaf 4587981) (leaf 461630923525)) (leaf 119311441764553))) (.fork (.fork (.fork (leaf 4571523) (leaf 127004935774343)) (leaf 140200686117039)) (.fork (.fork (leaf 140204578824383) (leaf 57432909)) (leaf 128108608643239))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) :
    Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 3 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 29 13 77 (by decide) false) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)) (by decide +kernel))⟩,(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 17, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide)) (by decide +kernel))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide)) (by decide +kernel))⟩,(monoC true 19 5 (by decide))⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,(incC true 2 4 1 (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel))⟩⟩⟩⟩⟩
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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3a76326876b04393a6e326832f04393a66326893d04393a5e326854304393a56326811304393a4e3268a4f04393a46326865304393a3e326822104393a36326843d04393a2e3268513126d3a2632680e1126d3a1e3268bb9126d3a1632687c5126d3a0e36287669d030a243b34e7f89321d9a73ec06b0ecd39ee60687669cf324dc409864c9cef24dc1f3864c9ceb24dc4f4864c9ce724dc2fc864c9ce32a9449b4e6f84c224da736c04d126d39ae5f689369cd31ffc49b4e67879624da732c9d1126d398e2ee89369cc3252449b4e5f90d624da72ec937085a14fa72dc937147614fa72cc9370c7e14fa72bc937042214fa72ac937169214fa729c9370eb214fa728c937063a14fa727c937125214fa726c9370a6214fa725c93701fe14fa724c93717aa14fa723c9370fce14fa722c937076a14fa721c937137e14fa720c64d046e043271fc64d08a2043271ec64d002e043271dc64d18a2043271cc937128a10e271bc9370a8a10e271ac937022e10e2719c93714a610e2718cb8d0ecd38be086879d0c9938b6086836f0c9938ae086897b0c9938a608685710c99389e1ce87669c4b26b43b34e238b5a1d9a710c1770ecd387e55d87669c3b1ae43b34e1b84f61d9a70cc8870ecd385e24687669c2b017c3b34e1388e21d9a708c767008a0caa707c76717c60caa706c7670fea0caa705c76707820caa704c7670ba60caa703c76703320caa702c7670dba0caa701c767054a0caa700c767115a0caa6ffc767095e0caa6fec76701020caa6fdc76716b20caa6fcc439018e24da6fbc439173a24da6fac4390f5624da6f9c43906f624da6f8c5ef021937be0da810c9bdb2bbc0864deb8dea04326f4c2bf0219379e465810c9bcb13440864de3814604326f0cb730219377e3c2810c9bbb00740864ddb90c604326ecc4230219375e518810c9bab14a40864dd3821a03dc5244dd1821a2f2c5244dcf821a0eac5244dcd821a16e45244dcb821a06045244dc9821a2b145244dc7821a1b1c5244dc5821a0a2c5244dc3821a22545244dc1821a126c5244dbf821a01b45244dbd821a303c5244dbb821a252c21c4db9821a151c21c4db7821a046421c4db5821a295c21c4db3909a1d9a6d8c4110ecd36be50d87669b5b10e4314810c9b5710e40f9810c9b5310e4593810c9b4f10e4398810c9b4b048421c4da394c210e26d0c6650871367e11c84389b3b114c21c4d9b803210e26ccc43902fe00026cbc439158600026cac4390d7e00026c9c439050200026c8c439111600026c7c439092200026c6c43900c600026c5c439180e00026c4c439102200026c3c43907ca00026c2c58d0439360e0ab821c9b0311d410e4d7f97d608726bec7fb043935ee1e3821c9af30cd410e4d77928208726bac21d18ca19326b9c21d10e219326b8c21d148219326b7c21d0c8e19326b6c21d042a19326b5c21d169e19326b4c21d0ebe19326b3c21d064619326b2c21d125e19326b1c21d0a6e19326b0c21d020e19326afc21d17b219326aec21d0fde19326adc21d077619326acc21d138a19326abc21d13b614fa6aac21d0bd614fa6a9c21d036614fa6a8c21d15da14fa6a7c4e306553536059832a9a972e141954d498f2a0caa6a3c367065535164b7832a9a8714fc2b5821c9a8314fc09d821c9a7f14fc53f821c9a7b14fc33d821c9a772d1429f4d39863214fa69bc9250a7d34d629f86cb126d34ce149853e9a6314fc44e89369a5f14fc60b89369a5b14fc40d89369a5714fc58189369a5314fc38689369a4f14fc16b89369a4b14fc46f89369a4708740bc8a489a43087455e8a489a3f087435d8a489a3b087413e8a489a3714fc3ab80009a3331041954d179492103c10e4d159492285c10e4d139492189410e4d11949207bc10e4d0f837a0caa686caf50655342e37e832a9a130b241954d0791a60caa682c4dd0655340e5bf832a9a031e441954cff86be0caa67ec965065533ee19580850ecd33e61958b5d0ecd33de3b6832a99eb0cac198876699e70cac49f876699e30cac32a876699df0cac111876699db0cac322876699d70cac081876699d314341954ce78c662922672c2011491338e59d8a4899c31f5c5244cdf949213840864cdd949202c40864cdb94922e040864cd994920d8c0864cd7949225ac0864cd59492159c0864cd3949204dc0864cd1949229f40864ccf949219e40864ccd949209140864ccb949211840864cc9949200a40864cc7949230cc0864cc5949220ec0864cc39492100c0864cc19492282c0864cbf949218640864cbd949216f40004cbb949206140004cb994922b1c0004cb794921b240004cb586560f343b34cb3834e0caa658cae1065532be159832a995b22ec1954cab897e0caa654c00116c62922653c0010ee62922652c001067e2922651c4d5000132860538000993f2ddc0004c9d8f12000264dc01f000132666148000992f20c40004c9587f60002649ca030001324600085850871323e000814f087132360008a950871322e000869108713226000846f0871321e0008043087132160008be10871320e00087f30871320600083bf087131fe00089cb087131f600085d1087131ee0008197087131e60008ad3087131de00086db087131d600082a3087131ce00088ab087131c600084ad087131be000807f087131b60008b570871) (ReplayFast.packedGroup 6 0x1574212852b093a1c242b7884311fe058419c8d291ddd406e613882e9d973b2c0ea4ecd9d9a032280cca1d1e113c0e06e8f029e0f2abc7834edd85b23b7280bc0bd172140563d08370a02725f42b95011827e2a12807c68504a140362338034a01730fc4245009881a2852803c62303d94016592872ca0070be448150018a1203627ffcbad0f753ff61c7899c9ff7166c0b24ff988fa01427fbcbf310053fd61e789d49fe717840d44ff195c61baa7f7c2b7117d3fb626180949fd7047452f4fe98cbe08d27f3c44d00253f96627885a9fc7106c5124fe1966a1d0a7efc30b12313f763168ee09fb707e47704fd9965a3b827ebc7371dc13f561808ee09fa724347704fd1903a22d27e7cee109ce1d9a7e6cee101721d9a718ce311dc13f2e3408ee09f9309347704fc788ca3b827e2c0311dc13f0e61d8ee09f8321147704fbf88163b827deca131dc13eee3108ee09f7307a47704fb786823b827dacee1129a3b7a7d9cee10a963b7a7d8cee102363b7a7d7cee114b63b7a7d6cee10cba3b7a7d5cee104663b7a7d4cee108963b7a7d3cee100223b7a7d2cee1189a3b7a7d1cee110b23b7a7d0cee108323b7a7cfcee111da1d9a7cecee109e61d9a7cdc81d011d3e665b08ee09f2f1dc47704f9586763b827c9c81d0b6610e27c8c87f1dbd3e3e2428ede9f1b016476f4f8b97f23b7a7c4c8091dbd3e1e1ea8ede9f0b3b7c01b832a9a33346476f4f839dbe212c1954f81975e3b7a7bfc7bd1dbd3df64cf8ede9ef7167476f4f7982ce3b7a7bbcaab1dbd3dd63538ede9ee709ac76f4f7188fe3b7a7b7cee110ba3b7a7b6cee1083a3b7a7b5ca271dbd3da676f862f1dc13d9e76f87451dc13d9676f891b1dc13d8e770851f1dbd3d8676f80ed1dc13d7e76f8bc31dc13d7676f87d11dc13d6e76f8c031dc13d6676f82fd06553d5e76f8909065533a66748ede9eab3b7c18b8ee09ea714b476f4f5181f63b7a7a7cbcf1dbd3d363ee8ede9e970ebc76f4f4993723b7a7a3cd2b1dc93d163dc861f0cfe23741698a8303422844560850501153bce553899511fe0ce44218d290ade3bcc24e87089e873b2c61382e7105e07546ae8d651da53d067708465147a1e6c79fc00f1e7b10cc2fd4ecf9d9e3b2c61380410d1e0df41c482e703aa20bc76a4f399e123c0c3158a1d176603743558bf51db53cee7678e5b1cae39447248f3b0fb618e47968e5b1ca2392435a85171e723b2c6138ecf1cb6394417381d51e4e20bc1e48ed50a560e24212868f0aba0c140b98f369e730df4020846d060a0e240b98f389e772a8c6928d2d1ade11dc12f838907921a3c2958305084a2adc4f087869e73349c77cc4771df2097a79bc5f104bd3cb65388e511e593cd617c89031c6a38e453c4f339d96309c0ea837d08da145c35a8f310c7226dc5e68b4107923ccc74d888311f22ef44178c4b0e36160a799c2411ca60b0412f4f319ca63cbe5388f2d95e2097a795cc7518fa320c643889e9e5335341078a369e4f3b2c6138d671abe0b9c0ea882f1da53c967818cd3199e331c7928ccf198e3c5c18d8dbd1b823c8c3aa4f2597a236fc6e3831b0eaa213c06e4f239e1e213c15c8f2197663c7e3558bf49e3b3b145318c1919ae334c03984a3159217045e8895509022b9c2644f1b8e6600ec7854f1999420a6a78bcf0308260374483884f0d561d545fa8dc91e2b0ae47874f138dee1ad428b8d27008211b4182838902e6393c2f8825e9e232cd43a1831e9e1f2db47878c6d18de2b242e0809b0aa53c3e7628a630246255404d8ac918ee1702771cecb184e0b9c0ea882f1db13c367848f031e1a18ac5d986ab143a037476d8bf50572026c77185c1197e370418d4ee38f8218ac5d986ab01ba28747714f0d9e063c2450e862b01ba330c6658f0b863636f43aa4f098f823c0e1368f0793b20ae45b68f051e0e31bc63b8f029e0f3c1c1a588c313b20f4415c8bd10136363c2e04f078246154c5318ec518da2b246c38d890b822f443bf83d111853c166388c791e073064780cec515923bfe4aa8a629dfb0df423685169df73b3c13280d514222a0c46e8c11179a18e4779849d0e1215bc42188ff02c20ce47288e5b04be0e2434783051c9205cc23b8ef98be2257a779cecb184e3b3c779852b06fa109417381d51dce20bc0b98ed9060a1a3c1c44ef7852e251a77acc7518fa322444f820c9de71f6c31c8eef00820c140b986b51dce145c212846d0a563bc61c48e9f07913bbe53886f715e2257c7724eed8eaa32fc18d4eeb98ea31f460c8ec5159201cc53189551dd313242e04ee7836e15743c385f11dcb11dc721825e9dc71d5476d8dc917ea170415c809a9dc32d9c76e4edf8ef23b7647084e89db73b6c65f8cc9063636fc5e84edb8eaa36f46e3831b19822f4276cce8f1d2e3b5e27f8d5911f13b566ad8d631da713fc74688f89da33b4472a8e8f1546357427f4ed1871234b46ad8aa31d2213fa767cb9f1d9b2c44765cc2707f13b2629f8971126d3b1e29f856d126d3b1640e86cc9d8720d43264ec187fe193275fca070c993af6309864c9d7707643264eb9962e193275bc71f0c993ad6176864c9d6723cc3264eb189f21932757c6970c993ab6023864c9d572f943264ea98fee1932753c2a70c993a9632688af04393a8e32684b104393a86326808304393a7e3268b5b0439)) (q (ReplayFast.packedGroup 6 0x42ac8408c19184a388c7ab8d171a2242ac8508cfd1eae345c6888c9319ed42862158f9d148a31ac291800f2142340c6498cf6a143388c8358992a1030d1476e86a51962420467b800f19fa148c2158c6b1f3a27fc52250af9c4630647ab8c8b1a2e34546898d11129e316c76e8c2512fe1a946588d4d088233dc840886d001e08bc1d185231672254c0dc8c6b134e42bc16a82292142398c29389931a12429421550a189ae37f470190a1201a399c51b85511eca3e247f180d103562c7c16f842aa143428468489930fda4232857cb790586398c2938dfd132634248505079928e42b470c8c2512fe251c7ab8d171a2a344c68890ab20f233dc65a8c99215e003c2228523061e31ac36890b10d9e3dac77b8fe71f223e2480b887b034203440258889077227c2857cd131a2241ac51e821313263f9c21790af094941f64c98e2507361f2c215808b2152064483e9075211942d62198ab2a167169c0b750b19eda3de42158f9d148942be4b4804aa0f33434682899308560bc47ce9079214142b67ab8d171a220d1462d8edd19fe1a946588d4d19ed41ae6d8906aa15733ec6a68d45132636c43f686af208e084a854d00d1eae07941788b1f0116264c06888691a8a3e2451b50a79a0633f44c982f1085542967ce8218a14308642154f47919a35a466c8981172e1c4c03b818d0a66190c52c88b90d3e03545088a8311ba30444db8f3316820834120812d05823d1a780c20d18e631ec78050a399b2334484f901d0792428c13280d514222a0c46e8c11136e2d046b88cd9213e40741e48ea3154635b474f83891ac23a4c27f8d691d3623e480d871b0b06312c5de888304820b04849849d0e1215bc42188ff02c233146e2831b0e6605ac66a848115ce3bac8508338a147373c5e850a19ca2097a84fd09b0a2e09dc35a8f36a13735b46b48d6110aa160c84d8d711ad2358484f9020a1370e247478e972135427e80d846d11f20df47468ecb09fd3c6e2858ccd198a310c78d509d9d2a3a7484dc4ff11f2406c38d509994b2190c299818d00ee1c4c1ba8f2399a233346628f22a12f35cc25b50938fb618e453888cd11062ef46258583212623e480d90210e361bdc27f855d1d26109429583c8a12b29a46788350a1273a3474d84ff07923b2c295837d084a11b42ae85170d6a1bda848cf9f1c963924214886707462f144d886931f26369c6d58e12a11f152443782289e473c5c18d8dbd1b7e37043aa8f2317a13c5e7818f17109e2f446e38754a11b016c4c9508b88561c6432550899e122f42840cdb11c4628f410983030b924202826cff11c6231842228bc5061e1a4c004904ca10f361c2e050858d56241c18d508392fe1c646d88f9f08121fb483b8218a103249c073808aa07340e4635507fa0020cdc5608f97033d41f62158f9d1f820794193507b9f823f0c2158bbf124d41e66d887ed20ef10ec8338212a0eb417455950739672242a838c43f03162b2a782cfc714893ba663f8ee91e0941be7c1834d12d2129276dc413100a12043558bb3120e213c76d50579fe238640b89056a0db1c64522506b8fda084a834cd8d1b263c3a831c43520c621d2833cb39045d41966d883b920be411c5a5506387462f1452586930c9e384a830cdb10b520ee482f9047063d417e6d88e830a9e0ee44d2505d886631aa82dc6a51dba0d1470c8db11c6e38cc5a59047156141664c68bb4a0af071c51a505582de169c3685053847e29bc5e288a30c014146436904f88b613ba826ca350c22384a825c6a51db9412659c843ea08f2ed44c68c60a08b18c432d50438fda2692820c94f1db940fe4c6825aa07b228c5658bc5167229bc21f823f1f521d4a81dc7d9207310cc0075037888a169c004503598d640ce2198c56a0632fd45e84f21997e33043aa8bd1109e3c82817cbb30d5534be0a284131e06241c315884f0d5615e43aa820d1992362c5e88f0f1e132fd415c4f398d123ce454481f51e113ce679c820d05723d0e6c58d911e1d3bc67788f43126e0a1c29f4f439e8619342db821c9e8714fc3cb821c9de33bc47a1853f06d208727a1c64d136a0872778c9370d8614fa79bcf371de240ac28b82771e6e3d0c80d826501aa284454188dd182226dc5a08d2f154639147268e571d460f246af90211e5e18e43ed849d0e1215bc42188ff02c20ce46948ed09de33bc472a8ea3071235ac1e44ef1954634b46b78ef09a5f099406a8a111506237460889b7168234946978d5d1ade0f2474984ff0e36160c6258bbd09163bbc31c87db093a1c242b7884311fe058419c902d9c923944768c47704be2bc40964f439e863a6475188f91ace0f227a1caa31aca35bc47c8e9b079140ae81588550b0634b46b28f4306fa11b476883890e363a5c812502b954639547488e992056406c47c8d591ac640a2815c8550b060b9c38d837d08da3b42814c4ff07123b2c813c37d08d9409680d88f89e6f099406a8a11150623746088bcd0c723cdc5518d251a5e3b9c212852b093a1c242b7884311fe058419c90239c92394477c4f3784ca03545088a8311ba30445e686391c9a395c79b8e4d1c8a34a477c4f378672058447f88430ade1c2424e852b084a3cdc2ae502185ce0df4236851709161ad45de8aa318963a4480fc5830e3613fa80ec26501aa284454188dd18222f3431c86f71e5a) (q (ReplayFast.packedGroup 6 0x31d463790d6a2e3127c8b7c8c9076542d685a8a42a2db0cdc8ad8c0921b627aa895ce17038e44f2838cb2f1fe238c46009071225545ae29985c6a2d33fc471885ff015a0c4431d8bfb22cf42cc00451658af240643aa51639e7a315a8b0cac11f2e10d443a800308760e8c5e2830f1672045412d89eb01e2429c05a82851ffe07746dd515f80561dbc60451019a4e3b9a789cf13220144a67f88e310bea153c8944f019e02356481051599c3a371c6e481c7227a10a462b83a30a4626c46358f930e323c1274fc3451db9447e0f2911e9d473a8c5518e9f0d6a456428b50c78a66431c215513f9fda44fa8aec45b01ad456674d9158a2b73e5c560879aa2b343646ac8d5b22af23e41c4901b216311b4173837ca1b3436485851559a4a3be28a9cf8f18cd45462c184f50e36280476b502d9cae2a8c72d8e510482215428b86b52059453e55a89af171140b681683891896097c5de914591060b02750ce9d228a3a828a6c8dd0279452e7778638a2930c4437c514794e218e284ed09d0b0541063529040a28b0df447c901b05cd449674a91251d41450e7eb907ea27b38c489e51419cea39e437c513f93a6266289ecff10d6628d288dce331c6a223288bc079222d3c0676c851709161ad45de8f011546446c1c4513b8ede42b289cce530aba446412f5137a002319a89acc4b01c944ce3188226a22f38547ce874d0cfa445c02d51319e5a18e2897d01311d544b638489770555434e8698aa2a25730045978600a2531804838d0710ea5449e06884ff1d961eb2892c4ff1d960df2856cfd5108242b2891c8bd1f6d448682787c2a23f0e14032511d9e6218e288dcc4b1d32160c47c8a0109e93b6630782e706fa21542368583071213d438d8a011db144062ae8ee30dee11dc7228e47220140ae2d28e1102d935568008d549d9f3b3c39d4ee7a0563b9a861d0c306293b8e7718786a23340ac2f84f37a0563cda88bd075064d44567258e531da143e687c8a92a05b349c8165023a056349c8115113977a312c1c450fda1fa3022888c339221f1a7c45c4e899d0a3a241e24ea19d423a94880510d9f9e3a0c7ed8a9b20fe0dfc885c4330d3144267e38b2f1c3a1e6c522910793d644162d380029aff402c4238d7f049d440e69e8d4319ed44061c48aa321ff11b486950fd8a4a41f45a950c1893a430277cd02b1c96394c77c50fb9422141287cc8f9140223ba6aacd511aaa001287bc0f121eb062c21d50f39ffe36ea878c54d0e1e09a2877c4330fb143666b18d2d1d263a6c75184ff11f2436455150ed91de2ef45498a229dab183c27a871b14023b52875c58309ea1c6c5008ed2a1d32ffc160825ea1cf0c3c3d750ad9f3e42b286bcff91125408681083891d1e3c0435a90d709fd43964888992a1c70dd442750e18342022c2fe82f50ade210a858ce9f21620e2286fc5fd0add43764c688a2a11b210c84650db861e2f1a86cd01b0d6a435e38d85170b06215286ac8831199434e28b86b4a1a314ac85e50cf9f9e2a6a782cf9d1e09433622d8360a1970634864c0770e25431e0c690c580ee2c1a76fcfed1dbd3b865e68c109dbf13144608edf02f63b82861cc5506ae3b8e0db902ba0560c14767c0411d9e3b8c1be508181aa28448408a82a1831c240b0856f217f210c47f50bd9086127485dc7090add42e685a87d8a16f3cbc519804aa11b0bd40454ecd88da3b3406850a19672269a840c70915fe15bc0d08843214e0bd419b808aa0c718c440a50a797d23ed43fc50ab9256270283dc533031a01da857c45b037142c67498ea309fe3bf65518ecb1dfa1ad26ddcdbb1c7238fc7448224a0ab04b45a04f2991ca040436a8c20a117257c31c502b84ee05cc8158516a15b023460490ad116d42a673a84549e1b40442ac4f398122111c3ae8bd70532209427686891e723c346398c7b0aa641e660c8ac89e0339547788aa29e8f2a0c5085093a00a25445b48746a14733343aa90a30dd21524218892b1382129c0e58d711ada35a46b08cd919aa33146e28dd11c7638f47208e931d363a7c751831b0b8213fc47c838915463c0c399877f2036424c427816b0e36127424085830e122b9c625856f1dd613245de8843110623345388f471b1a366483482b917ea1aac483803b172e3c027a3c3391e8e00ec48386ab1e0e2fd415c86ef1e1e362c60c8c73041a0dd4389860500ee06341db85330c8621bc52c88b915be1a7c06a82f514222a0c46e8aff182226dc5a08a33048204b405282c100ba0e640728417152626244778a010b9e0ef43f88bdf043641e4721825ea0fb18c410f50ad931a0e9283ccc191eae11dc12f9079215a41f467c8d011a1e341c4a78c5b132610ac76e85271f3a3f0485486a5211639fc63585231566122402d83e1032203440458f8913223ca283ecc1919563d5c68b8d1119ee33ec6a68d450d4a264c76e83450a4e41f2856cc1919563d5c68b8d11128e342c8568cf7184a33ec6a289931c36149c82a8f7d1ef23dc485880d1085608a421a87cb048e261c1d1808b0b260e140ae5055928e342c6898d110d9e3bdc7f385e7202e012c4e183f120aa2fea83ccc190fc641e460c8f571b16345c6888cdf1c62388c857907b215636744bf83451dba1a946588d4d1b6233dc6818cfd214e264c21587631cfe3e7483150ab9c4630647ab8d171a22) (ReplayFast.packedGroup 6 0x42628efcd9123be083263dcc7b15ce12048f04c7b98f6132464091df0b813c5e63d91df1e2d3c268f08c7b1e122db263dcc7b18e63bfa63dcc7b18e641e277fceff1d89478664291dd17a1477e63d8c7300e5477663d8c731902128a641cc8702d6142c20983751de9321e6438c7d98ea31f464184a2991b31d463e80729dcf34a477351dba3b63c246468c6f23b1476e63f8eeb17a1476660c8f0ea37739646b88aa29e3f366478f4eeb9dd646ec0868af9087146ee8dd8a49141a04328ddc001163a10e2775ceeb237600043918438a3772924203810c9dd704340df8438990f320c64391bb1dd53bd66418c871de9475e80683a1135e25d287fd01506493ba683482b91b2e364c4028bf515ce3ba45e84ed19cae35c45518e5b1a623b4487f8388a0373e2c1ad8608a09740345c351d3869a342c2528a8719ce253c8e9904aa05b3fc43a951d59b323c7c45c804f0f72187c33f80b7102e371466c83c9075a2d048ea8d71205a160c80d871b1ac213fa8eacd6911f1410e71b8e332085474e4ab8b0b0065428e8008e391c6605f47eb89ce9dbb36bc6e28dc11b7e3e747f08e2b1e263b7427b8c2b147a21b463083a3178a26c436f86931f26384c72b8e5b1d563a9a76ecfeb1f3a4634522919b10ea2c4c2af8bc5129e1a4c76e8e1315d61a92789c97f22ff1c648cd51018aba3b8c880917f22323b947898aa29b9f373c66890a317a1466e7f58f9d1fc2466c51e51ab9b16364478782b91b2a2f445fa8df5219646ac2d0842b1e0a249a6b5cd6f1ad6359c6af9154a3a33d5c6098ba11162344468b8cf69e433fb45724eeda02e235a781cf03063540666d48dab0df13bce1e490c3051a07141b5802f0e523bcc4ca8aa31cae0ce2697cfe505a13c567c1814119fe0a5a6e8c1450826142c0b58dd11e2a362c60c8c73041a37446e78dcd1b8a15e469790191dd93c567908f14a147373466690a31df309543aa4f3195722efc44f51b9892a15628b7ccff1f06282424a8959052e45bc26751399b323cac19c913902c2357c6b388ff23723cc476a8ef8a37346e442151b19b1608c45a68f23020246c40a251cf9bea37cc1238fc90c9536ee7ff8a511b75434686888fea39b36c473f8e270fda084c1eb91cba14208ba8e4ccdb05053a866ae8d5b1ab23a8276dc8db1f522e2278bc4131e2e142c2e0816b09923b6c5734d479a8e20e45508668a38f3f9c02a4f2d954e3cb447f8d2910863bbc8dc51c59a4634746a4863d0bd940c65fa86ee9e2f31bc63f8c8d1986332c60c8f0b1e1e3c5c35582b91b7e40c278bccc319963c5c18d51c3974222c467b51bba3762b9a77bcab513a613928d5cccd2355432e52c86431e3614cc86589809e67366479583391b1633346688d111a263ccc7918c11028a23744728a831842284436a80d502021a7c5a688b9046246ac158842b128e3de477b51c191ba2a0a88acce90535426e6cc8f2b0672362c66c8f2321360f240a2911511ca2d0461083ad0daa205c08080b7169a19fc118861f097a1ee423d51bf84f20e6c44f4ecd9d9a0e227a3c0d511ba3d1a8decfeb1e09410e73f9042a37712045e850739c26269483985869e5b1bdc2ae842501f20a340e2836b005e1ca4553899511fe0ce44218f2d237315bc31c87090fb612728dbc1230aa6298c5648c6d1d893b566938d2522ab4084797cefd204944e66cc8e531e5644e419c842502c223fc421856f0e1212743ed852b0c720f2479791551d453b6676a8ed8a36b232424f51b38d3e0ac28d8c6d5235f3084472507ba0f61c4a8d6cff7181146ae6ca8bd11b22362c78782b917ea1aac52c86430a66063403b8b07198a051478550ed89fe23e450090ec9e17104c5d98907109e3c2a8d4c62b20323c0c78551a79a8e117c09350279c623fc451a4f279ad63c9c81383889da339447248d2b1da13c7e6cb8d931b1a296484c8643041a14cc6398c7b190232140c68ec5159217045e8807714c61c4c4aa898109922b9c2408f1b02d53b4e7188ff102e22d0a765cd691ac20b9c765901b1da5426e35a909b0a2d3cce72c8d71154639746b683891ad2358466c8f3309fe3a3474983c911f22f3480d863920423cc2790cdd11b9e37346e284131db63c84573831b1dd2241c78f8bd0a34b01ec7b289f89daf3a6c74982e71d96406c76b51a3a15e21b28d0c5a70889467e1d18c1f037237dc6fa8d8b1b8236f446782c310463f7c301519d80e21e94161519ba072291274fc6a51d3d466629d8fab16a1465e7f583972319463e7f88f83231d46560568e7f1fc2364c6c6842900120e8c1878c1f088a05bc5a58bfb23263f7c4908b04a327404473f8311015a2fea8c8d0111cfe0c445be8bfaa31f29947bd86cea31b3e7452290391e21462e8bd903b1e21419e21f90671e2146267f28c9f070543768008e391c66429c60e90dd04b5461e7f484aa9dcb349477251038b9e440a8c2cadf128d460e17387aca30307944ff8b52a2ff157488c8e4d04bd45f67188753030e28d28bdce331c6a0a128bccacf225145de7e7854f1d062a6a8bac3a318be397a8b9c1cb172d3bce1e490c3051a07141b5802f0e523bca85ecff11c6228d4235863aa04710cc5214ef3932a3bcc81183389de70f24861828d038a0dac0178729154e3bcc47f8f3b21793bf67468e971d3213fc77e8388a1af)))) (q (q (ReplayFast.packedGroup 6 0x3a9a951ca551cbd4a863ba8fb6a53f13047db529d952e384a94dcbfd24994a661048dd4a52f1d3c6ea5295967e3752949c09919154a461a48c8aa51f1d247c9528d94462ef2945cbff11994a261208b40a50f284406a52858a9210c2941ca590c854a060a28412a4ff142c0b5527d92560eda93cc5e524f149ee573927989923bfa8aacd691ae235b46b09154a4ef3f844d987d90746148c491800f0c8216a428a8dd4a4eb35c44f7518b9fee462a88bcfeb222d45e68059178a253402c894504d9c2e4132832cfe120c941867f09060a1bb402c86e515f9fee457a8a7cfe5229d416e7f0905aa2773fdc69a8e812275406e80a901aa327386c8c951a7a022469a6a3d0111a8d456e7f2915aa2a740048a95003a0062a62939d0030d2949c68008004a4df4014290526da0222fea935d011110149a6808880aa4cf40442445265a0160fc27fdcffb06ed498e7fd857aa4c33fec4c1525f9ff62a2a92ed0050619496e7f38852a4b33f8432052579fc22d2a92acfe10eb5494e7f08a3ca4a340343cc524fa00a0b12926ccdd13bd492e8018024a4933fb455452479fda1a8a922d0150c11490e80085d6a4833f3411f523fa02a24ca91ed001139d48ee800819ea473402c4105237a01627c291acfe5016948ce8058600a463402c60e522fa00619d2916d003026548ae7fb8492a4533fdc60452279fee0a12912cff700c9488e7f2879aa4433fdc3604c8b9916154290fcdf901d148767f681aaa43740543b05219a02a042290bcfe7189148567f38a20a4273f9c20a5211a00a1d1a907d00b187948367f28382a417402c1275209a0161a0a903d015105148167b78a1ea4073fec2885201a022049a8ffd0110cd147f680b8abea3f7402c42351f9a01600ca8fbcff70e0547d68088958a3e734d451b51f19fc22c028f7ccdd145547b67fd8b2aa3d734f446c51e99f3e02328f3cff711194796808805aa3c73f841094ec59aea30ba763cf831d8d32066d48fdf13e540b6718902ca39338f480489049e2b3fc478a4ed39c463b4a68ccd19239144567f59114a27b3f0c89e511b9fee446a8bdcff722f545f67f8917c9e0b3fac7824e89a0023a22853d001214d466680a91989de73f9476d4f9b9b6a3e6a84bcf85212d469680a91a49df740045268f690ca142568089094a0af38c482b51bd9c3e46f2895cfc3225534c684c8294a24b3a848924eeb9dd6128a77acef51a62193424b810c9a6334c410e82cd0c9934c65248c3702193bd677a8d31149220fc0864d31843a1c043264ef58c9a22440864ee59c623f0c81651dfa0220f5a8bbd0731f6645da764cffb17562b6c12b8734a0e73f3c2d48fe11b96366472b8d931c6e38cc741905f077236c42a7906505fe41cc3d2865719d61da432750e783422bfc54151779ae638dc719905f22ee439c2874f1b8b4e1c52763cff100ea0b6c3675047a08e40aa851cf972145426684c8ec71e363b2400081e308713c6e49b8069087142667649099126e302c21c50999d8e000430d84389e17260477486ab1b321d54785803b06ea142c84c4f23930236646c68f231e360dd484c4f259fda266286cce270fda36c47884f379fda1662836cf9d1fd641b2777ce7f156140ce8198a42a13f10cc480518f950e33fc8c7501d92a240aa8d4c2c706ba475278bc5db1506225c46e510f9b7e3704788918b10da3b5e7c9845b1361421e4368c6108b6263452586931c2636ac675864ea0f33fec0a34c779b56193a8dbc77f0696154c8db8c7718de41e28dbd087236d45ce49589c1094e45ca880c02f06d60714861c28d218603e4212910106fa3b5c2ae910f0ded46c68d88f1704622d3408086d5184223942bc91a89e2f08c45a681010daa308447281451e2e08326e7cdcf213e4072765cdcf1d960df48808f2d884a14aa6e7ced11b9e33641e450c19b9e3b463d381cb094e270449584310a921ba476890c11e5a3bbc79b8d711ac24362777cd2b1ddd430631c87db21813b467968c8906723cb479b8ed706fa1e9c0e584a7138224ac21885490dd2099406a8a111506237460889b71da22d028f0d1e11c9a0f6c79284d304bd47861ed91e1014a477c3378f2509a63b928f0d1e1101a2a8a8f0cb751e493cde66c83c91e5a33643d381cb094e270449584310a921ba479b91e101823bd46958d311df53cb68f080c10f4e072c25389c1125610c42a486e922720832868c8171dcf02dc79cc67f2197187c3dc8c7d98fa12f48d890caa3c327d445287eb0642318c19e81a523c23ce4773842521a22a9a79ccf391e5a35ac55388ff108615bc384849d0fb618e46b88ef2a3c33ce4796910f9ad60f2279ccf2d1ae23a8a792c45723bf1d448ef8183102e02dc33f861f0f72432c6c58c7d097a08c45a681010daa308447281451e49477e0c18817016e19fc30f87b918fa12f41188b4d02021b5461088e51ba20f240c18817016e19fc30f87b9009e22e48ef8f39071a079c1248b8b0b760faa79ccbf11e71432e8658c7d097a08c45a681010daa308447285792351432e02788b9219642660b58c7b041931f602788b908f6477a8eed1dd11721a7c6cb8c7d067147768ee8d89213147768ee8d950419477e8ef8ef518ea306484c51df9e3e0ce276cc8551db2160a8d4cccd198a46a2646cc8d221e477a646cd93191a0ce28efd1df1b0e) (ReplayFast.packedGroup 6 0x4d629e7cdbd1df24b2c7ca8d2f24464f365d4938ea7973f0470a82e505aa4f269ac9035204d4f1e9a793c59b7a42129e1c60f21d54f066e08dbf211247629dfcdb1104e3c428b0cff7200245828b6cff7158245b287ecff71f3a43f2829ccdb1f9a414a93cc0730b822b245e887e305f6268443c9278a3a73fc480591d2a2133fac7ce9108a07b3fc4718903c9e83387c7f28f40a31b387c7f5918ca22f404488b50719c4a402c83850ad9fee34d485651599fd63f048ac50839fc23fac8414da59fee36942e4888ca4f701cc2e08ac917a2120493d53bd80e6170456487e300a649e277bcfe51f7a3bda8cbce1f1f8e465a9ddcf831fe211a43675169a022386c8b4511f9fee447a8f9cf590dae31648f950cf9ae6062c5d190cea77339e42d3893918ed48167428433188e48129dbce8b0cae2ccc90f524199b6195c1aa9240a76b3a2c22d851b243d4ece73c845b149631da9d8cd73131a162486753af9d0a26344289204a75b3a2c4c68915243d4eae73c898d021e31da9d4ccdb131a29bc92053a79eb2086c8f953a59ae6054c86753a39ae60dfc86753a19ae6032c867539f9ae61ebc867539d9d0a00fc902539b9d161cfc90f53999cf2150463b539799b62574920539599b604ac920539399b6156c9204edb84ea3f942ef8edaa0373e0480d51919386386c8c851c591d232c48e250779c3e3fac7e48db11f3a3f842e48a8120ee0c9a8c0cf9d1fd64602886cd730ef644329c8cdb71fc60e2a9c7cdb71fc6057a9c6cdb71fc61eda897ce87225d4e2e743901303a14e267fa8e3503c14e1e7fa8e3511e94e1669f900f074d3c666748feb1e3141be6868ff120dd4e0e8048e3d01b54e068038e3b0dd94dfe7f18cb912854df67c18ff111414dee7c18ff100e94de67c18ff109494dde7c18ff1052d4dd67c18ff10d9d4dce8078e7500354dc6743901316194dbe6db8fe30b29461e6fa9186a6db37d47f488a6a6d73fc4718863aa6d33fc47188b42a6cf3fbc71584a0a6cb3fbc715889aa6c73fbc7158290a6c33fc4718820aa153403c854535fa01e39d4210535da01238f4397535b9fbe36a458253599f3a3fac52250a59fd642929abcf9d1fd62d4a9aacfeb1f3a0c9a7ffcfeb1f3a0c9a720cfeb1f3a192a835ce271fc241aa7fcce371ff2390448f4d1b9a363ffc65e8bda9f373d5421982af1f35435e03985c11592201493d509b9eaa1b9c7cd51cf9fd638848e74fd19fe638cc7e851bb9dea426c8dd4d419a82348c86b4eff98322b245b68efea3d733ec4f391eaa3d334d40c58add23d14d4e69a85a70dca47a29a8cd35131a22dc8f4516b9a6a12ec8f450c59a6a068c8f4527d98b610ac93e90c4a193316c93e90c8a35f316c8b591aea15710ac85584a70c09438e10690e30ea945968b2820ca2e745cc106534f841a0dd4209534d841a15e4315534b8452296451f53498636249c39985a09e0f0c6c49389071e0d4d1e18d873302d544d61c49135132547861c4899323c2105c3e450b1a1620e229a2c389082e0e62771c4770096257c5194f2d88ee0f247718f2ca36711dc0258ee310c9422e8458476a0ab415423b4ee78792176c7738bcd00dd432e1e4855d1e593b8677083c8a1a343441d683c89e733ce416981a0a1bf068486190dea29b0aac8a690caa2030ce40459101164605828d8c339128e46cc8d850bf867242fc0b053438eaa05144274ef980761d52768ced11df14d0627f80d10e36262287cd0f909fd460e8c180d0a67f225c2ed50fb811643ec63e51459546451412f4ecf9546264c76786b4a1ab4354551533d95460174052533b95e2097a88cd11904bd4ce6025855d10c94cde0258a71146533de46486e119ed34ce36b87e11a653dae36b844f1ed53a9e0c589cd1d4d397e0c586591cbd448e0c591229c27062c2c38e12a66b062c3e75333831631a2998c18b18454cbe0c587dea65b062c395532b8b4e1ed40ae53298b4e08b472f53278b4e05447094c8b8b4e2dac6454f938b4e24747c953258b4e04a2991c5a70e094c862d383dca63f169c287531d8866110c72f4fb78866024c7db531b88661df46455319886603bc7c9531788660b3a98ac43314514c4e21982f2a62303f40ce8cf6a61f03f45e9530d81fa268a985c0fd051d4c265c786611ed54c1e5c78ad719ed4c165c782bca6072e3c3f253018cae0ad47db52ff8cae262c7094dd58cae18dc6ea52fd8cae07fc7c952fb8cae2f7297cc6570da53b1622d80211d894bde22d86df1d4d4bd622d859302b9493622d83d924994bce22d89231ba94bc622d895319154bbe22d860ca5db116c11e52eb88b607c2974c45b02294b9e22d8b3ca5cb116c41e52e388b616fa970c45b0b994b7e22d8502a5bb116c60f52db8f6226ec69952d98f6212e296bc7b112614b563d885e2a5a71b8c1d88d32a5a31b8c00a8f6aa59f1b8c49d52cd924e0bec1c852cb924e142c2d052c9924e2ecc783503197a21f8c24081aca36f2f443f19031236d4b1e4c68ad51d4d4b164c6800d1cbd4b0e4c68b651f6d4b064c686931c254afe4c683131ba94af64c687d51f254aee4c689d6a573263410152b7931a1ff284bc877212d4ad62978d32a5670ef47b552b1855233da957c4b319ed4ab62e78cf6a3df2b448f74d198db23462955c5611d894aa60cd8ea6a54f0f0c75352a58baa)) (q (ReplayFast.packedGroup 6 0x518637b8d6b1a4a44647218f2ca8bf373c8c2545d9d663afc932545b9d863adc93254599b9a372c97b521f9eb63a2c2198309243d515e7498e95252943a690c90b523bd3bde709822ea5af386c3a691e49a371d349364f2f9412090c7974d799af214749bb8a872081493e87d91c121823b82938d13724e2493c29c83df25ae346a927d13724e214e49274e879a5e514e79e9394a3d7438c78154558cc62b3c19b9227214e263c8794f09a7a63c246668cc518fb4d348b28dbd1e0543861d093dea187430c115886921c13d167a28c7ca8a320040e98fc71c2a512c1f79450a78b32348888cd523624f14a0c91dd21123c3c8ec93d31e124304a2a91eb250641ec9e28f0927a63ca46628ccd0de24fb47f38c8d19aa50648ee908923b23c3c86094531fce344c7948e9f2506177c74385df1d3e13ac2f38cd921a245545ef93c3288a3b848e0839b0f96431c87d8e150e323f1c7828435220a4bc44f58385229e3bda743d3771eda3dc47bc934b218e0fbc0e98e1528a2512aa29d0e31e06514c1cd90c6a3d733646b88d6d1ac2345c68a8d13199a33146558f57250641ec7c1937917be06241d989bd261e4f0c67b94451dc247ac689937907662f7c0c48d711ada4b6c66c90d1251235b46b48d611d0e39347488e991caa511c8744e87a786336486892891ae235a46b08e871c9e3a3c74b90ed22893a1e6b88cd921a24a2499e8d1719563d5c7c18cf71a8a3a7c2758dbd238235b4662928320f64d3c8899135228a386c612839b13561f2c8638f0721f6177c7828385285547ae8718f031f9a36cc8e08cfb1e523a7c8208f5725063e0c1cd89ab0f96325486392c921f63e7470a87191f8e3c1443a84352582457473c861107fa47ac6a292daa3d747ac69a8d3b1ed63dc49a58801248e4bc47438385258951569a68ccd22ca36f46628f02a8a73e547e68cd91a2a344c74f8f571f0643048ee8f9d1c2a1c647e3944b1e0a200443a934b275a3dc496193771ede2f7c2e192d127863d4ca228ee11e722da4a1b54519e0a3e84a27c435289b4574792544b9c2a1c647e39359220e34ba9f6d34f27d95126a158f04a51733648688d6d1ad235847228e911d32415487c93452515511e87c9344a88b45546b88d6d228e4cec72694439c9e4dfaa20cd711ada3914723937fa2264352790d1c1229a056487d52d9a5b24b5468a8d13199a4874790808726fd50fe8458e432675350e87390fa9a7b34f46a191c29def4cec99b542ba5e210d29e2d3c517be50ca9e2d28320f626046218f831a264ddc9bc8f6d1ec23df47b88f791ef63f9c2aa84cb0bce4f1479490c72696345c6b08d691ada33648aa90d128623974a0093ff222625e49e192ad285633ec84293491df2274c9ef83a11dee3bcc81283e9203e0b1c7e9854f219d50f655a89af1c2a3f1c9ac907d220a17144f592311bd6453aa1dd0411a2e027c8e15439910a26ac44f54379b664ea2a1ad05d253950ce6628ccd1ada33649e1943121a2397488993fea86340bc941907b285e36f4a0190e324fe31eaa17c981188642149a38c7b269d50b66a492ac9def0e8460a814b06ba50248ae8afd042e3bdc7da90fea85739748898df91f3a500c9658f95285640947469127074250b44a88db3275150b61ae8507114650247618951247150ae7e69183203e0d1c1638fd322463edc9d18e11272d4f0e6b48d6127854f16940902f0aaa132c9e24ea19d3a3a547509407224950a66e58dc319823324a13cef92109509674e8e9522a1508e70a94219f924d52a0fcdcb1b8645949a68cbf1e05507670c8fc920d9506e93f8c431df232fc9a3541998e231e4a0bcc1921ad505665f90e2a1a34304868541395424e9a707cf91274d3abe8aa88c71c763f146ed8e091d5e40b400491052342384488e8cd91b7a4f4c8178f431e5636546cc8ee123824a1c8888cd52506500c93f8ccd19a24d0c7078df526b1383e70790c6a82302fc92b522199a240c2a04cdf91bea052c79b4e0fa37e3c448184eaf9f8a37746ed8dbd1b863abc9fa8e0f1c1233ec71d93fd27fe401c6b88e5d1bf237cc72c901707c2203c3c792c725ee219c1d288e70c4e4a8481385e914ce015c4638f6f138e172c74f855f12c2502486990e5223a5004a07911322a24fd46818eaf19f6401c71d8a47212e407c8128d67092a3b848fa9201238207043d490fb229a488483c869b239145463079150a81f394c725940d9a4e502e99d9054a813215476c90972052501e80f8d632049501688c9338a8074a0c83d89811b7a333477c53d39b16476c9e98c7118f2435aa00d3371ca64cea9ffd2891ae2394c72c9144a7fb336486853fb801e3cf443692df27f33e546de93f79a5e4f349f453f580ae41028cfcdf51c2a4d648cf8434a7e73dc49dd846903124b5490e53f19c8e395486a9054a7df347468f920b10f648229f6d2c91e0e36f487153eb9a4634746a485eca7d33e5491153e79dd24f4c96253e5a1ca4f8e85893dda7ba40a29f0cdb51b6e34ba9efd183224e4f7674690249b1f15944b48ecd21c94f4e6ca93d2a78f4f1c87151b7a36e363c3f188050359363e6c48d8f1e1d4f6e7228e81210d4f66436800f25c23cf48c389d31a5d4f5e2bb85df24a63cfc69751979f2a387c6d98f05232e21d49eac6f327514f4e8448f42a78b4f149a153d19f82) (q (ReplayFast.packedGroup 6 0x4ccca458e5b291251ec8898bdf2986532c33b840127bd538666c8ee123824a1c13286e9250a45cc91e54dfa91e16a4a5a91732479537628e8f8f212d536e74e8e95284941be72d948928f641bc88954d99e9232cc68c506fa6f63b1c81290b1203e090c8724ce79a9e425a8abcab9177e34c291eccc5199a509aa61d4c31c7238cc7eb8463247a3ea4a65948928f6396c80b8969080243fc8728a8f22ad532e689937ca9af535c1329287238244c4a694f699d363a4ca12d4cd2161535e72d948321323664374928522e6396ca44947b281a444c898922d200a3ba46cb8e391b2638cc8608cd929ae05c41818cf10262525c853858b1baa509484c8d99250a45cc7b48ccd1df1535e86090991b321ba494291731cb65224a3d940d222648b478f8ee9230a535c6e58e951d3a50945ef94c12996396ca44947b281a444ca608bdf2262401471c8e3319ce0444a4b90a7153a4c7ca6490411b621f34821901f21ca41bc81254cb9df2532c84254d7a13236649429173188644c49168ee929ae377c13a8de5298a3392a6bd0c12262336491690051c6a365c71c8d931c664a5497990db08e6429ca4b8673249e172491354cda99a40a2a6acee9205e42646cc94d0a9a7336477a8ee0a9a3438c65f942ea99f449c8c194cd9ab24092678cc4326924b2c6c2ccbf1df13da68028ee91c7238dc71992cb210a04c45bd8f49292e493c8538a9d263e47e42e4902aa3f332cc5e08d18a997532c9bc937d19de33fc7b18d1917824102a65d4c117be532ca608b5517be32cc5e08d1923f23da47b18d8526f640946789471203d532e8208cff02824dec8128f651ec6407c0758d1919ea425a837c57520dd532667f8a8726f1339ea608b5517be47e43bb8ce7204a4de49be901f19e23d9484b54c18cee1004a63d025203d33966629348a98b336486090051c7238cc0988c2d292e3b9c8538f35219a11ca916d005291251ec78f90991dd2366472d8dc51b7a48b4a5a9173298a14541cb8f2328be522c5ef915522625034a47911319ca4a1c8e08cd91dc133961328cd90dd233346898d611ad2520c77c94ab259633e46868d051ef604c45bd80ab21ca42ac9be9497249e4f7c2e48e7f1f92405c67254c5a45a37646ed8f1f298a2eeca6390991b3252d48b98dbd199a3be2a63d27f294a517c802948928f6396c8aa9131281a523c88994c7195e530479154c79cb65224a3d91131a163714791948b17be344ca5d54c599b248b46de8dc51e3e42646cc915522623b848e0928704ca1ba48c2928522e652b4a52949f24fd50ee71b8e331cfe2692a61ce351c6648aa672cfd708c643a2671c7cb0d6e49ea8e9ccaf1a163e0c8e98ccb199232bc6858f8319c6339413393791a620ecc9818f571a2e33dc3cf94c2a3a747c444c8c1326164c0c05d937b23a63d845b8943aa9872dc48fc54c19a16522c4548bdf23e2329c64e94bf1a264de2a5fd4b5291251ec72d8e351c6625a42b2867708024f7c7e58cd919a2520c69890e50f960e6c92790ab150248ac71094bda1ee3ffaa5dd07b296a4dd49bc8f6d1efa3dc47bc89690cee100485593df2976470466c8ee0a9773a7c70a948928f6396c71b8e33250e0994374908f2906439473f824704e251e487a890aa973183c33b840121d552de5ef88a91a16365c6c68cc919964edc543816319564de493d899b193e47ba76ad4b122622d545ef90411ca239249bc857519ce47e43e68ed52232422aa58d1311ca23924a5854b5a50a52ce6e786e8a96319dc2008ed52232422aa57cee11e8e0992a56cd0b199a52ae84c8d99250a45cc6de8ee91df24b2c7bd8d1329162f7c9ba4e0b999633246cb8d8d1c16410465791f11356327493d54a9999633246cb8d8d0f961adc93d54a79c6e38cc73f89c3134952966cb90691b1a528e8188c7118f231fc9de54a1959e5262a4fcccd1df148b66eb8ddb121e1f1c8aa922ca067385c7e28a8f0f1e43fc819946aa93b0644a4c549ba232422a901ce512809524e9438ccb199235c472b90d31db224d46cb8d8d292632bc655904124f6058c3038191225a3b3c6518343111e480aa4cd0db22f5524e6b88e5721a63b644548607032244b4a498ecea45b44c4916948ea92f3ce4a4accd91dc1524e2cb8d0f23e1382e6658cc91b2e36349db8cab2747221493d53b79a02058c8f8540da9123944724940ca45b36f46e18fcd1b8a4014a44947b21323ba46cc8e5b1b2e38e47198ccd1a2a35846b48d6d19b2373c8898ee10dd24a148b98ef9259604c461680ab1e723b9c9ef90a71fae3f142c5815508e6442c99990cd245a0de454793b723aa4c0437d8e0b274548b67e2922d21fe3ad4a48c6fb23a9523ea448e5126764cdaa46cd0909fa47faa45d48928f6396c6b693c32225522666c90d0a90f4bfc6758e790cae1da463b54859c7238cc7ed9242a90735846b48d6d27c54ed67ad93b4a9034ea46309252a8ff3e747e68db1072e4ea49c9919718c24c9c4789252a3134624a3ec0e71a6151ee9448d711ca2395c8a2547985ca39029a9ce8101124d4a916ce391c6a48b2a3bcdc91b8e4af2a1fc6f7228e34a4a1f54759c86422aa39cc1900e63bac97e54718f9a19dc84b546f988a4872a36c7a524a551ae2ff936aa8d337046df8f92a7834b2c9e08f06a8cf2c3c72054659c9e4462a31c46926ed) (ReplayFast.packedGroup 6 0x9948c28171247948b666c90c122aa44c477494c529162f7ca148c43245a3b8488b948f15f607ac9279217245a07ac8e0928704ca1ba49429429188653149a394f71dd242146cc942f1ffa401413a917b1df21494a649045208243246d8868b1c3252bc8a65217a6923dec689937ca95f02fc8f15117a852310ca62934729ee3ba42d4923c9d47416445154c59b8a3c7c8aa9131298a45546de922d28523ba47518515072e523c0f5948b17be33346898ef9222e4df2a62d4c529ee038c8c28cd9295d445e7bd92caa98b42646cc927f1b7a52d48b98ccd1df153de6b68ee91b3248b475194a529ee50bc8428ffd200a5224a3d8f1f1cb6444ca149155226253148aa9131250e534c8e054c584ca430466c86e9230a3b8494294c5285252949168b0b29e2523aa62d4c5294a50a4a7854c5a91e27ec5cc882b298a493c8a68dcb29b63be487291172932053490b51179cfe3a7c7e194ed222e42aaa7bd1551bb63ff48028f1f1c6a38cc89894f72262371494391c119b23b82a7bc26519b24614487948f13f62c2c92794f71e76037a751d42918863a8c93f93471b7a333477c4ea3a852310c9168ee9294a342c751948b17be45546e98d1326ea4de47bd81eb26922ad4a474dd3a85248f47744ce58486531aa6fce291c5e38dc7198ab11c26242a79dd0ef244d3a8ea528d0b1d46371479d849d217637646ed94a5245a3ff48029287238225cc846917b074a4164a6f81cf19ca44c466c8ee09d4709943749155245a522c5ef8ccd1a264de4a5581eb1776523aa7bce371c6640aa672cd711cae50ec76754df9c6e38cc815522d998a48b4a6f8d6d2852310c6728e5b291251ec8899005268e5294a7b922d1dd242146b694291ae24a1c8e08ea31ba6372c8928ef92262333c7704ea3a50e4704a6994b5245a3394a6f8d6d2852396c7748d99285e522c5ef8c43268e529494391c11a1642148028d711c6a395c71991311d46434c79d849d21763cbc9a4949d240652c49bd8f7d1ef23b348558ed51df2377c6f2933f1f2e5384851533fa1ce19cc58a908d267e2a0479a94b7245553de1328cd90dd24a148aa94f5a262342c7748d99285e522c5ef8c43291251ec72d8cd119aa344c6b08d69290648f49ba93791eda3df47bc8f7b27be42ac9a48ab5291e25a487282471c4240cca71924ea9e748d4a49cfb5243153be66b8cd323df26ac4428d30993f342ca148c43268e3ba46cc942f29162f7c454908519b23be47708cc91996382c7498e9b20664d2492794ed215653a47e38e1520dd53b66658cc91b2e363413c839b24f541be72d948928f6444ca71867d150241bc7be94ce9ad735ac7518ee0a96f436c0574ed59a1652dc76a549d956a5272797cd711d463cec24e90bb1cb6395c86990b11a16522c5ef8f7b060e244c763937b211a42ac8128f2f1dfa3b3c0138e210cfa3b347e494e2a93b35c47518f3b093a42ec71a8d971b2638cc77c92951992332c86d9033211a2b3c9135429a1323664a5a91729e934a1c77091c099cb331491694df1ada33947a482650dd2455489890991b324a148b99297294a310c78f918519b2396ca44947b2226522c4548ee9210a53c4a4794c51b96536ca148ef9199652749a48fc32066493ca768e1729d33a7c8648caf276d53b6a458a4711524014a44947b29da32ac1cd93b7215653a482054ed9996291c4549005291251ec6cb8d8d29da49ec64f82792156538c806867d21ca343c8f88cf5195e47fc78690411d3e266c0ed91eea0671adc3e58d30a98b42646cc82650dd24a148b98c4319b243048028ee91ac235a491e8ddf1bca1acc9a4813116f630b405594c5292e493c77393df1e6a3f5c05787932066526294bcc43198a4d1a7a4d2872382534c943948b1e3e517c7a48cc529be529484c8d991ae248b46b69131224a52d48b98ea31e76127485d8e5721a64a1c8028ee9210a53c49019297211a53bc84c8d99296a45cc6b88ea31e76127471a8d971b2638cc94a8ef921b6524c91354f19dd2365c6c689a9165e3be46788cc919964e8e4d593a2a9df42646cc94b522e6310c79d849d238240147748e5b1c7238cc6ef8de50d664d240988c2d0156439c99f8ecd1e6a3f5c0578793293240fc85390338ef6396c72b92c70de640cc74f54ed994e365c6c68cc904ce49ea94bd0991b3252d48b98c431e7612747748e5b1b2e364c5bd86730f1a4d248738ecd0d66428c8859296a9d71d349314f49a13236646b8922d1ada44c489294b522e6310c7518f3b093a395c86991c1200a396c71c8e3324fe4d1c65f8ef91bc6377c6f286b313524b349018f49026230b405591f921ce4cfc7668e9f1e6a3f147eb8e17206623543c99133207e4b1c9b58ead214d53a6a718a81201a19f48728d0f1a92539e8ff94e58c2e117c53d93dea9c738d471994bd2455532e4479200a93b537ca52922d200a5224a3d8fe51c162dec90b8d0f249e0534a4e90e4a9873a4c74d915099cb48b47748d99198a50baa70cfc7200a162c8319234a9bf4554a6f54d78e825362a6fd22d21323ba46cc94df226248b484c8ee91b32535c71d94e129ae38ec9168f1f21323ba46cc8ddf04ea37940b894b522e6310c672913129a533968e0928704ca46146728cd9281a44c48028f7b02622dec61680ab292e493c7738f35015e1e4c26f90db207e))))) (q (q (q (ReplayFast.packedGroup 6 0x5032a7ac96921c953162e491e2a9634304a4a533fa67e50a477494b1298a53d478f81712479483e9018717241d480e30b845f298d483e90791fb0eee1f34a6353ef815a06ec1f094cea97714d47118fc11e5d53d677494c51ada4554a7a948f29162f7c99f9429188652ec77494c529162f7c842933f2852310c6668ef904ea4d247bd93ef1dd23664a62942f1ada4554a7a948f0aca396ca44947b2226100433b93df202e4cfca149085199a3be4a5a8c4304ea4d247bd8de12022522c5ef8fe11a264dd468290ab048e47329f7cd1326f952eea5d827526923dec9f28d1326f952eea14923d1dd14f96a44947b1cb610044b4867727c953d677494c5267e50a42d4923ca98b52c43ed849d21764cfca629429291251ec7748e5b1b8a36f46ed8dd90a2a0e5c0718f1f29ea410474f8cff1c324554a06948f22263c8ca458ccd17be2d5477c94ab29764b2c37481411ef609949bd9287202e25a42b2867723824f7c7708f2727de43947fe8eef1cfe1f0c485904f214253ac8ef912d08c6480aa69d34f259553d6a58933f01c63c7c1cb8dd91bb63714a44947b1cb653d4a6987170d163ff48e99495299252d4837912121915326a4190e4a3a736f46668f0aa92b52548a6506f9dd250a46de8ccd1df24b2c7bd948b17be33fc6899374a9b73a0c8ea5121a0864484a7554d39cb65224a3d9155281a444ca7a94b1267e038c78f94b5072e37646ed8dbd1b8a5314a148ee91e46522c6668bdf16aa3be464f92cb1dc23dec8e0928704ca1ba4a558d131ac235a4a418cf91a1a34149be90e52156405c2b287ed1cfe410c9ef890b048e42848ef4cb99a1a25a49bd54f5a67e14548aa948ea963455489854eb9c6a38dc05f94eaa0a341449314eef9b6238dc71987ed1ddd4cfe662933e990306ec963533fa852310c7748ed5294a4cfc6408dbd0d6652c49a44c819dd23204a14923ca9df53dc5844c81a67e1f1c76a94a528523ba46668ef9259652c66688cd527454cfe99f904129623b54a528d012852310c7748f1f190253bc6de948b17be53d4a588de11bca373499f8ab519b24554a47882b1732396ca44947b29162f7c7fe90411a023a7c71a8e371dc245349308b092142344ca41937919724392a7ad3491ef6344c9ba54efa8523ba491e94b11e3e4cfc8208ed5294a3404a148ee91b8a53bc6ec8ddb1b8a52c478f933f20823b54a528d01291251ec72d8bbb1ada522c666911322aa2f7c785948f1a2652eaa77cccd1df252ac96586e904ca4a1c8e094ef1dc132e680b874d1c3639fc9364c81a9623c7c99f90411daa529468094c52852310ca44947b1dd2396c6408dbd1ada444c8aa948b11520a8465c8dbd29162d545ef94b5298a50a455a948f27de334466a8d131ac235a4a7a937520663df4a69924e99734d247bd94f1194a32e49d14c81a8523ba491e94b11e3e4cfc8208ed5294a34046e28c811bb2376c6e2933f208252c476a94a51a025224a3d8e5b177635b4a458ccd222645545ef8f0b291e344ca5d4c8199b23b848e0928704ca1ba466694aaa67f331499f4d199ea2245c68c533fa96250a46218ee91daa529499f8dbd19023ba499f8dbd29162f7ca5891551daa5294a148c431a16536c585948f156a4d247bd8d1326e9536e6858ee91b7a396ca44947b1ada444ca458b5506522f7c15088a922aa52d46e68caf1daa5314a148c4323e2329c64e94f126922ad4a4793ef1dc2334468994f5206634c49ba8f45192a325c7b292f899033c7c359934919a233549d152f98b5e44daa78cd0b1ef6374c65cccb9196e483299fd4b11daa5294a148ee9267e2c2ca7894b11daa529499f82e3039e05245858ffd2852310ca44947b1dd2366472d8e351b2e364c7198d0b1ada4554a45948f17be4be468594291dd237145dd8ccd1df252ac96586e904ca4a1c8e094ef1dc14be6a17908519b23be49278cc919964e8ca7693490e0e489c29289b321b64be4827945719024a1c13290c10dd237549428e9d29b642ac8728fc71c4241baa78cf1f29e22c2c4879155291d53c6842915529e2523a640c7db093a38d471b8d8d238244b47708e3d24c23fec4118c80a9833f1c7108f2ea67f3b54a5294291dd24cfc91e94291dd21f1c6668cd119aa3be49d192ca993f347c68e920aa67f52c476a94a5195e5314a44947b1cb63c7c685933f193e50a4a44947b1dd235c472d8d6b281a444ca458bdf16aa4fbc7708dc51d263a6c84294c11df253248e94c9fa3824a1c1328cd90dd24554a0691131e46522c45491f1194e3274a5f533f9daa529468594291dd252d46b6948b11524554a47933f29623b54a528d0b28523ba464f8cd91dc237148428cf11c163be299fd1c1250e09943748ccd247a2eeca5554bfa9162f7c68594291dd233346688d131ac235a491e903326ea4de4a55924f1efa52fca69c7d327bd3c7e78f918504ca4a1ca6991c0993f2eec3838c9e9dab50a4621927f268e36f46668ef8a963455489852038afe4232a4ec1911e5f19f4a5ed4bd2235449687b91e69ba747c465393a39b2e36349d14f3b8376477a77ecf7d1d8e4dec81280271df952be6648ccb2065531666294c4a42f4704374928704c9445e80386631a323d4479c522da8524a5aa7bd0a124d95316a62942918864d1ca7b8ee9245a3c7c88b91552262534a88bd1c1250e) (ReplayFast.packedGroup 6 0x3b5458594a51b8a1a2ca4a866b1cb65224a3d91131b5e27747fe9017267e558c72d9482aac74394ab194eb241633fcac554bf9ada522cab795791e6a52fc6d7948928f6405c6e2933f16aa541467c958521ca55cc3f6958123f6525c80286732ae154165ef956f1e3e55e480b8d1326f155c68c5957cab0b396ca4150439ae2396c72b90d31d9e558c76654bfa97e3cd679a956f1e3e55e482195851a1a55c4a8288e92afa371454694951ffa396ca44947b2226352480b933f235256346d78d991c6a38dc6c68e19017e495c436904f24c2050c887558da41608eca45958b97be4dec9bc8f651efa050484b93deaae3405ca448d711ca2395c7248d271ab6358ca06911921a63b8c42a8ed923522f7cab893deaa0b410c79a8e5b291251ec8898dc523520ee44a895052916360e6868d49202e55bc99f94891ca239245ef8a4726f64de490091ff1eca3df46c193df2306409499d90971d6a415428e815b292e55f4ac1c48f21b954166b88e5b1cae434c76c90b11d9a2f7ca825585aade3c7cabc90431a1a405c66d8ed5291251ec6b88e5b1cae5294ac2860f1db2434ca06948f222646a490b91831e163df444c93032b05410e8219155291d410ea44947b1cb653eca4190e49aff405ca44947b1cb646a4a7d90e51db23b345ef95719efa4deaabcd57922aa5032abcd56f1e3e55e4ab89587291555c6ab78f1f2af255c46bf904322aa523aab8d56f1e3e55e46868cdb1daa35c472b94a52ae2434ca4792171e1622a4a4555898b9252f2ac3c9691a1a2f7c6899378ab0b34345ef8d1326f1560e3078d0d26f63b1c12190ea9e6b4554a474d7f9a1a3334a558dcf0dd1410e7ca8db3267e38dc719895107724ea49c98c61263e26947048f10a42f55bc66d8ed5294a371490b8f1e9e17073c65791f112a236cc808956f19b63b54a5a8dbd1b8a4cfca148ee91b1a3f947ca93a911fa070c43a83a51e1619b44738fdf1c6a394471b90f1132e52544fb926124c62ab49b94f0ba41641bcabe94a90e7a3c2c8558fc71c2a3c1417293cea0df38d47198acf193f26bc913557fa9123944724829d020a5254abe888f2a26502aa56d1071e0955e6a44947b1b8a55bc78f933f1ae2395cabc90d321ca36cca56948f297e1fb4abf868b292a53ac64f906f241555fea44947b2af24394a568d711cae434ca4794bf1cb6444cab78f1f2afe410ca45557faafe522a905d4b51b7a3ba481790991b32432466690e2993f1fb47138e7f1b663e54a808f11098e08bc8ea90a1124249b2abfcdc52ade4cfcac09497291e55cc3f68e271b6652d46de8f1f28523ba471a8e3905422d54abf906f199a432477c94eb259652547bd8f4d0262483464f91fb241635fc7f186770aca402452e8f1127be3b9c43690cd1e6a259c92555819f322da4a80557f9b7a3ba481790991b32333487155739b8a55bc99f90070b5e54047cc9496a08736f466d8bdf199a3c2c689933f1f2a540426391d50fda389c73f94b5208636cc6e194b51f9a4cfc6cc8e5719fe43c49ba8f792ae642aa821d0c9062249b41ca904521b154066d99501208552feab78cdb1daa3c7ca528b0b195e396ca44947b2226522c68588a923e2336464e8ca72ade36f46e28ee123824a1c13286e9297e3c8aa56d48928f655e4872956f19b63b546e18dc51e3e4cfca8f9503294a3e5490bccd91dc2485ca56557d99b2493aabdd121215555e672d9482a7bb42c4200867727b955de7ca83a120a555d688c87b31dc555ce7ce90871e2155c672d9482aadf455489854cda16206ec05694ccaadb3ea49d4556b85aa409aab4d0b10f1e1beca6655679dd2331484254918f1e5242ab2c1bb015a4752ab1c8d112c64752ab0cdb120821bcc2e493a91f2a4b2c5bd81311a854656004931f1c4636f46d890112329557e7748d99198a50baaaed3472949556e8279559945e498aaabce9f1c2e38dc7198e7f1562555617f890b226642849b4896124d9554e6d98e9f1c6e38cc70d8e7f1562242c850926d062247547e984c7219d55468d09252aa9f44b487d54f79e7a4fa2777ce9f1c3639fc3f68eef20b6242c1ac94f6aa9b3f1ca4e554b9cfa55267e993b0aa8f493421451958fda410c8ca953aaa8b433c9cb5543a482162aaa0c7cd212d54fe8249396aa7b265c8f8553b898e4752a9cc7cd1a9e30c47c39096aa6f468495255359c321e942cf9257246e41142e254f99c6e38cca7c902a9d4736c44e190431d464992a99c0491fb64e8268cccb31a3154c68c38e40aa5f274c70f8ef32a5b3cfc788552ba1560b948c65529a3424362a93d0a12321549681b9368aa47254480e9521aa2a0bfaa8fce271b5e3f346cc895129c239fca8190431f62521c17f521fa43e3edaa8ec92d1c4e546e4d7918aa9d7389ca7580bf039a411492b550faa1e42c2a8cc54f254d545e54094e2aa2b44cc9208fa92059544e6a2815b1e19544670b902caa1f136c2fa94cca3df332466591eeaa1b52843689232aa1717142cf9236a927524c9115509a172477aa83d0db244d54166868efcaa0736cc4a894a72a034c7c9c954ffa6d20d1c2ff91d4a9fb136c2fa91d4a9f72bcc5be91d4a9f33a8c91954b79f8240b2a70c9511b6639fca5382ff121649048508fb52322433c8ea51218cfa53264d794e2a67f331499f51d39ae2395c4b493e51d9e)) (q (ReplayFast.packedGroup 6 0x53043f694a4a2ef39fc7138ee91e6a3664a17956f1e3e4cfc6898d611ad24de49ba90170aca3de49ef90ab048e54be86c91cb23bd5306a148c43268e3ba46cc942f2ade32bc8f88dd3194e265c350903326925254698957d073601e4a6090aa9a373ba479a94292479410ea4590431ffa396ca44947b2226346c6a481cf1e464554a478cc520f63cd4a148c43268e5294a978f35285248f477454efa2ae4d22a94d3492abf455c855552faade3c7c6868bdf1f06344c68b8dcf26ea1ba47b0952f196a4ab2a06cf35285248f47744d1ba086346c8218e5b291251ec889940d22aa520ca4790e5198a557aa06cf351dd23664662942e9a373c8c8aa948f198a5224a3d8e5b2906439479a942918863ba49a38d1b1cfe2f7c7fe8f352ade3c7c71a8e371a160b8c0a4957d281a3734a4a94b502d24324a948e1b0e221d349bd9261202e53baa06d42918863cd49a38ee9210a3be4a5a8cc919964324a7693a31c3642aca068cf09a37529468d923caabf41ecab78f1f19fe0ca45ef8f352852310c77493472abe52948bb8f35285248f4774555f9e6a55bc78f8cff17be0b8cabe94b52a52344c9ba5529a852310c7748f6d1ef23dec85593491c424482821d48b2086396ca44947b22263cd4ab78f1f267e395c71b8e3317be54a4aaf9155291e53c46e68dcb1e4648b4a5a90c920ca22a46868d491f0632bc8f88ca7193a33446988f571a2e4ab2832d4a5077236c470c87a524ae41946309045258e17142cf910b198e32cc88b926506ba360aa78cf35285248f4774555f9e6a41ecaaf510baa5e373c374552faade3c8c78f8d0d1e6a4cfca148c431dd254bc68993492af33dec9ba5529a08654a4662956f1cb65224a3d91132af2442c8aa8f35245a2f7c78f8d0d2852310c77494f1294a3a8c6d8956f1b9a3434523957f1e4614f45ef933f2a5e1ba4132928723823b8468f8d231abe359c78e94b5126a065468694891ca239248308e1f21563de4a8450619b623734ab7933f1c6a38dc71990611e22407c436800f204a413c877859f20de55f47649495172a498278ecf1d238a32c4abe93eb135e002c86e94969d474d247bd8d1326e954a68aa948ea1bb198c86e55099e3255ee2c8940aaa5f52d46868d131ac235a49bc9375026a3dc47bc93df211e42ac1d0952ea9e355bc79a95791b9a48b44548f1f1a1a38d471b8caf23e23f7c4cb949513ee05a493082e121de334490b510b9e6a41ecaaf50dd8772372c6e68e5b1cae38e471b8e33214e437454e910b0b3e4c7c82f92a8aaf33cd4a14923d1dd1410ea4590432af253c468d9155291d53c6abc956f1e6a48b4a5a8bdf054222a478f942918865224a3d8ee91b32396ca528cc5195e342c8f8942f194e327486491552906523c87289c31cfe386ca7894b51a1655bc6688d13206634c49ba957d07363db4abd54f1a6923dec18394f112264decabe90052156405c8bd867d2a11346ea5a933f291251ec72d948321ca549c8648f22aa4f389c1dc8db11cb6395c71b8e330f4a419492b886d045e549ca2c554d873655f4aa690aaaaf3410c72d948928f6444cabc8d1b22aa523ca4190e5198a55bc78f8cff06522f7c79a9429188645dc7745579aade3c7c67f8f352086373491688a91c6a38dca528cc5195e47c48aa8fdf132e523ca4a89f702d2498417090ef19a2485a8bbd1771b623734ab7933f2a3a55f4abc8ee123824a1c13286e91a2635846b493751efa3dc49ef908f2a520e844e98d20a2ef4d247bd8d1326e934864f58ef2aaf3357c6b395791ace357c68e8d21125a389c6e6956f267e45dc80f90250b3e3a8c3319497168e3bec80292372a521b42abccb7d15e6531a64fce351c66327a68dd07b1e4540e681c9358a42f47c4653956f2852310c7748dd3206652ae9a4906f2af93bf67748d99198a50ba821cf35285248f477453838ac64e0aa95d07b1eda3dc47bc952b211d50367e39120a22f38ec77091169e6b55bc78f8f35281a410c4b48efca81b55bc78f8f35281a3ff46d9904119fe4cfc6b88e571c6e38cca558e5b290552ae869948f12a2407417f92411f2a3334a558dcf0dd15036a45956f1e3e3cd48218db3208233fc74f933f1ae2395c523940d21a6523c4a88d7f05fe41149208f95242e38641dc8f10aab702fc82d92571d0621b4aad91d4a1d7183c1218a0921d535fe6e290412912394471b8e331c92407456789f72afa525444795132815503672d9482a087410c8aa940ca08737146d9904119b63b54a44947b208635fc68d8e5b2905346e8728d1b202e55e45ef948a9aff410467f8d711cb6395c6bf8e9f267e396ca4194e0aaf333fc68993789a373ff4ab78e9f20824cfc71b8e331dde386c73f94a515622e6448594952142346a821d043202e3bf2821d48b20824cfca44947b1cb6410c777948321c9410e5ef90431cb65224a3d9113208233fc66d8ed5294a55e487295531a264de277ed041291633fc5ef8d1326f1554e454956f1b8a410467f84010cee15949ef955303220fccabe9495132e47c435b87cb194a33446985043a08233fc6b88e5b1cae35fc74f933f1cb6520ca704d7f9afe523c86990431db242c45ef8efca9c35224a3d8d711cae434c87294e1291d55e672d94829e6b55bc78f8f352af2561ca4555799e6a55e4ab78f1f297e35b4a45956f19b6) (q (ReplayFast.packedGroup 6 0x50a4a44947b1dd2366472d88a9148e4f94662950f29fa3004842942f21ca3be4a5a94a9276e53b4abe8cf521562b3c8ff8fc12acd382e8aa948eaacf4034a5e4eef9a363bbca45956f1b0a5294821942918865224a3d8ee91cb622a452393e52a1e53f460094d521ca52d46878d492ace33148ff8ef929da403470594af29d242ac9a4957d1c2e5322777d155291d53267e094c89a37410c99f8e371c66405c68d8dbd245a52947778ffd1e163a7c70b81c726d20024433931f21663c6c815955922aa523a777ceef291555667fe8dcb1b9a410cab7948928f6396c72b854f258e464caac94950186520c87255599c6a38dc38895589e173ff46e6956f195e073c17181492afa52547858dcb1b9a396ca44947b2226410c99f8e351c6e05a49d281691b7a372c6e69043267e5224a3d8e5b1a32520c8728e252a423314ac153a59db243947128e7f2a4240b49b48fab1bda27b49309151209e4e92785d155291d4e962a793a4aa4339fc72d8e570012219c89990b30b8a49b493289210a9e4b1aac1ccd519a252d46de9043267e50a46218ee9205a3b947e0934922ae42aa68cd56f267e3ba46cc8cd9285e445c68c9583292d3bbeab78d1b1b7a48b4a52901720864cfca148c431dd23bbc68d9017195a41c48aa948e9ddf3a7c6628e17038e4da48aa8cd119aa0024a4790db295740cc9d194aaa0e355bc6de922d294a32bc4549043267e50a4621948928f63ba472d90712ade37346de922d294a32bc45494b520864cfca148c431dd239fc7918cd119aa40ccabe9555198a53046e98eef21924d24004912aa0e3520c6688cd521ca343c6628dd3242e40cc9a485252afa3f0c899906326c253666f4914eaaab3894a5a8d011a0e432485581c70cfa4da4a7cd16723bd32b665689c322aa523a656ccad2ade36f491694a5195e22a4a44947b1cb62b3cabe948319a24394687940c995b4554a47540da3e2329c8194d1ba916346c7fe956f1b0a529480b933f28525224a3d8ee91cb6529ca0690171a36529c7fe8d85294a5224a3d8e5b22aa520ca4790e5039e548aa06ccd922aa520ca4790e5039e0fd4abe940d1df242146608cc3195a445ca7c89af274633c2a06d0431d3e385c99f942918863ba465f91ef281a4d22a91d0431d3e385c6d9933f1c6e38cca9154a79ffa55bc6c294a5208650a47748ccd1df24554a4794a719b2421465691172aaa08ec17194d92afa4b2c7e189af20e1555673f90431c4a4cfc71b8e3320823a7caaa902aaaaf410c99f95572081346e68d901727ca522a68dd155291d54fe9658f952a7e3b929f2ce5b291251ec9f2956f1b0a5294821933f2852310c77488a91a36291c4548e5b291251ec9f28d85294a50a47748db312a2333477c9155290643946879521195e3c2c9658cd11ba5346ea6a94b5290643946878cc5210a3be4a748e0b295e385c9a4957d281b3b94a06906eaa43410cab7933f1d3e35fc70b9520a7cb522ca5394291dd24f94ab78d85294a270ca5388a91a36410465794b529aa410c712933f2852310c7748cc9197e442cabe8eef001240b47728fc1269242ac6838e0aa7cb3be466290849ddf529c73f89c32086389485990db23be485c33e8d072155442e6658cc91b0a40cca524d1b9b0a5294821933f28523ba466290851df24edc65a8caf2aad529e8218e25267e36cc4a8951505fe529a6c2d42924fe361476a540da1b600227afcf611ebe4ab2821cd6d198a410a79ac39523bd410e72d948928f6444cab790431e3e410467f8e9f1e6a50a46218ee91b3238d471b942f268e4554a45948317be5034a478d1b1b9a52d48858e5b291251ec889948b17be410c820956f22aa520ca06948f1e3e33fc99f8eef1a264de2885d4a522163ff441589fb17324394abe94951c3639fc388874d24c62c2485092d724da19f480b93e52155442ea5a8cd12916291c5ef88a92216410c74f8e1b2ade3c7c8208cff19aa344c9ba90331eda3de4a8b957ca21755bc78f9043208233fc74f948928f643948e9937903b62c6488553e59ef24dea777d041202e3bbc9f25517a93a42aa885d20119ea47c2a06cee91e6a3664a17907b29162f7ca148c43268e410c74f933f291251eca06910b296a33447748f351b3250bca458bdf2852310c9a3956f1e3e410c8208cff1d3e33546898d611ad24dd49d190331eda3df47bc93492afa4f7c85583a11c2a545a885d4a52a4e36c41dc910b21c9410e6b6948b208655bc78f9587198a53c48218f352ade4cfca148c43291251ec7748d991cb650bc9a3948321ca32cc6e694b52192373c7fe8b0b0d165294a7594949b9f386ca5a8f3519a250a4621934717be22a48218e5b291251ec889933f1b9e50a46218f35268e3ba46cc942f2ade3c7c6578d0b23e2374c6538c9d20664d24aa68d309b9f52946d887ed0f4a495c11790a10fda36c470d8e7f1dd23cd46cc942f2ade3c7c99f8d131ac235a46e791770dd2341485590652a564df2659cee91e6a50a491e54eb9b6253aa832d0170aca477c12393dea9e33314ab78f1f19fe2f7c8218e5b291251ec8898f352852310c9a3948321ca52d4a788ffd161645dca5254f1aade3cd472d948928f6444c8218bdf1a363344a5a8dcd2852310c9a38f1f19fe22a4a6094a522ee50a46218f35268e22a4ab78f1f19fe346c6e694b519a2) (ReplayFast.packedGroup 6 0x3524a5a8e231f2a3b94a3f9017232546569658cd528f955ae7dc956aa09b36bc8218e23267e3e747e0902722fa157c8ea92571d564132a80d5231b5e370c8218e231c624cfc6cc95652a02410cab295231c464cfc8ca87ed2a4546568ca8f2f26d23ea42ff953aaa03465473f87ed26d240b47d38fa9290e54041ca84c724da3b048ea553baa765402a3ec17528f940f681e8efca81b340c83d9043267e52247288e49205a3db47e08fb9211e42ac594957b22293bf6774942924794e0e919938324c9464ea4690aa990352247288e4902b6502aa59cd03291239447249017101e136c2fa91ff299e2a84a05545ba4aa472c934503daa464554a47904329fa36bc66d8e23267e38dc71983b912a2545481e82ff20be4754a2d936900124684788508fa966423aa9fd33f1b86410ca7e951e9e1746f43389252aa4755bc6c29043291251ec72d95231e163ff4a528b0b10562e6474f94b12a7e37346e581c70e223204a4190e4aa7f50a4774923d2a463c2cab78d85294a2c2c4fd957d10565224a3d8e5b2a7e520c8724c81a086385c99f8e5b1c6a395c71b874d24c607344738b09226642849b49193190136166628ed49e173c2c454948a9e17410c7858e9f1c2e55bc6c28dbd245a52948208d01296a548c72d948928f6444ca148c431dd2331477e948b2906334466a8a47281a55f4a8b90e51ba655bc668940d2afa522c5238cd52086385c68094b51b7a50a46218ee919ea32ac698888504f24d248558fc329ce44aa6e9d1f11ba61a844cb8615269234c4a588fc30736181c85594bd201a2a04a729094aa2f55bc6de922d294a410477e8cd1281a55f466a8d01296a410c72d8e571c6e38cc73f9517032232d4aab8ab1037602b4a2c87c29e173c2c454948a9e17522c6c28dbd245a52946578e5b291251eca418f2319a23354785956f1b9a36f491694a5195e52d4821933f1cb6395c7128e7f2aaa36f4916903329495556abe81912aaa48b4a528d01198a5302aaad0c9038e545c6839555215606ec0568fc128b25252785d0e51a1e35248f88c9d1a623d5c68b8f0aa92b10a48135517a0863894a52942918863ba466291f11ba632749a48d311f860e6ca8b4f0b9a224ab26c2d4291dd23614a528f0b291652545238b550a7a22a4ab78d85294a32bca91904328525224a3d8ee91cb63714a5a8cad202e5594a539483199a33448728ef92932343c6a491ff23e2374c8068ca7193a4b2c8198d312afa325c1cd93eb21563b8470e94e3200a3d142d791faa94f3ba481790991b32333487154959dd250a491e4f0ba47a522ca5a90431d3e385c8208d012ade3614a14948928f63ba481790991b32396c4548a47199a3be4871948319a23c2cab78cd11b6641048219565292a555c6528191206655f2785d0e5281a55f47859017294e55bca06957d2086385c6808ee919ea3294655920123fe34c4447900d29624e8c13c8607259642ac7e194bca94f47c4a4c8ca7193a265c30a8d31296242541cd8607201a52f48554f0b99a252d48218e171a024cfca148ee91b1a3c2c66894b52086385c99f94291dd236346528cab1a624e8c13c94a725953c2e8f88dd32932329c64e902d1a62315c1cd93131e7a3c2aa9fcdb3208655940c89556a3df4ea443a4f0ba1564f3e9e593cea81b3404a068ca5206553e67128fc10cfa53e48165559832219f48ef4cada96a291c4548caf2ade361472d948928f6444c821933f285232b4a418ccd19a23be4a4c9559195e22a4a5a956f19a25264a4a920b1e16410c77491ef208638946d9933f1dd21bcc183953ea3df3cbc7e1830725953c2e7858f2eaab343946878d4923e2329c64e90331a6255f41cd90ab1c3a539c8164cad9dd240bc84c8d99199a438aa73c009220a3ffc8068a8129cd3c2e0c8957ca933410c7748fc11f8642ac9658d071ba53cbe73f90431c4a36cc99f902d22d200248ea931f098e50eaa4ad0431c4a55bc66894b51b8a3ba468091f11ba6329c64e8997259640cc69894951f8655f41cd8f2f2155382e30b84952401529e7e18ee52156315c9e593131e7a4f3a797c0791e5d548ea91956f294e37346de922d294a372c7058ffd20864cfca44947b1cb6395c71b8e332932410ca44947b1cb6073c6568f0aa9333a7c70b81c729323a7c7fe8e371c660024433931f21663c6caac902aa9334da4a878c0109b617d48729459254a0fd43e1957d20562e4ca4c5523a2aa523aa53d4a722aa523aa53d48b2ade3614a528e0b1ffa50a4a44947b1dd2396c71b8e33294e548ca538d85294a382ca44947b1cb6073ca4190e4aa47410474f952319b2520c87283f52afa0db48f78cc1197e330c88b8ef92056037c87793a320de4b2a8f7d4b529aa410c70b8d852852310c77490851df247bca76934921563f0c837852520fa44cc7828459217945ee86d917aaa47410ca7e9522a94f382c8218c01294d32b6a878c0121c9382e7059043195a3a7c0e38e171b9a36f491694a51b964cfc72d8e57198a45546688cd5291e52ac29283a522664da426d8eeea95755bca148c4329563ba2777c5f5258d32b6a458e0b195a3bbc4548dbd245a52946579043291251ec72d8e5720e2543c60084db0bea4394a2c8d0f198a26cc66892169ddf4554a474e0b9c16410c7778e9f1c2e410468d948b2ade3614a528d012086)))) (q (q (ReplayFast.packedGroup 6 0x3f9ca14948928f63ba481790991b32396c71a8e332ade3614a52953f2ade3614a5294291dd2333477c92cb209a45eca94957ca09b3314842553f999a3be487192cb1ada444c8aa94832916523c52383ed0bce231478f90851f8636cc7ca94b52a7e52d46d98cd119aa51fc7f38e7f1c4a5594816886727521bcca94957d29f24144855553fa1ca3524687953f29764ea437984c723aa45f40048c5721b63cf4a9493e92afa1f4c8f394e5201a47fa9e7cfc328fe3f9ca148ee91b1a4f3aa9fd4b519a2335470e90ab04f20e6c69854bb90ce21d47e1948b148e4554a3f8fe71dca405c8ff900d29763ffc855517ba8fe3f9c4a88db31f2a4e4c56789af22f5540ea3f8fe72a05557e3e994e2a0a7402c4d78f9520a5540e7ca9502aadf4554898533f90ae51faa7fd4fd1c2e51fc7f3913329fe5452828c27920a1410e33e94bcaaaf333477c5051873634c2a94ccd519a240caa91ce1124cd328e65191f6a81b2644785cd4d274d46567e18daf1c4646549e5902727f600248828f0aa8ff35b4a148c431dd251fc6de94b5281a548c7918cd119aa3314a945523aa4641446d8955728fe372c6e690431c4638c499f8d991cb6395c7ce8fc12ade3c42828d40d2aae51fca5a8dbd2a46410c99f942918863ba47918cd119aa33149a4904722ae42aa823c7a51c463f0482b903724a952eea448e511c9255eaab7cc61045e421c8248e8322fa4b1aa06d40d2022555ca3f90432a46388cab7933f1ca236347248fc31b624db4a5d933f2086548ca3f95571b624db4a069011208e3524a5a8e232ade38d471b88e922aa522c791940b148e43246408d0329623c345ca900f20a2495aa5dd57d23163c443e9886d001e08bc97090ef262e412488d902724a21c2c8c3918ca81b51fca5a8dbd2086548c72d948928f655bca148c431dd2520c7918cd119aa4394662940d269252ec774947f198a36f4a148c43281a4d2466a8cd128f952eeabe94bb22ae42aaa06d5231b625224a3d8e5b29064394aab947f1b9637348218e23267e395c81e8f11037602b4a9b536d9c461e94895903724ad411eaab947f1b96373482195231c464cfc72d8e511cae363474f81c70f4a36c482d92571c063a0c4368c61045e468496392e1215e41248238ed31f823ee4759936d0df1524699393b999d64ee2a6acfa11e49555ea9194892ade39447248ffd2aae53548208d03104e1724a58957d111e4554a458a472a264cec82a54d5aa4655bca6a85c92af95356a3f8dbd2852310c7748cd119aa5354a3e8cc526915356ab795232aae522c523947f1e4640447fe94b52086388c99f8db1104e52c464090c90f4a44ac00491a124a5555ea91948928f6396c3f6948321c955166a68e0ea8ff548ca148ee928fe5514aab94d5296a5244aab94d52a4651fcaa294b51b62410c711933f2852310c7748d971b2632fca0690ab2abe54fc9a454919df24214a068cc1198642aca488db12086388c99f8d971b2654faa48d15719e154fe7e1953eaaaf5514a91947f1b623a7c82094291dd240bc84c8d992aae52d46668ef921c6334466a9491209a4b2c8ab90aaa09b410c711933f20ce4132aa2d1552ade548ca3f85c92afa1fb4a44947b2a8a439482088272962223c6818ffd1ca23924a458a472a264cec82a55459cb6520aa06cdb12086388c99f8d971b263f04a9fcf112342515c823c0091b623a7c82090431c464cfc72d8e571c6e38cc8be90271c56157c95292571c76411aaabd0432aca555aa3fd47f1dd250a491e555f999633248ab5501935e36c48c5547fa8fe540438b948928f6396caaf948321c9557eab7947f2a0213c4abe94b52a4636bc7fe9043267e50a4774902f21323664ab294bb207a33346688cd51df2438caaf92caaa03522ca918daf28fe3ff48218e23267e50a4a44947b1dd2396c0ca950122aa520c666948f1df253f4a9f903d2596503466a904319a252d4a5d915721555036872940d00124684788540da96a5034aa2920aaa033ba481790991b323334871553faade5224a3d957d11d254fc87254919b5e410c711933f1f2a3f0c81e8f1129fa5244630822f2752412499a9500a07b388c8338ee4a09b410c711933f1f8241348165501a2fa3ab48fe540ba9123944724815b281546567e18daf1c46157c16a93fb24a551fea4594291dd248f4a3f8009267e548c6d791952086388c8d08f10a8ff51fc9059501296a40f452381952086548c7118e5b291251ec8898ee9205e42646cc8e511c924554a418ccd21ca438c6a48d03281a382c80b949123fe4cec82a8aa11a7255049ef5195aade51fc90595012a46291c41385c9296255f4640d48928f6396c8aa948321ca3524681888f19023c32a3fd5012a4636bc81e8a472086388c99f9429291251ec774902f2132366472d9155290633348728ef921c651fca44947b1cb655bca4190e519a2548c6d78dc5148e0ca415087db093a4cfc77490f10de61724575957d232a219c9d48f551f323e54ab09497259616bc5a391371eca33548c4547fa8fe00248d08f10a8ff3524a5a8daf2086388ca448e511c9251fc8218e231c624cfc6cc8fc1205a409c8be8edca8ff42ac6849545202e51fa8c9ce371c66131c74189a4a8ff55ec8ff5545a0864cfc81693691f523eac2ff91d5098e3a0caa2519599a2410c99f8ee9232a) (q (ReplayFast.packedGroup 6 0x3c3c2ef84eb0e323c1421a92f1070a3c84a27899726963dc48b8933b266d50f672e8e591bea26bc5678ab52506372c863943d2356153c83e905d2a164aa28b8c5e717324dd48b891f0a9fb1f2c8ec55619b9641046808c871fe24f146688dbd18f645e4860911119b23b8466a8cdd23ba55846688cd523ba1f2c60c86b724f55586927956119ea53848df9430aac3405c6688f292506335466e90c123ba323474f90c71f3a3f1c70a9561156a26bca568f0f29c250c46fb8e591cba46aca7e907d229e1714a9d55619d3e385468990411a0233648688cd51b7a477464691cf27a653848ec8f0f1eae32ac2ef84eb0e323c1443a84352572416495d92f1070a05647908997289e4d2c7b8956123ae3f9c9ba8bdf07664f0c8da8f2f251533d6646839b23b1374e94492a91c9e4512a8bcf792082340466c90d119aa33748ee8c8d209a53841cd91d89dfb4a2c9e18d111a2a3d143e98f5328824acaa9dcdeb24713cbe5cc91f0aac32b044b681392ac23fe4558902b1d064e02a27ce151e0a44144f5843522ba42bc43a8fc707de3c948a08fa31f423a2c91a92c5170604e47409350a39f3f1c8aa8d6d1ad2358466c90d119ba50c48268df51bf239749ff94011ee23df4a41911312d24d2c9ef90e513a60fbca2791cea09b45546899431286650045ef85e726e954666888d151eae3d4c95954fd9b96418c79e94fd0b8a3a0ca8c54fd9b9627ac8318f3d264e17147e79519a472167c95451d79c2a3f1c7ce8d111a2e334466a8cdd23ba3234a568f0f29c250c4a198df723564ab443a910519f627ac9608fad244552b670a85df0e3252b477954db96524b6291cd237072648e26bfccc5285248846d88e9f0f4a38648608c8722223364868928320f631ec66e8dbd208235846b48d6d2aba09d46bf83b924ae4db4007822f23624c5c8508cff29b6392c6fa8e591ca639749e993ff20a2520ca19911317be3ccc80b95350742475c9ef81352a31536e13a8e9f0f4a36c470c83b924ae003c79e8c611b7a31ec8bc8cd9250651dc60c8edb2a0626bc8638519249d35fea1492211b623a7c3d28e19190e444413a8d7f29b6410467f8ff104ea3a7c3d28e1919b243449418dbd1a264554a7e8df527a65004842943325022f7c82890c71e663de482654fd84ea36f47818e9f2506335463d8cdd23ba3234a18934d29c2476478795030a32431aa6dd1b1225600248d092529aff50a49108d7f04ea36f47818db11d3e1e9470c90c1190e444466c8ee1250631ec820924f1e8a17243e9925726da318400791b120ba3e0c67f94db19b243449418dbd1bea4f4c78294fca9b74d34a3b8c191eae3d4c6898d151ada35c4a6d8f2f1ae235b468a8d1318323d4c7ab904119fe3e0c66c90d119ba522443d93770312170c9688f9125b53cbe9ba81890b864b447c892daa3134cdc37b933b1c863b8a6aaced9065221546aa913722a63e2c8938e8f1d99558673b8e731d224e043575541870a4bc2705cd511aae4aca905c1df204955d66b88e531cb2392ca0090d31db20654aba8f190a32227aa8cd0e51cfe477aa9ac7a51b6238641dc9257208a17146e595352a3248caaaed34927a64fb28bccf0325024d3484293d2a0a33f1c8cd53cfa6ea45ee43d9376aa0738647e38f12a5174cdc8aa9443a886393499d5443a2aa35c46b6944326754fc69e18ed91ae235b494490e527e24a2c89a933ca91334548e394412612168aa6dce191eda3de483690c6a8834cdc8aa86f71ad235847c58f9127be5104771552990f6471a6bfcdb11d3e1e9470c90c12852321c8888cd91dc2434466a8cdd23ba32348208d7f04ea36c43d28e1922224a0c6de85c924ae4db4630800f23623cf482e8edb1de651dc7f189d31bea4f4c8de908525023ca4863934b1ef2344c68a943316521fc490e4d7fa49e35fc7fe87ed104e4534a7f8f0f29c250c472e93ff2866520c52390e5111e340ca8991ba9aff09d474f87a51c32444466c90d1250636f4820925726da318400791b11e7a417467f8edb28ee37d49e991bd29f95386a0c9088a9ff09d476d8f3f24a553f68429281218e3de46899155286650045ef8f33209b21ec9ba54299b7a33149a35221998a321c8888cd5236e33748ee8c8d2862362c9108f0ea36f50648db556fa8fe3f9c72d8e371c6655bc8208e9f28524134a458a4729fa455489854fd9b0a4554a4194a51b662ba43788d01291e3c7ca7e94ff29c20bfc6bf8ffd203950a6ab78e9f28fe3f9ca148ee91cb6395c71b8e332a52455489855299b0a5294a948e9f28fe3f9ca148ee9205e42646cc8e5b296a333477c90e325963e54a458cd519a24554a418a4729b63e546d990411a0251fc7f3948928f62544a81939322f6439498f957d07ea35faa6dd48f0bce3c7c70b8fc329b6131c8ea917d18ae4c4c79e93cf20a242aaa94ccf122aa54a472d91551d3e51fc7f38e571c6e38cc2aa89571e3e523c70b8fc322f2332c6649032aa533be484288c50996523c78f8e171f8654a48bcd57d159e26bc8bc8c9f0a4a0e9486d913320b2409c8be902b1c5638ec95254db9d3e385c6d9947f1fce38dc71993a92726219c98f917d29b609c276ac4c7275155bea3f956f209a336c76a885729494136a3f94291dd24134a3f9429188632fc333955ca09b3be493f90852a7f1e04a52556fa8fe) (ReplayFast.packedGroup 6 0x4f429fdcdb31f322da49d4517f92fe38645df91651f8245fa9decd611ad243e29f9cef11c9e451494454c1a2aa1bdc9458ee327863e44a8c4d7f998a35fc65f94c123ba3234aab8cd527e6362c78793bd19be3a7c70c93d3190e44446c58cd9218239746f98e531cb237d46fb8e4b23ba4104a7393a323624fec7e38fcb20e233447618d8b19aa485a761d24f1f9a38647ca839729da36cc2e4940910da318400790af25ca413c97b93a9258243bc98b8e7f0bd2299c928922923ce30149c380bf145e1be47619078a7f733fc7e68e191bee37cc7ca839729da36cc66c8ee119aa4feca048f1124a64efc86c8ffd0772157c8a68eef20ba4b3c7bc8ce9249e3e0c6d98f951f9a4ff49ff8df91be637d46fb8d8b26263cf484f93151f6e34bc9118f6f1fc62ea480293cd1dce3cdc1569013053e424c9cb8e1319f655d465e9003196e32ec984500385d6400aabad57514ba49cc3b282eb1db252e4982948d21c94b3e66891aa9ddf36cc7e69395118e4a729f9cc87222231ec9f98cdf1d3e385c7e18cd521824774646904119b252548da8f951b661f1c8db94e123b23c3c4bf93c52902494c8b28951098e21b4630800f045e4b9c82792eb20b23cf482490a1266a34bc91190271dca45f45f78da312c247247778519249d4fce64391112362410467f8cd518f643048ee8c8d1d3e3364a4a91b51dc23e546d991b729c238641cb91d91e1e31b44bf95032902494c8b28951001e46847bc8519249e325c9f98fbd2ac211a496790411f7a55842348f7918da33fca20887b26ee536c0c454419ef23d5c66c90d11dfa5102967d37529b606229f9ccd9249e32348ee8cd529c247648608ee116d23ce47a98f3d1ef225448038f0f1f2a43448208cff27d234bc8028fe3100255842348b29259e4fcaa54c3032952494aab3cdb107721ce478853b79b620c0ca0494a9a3423f0c9f2c009204d346e80f80272305485e2d5851924f541c68179283218e48166669342a77b40c46388c79277950262e48f10a7f736cc7ca8fcd1cba37e46f98e591b16392c4368c61001e4fec8ae92f727524b0c40c940924095546aa880089ddf17243e9925f23fa39fc8f28af7156239dc7fc54ab9cda42a28d6cac1066e46b28f4ce810ede47a2967cf5718da4b6477e818922f54fce2348cff26ea4fcc2e18f5d259e44da96acacd031e4b54967921d1eba44da65fd2cd2592321c63d9111250641ec4c09403197e336c8718cf127a5500e9668c7b26024f4c965940326914c06941907b199a4fb2a60ccc51afe430474f9557190e53048888e172602337c9d15301990e4444a608cdf19aa3a7c63d90c123ba32348da949529c2476478793c507364592757d0af0df14e8e9e98e5d1bf237cc72c8df71c963f0c71894e71f2a36cc3e393a322fa53b495392a924824bfc7579300a9db36cc2638e83222f384c9cb53a39b6637e46f98df71c9638c4004886718ae4c9c9d492c31d063abe757920596d24812656ce171f860b54400902722c634ba9f5d3c325154f163e38db31f2a385c7e18e311f3a1c64782887520ba4414a8593a918ae3a2c263917d2549555e13286e9250a49fc9a3940322223cac64491732aad530666f94c1190e444466a91b118f6410468091dd191a3a7c9e28cd9249e4fac66c924f21823b8486890171d3e362c60c94951eae0e6c7ca905322ca3f1c70a87191e0a44144f58cad1fce179c60d8efd244532b66c594951f3a3f1c74f8e150e323c14882901719b2493c83e83952ab227ac43a8435183232ac8208d01191a32b29f5cf0f29c246d4a738ca71c2a405c8298db31f9a37cc6fa8df719b243447828875258239fca7a4ca7a05e4a0c66a8ccd19a24d0c8df90c6a9eb4ffc72e9155290653d4a0053ad9eb64eb2745ce851d164a7a656cfcd1b66542c80b905319b2434468b8cad1f9a36cca85905925723e5460c8f571b163e0c74f904117be4ab48dd8cfb2ac24b0440083fd1a5e48d4a5392f11bb63fe44b686ae995b4f0c6569498aab339fcaac5499a7863b649448d71267a35b487291351c9e4512829cdb3177625445679052a94f056416e92f0995b25a49455441a5164f0c6d98f9513d64e4c9118b691f963ce4a209518a92b4a0c83d8f03199a438aa60ccd523ba1f2c35b8c1919a249eaaaacf292685539e941907b130248f2797d2c10d6146d66669430a3af3854a9dc7191e09459694190c722c9542e73c8e73258145c65d29388aac34d2c7949165999a45926bfccc51afe50a46439111250641ec66a8c7b19ba36f48ee8c8d1d3e45e4aae8cd12ac246c48958e17001244148b894e1286246fc8d551719d3e4a0c8ec8f0f22b20e6c86351cf983249ea67ace7f07e6477aa7ecd252311544e1f7913ea9734ffc6b88e5d1cb23b64869940f280252e488951bb9ee24eea89fcdf91bea44faa8bce5d290639fc87295172a2646eaa8bcdf51bee3a7c820900f111e1be4388914ca2b3362c8ac556199a236f463d9179208234048608dcb190e444466c928319aa33748ee8e9f1fe24f1480b95611c0e32d4a8b8c8719a2444466a8cdd23ba3234a7e94e128621adc3e5889eaa2f493ca8b8cf529c250c48df943c99eb26bc55a8c8d1e1e52b467a90c6aa2f336492791551a263ca48208d0121823b84868928319aa47746468e9f2a2e431c8e793d329c2))) (q (ReplayFast.packedGroup 6 0x21d498490f2a0c33e749ac843520fa43cc8ae92e31d0641849d050dd935e400a764cd01150e15549ba5061a6ca3e8c79255219e723d14a904f1d9a3e322488894329a3f0994374928522e646d462191112aae321a980cc6f18e631d488893012afe26ac8db50f390ea4174882950b1d164aa291dd23b24861bfc879557f98ea44448da4ea390ea4174882950b1d164b1c7418d83a58254ae6759398a0cb09d42ef8e1900e213ac7e395030e3241b47008435215e493475f86f89aa733f47ca8fe527d234bc40095611652532476f921d0a32325c64a8d530afa3d749388f44a2ef4b1c72293aeaa9b21b49ed9174a9d70e5c7ca8e231966373a780cfbd1e01373e7e1917c996736cc004886723424ea4a78c6f31e21561e80287d3226e3e2ca67550793d6181ca835407aa1631826adcd5b280d442e1cb8f9527264ea48d081c324b2560e6cd8d2eaa432da4a7b4ea19b663a0c26394ed272e3ecc8674f2f9e5e5562a46cdb31f2a1bcc57593932772445aa76cdb31f9a131ca7693b927253c064008d2ea04340846ad8f00a74b36845bc4ea59d4a3a549d2948d1d4136ee630903f10da4ba49218dbb24754e962458855274a434a68ccfc126a94e966968ef1222535fe6bf92871aae47028b3d16724d953267b994c8a22f3f347ca8db3222d459e8b3936aa9932ca488a54e99cde4922a57ce7f0a4e4792a20cf971fca09fc884511fa28a435488f548d9aba3594a635391a5be45749c85305824a0274a1354b99df22dbc84252739be637dc7e793099d064b029ddcd27231145ee234917b2775400e6d9895129ed3bbe38c9358a2c7177c89591631de553de7ca94f72729422666c8ef51dc15386a708c7f2111545e8ae924706f251be972915d25e2491c7379388a7fb38649fe4f759b8236fca708f0ea6871c649e8511f9c8641528afd15f223e4f9a9e3d3c7205d32f613186a92499551e4d4954721793ede72a93f29aaf336477a8ee09aff099437492851afe310c4c0907b250644447958c8922e535466a88d5725a152ae3f6882729564a4a6bfccc51afd40e66d885c92072478a761c1711d8555066129540a0433b64307848b21a640849468e911d32358c87c4c8398724d5483e90c49e03183c7804d7f9afe444464394292aad35fe6bf90c123ba3a7c8208cd52506336483d90d11dc2320c7db8d8b1bee37d472c8e531bf2397464793d3197a4d0c6de942922f23ca46688d131a2a4554a19927b0fe22f7c5238ab91eea431c9a58e151f760fbca3787a51b62545c8d88f7b19fe4ddc9ba901710f63f9ca0083b92a6a495c436800f215e4574977905d0df23c9479b8e410d3a064c75c938aa8df50e49105343997a3edc9e9902f19b243446fa8d8b250641ec6418cd51afe3f948ee8e9f2082555ca738cd11b6649ec6668d131a2a4554a1993430fe22f7c7948f75269651bc70c8ab9218e3bbc8d88cff2af206bc7f3940107722544ab6546f991a362c78791dd287240c2777ce191ddd3dd67ba842728dd55d64a885152ad932f666c90d11f6e4ffc9e98c8f1cba3964941907b190643047708d7f1d3e41047ab8f4b197a36f48bc8d131a2a34446b08d691ada4554a19911317be291caba87a5177e431ca8b91b11ef633fc9ba81af26ee4acc7f39401202e54d48019077091e4f7c7c58f38a007039c9275575a85235fc4d59220997b31c47db93d3205e37d4941907b190633648688cd51afe3a7caab94e71b6633348aa9343197a3f9caba8e1920063f9c9e9902f199a4d0c6d98df519b24a0c5df90c72126039c9275003a36206bca0083b912a23cc4ab690c6aaeb31c46468d8b1e1e47744d59030997b4f4ca198bdf205e33349a18d1329ce4a0c83d8c83208232f4aba8db31bea336494180e3177e431c84980e7249d55d68d88f7b2ae932f66388c8d1b163c3c8ee89ab2061545e0b88e9f038e38c46d887a51c323974a4190d127fe37cc6fa8df720823f048499057249e00248d09321264e495c73f8ffd21ca340ca8b54c1a0ea3902ab6cf11231a55b4630557599fe4dd2849c5c921253bbe0718eeea1273f048c64eef9bf237d46c582d51f7255ac62b9313213e4e4679b8f2501a64e427dbd28320f6336466a8d7f23ba32347db8dbd28523c0ca178c7b269a53848ec8f0f13563bbc8db4fb799aa35fc8ee8c8d2aae46d4a7091d91f6e32348ee8cd518f646d4a708f0f23b252546d9928320f6320c74f9093191a477466a8c7b236a53847878e9f12fe47648608cd91dc255d464691dd19aa46d4a708bbf23b155d68b287191f3a410467f8e9f1c3252546d98fcd19b24344073924f0b92478c4368c61001e542c82e9359214a3ea47dd81e5005655848ba8e8f1d2e4fcc946957519fe3dec66c90d112a22da479c8d611ad2530487c81af17be46eaabad4811fce46ec5ef93bca12746c4071917e9f6f26ac8db5455891e51529fecfc11e253bbe9418db11dde3a7c6b48d611a2613ac83d8c8321a24ff47db8171250617248238bbf218d3ede073924ea7fb46c47bd8bbf218e4b3c073924ea59f1c647ce8db11c3217248f18c61001e08bc82e907720da42947d2950b2683079433e802b1cbe3a3c74b93f3204a4a3480f934121f221545ef90e5026a4dda777ce9f1c3213ac83d8c83208233fc67e91b1218e05c438c8ec39f82466aa15cf212856) (q (ReplayFast.packedGroup 6 0x36845f78da3239249848a892f71c9e3a2c28c8dfd249e135c8f380a12151454673c8e7509ad507e6398c7522220e5ca4a55a5ab2e31cc63a9111250632348ee8f1d29c23c3c3ed849d217642fc374928522e6310c6bf9301197e56947158e2f1c52507c8d795a9177e431aad2cc730fb6127485d8c75217e1ba49429173188632fc9809597191a477478e94e11e1e4444ab195a522a231cc6d8917ea2a346c46b68f7b2b4a4c0464691dd1e3a53847878c752222565cab1897f1c3231cca4a8fcd1b62430466c90d11afe3b648aa8bbf22ca1c649ea8f1324a63ea4436800f290241744a884c7214a454497b937f27e606bcad18d0d21ca19f4073924eab4736c470c897f27aa568c86855a992fe38646d88f9d0e320b0c2f990af258221b4ad0caeb23c5569e7da93a8ab4b4c0464691dd1e3a53847878c752222565cab1897f1c3231cca4a8fcd1b6256949ea8bbf22c9569663a930118e64444a4a80e3236214547f38fcd1e3a565cab18cd9191a4774a708f0f1ef6434463993011afe2efc8b28d171ac235a49e1928b2b4634348f090ed21054f5673a8e791f3a1c64a8585f309ad43b674790ed27e5568e6b48d171a2652fcad191e121071c647ce897f1c3236c43f6908320d639fc9cc886d214a0bc48ba55a39f0632c47ab8e8f27e64a3487c95a31a9e562c9bd537fa9fa4cdcac9937eab2f337c9808c8d23ba3c74a708f0f2b2e31cc63a911119b24f54acb8c7318ea4444a4a8f9526020e5c6d78c8d23ba3c74a708f0f218233646bf959d22ca56947028e191c4646c42e495a718e65254ace9165072e36bc66c8d9b28a64cbc6398fbd2b425582ad3d25918c2003c9d48f3d12a23c04ad09560ab4b35fc9808c7318ea444466c8c8d23ba3c74a708f0f21823b84acb94952b3a459464a8c971f2a0e5c6d7959f23623de42e48da5001e3cf4780956108d24b529ead24f2716387c28c9164ab47100433b90f8a71731cc63a9111292a0e5c6d78d7f27163e541cb8daf2b460e5c4bf93d51f4e5232ad1c6f329014e2e6d2908798e652547ca8c6127523f3487880570a3245947ce9086a6cb3e541cb8c731f864d947e18f95072e36bc9ea86f329014d966d2800f1e7a41746978da1237a14648b253d59f2a0e5c6d78d9b1a5e4f540e1533194ba4822997cd9d1b3e366c2e48f95072e36bc7e68d2f221627ac0e183e907a62da426390db265a4cbc99891e7244e4d942da8c052716491c9d692c31d0a45da9c5ce65271556867bc8cfd1fca434463693c32516536c0c4917aa5ab3e5463093a9200e003c8778f3d1f9a43c402b83d316d23ce496a8fa7210d4b565948cfd1f2a34bc9f48fe31b4640148f3900d25aa5322acfcf95072e3f0c2e48da510da003c11792e31e7a4124780902721e24d9aacec3971b5e3f347ce8e1f2a063f1ca46910b2812566e02b9599a10e3182a29cf951f6e2544a29559798e631d48888cd90fb6127485d90bf0dd24a148b98c43197e039c9278bbf21a232348ee8f1d29c23c3c9808d7f292a459483091b11ef633fcacb81af1fce344c6b08d692786563c945559798ea4c0464691dd1e3a53847878c73222233643ed849d217642fc374928522e6310c65f80e7249e52545df916520c246c47c18cff1eae35fc6588d330b8634f47bd8f4b1aa2345c8e18d4d25a555ce7e09572a10f542c843539990ea4174960800f273256564bf91e2ab27393c85b55919c9a42da830cdaf01c641826d2cdb11e21563e70f8f9d1b5e3f340828f1118c2003c117950b20ba43bcac79355214a3ea46ce8da507a65202ac7ca812681443e0e98fbb26b156367e08f9d1c464f448c6905d15d654ac94e4d3399fe3dec6899374a0c3388c9fe8fc1212650240e9886d045e4b8c8249367204d4d16711897f2aa255aa980ccc526013ede4d78ef2a6034c04943908923813b466668ed09e773a0c33e81911e754fae70e8fc11d2217d4ac08009205946a656789af165e48c2980ccdf218232348ee8f1d29c247646398c75222233648688c6f236e4c046bf8c711e1e52547e68f95235232348ee8f1d29c247649808c6f236e32348ee8f1d29c247646398c75222252548608cd921a23c3c6bf93eb1b6643c47ca8fcd21a24a248608c8d23ba53848ec8c731e1e3f0c3e38d611ad235b46b8839b22ca3e7470e94ed21e643e4782928d1b423edc69793450386542c99e53eba3620e6c8b28fc70f96493c86e93eb1f8e43747ce8db31a023e547e68cb11eae31d46398d131a2e4f0c94594bf23c2388433e906126aa131c87950619ae235b468b8d131f0643c483083b3137a33dc6a68d32a0c33f1c8dd93792ac2405c40081d320c146a66d9956307361f2c8b2924f1f3a3f1c38c93c51c2a437478291b110ea41f482e910521e63bec68592b920b2542c1ca8e8b1d06131c67593951fce54147fc8d1327864a2ca5f91e1032219f44d291e50ede149c9f3557180564a8aac0d10523024d540159328aae7409cac2c00918ae44148c0935500564c72a82ce150e323c1483e8525086a21d430394a7005a457aaa1ce1526b141fe6d98f9516d2550c83f558b8766345c67b5563a50646bc78455219b6654829f5c5e727d547866b68d691ac252647488e5521f24782a5fcf8319623d5c6a489692386170c9bc50dd97764372751cf9d1d46554e8c090b69df7) (ReplayFast.packedGroup 6 0x2bac7aec1b125814d9667f91baa2db40348b6559f9c464edaab9ce1d2ae556be7118fb92b5e3c42942cd57250941fe9fd81c320fe3eac8ad55a58b925692745cc39163e4b12a95d1891a9a0e1c70755979f3a17246d88e311c46565c8f18d9f1b3a4f4421a907d20ba1494a95929d1d02201c8ba8d3383ca479aa65cd491a06532a78ec4a924c14a166b691c1250e33146398c75222233648688c8d23ba55fca708f0f292a1f6c24e90bb217e1ba49429173188643046bf8f1d17be45546998cbf1f2a3a2c6d783972b3e3a2c8e0928718e61f6c24e90bb18ea42fc374928522e6310c6998cbf191a4774662957f29c23c3c888949519b23c748aa8d7f26ca46c47ae91c1250e31d46bf9111198a31cc66c9495191a4774abf94e11e1e1f6c24e90bb217e1ba49429173188634cc65f8e8b26ca46c467f83971b5e3e547e690d11eae3c741948bdf0fe206548aa8e1912fe540c9c59253290245949278c61001e401c7bc8f3d192e3254780956108d22ca4a64917b26ee354c7d38fcb2a1635ec7f18fb71dfa3bca7aecf5d18e6344c67f8f8319b252549b283971b5e3f847ca90d123824a1c86091dd1eae2f7c0ca8f79192a1464927937526ee405c43d90532b22564c9bf8ea11c0a382464b932f1f563f2c7de907f2ac23ce459494c92a6e3384a445537a02e1fc476f8d7b0afa49049d094cea65f17241cb8daf22164cbc263953724b1567eab18e1912fe540c659925329024594436800f23421bcc4a883d30aae131c85792e31e7a43bc78095611ee6567c7ca8fcd25d5567e8d893631a0a472495295932b3e21ec6899376ab3f34147b98d1326e93d768b28e1f2b3a4e2c9274ea19b5e502475095369af7401c86883290fe23b7c90e857d1af63d7493890251e72460c08f937e9aa73e546398d2f1fc6354a9b2ce2326ca567c9274e8b98e647049438cc518ea4444a4a87db093a42ec85f86e9250a45cc6218d33197e3e547e68c8d23ba55fca708f0f218231bc8db8e8b23824a1c662957f18de46dc6398c75222252543ed849d217642fc374928522e6310c6998cbf19b2434464691dd29c23c3c6bf8f1d22aa41848d8944b1daa22a46588fe72a7a31cc5ef8d01237655841cd916503a620047de8f9506523fdc7908c97192a344c68b93751ebe3d943358b7123e23f7c9788afd246a401489b8f449dab1f2c927544ba8961f2c9274e8baac636cc745839b22ca3e747e38e150e323c1443a8ed521e53a2e6398cc518ea4444a4a8db31f2a3f3464691dd2afe53847878cd9218235fc6588f571e3a2f7c4548fe70f8e376c8d88f831a160e6c8b28f9d1f8e385438c8f0510ea10d48828efb21e6542c7458e0319d64ab433591f10f963f7c689924f26ea4de47b890172ac24ec44008fd92a8245d2a25cf57196234047c191031f2a3f348608c7317be22a4a258db3073645947e390dd29da179c75195912b264cdc71090d51a2e4ebaa76cfc71fee34046588c73237654f4ab08f2110023c040e989eb220a322c8c08fdf29d94ebea4192ad1a924392a76d1f1161642daa25cff71a023e547ab8c73073645947e3944b1c2a1c644008f052ac244148dd8f7113d6179c9f489af1df9400670a94a7086a3c12a9ecd01029254f2830cc73292a336487890611b661f1c7e18f951f9a470494390c123ba31cc7fb952120020e6c8b28f9d1c3a53b48798f051ffe443c6d08a81005634bc0e183e9275a4ebc89150618f96493a699d1c1250e33146398c75222233648688c8d23ba55fca708f0f292a31bc78e82a122aa3d2c073924f135646dc6d78d332ac6172470c897f23c621b4630800f215e4b8c976905d20c236bc63980e322fd41868d88f7b20c247049438c7523623dec2e48cc52afe4444ab18e19191a4774a708f0f18e652546d7897f23c6003c82e8c61207e21b497692e3215e3d2c7e68cd921a20a847f38ddb1bae14545df91650e324f5488790a526c619f40f2802b16f242dc96290a9294e3f8c906900502623a2479c5061a7f62efc79c91650e32443c852956d26c619f40f2895116f242dc85481af0262529c7f1920c9a6747049438c8d23ba3314abf94e11e1e31cc63a911119b235fc78e80e7249e31bc8aa89ab236e52546d78fcd21a232c47ab8bdf0dee4c046998cc518e631d48888cd901ce493c64691dd2afe5384787949520c22efc8b24d33a3623e0c7bd8cff1a6606bc6898d171ac235a49568d4d177e45947ce958f1dc64d0470f93db28114d067ce8e1912fe494c630800f045e417438c941d2a164d04852530198e6331463a9111292a3f9c0718d3323613c7678e8cc526013c7684491c1250e331464691dd1e3a56c6a7091d8ab47388c71895a2ab5f40dc81353c99c321c647e093c8a6033364980928723823bd477055ad8fa644ec77992a31b461c9491255ab9f3a387ca7655a39b625634acb8d9d24a54ef601593e6a83f538478755a5a3c655c6007904520ba42940f29570ab2f3f047188f9d10da003c9ed905d22ea27fc9ac530199be35fc9808c8d23ba3c74a708f0f2b2e5694a0f8db118e631d48888cd921a24304a4a95631f9a3e5470c897f2a065204659925322ca1bcc4a883d30aae131c436800f234242bc9718f3d21de3c04975936323924bdc9f993bd2519472673c8e7501514bae97692eb209e42bc7e18ee51a5e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x47847e7926d1cea43b47534cf79c3e3e746d88d111a2e344c8688cb11eae55e41d980e719ee493c67d8d490b9247848f1867d10da003c11793b320ba48c470952d9a80609d48288fe903a64d2c7b8944725b245ec9ba826f238d4fce80f93f310aa439288fcdb11b9638c40b891adab32494a918cfa526a950ae6b88d6d1a22345c6898cb11eae3de45df942b1a22345c6588f57076633dc6a69442a8574dd49bb887b238e168c9838f3b9a9a3bf2957c1711c4638c46d88dcb18e636f48bc8f291a22345c2bb94b522e6310c6588f5718da2efca018fc32952494c9eb870b10da08bc7d8934b27663dcca6d8e1319f64aba77ecc7518e63de49ba937710f6471c96d826ea89f43c46bf54479ae235b46888d1719623d5c63a8c7307664c3c67b8d4d2569497e662925f250a37246e3957f29c23c3c63a9111288e558ca5a8c7322e6310ca149221250636f48bc944f1a0e342c86391b122b226aca01544f98ea44446398dbd22f23ca46898bdf1b92371cabf94e11e1e13ac66c90d11aae4a0ca5a917318863d5c4d594030bbe513c8ac839b218d513e8d8839b218e3f1c38c8e151e0a10d488292f113d61f2c927914f2a82513c9a58f7126ea3f9c2f38efd2959497e662925ea6ff4eec9bf525fa50a55fc63a91111b92371ca708f0f288e558ca5a8c7322e6310ca149221250636f48bc925f1e76341c685942a9e774a146e48dc72afe5384787925f18ea444463994472ac652d48b98c43285248846ab91c1250635fc79d8c731b7a45e48ac839b218d3cee8d88f3b1b92371ca708f0f0bbe31cc6de91792786345c689956319b243449418c7124624f0c68b8d1318e636f48bc8dc91b8e538478790d118e23f9c55a928b161652fc8f091ad0736431a918c39b218e1c64a569001135e4534945814924613cee3e590faa857431c8ac91b0a4bf4a1463a911118e652d48b98c43285248844d594029af743b498e557f998a55faa23ccc5288e4a14a5a8c7322e6310ca1492211afe4a1463a911118e636f48bc8f291a2234046588f571a2e4ab46a68d69204a3584689957f06522f7c4548cd921a2355c94194b522e6310c638915506a619ac5b889ab2806177c1cd87cb192a431c9278d7b1f8e177c8788d0118ea44446588fe70d6637946f0953d2362453479091bb0c0e4d2c0e992f1263610d41708a6d26b2460492f8e2126e535ee6bd8cd90f96493c8788d111a0232c47ab8d17255a35346a48d711ac2344c4e490d125123874a15824b08ba3fa49e8944320fa407c1ca8e911d1e3ceca4190e5223d50ae70e85df196234446808f571a2e4ab433590f11a9a35246b88d6d1ad2344c4e488a91aae31d4639953d23e23f7ca158fe900464b4c07993849af746c4a8385e72886462480f89af1f6e2b3c7488e8f228b27ac0e190db22bd541e7e38d012a7a47c48dd93751e42541c7ef934b1eca074c89b8c8b200a3482a21cd711ada4a24a2190551c86391472391132289541e8a68f39249e3d14790915b066e541aa23cc7522224a146e38dc9288e4a14a5a8c7322e6310ca148d7b2441511e787943329c135ee680928518ea444466c90d11aae4a0c6398c711b7a35fc6bd8cc52afe45e47948d131a2e4f0ca23928d1afe4a1463a91111aae35ec66294472382489caa98dcb19b243446ab85df18e636f48bc8fc31ae235a46b08d111a2e344c8788d01250632c47ab8dcd1fee0e6c8638e1d21f247846a491c3049629dc22e88371fd2223ca1588e32299554e3e590faa44f4a146398dbd22f2355c8e08cd9250645546bf839b218e489caa98b0b1c3a3e747e18e311b9631cc6de91791e52345c2ef90f11a0233648688d5719623fdc64b95931c3a3e747188d1721a232c498591d1017633ec6a48b7123c2064433e94f926aa405c43a907d23f64eac9608525200a2fdc9145593aa7a47c48a68f211fbe181cac9942b26963fa498891e11cfe19f49aa887520fa4eac96085251a81554e3e590faa44f4704868922727864a2c70e8f9d1f8638c42ef95531f6e4fac89e81c320c6542c6f885c5090646a2913c7cb21f54a368d8839b0f96431c927928d1a22345c68985df21e2340466c90d119623d5c7db89eb220a489c8a689971ba638848f08d49111e470c53b88369ba73f1c6888d171fca32c47ab8c6d221e4d54782934b0cfa3fa47b891e125b23524957528da5162c2c918c5e7297e46b48f052278bbe05a44fb89af1f6e05644f5906321b6171491383d3246143e670e8e7f032219f4a7c9355037641f482e90f9072a4a348f28e751ba535065fb91e6a62345343038d711ada344468b8fe519623d5c63a8c7318da352498392b126224abc1d4848725b235047b285ed0b5e4ad479c916d23e5511e63a911118e636f48bc93c31a2e344cabf8d0123823364868928318e23f9c3598ab523624a2c58594bf23c20e6c86391ad0f9643ea8d6ce211f8e39fc68981910cfa4d5443a907d0a4a0e548d691df23ca3ce480b8e750b5e4de4876930322be1e7c80291faaaa7177c0048c57220a3cf48a795529af752d46399173188635ea9f5cd711ada35a46b09289267a43b49f59446a1db35a46b090ecab2738746ab847903a650aa6bdcc75222233144d59402a50b347c66f92849a3f3b4484491c1250e32348ee8cc52aae476463d8d1f29c1354e6a692aca717) (ReplayFast.packedGroup 6 0x53aca82950324a646c437993f512a22da48b2822f1f063ce428c8d051ef242849278d132ada170c9878d3d1aa2562c6a692b4aadb55b49ba93770652440c705901710f64cdc9bf9301004e04d481491c321c955b69bb94fd202e470e188926ca37746ec92750ad8fa642b2980cf9518c2003c82293a91e7a43bcad69007224e3e3c93854fda6ea4ddc43d94fc9db333fc9bb917b29fb53f476c55979e7a3c02acdcd7f21e2347c64a8c73250a3a748e09287198a31d488894952afe31bcac291b71b5e3f3464691dd29c23c3c66c8e971d322efc0739165249e3e7470f85c92a9a3674acd91c1250e32348ee957f29c23c3c6398c7521e2565c8d88f7b19fe3e0c6588f572602170c9878d3d1aa2345c8e18d4d2569566ea04959b2ad94b466a88d1525a23e4495a554d8b92387c7ce95a523c627fcaa651bb8e325692a82cdaf072e5202a21c3972a054ff66d780e327f9561694291c1250e347c66c8d7f1da245543e589ab249e32fc8e0928718ea31cc74e8cc52222525464691dd2afe5384787839b22ca56148d88fc71f2a3e744d58c95192e1f2c7e68cb11eae31c474b8e991b664374a2188a917be0ca4a82832917be22a46858f8319b243448dd85e71a2e4ab46a69188a377344c8788d0b22ca3f1c8e09287191a4774a708f0f19b23a5c74c953d23764dd48a68f212ac23d947be860724be20040e98fdf1f8e4344585823b21124eec9388ecd1e723d14540833721f93f7e8f88fdf25e24a4421a9181277a4d5aa82d5630e323854782958110ea10d44f582f72a0a42bc0a492db1fce54849c993e91e02401c80293ad226e3dbc94f52db9a1647c47ef8d1326ea3dc4ab088191002491c75c8b78a88731cc8e09287198a31d488894951f8e437464691dd2afe538478795852362342c66c90d11d32510c96d8c731d3a47049438c7522223314a4a8c8d23ba55fca708f0f2b0a46c468990f11f8e43746d98d0b1f9a33648688cb11d324a2c63991c1250e31d48888d1321e23314a4a8db31f3a3f3466c90d1196222649819379202e474467d8d491a9a4fc471090eb2ab14a2ea9e914d24be345c9e19499297e4a2a96dd5630e323854782907d072a344c68b93c3251652fca4c83111cfe064433e91e4aa0b47049438c8d23ba538478787191c2a3c1421a904f1b663e5474b8e99229a3c8451782dd0c0e541493185572725510e66c90d10bce4f0c9bf50899616073ca7e9088a4bf181c7ce8e9d1cfe19f47108921290e0e548f250eba90e0e5276cced9266e4dfc87590e4a113439499b55859f8e3a5c74c87c71c3a56146e75285a50a4a1c84491c0a50b4a146e38dc924be4764a708cdd288632248888cc52861510e9428dc71b92497c8ec94e1296a45cc6219429190e44448a2ccc52369497e92f92871aae47027dbcfb7159e26bc8a252cf9f6a34ba9f9c5e7266d443680b910c9d873f649a855919386477a92fccc524bd4dfeac8937ea60f3f3c7419598a89f09d47d38fb127ad56be0b8870b2b5d3cfe0828fb71e7e36929e4c1c702e24f2299bd59121aa4cda92fd2851b92371cabf94e11e1e497c2bb8c75222233648689283296a31cc8b98c431b7a45e46b08d69204a513cab18db11c324c1c7618e191b6231d488885771a0a46c40e38bbf2952500a761d0c70e324b64761940323623434073924f0b9240e48f18fa5001e4f5482e90a50cfa079401593f326394c1e92f92852afe31d4888944f2ac638646d88c731b92371ca708f0f0aee355c8e08cd921a252d48b98c4322aa4c1c38c8ec323624b64a018d691ac2344c2bb8f7b259e039c87d53079c3236c463a911118e636f48bc8d711ada344468b8d130aee3f8466c92831afe32c47ab8cdd218e2efca01827524a608bc824912b23623de49838d4d28862f7c9ba937710f6471c96d826ea88743449e19442a60f562c983937526ee168ca9453f39d1e4fca96cc2752a05513e9428dcb18ea44446398dbd22f235a48128d611b92371cabf94e11e1e497c2bb8cd921a24a0c6e6944f1b624b648f08cf919fe340c67e91b1218e05c47ce9253223e08bc7398e831cfe4fcc75351e197be36c46e58c75222231cc6de91791e52344468b8dc91b8e55fca708f0f0aee4a0ca5a9173188635fc6588f57255a33ec6a691e118ea44446b88d6d1a263f846e48dc72afe53847878cdd177e4abc77e91b0a3c3431c7ce8e1f223e46c48f08e1f1f3a344468b8cb11eae4ab467d8bdf0fe236c468a8d131ef655e47f385d924a6003cacc905d1f4a443c8cd934b1fd248728f0d40304ea3f1c9eb92531f5a566296cd25f289e36c49428dcb18ea44446398dbd22f237246e3957f29c23c3c2bb8cd921a24a0c96c8cf919fe340c67e91b123c2431c71881711cfe3e748d652d9a50a372c63a911118e636f48bc8f292786497ca278db11a2637246e3957f29c23c3c2bb8fe119b2434494194b522e6310c6368cdd1b9a45546bf92d91b62372c6398dbd22f215dc66c90d1250638c47118171255e431c7ce958d24a627fc630800f27b6542c6bd52d9a36250ac8638e1f25b2387c7ce93c31b62344468b8d1319b243446ab8cb11eae3dec67b8fe7035e494c945886d18c208bc1dc927725d24ecc81f90a125623d2c6888d1521a23d5c7b580e7249e515479c8f9128854ac64de92b126ee33ec6a490171c26)) (q (ReplayFast.packedGroup 6 0x44ac8d88d0b1df62f7c7a38f29269633146898f7126ee413480b943c9e8f36f46478cc522f13beea1993d2a33f3dc4a3154d99c3a5362653ccdf194e4a1c6ab91c0994f347c6c88d8b1e1e3654a1494a319963f949e9902f1e5637e46f98df71c9635fc860911119aa3344a738ca719c646fc7e68f951f8e493c8cf8d1f1e56332c860911129ce4f4c6538d9519a250a46c58cd519c63bec70e93a29df746c46bf8efb17be22a46808f8327a633446538cd5249e3d1c7e68caf21a237cc6fb8db322aa500458585e723e2327444f8f571a26345c9bc92ad202e53d467d8e211e5d3bee68f8f2b222250cc9e9519fa40a467c6d98e15235621d483e91051df64b0c93992c1000e3adc75e93f515d6201c8b0939d0fa62a048cc555797ee4b027a3cfc721b950a6a61907b1302310ca1494c320f62604621941b1b8a336c7708f472aad332e68f93d31e56332c6e68dbd1dc24704943911119aa3344a1c8ebe9997530c83d89811886347c6658dc51dc23d1c65f8cd519a250e2665d3d319e226ac4428ccaa9b33f0c9ac905d220a315c4f594d92279539ea7393d299974f4c6658ef9210a3304661889e99973324665889ea987347c795928322224a1c8e08ef51dc1408668f90d127fe4f4c6b88f2b1cba4084a07911329863b848e092872222539a75fd28320f626046218cc5269148169419204a2b73f0c9e8910513d6456a973d1af20c946ee9418c8f218e41966629178a40b46bc9024d1f9aae347a8cdcdb10b924962acdce971d320c448f28a0f11f64b12637cf7122f54a1663090d8a003385c6e74d1fa96a47049438c8d23ba347c6de8cdd2002347c6de91c1250e477464692851d2e3a3474c8c6f18e231cc63a957f2222538466c8f0f2b36558c2758071233646dc6d88e1920ca38646d8928519b23a5c74c8bbf01ce46ecac25065a806177c13a906529fe494cac2886d18c2146485792e7249a416495d924f0b3e2ec475f85c9158255047fc80a927024f9c7019164a0034764a709001222232246439173252d40066629430a2cb1dbc4d2519ba3824a1c63a919b23623e0c9428d1f2afe4444acd956300e232348ee94e11e1e13ac66c90d118e635fc6588f571d2e3a6474d91551a160e6c3e589ab2b0a493ca018e151f8e1c648b295810bbe4d644f59001086a453c8a68d171ae2520c9bf90af25e2422449a92ad16f23fd44c78d49040a403c77390e523da297499b519ba3824a1cabf8c752222566cab18d1f296a31cc8b98c43285232348ee94e11e1e466c910839b135656148ac9402a74b05c470b807109d621b411790af20923b4c75a8eb3274a4932acdd28523824a1c63a9111191a4774abf94e11e1e31cc6bf8c7118de347c8aa959b236e466c8d8942b23824a1c68f92852afe31bcacd91b719b235fc073924f1d3a4704943957f18ea44445df9585191a4774a708f0f1d323a5c63885772a9950aea0190652b0a331467f8cd921a233746898d171ada35c479d93c328553ede73f8e271b6209d4a2795991f4a3eb49eb4f3b99fe3e0c6588f5717be3cec95655a3a0ea47928cdd2851d3a33646398e971d3235fc4f6919b02e2568a8cdd5850a322efc927959f2805568e9e495a2a0cb09d42bb8e971d3a3a647ce90651c3e3f1c6d8919b24a64f5c4ff8c611f5a4f6c9f3554d9c3e36c487885c92b4a55348f189ff1f5e318411793e7005647a2acdcd01250a47049438c75222233648688c8d23ba55fca708f0f18e635fc6588f5718e2347c6de8d751d2e3a648aa89ab2806177c1cd87cb192e32546629585249e45e47e38f291a26345c6888d712906566c8d891651f6e4a246b8933d290635b46b08d111a2e344c6808cb11eae3f9c55a949911522f7c956953d26ea35246a6914d1efa44d4872860727be43543e9913a9f6f3edc844937f11522f7c19492ad1a922dc487293f32a0d4dfe9e194990bce4dfa89dd13b20a9526668b8d1327865264a5f937ea2cb39fc0c8867d1c424d5483e83952ab23acc8f2559b9d2e3a644f686b32ae555b679e929aab0b4a0c8638f08a80752d48b98c43198a500aa21cdaf2885347e68f8c73250a47049438cc518ea4444a4a957f18de56148db8daf19b2434464691dd29c23c3c6bf8cb11eae3b4474b8e8d1d32455464b8c952ada347c63992851d3a47049438cc518ea4444a4a957f18de56148db8daf191a4774a708f0f1da235fc878959b197e0e5c8b28d1f18e64a1474e91c1250e31d48888d7f2afe31bcac291b7198a5254768959b197e53ac8d88d1319fe3e0c1cb8c95192e36bc66c90d1191a4774a708f0f19623d5c6ba8e971d1a3a648aa86f70a323de492785c920fe3ce496a8e091c4e514c5ef83292206382c9ba9377202e21ec829937f2a564c0492c8d9b2b5a4b449868ccd238d56b635691c72b5a401c1e992711f1e3e449ef90ad1dc556b67ca93a92482070c1d295ad1de6449c8028d7922a5514e1cb907f1e7217246398d1319fe3e0c6d78cd921a232c47ab8c7528a631cc6898cff1f2a33648688c61001e4ea479e89511e025584a238ed8a8a749646cd945329fa170c9878d3d25a14b562e483971f2a36bca0492d5001e565cab05165a2ca3e7470f959d291a3c4484390faaadb558c4bf8e192ada38644bf928519b2347c6398e971d322efc07391bb22c955b665f8f95072e) (q (ReplayFast.packedGroup 6 0x4ce479586f7223234942c88e4d1d9d4f0e9e194449aaf50cc941911122aa50fa795d1b32672347e7219118a8673364a198d1f1e56355c6e68ee123824a1c8888cbf199609d46de9429298637cc6fa8df71afe36c48dd8db104ea36f46f98df51bee38c47118fc3276e493c6538cd119aa36546c59216a37746c48dd8cd119aa373477090d11b2a362c79d8cdd1b7a3f947f08c8f233a323c6de8cd119aa09d49ff8e5d1be637dc77a8ef71c324b9c8aa940f1a0a3de46748f8317be06547298e4b1a9255ec78c9115113e32c464b933b255a41545f38e0f26ee443479c540fa90643928ced19d1c32389c9739155198a503a8cec2751b7a372c6e68c8f1cba39646fa8df71bc221b482290af22ba4bdc2e2919d191e36f489f90651a0a3de45ef915508d245ec9bb9401202e26bc939519da33a4b9a79dd217249d452603891489bcf379c779540fa81e34147bc819519a233549ff8d711cba394c7258d131a2e520c79d90e52a12227a939c59f247144fe7de8c15227d3bde7418fcf1b623bdc6f05065a6963ca483253b79c4636c46e58dcd1cba39649db8de113da318493992c6a867347c7958d571b9a3b848e09287222250cc9e951bba376387c7e391bd20a2463443a91051bce2bac96089eb1d7f3eb46974ca7994e46ea8d1d1a30df13bd67418fcf1b62389c77b90d89aaf347c7958d5722224a1c8e08ef51dc1329e8de918d10ea2bac9604d579a3e355c8e092871d7e329aa13c34d0576509aa6ecd4f29b941c6956825922293afe75f924f1a3e334465f8ccb19aa50a46ca8df51b1635fc8cb921720e1465e1cb91969d7f32fc66583971a3e37d46bf919720e23afc5ef8ccb197e0e5c7ca8d5723824a1c86090d11a3e4f4c8178f2b1be637dc6bf93a323623de4682915b1c32389c90294f521ba414c7de901728c65552a7acd0529ea3cca8adcdaf1f9a502463093a900ae4b029d1cdc31c464e8a75fcd1f28664f4a65fcd1f27a63cac65f8dcd1b7a3b848e092872222335475f8cd122b6347c7958cbf1b9a3b848e09287222236f49e98ebf19aa334479891bb21a24ffc6658df51afe3d248d89139086e387c9e98dbd1b963afc6e68e5d1be639646fa8df71b623784630800f045e49cc82e8ea726b242946ba8fa51f523eac7e4900d0cfa4b0440380571b763ce46b08d6d2906444c87293df026a406a89cd43327a5456e927817501ce227a65fd4c320f626046218d1f27a632fc68f915b02ea039c66a8cd1113d456e665915b20e2387ca61907b1302347c86893ff27a635c489c8f2b1cba493c6c88fa51eda3f0471d9111230a4a1c8e08d6b1dc2503c6e28e931d363da4889902117be36c4a1a90e52972339271dd15b20e236447e48fc11eda3e949278ccb1a3e43447958d5723824a1c8d88e3b29ce2f7c70f8daf22aa503c9ff8e5d1bea1724a1a9575280206bc6c78d1326f938ee68f943327a536469278ccb22b641c4a618d1f21a235c47958e5d1afe1f6c24e8d9122224a1c8e08d6b1dc2503c6e28e3b1c7a38fc7498e9b1ba23da48108b5517be39749ff940f2226387c6fa935920ba2a44007907d072a149421a92ef219a4b9496f8875207e41ec4c093d3227237e47298d8b1b62172481c94091fce535c7f38db11cba4ffca0791131c3e4f4c71881fb286a5004872920321021c5c90794d923f5535e8c2925b1ef6535c67291af21ca02fc33e8e7f2ab2278c8f281c9025e48949c8938d270d36468608ccb22b641c470f8d1f1bea4d6443a90d11b2a3644917937117be332c2e48d1f1bea36c48c68fe71c3e4d6443a92731aae4704943910527fe3cac72e8df91be637dc6bf8fcd2aea038c6eb929f286a4b048d88f6f19f63dec8aa940f280251c48148cb921c94dc666f92bea45f347ca1993d2a71b4e349b8922ea9b33be45e09084a12736bc0719092a2b7347c66a8cd11e6146ae8e5926c9df736c42d495138772495a6f0c5c91b6250246f091e29e9336c40b89092997f33c465f8dc51e9146fe7eb90e899cb34347638ce526f5535e7bd8bdf19fe463c77c908516de535c76394c6a10340140989080a9732994a5c54359be637d46fb867d1cfe50d485255759b5e387caba5071a986347c9e98f2b218e41c46e88f492221329e795911129cd55569a58ccd2aa9332e66c8d1f1b22362c78793d31e56323c6ca90d1298650a4a518ccb1fca329c6e68dbd19ba3b848e092872222335466891bf19c646ec9278fc72a26347c6ca8f2b194e373477091c1250e444466a94291b16364478794a31b7a3344671924f237e46ec6658d7f195e43449ff8e5d1a023bec4e48bdf16aa291c8d58dcd1dc2372c8688d711cba394c72c8df50d6638749e8915b29b221d421a905d220a3ce482792ed18ae27ac8958dcf227a3b949638ded1bd237c480b81bb24e63bcc9b981b1069e401460290791dce45340a494cb1d9e50042d79330a35746c47c191ab1c2a38846898d17290643946a48f5f255a4dd47ab824b113e328422e51ab97be34046de91bb1f8e323c6688cdd1fca4ffc9e98e5d235610d483e910522ba17144f58cc51a2635846b48d6d22f2444c794904d1ee23df49a593df13a644fc3e98de31de541368269377156a26bc8a790171bd648e277dcd1f1e56373477091c1250e4444a1993d2aa274b9c70a91ab086a41748ae8c572a26) (ReplayFast.packedGroup 6 0x462ea778e1f28fe3f9c8c5503ba076479a93dcf1f0de24d22729d4972676551482a54efa9de45548988d85294a394c6cb8d8d04f20e6c66a8cd124f5553eab78dbd28fe365c8348d8d2a9d49ce0e791feaa1b55bc6e5947f1fce396c72b8acf2a1a52842a786d124e64a92919cdcb28fe3f9c72d8e570b8a48dc919859f0a9e4a9aaa7c09d15d2553a894d56f1b7a51fc6cb90691b1a179c15d954fa68e528a67ace7f23be33d40c8954eaa7f55bc6de909928fe3ba46cc934f285e49fca9f92ca9bd755bc6de909928fe3ba46cc934f285e49fc26594a4a4730e8491c8deb1de5432e2e28fc31b9651fc7f38e5b1cae2b3c4d7912921953fdeab78dbd213251fc7748d99269e50bc93f8ff6a42f55bc6de947f1dd24d249668ff7918a5292865d273254d48ae71a8e33245553bea779155226153bea7790cb1ca63fdc90b50cb8b9255f2a77ce5329de432c6528e532af6485c6828f7928fe4554a458bdf1b6249dca47887b1a264ddaabdcdb12af6432c6528e53242e51fc7f38e271e22003c8778c6120b238d4719951d2316479c3e98ac1201a525c6828f7928fe3ba472d8e511c6e38cc73f8ab11ada455488990b7291621eca1381950652537466a8cd123263c6489392f91a6132ee84c8ee91b324d3c65d92caaaf7396cabd948321c949de6e5947f1fce365c6c98c9f135e49dc6f38524aaf7432c6528e531a0a3de46748f831ca239248aa957b2916065478c921724a2386474f8d491952345c9568c9319a234c2652d155226132a66548ca525595596a3f8fe72a5f389c73f952ea197432cab28e2728fe3f9ca328e2b1b86372c74e94250012468486c55659e3e4554898519d9a9a4672a12d47f1fce3ba4728902726d23f0c6008cf1260a42daa32ce2728ca5094824946528fe3f9cab290d8a84b51fc7f38d971b2608bc78892551b5e1e9494c5565a14238c4713947f1fce396c6cb8e571b2621b463091a12aca40b49b48fa7038e17fc94a8ea71b5e39f48b981d72581559672d8d971cae364cab281bb015a516497954659c62389ca3f8fe71b32396c72b8db11cfe4364acc822f1f4e4124816917d03763a9a865ce532196494490b91552261485e6cb8d8d1b0a55f46688cd5242d432e7118f1f22aa44c26f3d0631bcd4946a3f8fe71c6a39447198e491b6250248c5800f21de4c5c8f385b524a143a67e98e7d21d1349e8608d272196519488c8e4d284a518288ed0c128c1509e88e9426a60b447498250f3a18243caa0dd11d283555eeabd90d0a297452caae50b7a16e4342a9ad0c12a6952eea5a94baa92f4304a4b4cf1a23a33c291ed11d24793cb68608f2ca1cb439486a52cda2964b3293cd14b24f137568608dd4a52b430494a52f3a1824bca77cd11d1df142aea5a90aa9d4f430475352a5a1824a92954d0c125514a9e86092a6a5ef430497b52c7a1824b1a94cd0c125314d1e8a59346a57f430495f4f39a182432a9a4d14b269149f6a5a927ca19352d48645113a226435293bd0c124ed356e86a911327de4394ab48ecca99b53340dd80ad1ab5534e79c94d2a27f35846b493de9e734264a3f8ee91b32027409293c699774264a3f8ee91b322dbc53293c6996f32dc65d92b2a21b3ba46cc914528fe06bca2f4e53a96a42ac7915157a9723c7aa77d11d29de3ba46668cd519a23be48ab92caa9df452c7748dbd198a335466894eea9734474a3f94b91dd1551662e9544a81f4cec82a4ef7965e3a9277ac76f26a14d4e7ee935299073f247ea8c82ab2339fcac853ff85aa4daa8cecf89070e11049d354c999fa5322a0cd41924314766a5191d8991f07ec8164f3b9f22351451c8ca782b64e9a927c86928254ede2208f530b5e3e4489b51bb9f8e3ffa97ccf5300164be26bfc0e721194be67c58a7525f137d66a28d03148e06542c891f505de0e0488a8c931ebd37ce70086f89ccb1c8424a91f4a1ff43fc7329218a987083c7855429a6d611647204c7f8c3a3f2c90c50d78e723692a09cd451f12504aa65ca8d299531c667e838729913a967e2880f205945ce73e926ca8d7385ca3551b7a3b646da916d56f294a36f49165461a1961bdca3090d2a36b4ce4727911899974474a0d8ccb198a321c8889494992332348ee8cc51e1e3244a70911123693d26a3f8fe71ca2363470e8db11e9256be78895af10da4b848c34edda8fe3f9c6cc8e1d1f823e747188dbd2ade36bc788822f209245f4816902723aa3b74983547b9c3a3f049d4886722f9415686891472866392482a50d58916435472690d128f650cc99d9146a1ab4344a3d9433228e35c486a514b9886447688e91552295447688e94b522e5434666c90d09b0b3614a194e9d9d3a3a9263ccc7918e2306463f90d6999745548a5cd2b2132452a648d1551a5232448a5d14b286544768aa911c9cb344746b88e5921a544766cc911d286532fe7408e451b66370495c905910fa09c43a58ff8a82f476c8db941723b626ac8db5417910a505a770cc8d23ba56c2642ccc5292950669a88648a24b0e149e881e522493b46768941919aa3b445df8c191572244c7759279190a33247705419a59a31eca4f92cb23b646dca0c8cc507364f02a1fcf9f1d024c9aa4fd4b522e6527aa18d433198a33348aa9431287e42fc8c251c1a4562b649124ee19dd63064a5a91731df249fc668927a9b9b)))) (q (q (ReplayFast.packedGroup 6 0x444ca458a471e1a4804a0584052afa44fc2d8918aa9bf36c4a778e151f3a51fc7f38d971b2638dc71994df1562416c17f87a51ba9446e898900d2816446cabe5501a9de38548aa8f49291e44c46c28e5b222651fc7f38e351b2e38dc71990691b1a3ff4a80901d2a0241047fe91551e92523ca8e91311b0a51fc7748e351c6e498cab794a502d21c441fa92612afa239c170905921de327c9898cc524f54076a5880c3130a528cabe8db123163c44802848f0b623184007822f292e416487790492056479c5c9900d296e407478f5263a08253bc70a947f1fce3ba471a8e371c6602fc6d8941110da3184007822f209e416482e904924c649848158a7302d2094c8de9156aa033ff4a778e1522aa3d24a47951d22623614a3f8fe71dd238d46cb8e3720d236340e788e9151a528cabe94b1017e36c4a8093bf231621b4117904f209249840b4814322af33c4a5b9156aabf53bc7748cc5227e4d247e4955e9e9353bc8aa91311e9244a478f8e1d2a9e485c8058ff71d3e515c8aa8e51207e351499d9054a07f45548988f4922523c7caa792172ade3fdc74f912b10ce40fc0048f1b2082396c889948b148e51fc6c294a507da343c71a8e511c6e3c348ff900f111e5394a58933b21461c449319055292e181c79d957caabf53bc540955e9fef396c8898f491fee522c52394ef22aa44c48948f1f1f823874718947f1b0a52941f68d0f2a9e485cab78dcb1ca23524a5d903f1ca653bc8aa91311e9244a478f8e1d2a9e485c805945722aa44c47a491291e3e553c90b8ff728fe3614a5283ed1a1e53bc70e8d49297640fc72d91132916291c72891ff29ca428ca4b954526764152729ce53226253bc7ce8d99201a502cabe94bd237606c4575905d1b053d26a8e94ef28fe3f9c70f8f4921323d24820951d22aa44c477495892b1a1c5c6a48d0d12d247fc523948aab1b3c7cac6923ca133426498290c92aa23f0482b8009234251b27a4d51d22aa44c4a77947f1fce3ba47a4948b29de387c8aa913128fe3f9cacf904722aa44c4acf957d0c16562472d91132916291c68194ef1c3e5474808947f1fce365c6c98c81111e3a7c8d39095202e185c8e9909d1e3e52dca508e2aa08f52c441393bf208e44c4abe94ef1b62387c808947f1fce39447248f1118c2003c81f93172096428ca4b8f3b26764152823c00f20ba46ea7a4d305198a3344aa893491e923354a3e4f49aafa17248238f48ab1b38c4a778fc71b96387c7ce947f1fce36646d894a11d3e563457593e5223d5636a3f8fe71c62372ca778e9f1b32563470f8e511b1a56ba9f2d4911bda4f92715d0492531567e8aa958929de3f1c6d88e5b2226522c21b8e1f2a3a44c4a3f8fe71b2e364c2e49409297a462c8c68c611502401456094e5227e525c7c592451efa3c7cacf8e2b08b23d2495f5589a9de3f1c70f9131201a502cac4957c9ca747fca7290a31ca5515ea778fc12a3a4554898901128fe3f9c6cb8d93201a502c8dd957d220a538c004839f0fa644ac80094b728ae47f280ed13f29163df47c58135086e4912a8ed4ef1b7a55bc70f951d22aa44c4a3f8fe71c6a3944719901d216e5214a778dbd2ade387ca8e947f1fce38d471b8ffd0e2e1ea474f955b29615216a42900d281655f42e4903b28115216a4591552262394480e90b71b7a55bc5239485098e37748ea95ab29de36f4ab78e1f22623354a3f8fe7221a3f048be8cd1212653bc6de956f1c3e51fc7f38cb2a1273a7c820909328fa55f2ad5d5ab232a53ac6a48f1f1a1a25a48ff5485886e291c8aa9131290a525c728901d216e53bc6de956f1c3e54746e18e5b222651fc7f38ee9222e3f04a3d8fb51f2a33446668ef9259652047419515202e1bec80d913ea90347548be8009263e520467d940f15d63b72a07ce371c6641048158d03104e3c3444794b0a90336f4ab7951d2262335471b8e33134a51f42e4957ca22f53bc6de956f1c3e54747ce947f1fce3ba48868f1f1a1a0d344b48ef923fe4b2c67d8d491f2a445c74f904107fa52028cacdbd2ade44c4a77947f1fce39446c68e9f2082340c8ca8f1f12d247fc6a2940eab5736f477492cb199a3be2a8ad515274151eea778fc11b7a55bc70f951d1b863f347ce947f1fce36646cb9397272a51ec82491d5296e409cad58ea905aa487aa42ce5122aa407485b951d2262396c889947f1fce38e47198b691f3252149208f1f0b1625a48539243200a3dbc7eb948b227e10dc7be9244a03b36f4ab783b912a253bc70f951d22aa44c4a3f8fe71ca238dc7198f1118c2003c82c93fb2752417480e94971f523ffc806948b2a8a4cec82a5239a9de51fc7f38e511c9246ec91c904aa9433854a50536faa9e485a982d47f1dd24c14678546d9b6251b2a50c1c71b621e94a545485aa3a53bca3f8fe716d23e64920947b0b1652148ea5313a8fe3f9ca778e151f8255bc0e3902718ae4c4c00491051c6e38cc6c69359159e52841728671205617dc01c936f2a8d534ea77947f1fce04148235099a1323ba46cc94d2aaa33ba46cc914528fe44349a482bb28bd424ea778fc11b5e3854a3f8fe7212611643389551204d509e7be9376aa3b36f46d7956ea4ef3354819957caaf72b2c02b9264994b38d471b8aad1ff5354e7ac8d52a08753bc7e39042aa5b36bca778e1f28fe3f9c7e3952d27d1) (ReplayFast.packedGroup 6 0x3f34a52951d1b0a51fc7f38d971b264afc9424e359c6a38e446a885f24953666a5294652a3a39fc8988d851b6253bc70f8f9d28fe3f9c6cc8ee91b7a4b7c7748dbd294a547473f91311b0a36c4a778e1f1fc23e74a3f8fe71b32365c7e390d9231a3184117959920b24aec96090a105ca1e94a93943b05d24eb49368ead27023e5c7a084b522454b7eaa890b72a4e5664788524ba49649ba774d4a52a3a39fc8988d851b6253bc70f8f9d28fe3f9c6cc8d971b2636347748fc721b24634436800f2b324b7c9798f3d05ca3e54a9693cd1a5d3ba6a5294652a3a3614a3f8fe71dd233c4a5c910d29f6547a886d0b7221a0d3477c92caa9733ba46cc914528ca517a678cee91b324514a328cf12972517aa52d51d1cfe44c46c28db129de387c7ce947f1fce38bc71492c118c23c42a32ce312a3a39fc8988d851b6253bc70f8f9d28fe3f9c86c946518c238bc96051319b0a1fb4a8e4d859b0a45548984d85aa3a361466894a51e92064493b4f499b0a52947a490b719a24dbca77951d1c42410c93b50b79ca242da7a4d51d1cfe53bc7108f491d3e3ba46cc956f1b9645147ce947f1fce39444e190692a3a53bc7108cd51ae2395c7e3912120b6434c8988d8519a255f481994a4a0d341a4a2f8e31180252dc004904921664c94a488acb24da120c932945d02d24d7a834d47f1b2e41a46c68f229e9353bc70a951d1e92523c7e3912119aa35c472b922d20b6434c8988cd1206655f282dce5b2905523e7a4951d1dd23664ab7914528fe365c8348d8d291e270c73f8dcb29de51fc7f38e5b1cae3f0482d8c0122d2219c62b9049226653e49639315159648cc2a7953324ca552c2b1926ea91f517c791cf2309962dbc96694a29e4755bc6de947f1dd24d1c9a486f129493d267288f491e4645548984f23aa3a53bc70a8f23208633546c28cd12afa40cca524f49a6de42de8aa90b6aa3b547472d948321c93c8e791915522613c8e0c88cd51b0a3344abe90332949407618892c6aa3b35b4774951d247a4554898901d1e46340c74f8d491e92523ca778e4910da37ac70f8efb172a52c4546888f240137ae8aa913119a233546c294a51e92523c72489b31bd641bc819957c9e4743247914deba03a3a7c8aa91311b0a52940e78e49085235247a4948f2a3a396c88994ef28fe3f9c7748deb2a7e4324a458cc5148e4d243788f1f296652da724d1552a3a44c46c2947f1dd239246f5904f2816529466288572691413e6cc901d1b964ecc8aa91312a3a39246f5904f1d3e3d24a478d851cb653bc7ce947f1fce365c72b90691b1a41cc724951d1dd2331499f9348a0e7528c6d883b920e651642cf951b203a3a7c8aa91311c6a38dc4748a8d2afa52c45ca8f1caa37522c523951b203a3a7c6a48d0d19763c3486491551e92523c898900f111e3294a58551b9e3e38c4a8d94b700124124abd9326a81745547a4948f2262502cabe8acf28fe3f9c6d8911b0a4a4114a0453b399d64eca6f5cd8529de51fc7748e1f1c3a529478f86f109964d22724d04f25c2407474f8d4922aa3d24a4791311b0a53bc71a8e371c9233e470f8e1d294a3c7c0e78deb2192522c5238ffb203a53bc7e391551e92523c8988feb1ca238cc6c6900d281655f456789af245643f4292918720c6274c8a74ffb9e1a403c4478ffb29613926970901d22aa44c47a4948f20223924aaf8a472915557eaaf900d281655f456794bcaabf407474f915522623614a5281cf1a1e3f946a4951d19a2396c88991ff2abe405c8aa8f49291e4044a77947f1fce52dc0048c57209244cc88293231e7a2b2c8659238aabf3c7c09a955f24ed3fee4fb81691ff5546e72d8e570bea136ca2c4e49a9de3f1ca3f8fe71ca236347248db10772546cab3918d001e46848c38f3d20ba4c5c36889d3237648e47798b37209540768aa8f49291e4044a778e5b1ca2395c71b8e331c92385480e918b28fa559c4368c61001e468482c8f3d20ba4c5c368905f2376412c7cd949724713e6ea8e923d1dd1525e1ae9458a8fb4554898918b2afa54746688cd51dd23314a3e9348a31745547a4948f203a0ee46d894ef1c2a54748988e5b222651fc7f38ee91c6e38cc724951b2316502424785b110da3184007822f2342525c7cd905921de417c88d939d24c6534c78f948b198a44fc09a843720364d22931d4ef1f3a3ba46cb8d9325e633c47148e2d2972448c7e08f1ea03b45548988f49291e4074abe8acf198a3614a5294ef1c2a5474a3f8ee924c64034a5e88572691498e8aa91311e92523c80e957d2916291c6c294a51a1e498c6a495011ca247fc80b933b20aa5514a4b848f2a1952f6a778fc7297940768aa91311b0a52946688cd52065498e8aa91312a3a33447a4948f1b0a3354a3f8ee91c6a38dc93190412a0253bc70a91551e92523ca8e91311b0a396c889947f1dd2223c80e94a529163314523927b2afa538c8aa8f49291e44c48208d85111e4074a52927b2afa2b3cab7905b00124c7c86d8c9f2625538e78f86f12abe4d2409a8fc7135e425480694e2a4c752c44fb92632ade52940b4871124c233140e682e1226643bc82d8f1f0de24d2464f90332af949ee6688cd5206540768208d032a0245547a4948f2a3a0ee4a6f8cfb2401416ea778e1528fe3f9c7e081c7204d48068aa8f49291e0ee46d891311cb6)) (q (ReplayFast.packedGroup 6 0x5192a68c73917765342ab6d56d28ee070c779556d8aee55b476d52e192fe36bca4ec39724a5549e7e49466a16f3f14a3550e1881238848ef533990ea10d483e83951eb939966818e649ebb0bc47108f9d23be499c2938e2f1eb951166f194339f2a332a8dad1b5286555c66c29570ab4b3614ad24ccb9b0a332a648cd851921355e6c28d569e573caca194dcd9b9a50caa18cd8528613a2e6c28e8aa1073614841557f9b0a55faab9cd852ae556066c29580a2b336148ac5155a866455437b8d691ac251148709338a8ef3614a3b54739b0a51caa34cd8528d146ce8d99432a633361498c4ed79b0a3b5aaa8d339286542fe6c290bea547361495151759b0a45d2962cd8525894ca66c29328a63b361498e4e5f9b0a397a947cd85251d422e84594329f2736147c951019b0a440295ecd8525794f66a229432a223361488851b19b0a46c2a32ce83276136360e389a926d1395e74f897f239949769d692c29f6b23ec86950038b623f2c801520794ea481a964d02f236e25fc81792c92a0a46da8f7cf951e0a2eec8f754499c2a5122a26cfbd28994b666d892d89bcb2d7c9a8516f828245ba761ce830ede3b0a762c1911cfe0c448f252aba5564664762921b1bca167c7da8fd71a5e4972a26c3f707de177c70c8db104ea5134a364f279c3236c4a7f544da7ae21b47d0944c9acf1fb4a5750919f3e4242a60d0411d3e258422c94c124cd3bd67408fd51de93d0e58f90d2a123219c8488db99b6a36e49615525832252ba9fbcdbd0f8e3f0c7ca956b27ed37be7408fdd2189378670c8de0a8eb325c8e7516f9a8a45ba97ecd8525f9357e0f290d2a7c70bc48694d1f9b92528c78752fd9b8236fc97e4e559b0a37246e392fc9c9f3d3c15d91f89f6f15dc7db906a9de33bc47278e55228d3a3e74b8e8f1ac235a4a634d6f9ade347a696cd2d1aca35749f14ecf9d9e50ca6b7d4331b3235bc6af9474a82b4d1c783908515722efc8ed91ce9b2b1ce44d781051c4640f47728d951b4e219c62b92bf1e7a36dc77953c1a69e4b2c96493c12b62505291bcf0725963dd26cace231b2a48dc6f78df12a4a49526cac6d1114646846ca54959b0a506c63d8c87217e33148c294949b2b3614a3b857724b2381c6d25405a80a50caa68d1b729a2506c6c58d9529463d0a6afc8551abe359c7938e8f1d2e531a728cdc71b7e48f28b9cd85138639fc7488e8f15e6153c9cf90b32652477c7319172a24735948728d632181391e7cf8e471c8a21b411792f71f9e3f648914e5ba78e3dd478190e328ff37246e3941ea3d716a428a91ea9ac7358c6ac8e911caa40a2a77cc19278e56c47ba91eaa9bf44dc8734c7fa59646da660c9c324d545de1638fd31f960e8487f55b19b92371cad84ecf9b3251d674a947521a5444e6b891131caa393c86953c3a78650ca83ad0752149348e68e8d230bd94cee8ed8c791a0e0e1c7bf8f190736473a9d9ce2523bd3d6e95c90591ff2269291dca9d066648ea9c1c62711464e0a7a8c9171ea244da725c3f301ea49aaabbce171c9a393c29392c71cfa06ec9334effa36e53841cd82791dfd4cae612838526553ede6e58d8b1f6d402e5dd900b2aed4f5e13a93d6a2df3fc4808916ea24b27fc70e91249e7f1ce479f53db9f3e392c9ed4f139c323c4a8e6cfe1202247328dccd03202246e2a27ce05289d49e67758c1924f150367c4820f281931be67f8c6ea7373f1c70f8ffea39f3bac8e74e2d9c5a3d6c9cd53b59c5a4ed29dccdf727714eae6fb8ceb275538be7178df727654eb66dc8e2d27593fe673b8dad1ff1451e8a38ecf2675434e8a390d32675430676786f69d2b434c37b55179f7e545a8afcc7922bd447e711911eaa6b16a4a9a50e991a243a28b3ce2522cd56a6ad49040a7ab38549ea546d9c3251b2a08ce19282154be3f6952eaaeb0ee4aba54af9c3652baa82cf952a094c1e74a93069d0b3a148609176a0072eec80150399c3e40e2885cdaf2215458e3599162a9ff15dca7f54a99c4652a29e2cdc321824f12a04cdb128114db60b8936ca07b0c0c81e4c8f9c46323a973d28325cd4d0e70a9342aa7b32bca9e55599c425562a33ce1528cd41b670f906ca33f33fc8cf54cda99a2152a5bce1d296d4f4670e93d0aad7385cab5554b91a2552a9e0ccc12781529670e93d0a8bf517c9414cc1998231e27bad1db1ee942d673f8d850fa6258c74b8e99216a52948ba8fd518fe19243b79350a94b258c139821724d63ae48cc50b592c62f24346926b216a4662796c7b3298544c693f9131268d5356a6a9234a9a3506c63d94d1205d50de7ca84c7286d347e79c8d1f1e59526ea198e471c9e526a6ccd4331c8a3934a4d4cc9998a42ac7818ccd21c5451e8a394339b0a50ca78acf7d03be3c52955ca8f0f7e4aaaa8ed51d259533069658cc1199254769a491319b7a3be2a3cce151f7651e26c2cd852262547473f8d991f9a5294a6f8d991f5a3f3c7d28dff2a3a44c46c28db129de387ca3f8fe71cb6394472b8d8d28ca43648c6886d27b242bca2c90f10f4a0c4403880a8a8cb36647e78fcd1f4a5194a8e8e7f226236146d894ef1c3e51fc7f38e5b1ca2395c6c69551216e549c86c949d231a21b4630800f045e4114970945920b24c54850918716fa167cab2943b24da48cc12386631d7249bc34e8e34a9bf537c74f54a59b32) (q (ReplayFast.packedGroup 6 0x34ac6948e4d1d3e48ac943911b21ca4f0422090fd1a3a423428c90ab269e3364965911d093a439c7c887cb1ea246dc78385152a5d4f0672e93c31c9a34a46958e9f24564a1c9e08e5d1e3a39fc4e192871d3e3934721947319b2447424e90bb02ea4232a39ccd928e6447412e886105fe0e5424e8fd12b22392c8738e071ff231747c88f4d134a401c89b53c199b24f0488e90ab093a42ec873908d1f223cb2861d57d10e63ba472690c3058e337c95250c390e63ba47268cdf21853cde4c38f36994f4f0c6a28869194d40ce7e982c7243152f60ad90e4a18755f482d92a4a9df39748558cc5199a53baac2ce5d228a5612aafce5d1a56393472192872abe430c78e8e5d250e34ac22090fd1a3a423428c90ab19b2447424e90e71f223d4466693eca187430c24e8cd91e71430e9e18f1d1cba34ac60c92872176439c846954518ba3e447a887b32156333472d555faabe430c68e908d0a3242ac9a794bd1e3a4f0c7a98f910f963cec89b90e5200e40cc4e18e7f0d624adc82c8fd110fa36c48a791b6a97b439c765849caabf4f0c72e92871a56306466c911d093a42ec873908d1e76439481983951caa4bf4a3985ab1991453e07392caa1fb11040738d1d211948ae72e9111228a500c7708bbf2b09446e943911b211a4f0c79d90e7093a336479c4e33aafa3f247ce8e4d24361a344c392c71f9e49727fdcfd32435446e85d849d19b23ce2a8cce5d191a477495e4d43a78639741d08b371a5634a466c9111223a500cabd849d01ce323c6a191b11f223deca8c4d1da1be3d4c68e557b9cba4514a0189ab236d47169e18e37250e423479d91c521ce447424e4d1d9e3a42ec86f849d1f223ce468e9136a64f36c44bf83b923c5329621b93c2a01f291c9e14cbb96aa4f0a78ec329278538de29e93c2aa37042c9e1533f97be4f0a839c7f12785502e0ca93c2a09f22a49e154b39b6a36dc91a4f1fa5963baaa45c5c92a7d3756a5b8de326d53b961038c2516f14e867ec93a0a26736246c391331f863b9488686b31ba954fe6d89594a0df13ac0e38b78a4031c6485255a7898e36cc81695152b4e219a6ecd4091dd554567418db3098e54526ebcfc50df640b2730ce61197d370e38c94a52afa38747e08dc31f9a3e7443a9105001237ac6eb92c72a163764abe9105001221d482e8e1d1f82370c7e68f9d205a45f437d92a91b66542aa58cd611ad23a5a6ebd10500123f3437d8e491bae54426f5c78f28d53926882800910ea3f4c9ff82d524b9419e71181fb191e36c41dc9066aa6739746c9800920ad53e672e8e1f1f922a0483b8fff1b524af443a522da79251faa47cfa51ffd3c8e70d8f9d0cfa4a7485288f123c54d7e88293d0a7df4fbc77250d9872e436296fcfc325bd49ce6878d4924e5517696c953aa64b1f1c9f44eeb9dd646da819ce1b2b2139665dd8db32729507e72e941e9f273e4c6da92229f2739748d08f931b1b369c6d49252a9a32ad4a684d1ba99e482c68d51219cba385c6c48d871f82560400495111b1a448274bce911d32407e812901e9c5336246c38e291f9a4a52ab6d3c317be42c47668f1520493bc672e90e51de242c47669025074201c42cf956ca01736bc8728ef121623b348128e99218255444a883b920153a367468e972051397672e94831cb1444e73f87ed23bd531ea639112aafb3a3c8894d1b9a36444a6adcd6d1ab544fe89f9112ab0f561c88953dd9ada4f72a67d4cf22255396a729112aad335b4ab4550f9ada543a9f7d3ef222540a66b69028a24f449c889501fa03e444a858cd6d21614f7e9ef9112a307460c8894ecd9ada3b3282dcfd31d06153c9cf5121921e4a529ffc6fb1c2e4daa7dccfb927fd481e7c5920699cf3e1c67350699b664b02ab7c97f2399410e7ce8e1d25394dbe7119408a22735b442a9112a36b46d4a028e4d258d49de7e195829e930ee4788510796d24e4aa0fcc8d23ba55fca0f5179a20e45e2a7dd07d0a4a48a2a8fc08926a154eea9d9443220a4422886c7c7205952e67e5817d243133c64688963258d4f369b58de3205954b62639464aacb038cab252f39c4646da9ffce1727fd3d0670e8ffea5bf0c0cab24eeb9dfe09e41cd8eeaa07b172481e4ee98d1a0d748cc524b9d3e3e747118e31294a463443a905d15d64eac94e55839f2a36bc711902d0012315c8d08f3d2b06527271cccfb1cfe4ab468690e4a50b370c7e68db11cfe5664835518fa7862f7c8c7549ba93635c4a418ecea7633a044368c61045e42848c892f715e64ec276bce7321a5531e05681bb298d371e7df814b243537266e48dc71dad364e6e48dc71f2536ae6d58da725813a162ff8e1726d14ed622c936aa883283c8ef51099b0e362494a4cad9f323e5c78353b19fb2153c9d851d9983237246e391d8a6cb4f0c5ef9364a2f330646398d891b0e4fa477991790bbe368486392bf10ea550a8f7cdb312a247ba782cfc31c2e3e546df8dc31f9a3e7438c8f05195a4424a208875086a44149da83a100124b0c8168dcf1d523a12884cfe52211365e60c8c75236244449e295849c6b405ca32526f899a477a919d10500124daa6f7c0891bdd50ee7e0946b206a519a99cce7d1f9e4ce26a1c5b11112350aab2ce23205948fe90c8eb1247d461e77a80891a8549ae5dd93e8a4d349a4704926aa5c3386497053158a9e) (ReplayFast.packedGroup 6 0x3df45b8835321164f7c89b8c831872461a7f5ce5d267e337c648941f238a475c88289eb086a457438c8e151f8e3facabf91b71a1652746628c75222231cc6ab91791982177c6f194d520ca3dc468993749983397499f8c9118ea4444a0f8c7319963e5491a880120ca3dc468993749e0b3974a4e8c9118ea4444a0f8c73238a3c14ac28fc723ae1c646608435220a45744f594331cba3244a0f91c518ea4444782958523ae44144f58cc11f8e45649928ccaa86746c49b29065100250cca6a944524693c1672e8c912afe3baa660ccc11cba52746488c752222507c63991c50e0e50cc8329365236245647828cca99833974648941f18ea471466093cb267e39748e28cc11922507cabf91b71a0252746558c7522223d5c639936520ca344c9bc93c31cba55f480b88011f061f4c80a91d720fa0e5421a88750e32385468b9483296245549568e8b12d233ec87292670e9a0d644b09516a79746c48ac8dc31995330672e8c912afe46dc680949d18ea330472e957d19be3244a0f91c523ae4414004887520ba38547e38f9d1c62456466587c71f2a44349e58dcf27424972660d1b11a26558699f937526f23df479c9551080219dc9ef54339cba3244a0f91c523ae44144f5945128663c02832ce5d20ca36f4ab0549d9cba55f466f8c912afe46dc63a9111283e355c8e28fe7293a340466091b11c62385c7e18cc71cba3244abf8eea998f56147ce91d722b221d4882905d2796332c00493ad1f2a373c88692c327433aa4a5892a899834f0c7f391b719563d5c7c184cb0bce440c68b92ad19f63bac99f8e5d2afa52c4a418e952aa2344cac28e1523ae45e443a843520fa45541ca9427202e04d48728e870f464f8c66083110a4e4bdc9d092c49d0f4f8c8ef549d9cba55f49e18c912afe46dc6558c751eae41046cb91b11f06342c8818d172906354c7674d979cba324463a91112afe507c8e28ff11b2e3974648957f1dd5365eac28d9722b2332a683d57d2786341c8208cab1a2e34446b894831aa63b3a8e2cc9118e631d4888957a9923397460c8c909e7355f47668f392afa3b346b98d5d238a533a79cd3df224e35947488e949adf0ee43f6955129ca43928a9cf1d22a644dc7c593dea6a3397471084091d023e741ca86b120fa3ffc8528fa51f561c64a43935117ee3a7a8bccfc722f23bba9b3d3612a224d9a693cd271add32ce65990271e723694a4e86f31b363a1a79cc86d001e4b8c79e8f0126cd471674c8e94a837531c87251079b663e6488352f3aa2240b491592f2a2033974abe8db31f9a4f5484150699f9a4eac73f90689aab3d4c6aa511d9faa21048f44dfb96f237ec3c54e37a16254667469024a23755f48728d2d218133c6abe8e7f19e2499a695ce5d1d9e393474a90c32aa2337c7e48d2b1a5241046a6911b1c2a519c83e83952abe4394a8c8717183232c42208e37223a127485d90bf2202506c6878d0d238a423407393ff230a50c4a0192d9236d471672e8c192afe46c49e491b6a8374f0c8208d4d19623d646888d17255944069e18e4d20823b3c6a68e952186554466f911b1c2a3f24a33907d072a557c87287172a32306465884411c6e447424e90bb10ea34a47ac88732212440472e8d0f1a1a506c8db8dc328614406880900f1c9a353465884411c6e447424e90bb211a47140ad8fd71f3247fc80b8e32a203345c9568f831b8646c29ffd57d001237ac0e393ff254943fe9e190411a9a3d647858f6721fd506e72e8d29217e306470a8d2b2a764ff48d89185211a039ca0155199cba3b3c7268e952186554466f911b1c2a3f24a33907d072a557c8728875208234ac439951928ee4a1c94a941b1cba4f0c8078fc928ce21d494a947720fa0e546a68d29217e440485d820f09e2127479c8cc7199e334c66b8e3722623be46778cb1195e473c84291b71ace439479d815b21be47fc7eb90171c6605d4656541ba8363b2c24e90bb211a48f464293c32afa410438b8ecf1a9a3d6472688730012083c79d815b29863d9c8ed8e37223a127487390ff1a1a46146f592a51d061dec37d9548aabf55f472685271cfe557c93350ffa786345c95651dba786403ca8d815b29863dbc10791db18f21c5c6a68cef196247fc8e7901721fe401465152959cba37046df92bca23734ac86495631a46337c6949111223655f49e18e5d1e3a34a48889287208230642208cb1219235347e48d2b1c9a21cc27880e71c6e447424e90bb217e4a547188faf1f9e38a48c292a519ba393c91f93ed200a05f49db529593fe3f24695922b1cba306482080e71b12361c86487cb252a30648208f9d0f964d5c8db887520ba387c6d885772756003cad0929ca52b46dc94a8cdb232e33349f6511ba11a42ec765849c9a4739746628ccd1cb5558e72e91452ac54ede9db90e69c6f38dc691555f91a2258c952522b9cba43246628ccd278d430e8618e5d1d9e34ac6948e4d1d2a401459b8889074248ac72e83a111123b3c6958d291c9a3a54aaf8e1f1c42439488d9111228a500c8db89ab1dc1557e7e48889166e3b3c7268e950012557c60c942120fa0e54ac890e52236350aaafce5d11122cdc694955f1f92222459b951922364394ac8839520fa3ffaaafc6b12b22439488d8c8d23ba4444787914529c148ae915955f22224514a018ee1177e5612915ce5d1e3a))))) (q (q (q (ReplayFast.packedGroup 6 0x386479f8e43211631c48eb9449086a39b47574c71ab0a47ac63890e51d9a0e8477989eb2642322c73686f89e7f393c77d95511b2e386466f8c91283e3cfca6891871aae41ec63a9111293a49544bf93272b0a475ca9d94ad289210d41f190af25ca49349c4803d0df14eb699f93c31cba55f48cf90171fda3d5c6398f8328063d2c5df95851f3a34546b08d69290652c495990e51ede04d49ef941d1f9221d48828f13275a3a2c4398e0d1b5e4b0c90c88892135435e76683a123314c9e9e18e5d2816461c67f95511b2e3864648941f12fe3d5c7c18b29222a324c88191eb264e435ca05859118e243948a38d631de1435e8458e45228d4c9e66589512a09534672e957d1b2e461c66f8c911aae41eca0f8c752222393ca4e8efb2aa249546398fe1184a1c646d09585177e500ca689327290647ac87252cf9f564b3a993d57d1cba25fc70c8db1264e21b4007822f215e3cf48e491751f3e3a047098ebf9f4a3afa92ad40b2afa39744bf8c731c323f8449692551fd2309438c95851a0a2efc88a9403201a435ca68886d215e548c99f8e19233e29cc80b945aaa4747249d89174a4ab4cfcabe8e5d281624b44bf8c731c3232f49b2919f1fce405c92a886d045e42bc85086f92282149c8ba8e7b23be438480694c92b0932f670c82c3215e21b4a894efba93a365c648941f12fe31d488891871c323bec88d8cbd1922507ca918c252231548e9e19187293a4d947f38cff1b2e3244a0f8c7522223bec88d8e4f12fe3d5c7c18e192a4634948818f2b223232d4496852723463c42a91d33f281652748c3919f202e4d947f38d971922507c63a91111df6446c4bf95232afa365c66f8c91283e25fc8c38e191ad238dc6b980271e72507443a8435215e1be48a0901caa475614a64900d2a46149c88c4cbd997a309488c4cbd858642bc436906aaa47386437c90af10da09cca9192529c6f55f474b8e369df74cfc9e1957d1eae3e0c6868efb26ca467c7f38243141204d474b93df23d656147e48f13196a440c71b4efba78634347ab8f83208232c46a48d17255938de71b8e94a3d7502ca648591293552767278d971922507c4bf8c75222231cc6ab907b1c3241941fb949d267e55f472e8c9118e631d488890651c9e507c8c38d9719fe344c9bb93751fce35c4a4194b11d2a5544a2e940323d655f472e8479202e0fdc4bf8e191df621b411790af25ca4bb4978924d197a428437c803d0b3e39b48549175271224b476b94409df725fc70c8efaa3d7332c6d795a8a93b0b0c857886d2a25446e88d8e992939544eabe8e5d1b6233146668d71290652c474a955123d6544aad4cbbf2b0a3eec789545d9cba365c648941f2b2e51346655597a5c23e54acb800ea0e34f0ca058d3b1a7241c2727d33f19be324463a9111283e31cc8c38d971c9e33fc637906526da344c9e74e4f9cba337c6488c752222507c63991871b2e38647278f7b1ef2500ca2e95849c9f4f0c72e957d267e365c6d89187192241047278c752222507c6398d571c323f84ad48fa51f9a3f3c7d68ccb27ae3374a0181af1a26345c6b094832af24df48938d0d297d449e68290170aca43948938d8b183231cc63e907b218e46bc9e382472ade46daad4d5a92b0a341468993cea6db397470c8f7b1ef2500cac2953b04ea51429e7d33f279d461e66f8e5d2afa502c6cb8e19192231cc63a941f222246c44bf918726da4d143f6912aa68b332c6d793fd01c656149299345045e41948248bbf2992500c7e1958327de53346b883871d9d4db66488c7526da46c2895ce1902e24f24ac2912b001246846d2512b9cba31cc895536d9cba461c6cb8c91283e31d48888c731b624db472e8d971b623244a0f897f18ea444470c8ffd0b920ee44138cd91cba31cc9e49585225605c400491a128d9336666580e319b200248d0925299b3397465d8c9118e631d48888d97283e4ff4ac280e312fe386466c8bbf0a32500c92990fb1f865414ac1900118c2003c11790071d5a405c79e93351a4e47f49f4849d236a4014030912d2412297478b536da6da3974abe90f11b6225fc6398e1927fa038cac2925718c2003c11791a1256e41649fd8f3d20924cd4ab593ad177e500c7e195051f2a560c8009437264a391c4a892a523fa39dc73987d31fa22ac29b6cccb27924db4ac28bbf280544ae8958bbf2805461e6cb8c91283e31d4888918702e24f24ac2946d1cba31cc117904922562efca0151879cba365c648941f18ea44446398ccb27fa56148c38bbf280545e672e957d02e236c44bf8e190fda45e43f68e7f1f4e3e942bb8db11b9605c492b886d18c208bcacc93a52a1641240e392f703764da28bcd257206e415aa4ed57d21ca448c81290b0aa2b55f400492f31d0a3eaca8a92a4a30f55f4071904112fe38649708fc32a0a53acac191a11d5a52c49524d97992231d46cb8e5d192255fc63a9111230e4cfc72e949d192255fc8db8d0b22f2344c72e8c91283e47148eb8f572afe46dc655949d1e0a342c3e58875086a42bc7f59005226e3854665871923de55843e9817d21f64f0c78e8f631eca41046558d171d963d7c24e8c9716e2537a8bccd1326e9461e77595849b2f365c8d85137aafa4cfc9e18f1d0e3238547c19103208213ac8a88d131a2e35846b48ecb29064dd47af8d53093a3a5471c8f651ec6) (ReplayFast.packedGroup 6 0x4f648db8c752222365c74f8cb11eae558c6888e011cba3f3466f8c912afe4f648db8c752222365ca0f924b177e5612700d1b119fe344c7bd910326ee405c68b948329622efca16958521ca4f8ca97524baafa39747118db11f3a3f0492589ff1b3a494c4368c6127b6542c8ba4e8f9c4a39fc8ef913307294f669e18d971d3e32446588d112ac6340468b8d531ae24f6474794831d9d3bee7f08c9118ea4444639957a9e9355f472e83b91f3a387c7e38f49231a21b463089ff25823a048ba55639b2e324463a91112ac5365e6cb8db11df64cfc72e957d1c02393c7f78d97230e337c6488c73283e31d4888936d12fe3f9c6f1937526fa332c6768d0d1a0a1454ac291011e7d3bee77d933f1cba55f46cb8e011b62393c7f7918719be3244639941f18ea44449b6897f27aa3fb472e933f2786365c7008db119be32448208cb11c9e3fbc8c38c73283e31d4888936d12fe3d5c7c18ff11c32494c436822f25c642849b18e5d278655f46d88e1912fe494c1178c61196231cc9b68f571f0601c498a933f278637a46f880711b6238644bf925323421b4411790a1001e3cf46308fef26da3e0ca8194ff259e513cac28d0526ee4f3c88190172246405c1dc83a124ca153c68d5123aaa24eb47e78d731d0651949608e3703ae282489186f324d94c56a018f4b035e345468b8d611ad235c4a4194b1256650b471b8ea71ede4394aa88af326294d8e66593631d3235d475b8ec120e621b48579041196225fc7ab8e19293a135c38c8bbf2b0941cea0195032a0a56149fa89510de634149369377279e440caa88e37048643029ead37526fa33b46868d052b0a3c4c7d28fc927aa420c872907321623b34038920aa75b46d46304e01a67e393c7f78d97230e337c6488c73283e31d4888936d19fe11649ba8fe71c0256149d6933f1cba337c6488c7318ea444470095851c9e3fbc6cb9187283e4db467f93751fce0fbc7dd8ccb1b5e3c4a9d6d0651b623e744bf8e191e26494c9d68fa5280d380699f8e5d1c9e3fbc6cb918719be3244639941f18ea44449b68cff26ea3f9c700933f2816365c8c38cdf192231cca0f8c7522224db47278fef19fe4ddc80b897f299240348e6957d23d6520c8724e01a0ca0fbc6659597177e500a727d33f281639749e1957d1b2e461c66f8c9118e6507c63a911126da25fc7ab8f831c32393c7008e031cf233ac6fe8dff19fe31bc9b2919f0e3a20cc7f39017275a5614a6491eb177e324c806940324a64ab4007822f1aee408c850926721ca446c8148e8d2aa255b47e583a1206537fe9e18e5d1bfa365c8c38cdf192231cca0f8c7522224db47278ceb1cf238044bf8f571f0638648208cb11bfe363cac28d051aa6440c9568d4f16e219ac5df940329a2517472e957d1fce38644bf9253045e42840078f3d10da53fc2ef9005259e493480490d5276246448b98ea6a1ab32ec86a8687103e38dc9049550a8bb332c689950512a24352a68d3c31b2e461c66f8c9118e6507c63a911126da393c6ff8f57208232c46c7958519d63e0c68291031aa650b473c911b2116390c8a353ada67e55f49b28fe718de31cc9b6897f1c32540c929800f20ba42946b08d691ae2520c71b93e3275a554286acd05279e3caa6c7ce5d1fce38044bf8e192a06494ca4e94029bff55f472e918719be32447ab8d9718e6507c63a911126da393c6759041196250b473c8dff1b1e3414ac290832afa520c8724d8fa67e344c9ba542da7863e0c686942ca0e7397499f957d19be3244a0f8d970e32461c6398c7522224db46658d132aea4dd49be8d0d20e635b46c790d4a0e7446caa84f3fa2363cfa6fed57d1cba365c8c38cdf192231cca0f8c7522224db47278ceb1cf2380c7008dff1bfa25fc70c906507ee41cc72e8cdf192231cc63a911120ca365c8c3941f26da393c70094d11fce5174ad49402a9a34cfc67f8c7326da344c9ba5073a08241cc72e8cdf192232c47008d97283e25fc63a91111eae31cc8c38e191fce494ca4e94d1280541ce77d907328062efcac28fbb2b4a32f421a90f52732457485792ed104e37ec763847928de491c06287e929553b1eabe933f1cba337c6488c7318ea44448c3906520e6500c5df9585208232c46cb941f26da25fc7ab8ccb0a2a44047638d0d22364394aa893dd1a264df2763d3c3267e55f47c19103255a3b1c9bd8d771a9238dc79fd0e527ba5542839ce5d1922507c6cb944d24ab0e5c6654efb9cba32446cb941f18ea4444639906512fe3864929800f20ba3bec72e8c91283e53446cb4efba80632f45df9584997b3eec83654d1ab2e5134665549d9cba55f46758e791bfe3e0c0d78d611ad235c4a418e372aa252746868d0521ca420cac2549da78655f46758e791aa64ab48458d49276243926abccff1a264f3a9b6cf7126da4192727ce4f1b2e3244a0f897f18e6355c83d9187293a534465e93651fce365c66f8d5720f632446398c752222507c4bf8e4f1df65544a688cbd230e527492a93ad267e3974a0590732afa52748c38d9719be355c83d8c9118e631d4888941f12fe393c77d955129a232f48cf901708d233fc92a8e191e7e3f8c2ef8ccb2a764b84ac2800f165244548f590231dbe403487290130afa435a79fd40b2afa53446cb918719be32446ab907b283e31d48888e4f293a3becaa8925512fe)) (q (ReplayFast.packedGroup 6 0x31be99f8c6ea207440c9e15083aafa337c72e9082a923397466f9490aae755f472e9572a733337c72e9398ab0355f472e9580a1e7337c8794ec9a67e3b229e3ce5d278d55e699f9578aa6b55f4a9a5569aafa55a2a87d57d2a1d51de72e9476aa7354e49e154879cba337ca4351f9a3f24f0aa2cd57d28b1520eabe9482a8d33974a344df799be37dc6758e7903160cb463b5029aafa40a298cce5d2631383e70793c2a74f4e9c9e150e7a1ce4a1a9edccdf27b53a9eabe8cdf1d4d4a9666f957d25494a9e66f957d254d4bdeabe8cdf25ed4b1eabe8cdf258d4f9eabe8c7927cd4a8eabe8e5d254545d672e957d22e94b16abe8e5d25894ca6abe8e5d26514c7672e957d2639397eabe8e5d1cbd4a6666f9298a51f397494753b999be4ee2896d12d250d42368468d28ab33337c72e9598a757337c9d552bf99be4afa95ece5d2579438e72e90e2a69b39749a6534f9cba4d3aa17ce5d285d4fb672e93eca16355f485852b3a5664f0a84bd09727854ab695693c29d9b55f47664d47a01e351a8dcd00f23714456a0591149e33502c78c537da67e4df29bcd33f26f149166529244a6ef4cfc9bb5375a67e4dd28d2cca5234947fe80791fe997732ec8fd51f7aa3647da84ad00f212947d680791f49e1b403c78651f1a09e47c26b6ce5d2afa35b46c29274a28f55f48a38d2d21c9411672e957d1ce639ec96252a999be55f473a83112551555e66f93ab2aad4a4e2ef92929cfb55f47398e7d28b1472e0c89525239654fa7b3c5c92451450e3319142a0e34f0c6a290411a063d5c74f8591192e4e9c6498f659eca3d9c8384d7da01e47fc6be8f0c9deb210477a5063a30a5612912c3850a6a48942929063208a48d46cd906aa2233974abe87251082397a8afd57d159e457a943d2871a53337c72e8d2922224514abf91b7283e32448d88ccb0f8e3bea665ce5d1a5232448d89111228a55fc8db941f19961acc77d4c919cba413c99f957d2786507c7f38c911b2e3a7cab18d2922224514abf91b71a021f2ca9e8c8d23ba53847878cb11eae3e0c8818d1326ea4de47bc90172b0a345c6b08d691d96520ca58942d1aa638dc24e90e527c6422c710935119e955fe6488c731a524444abf8e5d283e038c0b88ccaaaff55fc8d84d299a52526aabfce5d283e55fc7bd940304ea4952abfd33f2ac633fca0f8fe71a264dd2a0fce5d2ac6365c6488c7318ea507cabf911127b246dc6d88e4f196646c469793c31cba4cfc6488c75196646c47c1957f27b246dc6cb8e9f19623d5cab18cfd1ef2440ca278e271a264ddc9e78dcd2786397499f957d192231d465991b11ef2558c67e911118e63e846899377202e4f3c7278ccb1f2a50dcabf93d9236e513c7138e091b2e3a7c6588f571f06440ca0f8db10772254492c910b27524e5c1b98fab1f7a4e0c86790651aea47ac872900b004e40a26e6cf2b2aa2446c6e6916f275934beac28f9d1c3e34bc4368c61001e38bc79e905d237a27fc0e98da120ca3afc7b8950b1e92355a9d6c2431c6d3e86a58957d1cba3244abf93d9236e513c713956318ea44446398fa1278655f46488d971d3e32c4ab18cfd1eae31d465991b11f06440c9d68d3529063b3a7d0d06523d6520c87253ddaafa4f744b490e4a75b397499f957d1c9e3ef466f8c91283e177cabf93d9236e15dc6cb8e9f2ac633f463a8cb323623de46d893ad24b21bcc1dc8d5700fa3e844f581c307d23cf4645932d1cde3c949238fa31fde30549bb8e3525513e8672e957d1922507cabf93d9236e393c2bb85df1f7a3c047d08edb2afa397484f931d00fa53a498d4edb9f2e4b3c76d8db1275a4964413919b2522397499f8a19192255fc9ec91b7283e393c6d8857724b20ee4413919b1f7a177c63a8cb323623de4ab18cfd1e4a0bdc8ae8c8b03fa085c7338e6f09f6484490d901726ee3fbc94d8eb526b94a469628507186a4a448b892489aaf355ca024f259cba4f0cabe933f1c9e3ef46cb8e9f192232c4ab18cfd1eae31d465991b11f06440c7bc957f27b246dc9248f251736261c7f7956d26ee3a546b753adaafa39747de886d001e45748ba8f3d00fa3c0498d8fa129d1513e72e93c3192231d465991b11b2e3a7c697943719623e0c7ab956319fa21b4717957f27b246dc6d8941f1c9e513c630800f1e7a177c75f92c119f6345c9565437a786397499f940b001e3cf46308d971d3e337c6488cb12ac633f47ab8c75196646c47c191031ef2507cabf93d9236e393c6d8911118e6332c6898f95286e4ddc9e793a91e02405c4a89065275a55448f594c91d324304806952e9a5f397466f8c91283e55fc9ec91b71c9e365c6d88e9f1e22494c3798aeb0aee366c6658fcd1f2a4ea49c981c329223e9c6974cb39cba3244a0f957f27b246dc7278d971b623a7c7118fc3223e332c7ca94eb1965447e72e957d1c4636c42bb944f2952494c88f89ed10da4c1c73994589c9f397466f8c912afe4f648db8c752222365ca0f8c732806393c72e8c9118e631d48889403230e3974ab18cff19be3244a0f957f27b246dc6398c752222500c7008ccb1b2e4db4abe9482a6db52c49e18db11c3e15dc9298e9f196234447ab91032462345ca165187977e5612727d1b11c62492c5df9584a4633974007905d1f3a439473f93e324625662700d33f1cba55f49e18c912afe) (q (ReplayFast.packedGroup 6 0x442491e949f220a475ca0b8cc51e0d47768ee8db11c4640b47ce8fc1249605c4884910527725244734943f223d477660c8e9f196235946cb8e1d1baa441468c8d71296244fca418b1f21a5447e7399328a05b42ec7118c19268e31ec8558cc9227e365c9a78171198a3f14816911f00123c1c8d080e726de4232a87cecf2a1e3caa6eac00922123f0470e8dd4991b3e7474f8e811872320c9aa955710e935969408e9f24fa477e8558cc51a2e3444a4d942f1aa6558e68091b6a793385c9e48c191962385c9a38c7b215633246b894b1227e071cab18cc51a2e3444a41949b1f8a4daca178d5327fe219c8db90b31a1e477c8724f859a063d5c7668d5d1d9e35148fa8381092a4f7c7c28f8d255a326c9d34d5d9aba35949ef553d9c2e3d5c9a38c7b215633246b894b1227e071c6628d171a22520ca4d8fc527fe4daca1790d32166219c8db8d0119564ab46a290e50a02149c6784d979ac2365aab1d4b12906434a9e4cfc10e324f24884910526b14f2638c8fc11c2e071c9b58009220a4d62916d22d279248f26cbd13f1ad21e3c37d901ea17742ec765cecb093944567bf81f722294f6e7e68e2301c64f6c7884efb838e3b4a63cc90f20594ece73f8191276544be4338fc51f7242dc8975415a82a421463c4ccb9d3e033482051cba39646da9cfd0f525313cd66d887ed290e3cd27ecd47710ce4f32a98d2951b5636e495f52fba4ce0e54859907d25f64424a9852f58c6a2a7c97a51b18952478aa2dc53528b531be637945e9cf739ec2048f9f10ea441483e905d072a499c87091b11fb21bcc9cf51b1a5524eac86281b11f5e4b0272dcd691ae2358471b5283a50641ec6668cc51cb633348984e5b98f6396a898ccc522614d1e66293469923352438b91fea83f20ac8ff557f870e44527eecd9d2149547e7ee951e9e6f3f5483e90c498df31bc8474fa3905a371c7df88191f463cda699d017284d552e70d887520fa4174aa583951a6540be88d908a9cd33ffc7349358a533361c6c492989dd316c47744f099a92340c9564da39c2e3f045879358a98b48f48db4da99b52369ca6254b3a9664a3c94c8da31f2a48d29a6caeb100e53ea87bd1bb21ee4702a7dd4fb1ffd3926a859328a1e738c472490f29e533ca4940d28124fe31ec9a6902f1e11561e8029586a2fb36c43f68f10a36b3004a8790e49d4b3a946eb4fb1845e41246308db11c4638c44a893a91f523ec4ab2950b1d4d375eaa891b328263ce2752cfc51d4a375c8be91b49d4f17d426d92c699771c5c65d4c8b92fe38649294e5992a23962690c5df156a13ac6458d20a2ef4ccc77491771d4d47e63b78cbe9e9f3d3c8fc51459f2a3f2c3e992229b373f745af923a9a5b3e24785515392fe49d2699d2a924cd367e7ea90c49aeb172470f8f9d1aea367c6ce935910ea10d483e93ab2a1614949608e81100e34cc8ba4d758b92387c7ce91e32072318411793db13fe397ea858e5ea4eb1c646d890391f4a1c6470a92752915561eac38d7522a549d67ce8c612a1655c2827c441282554ee70a92d92a75355680287d315823552a8dc71729ca47ee6a491fe9aab355487352878f9646da99dd0e51d9a3c748ce8e912676422a63bcf9f1d02384a675d0e51d9a446caa88f1d25f2025c873559ba116366499dce43228d436686c8e2720d23182694d3dd2aa234a488d4f1da2364394aa88ecd2a7240a2937cf112342441a831cf7f1efa418aabbd07d072a55da897c9fd0c92486490d8967225d431673d839524de4312935d4b324d64afaa08d037282141b630594e523fd48b66c48d871f8248b49fe906d21ea4a62a78cdb129e142467ea9090996f1f2c0738c7ea67f4cfc5df89ab215632da99fd3ed2a3a3bfc85551df8a0239fc8ef92670de62f24aa592c6a17345f46eb92f6a5af056496b90b923cd31f663e90ab218e4fb4747945e9bcb3f746f24f0b88823c2a764c1bb015a4b1a7ddcc190e32385485294a526b2475c7dd90bb1d9612727ddcc7328063eec7e48f6d18ea423485f867d198a461476493ed20f644fc8cf9483026a4392903d1b7231e4f1a890cc5323fd549647d9524a01f21cc86185b1233139061788e409a53090c5048e36996f4f1c8db519fa8be467c84754759a8a41046818f571d3e504c5508c9b23ea0e049564ca99eb233f41c38f7f1e3232a49d38cb728e9337e7c48aa110724912918ccdf2461492e66f924a9d1f337c747551599be54526bfcd7f1a5141a666f906899e3337c67853ff99be4ffaaafccdf2abd38ce66f8e32a267337c8995273a01e49caabeccdf2afa4482652cca5240d372672e8dc8a84f4cfca1353b1aafa337c9d851b599be46d2884ccdf2211364e72e8d9299cf339c9e14e399c724f0a732d00f1cc94a1672e9284aa77337ca9d557799be55da664ce5d1991365672e8cdf1b29467e99f919e9cab397472a4f519e3a3d4265bccb727854bf672e92fc9cb7397472d4c7d9cba31f278ad33f1e29525672e9494a817502c99d4d539aa64f0a654cca9278542d672e90b4a5f33c7497c4f0b9e164f0a8ced19d27855516aa293c2a49f493c9e1540da81a4f0aa09d41327853cee79d93c2aae355f472e95709ab755f46ad4d859cba3614acd549f9cba527aa66d57d2999500e72e9402a993502ca644e8baafa397474554cba01e532aac3cf1d2b0d) (ReplayFast.packedGroup 6 0x44b6765912ca11b42ec84651cf99aa33448e7534ba6963ca28d7d1af250149f693e92809b6b334466a86b70f96473a85bd347246542467ce8db10b9241dc7ff8875086a41f4aab8ef52a164b7429291e7258a4d6e54f935aa467334466a89ab2465384663d90ab1a453bde89f8ef723ba365c7e2900d1c2e4d1c63d8fd91992384485d8cd119aa385c7e28c7b1fb2527c7188db1212242dc96f8db519ea42340738daa9c2342ec70b8fc5268e3f6491e91b71c22334466a8e171f8a31ec7ec949f21ee33d44d58885239d38468468fc51fb238426dccea91b714bd67658495111e40948968eb125e948ce44291cea23f43946b19146a99f3e747e28e171fb238c47ea8e812a6221d4a93912e9def365c8ee913f2176334466a8e171c624d1c63d8fc51fb23324a4f8f9d1dee533c5408b1f048e4234994911f25be33d40738daaa23f334466a9347247a46dc35b87cb239d533e85d8cd119aa385c7e2934718f63f64a4f8e31299e3b2c77b8d351c2e3f147ec8e3121ee447c8739545208237d47e28e1720ee157c9198ffea99f4234a678db121224b7c67a80e702ea473aa67ccd119aa4d1c7e28fd9247a46dc3e586b7239d3aae7558ea92a61507e687941e9d335014aa88e4d1d293a467488e99299d36ae0ba91cea1e731ec847907b1a4538466688cd5268e48f48db87cb0d6e473a994cecb1a6a00244338e49265238446b1953121ca3f5c79d90e6a23f3e747eb86bd243221cc32491052a62549c88f4ef7a68e3bdc8798b1f1872446484550f3a176334466a8db118f6385c7e28fd9293e38c484890b725be36d48468cf501ce05d48e74e49801239244334db59b623e747e28e171ffe53e46da90f2a1233e74004886721224414a85952726513bde85d8cd119aa385c7e28ef7211a4d1c7ec923d236e1f2c35b91cea1233a048484ef79c2e3f147ec8df521ef2a047ce8fc51c6246ec3e98875220a43d487b89eb001252cc77b8dab1b5a242c67d8e731d063e1c7418e811ce608bc6d48dc11b0e16041f48b211f8e4b14963858f03ca39b473891bb269a10d474f90af203217fc40c9213271e3bca7c3c87523760794540856906ca50146b890d320523b347c39539186240ac80390969beb4d1c63d949f247a505c67accc5246d477685d8c1923ba403467a91631bea42cc8ee8cf51bea458c82b8e2302e240bc0048ed3279a27b47e291831ad2409282bd1dd19ea37d49a38c1920ae3a7c60c8cb119fa5162859d10921664ecc85d92992666442486d934718f6527c91e8c191d3e40346c48e311f8a4ee428c8c971a7242345df8f5124323ecc77f8f671c4636c440394909ecf3d9c77553b99f8a4a64824910927724d1c63d949f247a3a7c60c8e311dd6388c6d8902f25be323ca1f8fe723663d3ca0a53b39d9a357476785190b2242349d990e4a05f42ec6d88e231c6246849dc936f22fa50fc84684fd0f6640ba82bcc7b20ad358e8588e991ac640927a8cecb200a1f4c35e8f511e0d4f0e34692c69beb458c6fa93c3239237d29e1d0bb2212468470b8c190a32522c8465163a2c6356a6facdf52786458c6ad53c3a7864c8489f4df5a47a3baa8b1c59122c54c8685d8c191f8a4c8428c908ca9733f5ca5c53c398324f0c6588cfd28b14f0e60c9041278637d48168fc527bd40b685d8c19038e385c9b5800910ce40b48598c19293634d483893ff2a4a520c87253ffa9624b12816c519211937d691e839b236d4f0e80b8d5b22c637d49e15163a9c255a46b88ecea7bf35846b493de99eb47748068e3119ea388c8b18171205a42ec8068e2322c644fca588fc527fe4684a418d7102e2522c8be8ecf297a4232816d24b205933d694091dd201a33d48ee900d183235948ee900d1c2e458c6cb81c71c2e47748068c19279200248828d192a794f269b58fc5227d359674f8cb11aca38747e09355220a37546ad8d0328b133d667a90411b2e4f2267ad27d1c3a3f049aa8d97220a3752aabce9f100e555a8b1d34718f6442466491051a31477660c8f57268e31ec8ee91631d3e32c467a8fe11c4636c47c290c9227e365c6628ccd1a2e3444a418fc51e0641bc87290e30fda15dc0b89257206e4bca67ad16323ba30649a38c7b20ae47748b18cf51d3d3e1660c8e9f196233f4a2c5057a456341c8db4cf599fa306465894599a2e34446a9949a9ea33d448735163a3ba458c85d8e171832516485d8c1919ea05c49b7822f2092415c6b08d691f8a4f7a67ac5192119516688491a1291614648465163a3ba365c8b1506f9a123d966a492aca39305c477d8009234251b28b1d0bb22c6306489f8fc5239230647b2949aa393341c8db923d26421464846532189d6071c70b936b00124c848e48c57204610a44338ef5265230943928ee520de51647358ffa9ecb33f46588f571eca3c2a8b1cc192082458c80b8d5b20e233d47c25163a08253246c48d8722c641ec6b894b1227e423ca418fc507ee3ee416a886718ae4afc84f8479248e261c8695163a2c648f47754cf5aad2322e6b88ecea2c742ec9a38c7b269e306428c908d177e33146b08d691e0e458c3e993dea9c33b346ae8ecea3bb38c48ee934718f653846d8922d199252c489f81711f8a4ffc8d08c8aa9c353846cb93c8a9c3365c8208c19268e31eca9e94e10e323f0470b81c726d600248829358a9c3)))) (q (q (ReplayFast.packedGroup 6 0x46bc89f945f198a333468b94831e0650b487190e50aee091c8e650779c3e3f2483b8a810aee4e7c9aa5219983240a474f8cb11dee4d1c63d921920523a7c77b8c191962558c60c8cb119fe516290cd1af2456517c69bd1b71a165162a60ca092981558e72e956328b140a69ef9029293636246c38ef71a6e4864a0e8875257e507482e800f220a21cc20f89eb086a42bc83e88750e323f2470c897f1a6a403493a91cd28da42346ef8de302b64bc48a090e5228e358c7378e6d216235649559024a4333bdc814949b1a6e25fc6928c191eae4d1c90c90411962466269bcd371a4a34d48068c191b12361c7fe942310ea4afc8a8900d284641f41ca910510ea385469c8d371a6a3f4c846815b290652c4872955f258945462759423220a21cc21a90af10ea1c647e48e1522a24b146fd8de900e255049638d2b1ae6358c9784dfba2a237ec7728e6b1ff73fec963554b9cfe552a7e9d423220a21cc4f58d871b1221d495f8c191eae4d1c63d8c87217e34447e9957b230a331468a8d1719fe4ab46558c99236e4acc7bd93489ffb3d5c9a38c87217e3444ac290ab230a331468b942f236e32ac68592aca05340a477b8ffd2082320c9ef8c19196234944bf8f57268e4664a0e8de1273d320e7fe8ef719064f7a814d3df18323d5c6c48d871dee40a460c8d891b0e3bdca4d910924ce1c648eb8875086a441483e92bf215e27ac439839509d6177ca7992f1211a21a4a588e8b2972383caa290e6a4cf44246928c191eae4d1c63d8c87217e3444ac290ab19924614a58934f09d6177c67f8cc51a2e520c84290d3236e32ac9568cfb1a8a439470d85010a4e499c13987cb2a824232814d041196240a4a0c8e150e32475c43a8435220a41f495f90af13d621cc27585df22a253cc745908d2972439caa287cb236e397468b94831cb650b48458d9f21c93f4e2ef94f2a333321c85f9585230a52c468b9483285a434c87285012399320e6d890411c3225fc6c48d8723ee3f2438c941d1e2621d421a907d20ba4afc857800f1bbe378c8a891e325e237ec57584cd1cda320c95151f7983232c47ab9347190e42fcac291851a2e520c72d942d2116439430e91cc9feb039c8464ffda7be36246c39219283a21d495f949b1bc334d4a0e905d001e44144398435215e21d438c8e1912fe30646f08db128da42348f18ddf1bc621a47fe92f122823fd474592c523ee39bc8029198a43330649a38c7b190e42fc77b8d112b0a4a048558cc9230a35c4a58934f19fe33146898d15290648647e98f571ef63d2c95993cf1f223a6487388892a693f4e79b8f06a433520c6b88ece9e6f3c9ca268c6f22a93c366a28985111e3c32943c0e725964a1aa0ccc1919624d1c63d8c87217e3444ac290ab230a4d3c6628d171cb642148db8d0b1aa650648455029983241046c48d87205238547e487191e6e34d4aa28f0b21ce3dbc7778875086a441495f90af10e613ac8a88e8b258a486490d8e330d1a22cca3292c69e6f41049a38e15183232c47ab8c87217e31ec68b94831cb6422c61c94232af63cdc8c2942d21c940a69a38c7b21564d3c66290851e0e26ac8db54c184863a5a707c8731c2a3f2c6928d352972439c79d8e0f19f6352c6b190e52982557c8a090d29ac7358c81492c51fa639bc90d5109a68e31ec8848d251832337427591dd1c2a3f2438c8d17290652c48698b1f28ce10d483e90af072a45242938e02a2933d5c68890e51a06351464992ac9c07499c70191491cf947766628d1323b953ce7e587d3150253caa0cd419211a42aca1787cb236d50667408fd51f961f4c4209418a213442466491051c2a3f2438c9358a3bb4d1c64390bf18f656148559185285e452c67f91b70de255e277bcef7227d40f66d8903c9def3bdc8ee934723ce3a7c87b8f931ab6458c40795691ae23b2a7c9d34723ba3bdc7c9934723ba3bdc8f38e9f206a4ca467a8fd7201a1ecc84687d326c248f47754fd7a68e4ca467a8fc51c6255148738fd71f2e3bac91e8e511fb237246c9947f1c5a38149505329977e4ca281ad3471dee40d48ee90b71ded40d681a908c9f27388c9ad903519ea3e4c84653619f8a3954a3b86b3000e070c433921926c237a496750b79f8a4d1c9ad8cf50fa6396c84588411faa3a04a0cc76f283151fea3b86b30e16219c9b04cf598f633d4a4f8cdd28fe3314a8e50f798f6432469151e79b2e3bdc8ee91e6a6532ae48e751e7a68e479c84690358a3216ac8e751e7a3ce4d1c63d8fc51c2e3f64a4f8f93198a50527c9cfc525be0c0c3e9800918ae3cf47c9535b95722efc8e751e79f8a385c7ec923d1dd53bde77b913ea5bb36c47ce85c91cd221d421a907d20ba555c96e8525001e479c9ad91e29b6b340ca8d4ef7a68e47747088ef71b2e4d1c63d8fc51c3a3f64a4f8f9d1c62526c6da9091211a40d458f824726524b7c67a80e702ea473a81ace311c3a3f147ec9091211a31eca4f903519ea039c0ba91ce9b6b4d1c7e28e1d1fb248f48db8db5268e3f1470e8fd9247a46dc63d949f21ee42dc67a4db59b6a4232765cd03202e324474c50919502424281ad39b206a4b7a6aacecb1aa933ae7658ceaa17742ec6bf5495a176525272ed0bb1cba50c2768ce5d1da133466688cd519c5439e76590e6a4f333546689278a063334481850bfa17642fa940d0c72501) (q (ReplayFast.packedGroup 6 0x3c9b5946b23c64a9c58993089feb26ac44291ceaa773064a9d91531fea500a96fcfc11c3a4b7c181800918ae41248d08f3d1b194b760f292dca6bf3f0470e82f128764d7cabb9428a6bf2c3c72054299f82387443a886728513ee67dc82e526be002282cd2f921cd3c266888d171e114ae60dd80ad2549361e0c88e8ea03f17d426d901e9b133a7c38c8fc11c2e36246c3934310ea10d4882907d2572416495d92bf215e00240e384eb217a4504ab98ddf2a82529c8ba8ff91d021dbc015951f1d864e0495382711d6637ca77dce9f1c2e522c81b8efaa05340a4a7f90171dee3de46828d1326ed3bdea7f90291dee3444a4a8e5d1a2e520c9ef94ad2b6243948379071293541be6748cb120dd53fe8149347190e42fc77b8d1129fe4a0c8c293df29364d6c67a930d1f96520ca588d7121a63de46828d1326ea3f9c72d93cf2aa2345467485b10e4a45dc1f481552286439c7c892b31eaa488a986d08d0a3216ac8e74eed84f20e6c8e754ffa0523064a7f8d051dda32c4a2c4eeda05253fc6828f79183233146668d131ac235a49e7937726ea4b9c77689e5261a3f846b08d6929fe40a46828f791a264ddc9e78c1925ce3bb41658e5b2aa2520c8728e9f27be52c46b88cc5208231b4a17907b238e3f948478f7329b5423e869908f0a32149c2808987211a4cac80751c7999a33148148bbf2a393f867758fe1177e471a973d07129353ed67da8e56a89b118c72b4d21870a26bc69054ff983240a49a38c7b190e42fc77b945f230a525472e907b198a4f7c9a794ff289a4b9c60c8cb119fa5162973d2e7282a3c9c3e98519211951367759028a9ff31ec74f90411dd638646d8935b280653fca2687d32696423422494c8a0534d1c64390bf1dee40a480b8f37250638448c28d231ec2387c6898d71290652c49ef94ad19e23f248728d0d26ee4de47bd8fe7273633d27b0cd23268e321c85f8ef71e6e4a0c8c29029202e39448ec8d0b1a264f7ca288f6126ed4e6e7b2939a99e340349f18d5f21ca42346868cf09a474d1c77b8f371c2240a49ef9347190e42fc9419185208233fc74f8e15202e31ec7e48d23208233fc80b8d131ac235a4a4194c526f1348e7288d131a464de49bb907b1fce3dec8cf8cf505ca46f47b2d10520ba43d44f5800f1b193cde8148ef7268e30647ab8f3719624d247b293de9e6f40a480b8ef71d3e410479b8f4327be25fc93a908d1b6254ec60c9347190e42fc63d8fc91e263f9c8aa918519fe344c9bc515581ce500a7a1cf4327bd3cde8208e9f2052405c77b9347190e42fc63d9585250242ac6649185227e4d3c67f8cc51a2635846b49483285e4de49bb8f7b1e0e3cdca6291b699e3352447491fea50f385460c91d7250e42346af92009ecb30646588f5728a230646588f57268e31ec64390bf1a22517c8c294951cba41ec6628d1729064d3ca5690e51a923d9495691b71a0615dc97392752a7642340738f06a95b35a46b094ac9ecb343c7b25349990e42fcac29185227e514668b8d611ad2520ca1690e5295b23444b1901e9e873d0c58f94831ae252c48694f43a02e410477b8d111e8633fc74f8e1518323d5c6c48d87284221d495f8cc51a26345c9bc93771fce3deca56907b233e51449a491b7195633c495654ad9fce331466e934718f650bc8a591b7295a179c8aa4f43a08230647ab8e5d1a2e35c4a4194b1236e340465592ad1e8633c6a5894831d3e3854a10887520fa41741ca8cf11a8a526a678d0e511a24aa467854c58bce3a64163835d203d40a69a390291c2253149f093df2906549a9f0d4831dee40a49ef93471c224f8483d8d7129623d0c6b8947920814f869a38c7b1a4536366c693e1251d549e9a38c87217e3bdc94191852a4e40345408b1f048e42346b890d321ca23a4a608d0d23f5549e77b95271f92387c7ce8ef72962444c9a38c87217e344ca588d711d2a4a0c8c28cff1c3e4044a498fe71caa417400794cb1b62387c1dc8f10a99755444b494cb277e44b272acfc91c3e3ffa889d0e521e2444c73f83950d622acc79a8e5520463ebc7e78fad24364b1c7198eb902964beaa93d347296235c487b952720b6434aa93d4b11ae2549c869505ba20a21cc0a689eb10ea51dc6d8934721ee3f246958b0f20b61724a7c918d1b6e53cc92d505ba20a21cc43a905b1dd24b1aa49cfc926f255e49ee8cf51d324e6c88289eb10e6524a74ccf2b1a4a3a62a49c3a10e72524aa62d13f290640a49a38e11298a41048ec8c87217e3bdc94191851ca2342c6888d711a2e354c7674e51a68e46dc91e8e511a3d531677b94c5290647649a38c87217e4a0c8c28cff1a22486468b8d52a43335c476754c59dee531490c8b1f29063494a5890d2a433520c692947920f64d1c90c54c5a90635c476751d9a68e32c465791d9298951e674f94b128f2434c63795271d3221d4882900f20b64f0aa3cce9f1c2a3f247ce947910ea10d4882915d10e6371c96289871f463fea6e3d4771faa3a046e395311f9e4b1a90ccc7b1a4540a677b934718f630647ab90291d3e32c490c8f03243240a477b93df18323a7c65891f720ee42340738fb719fe51627dbcc191d3e32c49a38c87217e31ec8c294952806520ca2c8fb71a0643928fbcc1919624d1c63d8c87217e3444ac28cc9230a15dc67f8d171aa647da781d27d2192) (ReplayFast.packedGroup 6 0x3064a778cc91c3e526c6929029210a3df47c18d2d1f122a8478594749a5b34b466494ef2936421481491532b224234a0690409a5b36c4a588d1329064df487292311eb73f9c8be4cc9a9de526c6929029210a33247ad90170aca009c0ef93811d323a5c86993e3257639446858d2d161e388487090a49a5b3a7c8ec9458a57727fc71090e121493d6e8428f5b18324aec6589085268e31ec6968d3718324aec658908519fe516269bd22b1a6d34b6a4d902918324aec696900d281a4234a778cc91c4234d4900887520fa0644a5892c5072a52ba664d08520523d648428f5b18323324a4d90851f0640a493994749993520c8724f59826a4e048724f5b9ca2342c7ad52bba10a4aec82054efa68e526c8148c7b29de3e247ac90851efa3e0c68a8c9525654e0601381df2a3137968148cff1a26509a731ccff2052344ca13559199fe40a46899426a1c3270c73f887520fa0e54870959124da398c96252bb99fe40a468994269eb740a46899426a5af4b5c63093b11eb64aec7618de5270142168149347190e42fc63d949b1a4a4214820940d211a3324a4a8f9d20524104a06908d1f1234d480a8e311c3a3f04ac08dd5245a40e4896905d202e3b5c814940d211a17247e08e1d1f1234949a38aa128262a3484a8ff312b6019c67395191d2e357c9cd94fb19ea40147c092449daf3b5c8da8e4d161e368cab888751b523b2495e8db91e39417684685c9245a3f0470e8f9d20524d1c81e905d20ce33d46d18fff280a3e040559559201a29ec9224dd59f8238747188f9d2052410469290151baa405c93991b5299a38748149041281a423460c93431a5a21d483e900d072a520c822952521c95336a668e4d1b4621d4a3b8eaaa99b447ca6694b121a537568208fc11c3a38c47ce9029281a42349a38dd51f723f64728943b1f8238748149041281a42346a68d25202a4d1c5509413039e343ca8d8ff31a8e35f471b95191d2e55446af8acf246653ec4d78cf4a877556472681e51b4650ec43a8435220a41f495392e3001235cc741933926ce54c488d90e521e63f6ca8c8f77176e439c7fa8cf5165e554458d8ca4ab033f0470e902920825034846934721ee30646ea94b11a5a5604a418aa125724392a4ad45f230a525472e907b235e4a0ca9d9483296213acad8934f0e324a1c86990f5070a4a4cabd4cc9a052526c8429041281a42349a38c87217e31ecac290ab199253bc708927d230a33746968cc51ac235a4a41900d154250bc8729179298e06448db89ab18f949ce8148f8915423c2c9398c191ca155667e0908d223e556433e839520fa3d02842d49b1a4a40a49a38c87217e4214aa090291c6238747e08eef281a42348d890171cbe448472f91b1205250348468fc11c3a38c47ce9015245a54cc73291b51dae39346d18eab10e944866d891211aea3b5c73492dd28ee21d2777cd352052405474f8eef202e36246b08d692906396c80f94c72aa243945508d451a0647d4836888f211a40e48964d899dde362480b90291ca234046b08d692906407ca638e9921ca20ac5508d4523fd55068c294951cba4a0ca4194b12b62434c4ff9541281a34b4658908d15425164ab190e519f215dcab8906aaa834a0cad8934718f63a7c27595411d3e4a0c9a38c7b25b2454ca0180e7211955068db957b23ae177c21a9541228d4216a4d8d251eb240a49a38c87217e31ecac290ab199253bc70891852962331468b8d111ac235a4a4190d3210a34b46588f09201a477c8728577298e4732842d029210a405ca63947521c9421674f84eb038e4d1c63d934f210a337477d8f591a0232ac9568cfb1a8a43944d585271e0e3f0c8b38191228d3bee8db8efb1b6252a484680e722953aae7648eab1e393b5e7e08e1d1a4a447ca66867d0a6a3b5c8698fff1cea568a732d017281a42346a68aa12826340c7328db523ea47fc8588a2d19ce407a72fd1b1202e40a48ec90f122424bd49c58e511a0251629c5d40d211a38747188f9d183234b497c900d21ce346419b887520fa4eac1ca904527164492822cd35223e4b1482281911cea4792890cd4d1542504c6819120a36340a4a06908d1f8238747188f9d1baa3f648d890f120ce4b74a028db5223e39fc33e8f349b6b40545508db4a36337548ec8e511a0251626eace1d205230646ea8d2d220a403468c5039817e36c47e08e1d1c623e7481c91b1161e318472f822ea5eb46d4aa88e99299a446a858d4051d322c3c0f28da321624bd421a4d89a0523e2460c8d89211a26449278869274e352c6b4948328353bbe74f8fc11a4a3d6469a9029268e3bbc68b8d11290652c4869935f21ca351468192ad196a37d496f93d119ea42347c084d919bd37d6a418e9f1a4a52c4869935f21ca3f0470e8eef1fb240a47288df5283e52dc8465519aa3242c266fce9f1a4a40545508d451a063994786906d19be44b471b88272aa2323c0fd9410a7a33a7c7e08e1d1c623e742e4905d1b464f4472493b4a96f40a49a3924f0d6e473aa0fcfc11c3a38c47ce8d3515423514732941f296e00244338c57220a3cf46d18e49280a369c4d7926aa96f3f04a5b946b165e40948588e98a83f29eca0f4eef9f8238746ea91051ddd451e3e5908ca7373f04181939a9c8b3914721914719175334645505d9b6238c470b8875220a41f482e950b0012))) (q (ReplayFast.packedGroup 6 0x527c07392cb0f9646da6e1d0411b7a4d1c60c8dc3211a4ff4639949f278a039c96587cb236d54eea2f91851cba4a046b894832962526c70a90d32a7652c46b8948321a6526c6888d171cba3f3460c9153211a55ec60c8f571a06351464992acaaf7439484187cb236d54ee820953b196251648db957b1a1e475c8729075220a0bc48468d2b281a4f7a8a9ce1518323d5c8a99075236e43946808cab1a8a4ab26e1d3471f9a36cc6e18f9d1c2e30649a18875220a41f4a8583952afa33aca92911b227e413ca4d4ceba2323a449629551005637bc82c511ba68e439488d8ceb1e3a3b34aa892f921ce3e6419b8fdb24753576748940d29353a467488d5d1d9a434a65fd483268e32fc726957d1c2e41d46e18c1921ca3a64a728d71227e3b3c6889474aafb4d0c43a8ea72af953ae6de8cdb183231cc8558d7129623334a4190e3278e434ca758cdb268e35c4a588c192906434c63990ab199a4f1c6b48d611c2e3d5c8d58cb128b240a468094c70a4e46dc071897f217623eca2d50bba17649dc9f651ab99b64d1c6b894b11832520c8698c73215633349e3949b1ad235846888d171c2e46ac66d8d7129623064a4190d318e642ac66693c7293635a46b08fb5268e30646888d171c2e3d5c6a28d03255a32ac64d91b72826038ca4593df1b2e08bc7e290492a213ed68728191298e23ec7da941718f946ae84691ab268e36cc60c8f5702b635146818f3b255a3c348738cab225a46dc41380e324dd46ae8728e7f298e149c8d587cb183146ae8db80e30fda46ac8be54eba08232c4a2c94eb19b64d1c8208c1918e633349e394832962385caca8cdb183231cc68789ab21ca4fb429388fb1f8639fc0c891691cfe38948f28e8f0d6206ec9635595a36e038ca4595952342365ca8a54eba11a039c9f687cb29d552969a3929510ea1c74a525043a68e3f346d98e1d18ee410c73992a2a9d74d1c70b91b725924b84a7584c723424a92acad3471c2e36cc60c85c901c656546308fb127f6416474c5573a68e3f346d98f9d1c3a3a040158d1910ea4eac9604cbf9f9a4d1c9a188751f3a38746d9950b258a3a043b792c1197e18446ed9572a053520c78490e4a8433f347ce8e912a162a0443a94209b7b36f49a34cdb99b64d1a6dfcdbf268d3f367e693469b8337049a3d347205242147bf8c871a0a34948428c871a0a40a47bf93472a5e473c78c83872935349684688f70a323492a97d085205254bc8428c871a0a3c5465894589e2b40a46438f151eb233247289085268e3a7c9d890170aca009c9c08e971d32559c9ad8cf4a76342146438d052052344ca13552fa0824674a4d55679c4e559c39c952f001e4ec447d931c9993421460c8cc9183242146438d051b6232c4a2c4db19ca23d647138c871f06421481493471d3e4104a458f15001e08bc85095251b6234d47c4931d1952352c74b4db19eb23a7c7288e27291608bc8509525223236646d8908a9eb342146438d0520523d6468994269ca342149a38e51210a30646649085190e34147769085190e341466e91d928b133768148c871e2a30648428d051f063dfc6748bbf1dd6324c66e923d220655fc74f9085190e34148148f7f1fd2332c9bb93cf004e4e0474b90d31a423a62abfd57f29353bb682091d928b139467768e50999314648464f59990e3d648144c87a68e321c85f8cc91ada4a0c8c291f5268e40a48428f7f2a7e33246b69347190e42fc9419185222a53bc80b9029210a40548ce92d72b36342428c951b177e42347958d9519e954fe8e792d71e323424a4190e49adb33248149085183235b4a9f919d293535b660c908520de35b2664ccc9183240a48428f7f19d2526c7c48387192e4e9c6798c951a2a4aca66ed23d19ba3314a8e54efa68e321c85f94ef1a9253bc6968c19210a40a4a9f919d2935352694191851a9247d6842934723ea42149a38d611ad24d6ca63903d19e947d684685190b56473a6a4d3471a92473c81490851efe4b5c78c8d09290643926a4d1152052421480a9347233a4b5cacd8d090a323524a8d8bbf211a47d47958cf51a7e543c6ca5115a10a40a49a3904119fa4b5c88a908529064b9c8725115a22a473a96bd0852052033c1c3959a9b631fb473f8db11c4e522c507876f25ad54fe7138c19210a3a7c28c87ed211a54fc11790a12a4a35c4a4194b121a534b660c90851ada41be68b8d11290641bc8724d6d983235b497390849adb520c87254efa9de35b47284cc99ca235b6842934704f20e6c8e74c7b9b3231ec64388fb141e35b2a77cc19205242147bf8ce929363e241c38c97274e32546798d152565349678c91ceab37446cacd5085a0524214a4d8d2529de3e746648e1f1a5a405c09a8565004e077c9c08e991d2e43949f190d321c2526c6929029210a34b49c0802703be3a5c869813521ca53bc9f18cc90aca3a6449690171c3e2c3c2939269072a41f485250e19cfe438479a8fa51cd134b6a778cc91c3e526c69a9085205234b473192bb20821fb4a068db11cfe423433e90751cea4b1498e8c6110ea523c79152bba9064aea696cd2d210a4d1c6f290f69ceb3e7473c8e7523ca0e5483e948f25fd41d633e8b0f20ea549295dd085205243946868d13284d34b6a77949b1a4a40a48428d2d202e04d42b2802703be4e0474c8e9721ca434c9f192ba9a5b) (q (ReplayFast.packedGroup 6 0x51a400489eb0e4e42e474f93f71b7e37046de8fcd268e36cc8d790b91d3e385c820929518c251a4004931925fa3b440718f1124a6157c1fe90271f4e3ea494e88c7272546be97e8c19235e36f460c8c7318ea42fc97e945f18324bf472b8e430a32423272bd2fd1832395c28c908ca8bf517c8c28e5d20f6333487192e7268e30648378e1b296231cc8788e7f1a0e46dc3f69403177e3062a01d40325924b842638c61045e468495290a11b0a146484652e79b7a52c4a418d71183231cca4f927f0a32423497393471b7a3064639949f24fe4d6ca018fcb1f2a396ca5894831ae21f4c88e908b21a641c439290e5244a3baa973d3df25ce526c86990e5281623ec70d91caa35f3a7c65891af183234449a390150f8e41fc8738fc321ba3a7c60c8f2b268e36cc74f87d3228a53dc4f583e90de60f4c86d9229201a4444aa28d989e573cac8ce95451e7240342c8933b22c6361a795cf2b25f25382688c519211946bea2f91af1a2e34446b8948319fa354c7675015983240549a38cdb1b663a7c60c8c731f8a3c7c0718e230b924dbc9ed886d18c208bc7d88e2f27f641248738bbf2aca4d1c74f8fa71f52456aab2d5652192002c67e959b2a363a92864d0c9199a4fb280ac51921193f1674f8c191f8a405478f9565a68e038cab2936ea02b4054ab48d5aa23b37046de87d31f963bd488e884103860e94a5991c0ab37356c8ce8c8b2b35559681b95649c874d1c70b8c191c8641647a98e432a160e1470b90150e4a356c88c4f539ea63c7c60c4e43a68e542c7218c191c2e34248998c95192e3a143e38fc320fe43748738dd72a364432742cdbd1832542c8998c97177e34247218e1718e6527c78f92cb1d0a376480b8dd71922033c8b1551ba5f2458ca8d5133aa160e1470b87252ad2446688c87d3226614948e0511998323a1478f5569a02a342480b9569101e458c6488e98aa174d1c70b8c192a16416488c911f03223a3c6de9347032239fc88c8c73293e49fc5b48f991d223f141f084630d7a46fa748ce91233a422c63d8d9a9d1f439c78f8fc321ba554497c8e911ab6118c7474f538f8e41fc8738f53001644346ad92f925e944369a38fc31f2a1f1c6d9910d27521f1cad353a990ce315c9d48f3d200e561c9f45059a68e385c60c80e329163a146308d5b25ea4fec82c4d9ba6a6366a78fcdbd18e6527c5df8f1eaa1743c460c8cb11c2e3424a858e81192e164487f4e81a2323664740550b9b7a4d1c88c8d0918e6527c74880cf2a362efcaa88dd925963f0c86e4e819d02422a6ecd347121e3bac7d88dd89d0b3f349a38db31c2e522c7428c61045e53aca854e579cae306497e8ce91faa54ec64b8e4d1ab63dfc1c38f89274e32546798d15256539369a38c191cae3f5464b8e4d1b66385c742952d0f8e3e547e19133221a0e544338c572a4a4ea479e90e5200e35549f4552d9b7a3b4497e4e85a68e385c071948b18c208bc82495651d0a3eaca9692c6aa7736f497e959b032223ec645953a9fab306497e90712935395e60c92fd1cae446497e8c1919d23f5488f8e451b7a3f5488f819125fa0f84231944d1d1e3b42722ce911efe39141c38c971f124e9c64a8cf31a2a4aca722cdbd03223064639949f24fe4bf48458e4518f654ea72bc519211954ee72b953a9fab306497e907129353a063b78e811f8a3bd47ea884110ce44bc8b58deb0df64bdaa9dce8f1da14bf69a38dbf1b824bf466d9347183231cca9d8e9f2b0a35849a38fcd1f3a306474f8cb11b663d5cab18e9f1c3a3f04ab9908d1aba27fc7668c1919623d5c7844ecd9d9a36f49a38c1918e6527c68c80e30f8e32da766cecd268e3e7483488751c813b36acd90e5281a3b326aecfcd268e55cc8468fc11c3a3e7474f8c1922323574646908b1b8635346b888e9194e056c7c691b91d2e54648694dc3a23e41a41238dc2aac7558c68b8d71290652c48148e1f0fda4a148698e7f05e24e647ee4d61a35e43246b894b128be3334a41949b2ae6434c84680e7281a4fb49ef87c71a31561666d8fcd268e3064a9d8e9f196236cc63a90bf1eae31ccac290ab24fa46148148ccd1ac235a4a2c8e7f1c4a4f1ca638d01236e038c8be822f29d6566297ed29525fa4a3c98c88751c2242e47e09539268e3f0494a88751c2a39a46df8dc1268e529494a887528d2002498c928f25fa410c73c92a31a6a550c73c92a31a6a446470a8fc1223a4d640158e9109ee37bc85e902726d6439caa88fe7202e39142d78a751975550e8469543268e3f04a3480091bd630e495286fb299d550e74895431c8a405c4748ba7212a34fca8790d2aa874d1c70a8fc1252a21d4a34800926d613dcaa155399c3a37dc7349042aa1f543c3c69539234a3604a8c50b9a68e39747ba54a59b7e37049a390411c2a4a5443a9319251e4bf47e094a51cd2410a708ce11199a44c268cce4d1f82387458f8d19086a441400490b8aae74d1c7e68fc11c3a3e746d98e9f2ae6460443a93ab2aae4b045759124aae73f349a395731f8238747ce8db31d3e306488c8e4921161104a10941327164bd463c9550a8433874a108e91258a2a046e1c8751a3153ae8248fa72ac954ee60c8c75217e31cca9d94eb1b8653ac60c8cbf19623d5c6b894b11ac235a4a419029298e4d7c8694cbfa68e53ac65f908d278a4ff460c8dbd18e6) (ReplayFast.packedGroup 6 0x526c68a8f9121ce3f9c9a39469220d345668a8f55272a4c6472d53959fce36bc9ca4d159a2a3e0c6748f79256536be6d78e5b1b7e345c7ba4fe79fce344c7bc91af1b7a4dd272dce5b2aa2344c8d78f791b7a4f3a6dfcdbf1cb14e569a38dbf272936be6d79346a63325449a34dbf9a2e36fc6e09318a8d3345ca3493469a2f33a47c18f791b7a345c68a8c191926325495692b31a76526a6decdbd1a0a46ba7bccdbd1ef246ba674cce91b7b4d1c6e091af1b7e3e0c6de8fcd1c2a3a7c6d98cdb28d23c3c9478e1121ee37dc7ce8cff199a345c6b894832962396c8989031235e385466d90f719fe3a7c6579458a06340c470f8e1318ee33ec73f90d3211643946a9878314d6504c9ef8fc921222c7c84690c302b634a48ff4cdb9f064d1c66d8fcd235e38546d98e9f183231cc7ab8cb1215646bc9a38e9f183232c47ab8db31f3a38e470f8d171ae2520ca58942d24624394835906927c6367443a90a4a15742ac93e8cff205233346898d171cb6354c73f908b1f3e3fc486c8e2727da56647ad95789fe3336c7f891af268e30646398ccd278e520c6898cff18ea42fc90391b727da1f2c88e908c9c733e0c9a38fcd235e3e7460c8e9f19623d5c6398db31a26345c6b894832962396ca168e3921ca388483493e3290e21d49aa8fab1eda4ddc67f8d0b245646da9bbcf83235e3a7c6a993772116405c8624e15a35e4d1c6e08dbf1c2a36bc70c929519b63e0c8d793471c2a38646d78c1912fe31cc7ab8f7b1fe24d1c60c8e1512fe3864a2192e1072e5414940886d045e4684acb90a1290641046de91af268e3fc4a418d17296231cca4f927f1eae385470c8cb1285a43949fa91af19fe51629fad3f5220e131c4a886f321ce4bdc74c92f906224d249365041a08231bc4a88e989ef73dec9a38fcd235e36bc38c8d131a2e35c4a4194b12aea420c8728d291a1a4de49bb8fe71eda3c4a7bdd0ab296233346898d151a2e520c72d93ed278e3dec7a592b31ede544c8d78c191eae386465880e7285a4234872948b18c208bc850952527ce283c8f45513a08233fc9e7957926ee544c74c8fe7202e21b4630800f23420ee44a8910728ca408c368939321ce4bdc9328fa91f223e2c75d908b27be398490d5295a52a4a3c7088c610d623f1c67a8f7b1a2635c4a4194b11e224d1c7e691af1f3a38646d78e7f0fda4f8c70991e51d0e281480b92571fce4df2788d0e51a1a55e49e78fe71d320ee47884fc7a68e4a5443a946913d61c9c7e391bd072e0b949fc4e159c2a336c7c18ff1235e4d1c60c8c7318ea3d5c85f910320f641046588ccd1a26345ca418e5b285a43949668cdb199a41ec60c9041220631cc83a8f83268e46bca418c191eae32c468b942d21ca386c71c8e5b296235c438c91d723de4f8c83e8e991eba51449ef940d25f2422c6f790e6a0eb42ac9e387cb236d4b3684692cd0e3241d2966d0ab278e46dc6858d53223a422a70ace111c2a3dd267ad2cd19e93dd69a38dc119b636fc8d78f0f1eea333468991312a3a528c7bd8d0b0de24dd270ad4831b824d1c6df8e15252a21d47878ccd1ae252c489894a31abe33448464e59a68e3e5472c4d5f9abe46ea88ed11d27be418ca1393cf202e414c74c4f5d9f9a41f41ca843510ea3d7473d92a2a0f7336c7f89347235e33fc8818f95183231cc6668d13290652c483d91af268e35c46898cff220632ac70a871923ae47bc83a91051a5227ac9bc94271fce45149ef4cab99b64d1c8d794b12906344c6668cff22063064639928121564f1c8db8cab2006414c699913e99574d1c7f891af183232ac67f8f951d3247c42f38c6f1c360644ab08fbf10021f4c231923521d242d497b8afca0f742343e591b7278e41ec8558e150e32475c8f78875220a3a644f593cf18de3df478093df1fce376c7459379202e552c9ee4d299a5246ba8f8d1af19fe3a6487285e727ba20ac9bc8b1923e1440e6de8cdb1b7e46bc60c8c73293e3d5c88190411962333468b9483267e50b438c90e520ea423407387cb18fd41d69a38e151b6639fc83a867d0322429473a8875086a41f495183951d863b1497b5103a35e306467f910319625162881ccdb1b7e46bc7f88dbd19fe3064639949f22064b2c8db87cb211a4fec7f38ccd1a2652c499f93751f763df443a910520fa44fc0a68525242a16c48af53fb9b7a336c6df9347235e3e0c60c8c73293e440c96591b70f96423464a8cff2962333468b94831cb64cfc7dd887520fa4fec29290e7231e3df489f8ef52546454c845518fa35e3e0c60c94831a2a344ca588f57279e4acc74c8f8b22be16c489f510399b636fc8d78f83268e33fc60c8f571926440c64a8c731ef6463c073933f211a3854a588d131a2a345ca418e5b279e4acc9568d5f1d3234ec9008951211647e443a5207a35e336c63989ab240d3e0e7c191ae9fe33fc48d7d347235e51a494a90b918c24fdc70b87c71f2a36cc9c992fd1c4653c297ed2fd199a44c297ecdc11b7e46bc78792fd2946473c1cd92fca39f09e48e750f7a1ee33348984e17a68e46bc94a8c6121724bf470b92cd246e038c7119408a46f4bf491b8e1724f24b3270bd237235e4bf48e78ab919e950265989409211949e64898ab924f148de6de8cdb235e4bf4639949f177e48da9fbd347235e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2000000000000000010000000040000000000800000000000200 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000000000000010000000040000000000800000000000200 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok

end Q7.VReach.RecoveredU60
open CertV Q7.Orbit001247 Q7.VReach
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have b102 : plus l z d 102 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 102 = true ↔ _s 37 1 := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)] <;> rfl
    exact eq.mpr (j4.mpr trivial)
  exact peel_all [9,59,102,136,205] _ (RecoveredU60.last (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl <;> simp [b4,b29,b51,b68,b102]) rfl
