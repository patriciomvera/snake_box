import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
theorem chooseC (h : Labels f idx p m) (hm : 0<m) (hx : inside x) :
    Valid f (neg x ||| lits pos ((List.range m).map (idx x))) := by
  by_cases e : f x
  · rw [h.phys x hx] at e
    have l := Nat.mod_lt (rank p x) hm
    exact right (anyOk (List.mem_map.mpr ⟨_, List.mem_range.mpr l,rfl⟩)
      (posOk ((h.spec x hx _ l).mpr ⟨e,rfl⟩)))
  exact left (negOk e)
theorem adjacentC (h : Labels f idx p m) (g : Good p) (t : touches x y)
    (hi : i<m) (hj : j<m) (no : ¬consecutive m i j) :
    Valid f (neg (idx x i) ||| neg (idx y j)) := by
  by_cases e : f (idx x i)
  · exact right (negOk (fun b => no (neighborLabel g t ((h.spec x t.1 i hi).mp e)
      ((h.spec y t.2.1 j hj).mp b))))
  exact left (negOk e)
theorem differentC (h : Labels f idx p m) (g : Good p) (t : turn x y z)
    (hm : m=3 ∨ m=5) (hi : i<m) :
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
namespace Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 40 v)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4588025) (.fork (leaf 4522433) (leaf 39729766433))) (.fork (leaf 138003676356763) (.fork (leaf 466329117457) (leaf 70926889590849)))) (.fork (.fork (leaf 85214231748627) (.fork (leaf 16084282273381965851) (leaf 56007327))) (.fork (.fork (leaf 136902151184565) (leaf 871577492225609516479488327712)) (.fork (leaf 44562194537) (leaf 68723570810925))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (bothC h 15 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),⟨(incC true 23 47 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) false) (by decide +kernel)),(monoC true 18 8 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56628540203047) (.fork (leaf 57842559) (leaf 72022508068867))) (.fork (.fork (leaf 130303738880045) (leaf 141304224768221)) (.fork (leaf 62129454243881) (leaf 52615184480)))) (.fork (.fork (leaf 55597677) (.fork (leaf 42548682827) (leaf 53418339))) (.fork (.fork (leaf 68727329300533) (leaf 1228109365533442170262822191216)) (.fork (leaf 107211444477955) (leaf 1129071441495734758279360872520))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel)),⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [9, 33, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel)),(carry (missingC h 47 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 16 5 (by decide)),⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(monoC true 4 4 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 69826572574799) (.fork (leaf 16404059292234702979) (leaf 139104396091565))) (.fork (leaf 86322065858587) (.fork (leaf 9328181252) (leaf 792339658304644127970357018656)))) (.fork (.fork (leaf 1188499817268455153417691201632) (.fork (leaf 54516201) (leaf 931005867666333557036501762136))) (.fork (.fork (leaf 138005018271867) (leaf 130303738617901)) (.fork (leaf 125908377247941) (leaf 65427854876711))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),⟨(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),⟨(monoC true 10 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 51004375112) (.fork (leaf 1198399711211152762293703704676) (leaf 1000319630567095617528907464724))) (.fork (.fork (leaf 41233498071043) (leaf 41206341687)) (.fork (leaf 434381398715) (leaf 114912724033677)))) (.fork (.fork (leaf 66526963769369) (.fork (leaf 141304358904001) (leaf 59930162339885))) (.fork (.fork (leaf 141303956250857) (leaf 56318661)) (.fork (leaf 103915996946589) (leaf 689))))) :=
  ⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)) (by decide +kernel)),(carry (bothC h 26 (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 70] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel)),(monoC true 20 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 113811198713999) (.fork (leaf 124806583574659) (leaf 475457037097))) (.fork (leaf 54225993848) (.fork (leaf 55794309) (leaf 43219853397)))) (.fork (.fork (leaf 440421933773) (.fork (leaf 4489677) (leaf 66528440279127))) (.fork (.fork (leaf 472101184289) (leaf 1074605100974805312646807699506)) (.fork (leaf 38118957065) (leaf 4473219))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(incC true 29 59 11 (by decide +kernel))⟩⟩,⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),⟨(monoC true 17 6 (by decide)),(carry (bothC h 41 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 6 13 3 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 27 55 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4538825) (.fork (leaf 120409073868827) (leaf 56728311))) (.fork (.fork (leaf 125909316427875) (leaf 54860307)) (.fork (leaf 95119231787051) (leaf 123709085524113)))) (.fork (.fork (leaf 1247920940039696207939779362936) (.fork (leaf 58384713) (leaf 4440491))) (.fork (.fork (leaf 139105066770555) (leaf 130307766132963)) (.fork (leaf 452503003883) (leaf 601))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel)),(monoC true 22 8 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(monoC true 12 4 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),⟨(endC h 35 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel))⟩,⟨(incC true 14 28 5 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 52828443) (.fork (leaf 53328528793625) (leaf 911196409186092210184163819568))) (.fork (.fork (leaf 467537224469) (leaf 70926621089857)) (.fork (leaf 85218258280467) (leaf 673)))) (.fork (.fork (leaf 69823350956079) (.fork (leaf 54139323) (leaf 1143928535577249675705230409806))) (.fork (.fork (leaf 89618989211651) (leaf 4506029)) (.fork (leaf 4538837) (leaf 113812943986823))))) :=
  ⟨⟨⟨(monoC true 1 1 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),⟨(monoC true 8 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 17, 65, 81] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 62129454227529) (.fork (leaf 455724622579) (leaf 25840603766799))) (.fork (.fork (leaf 42817151055) (leaf 35737953542185)) (.fork (leaf 53598585) (leaf 1138971334737397541162416439372)))) (.fork (.fork (leaf 4506097) (.fork (leaf 470893077275) (leaf 67626072629275))) (.fork (.fork (leaf 107213323526147) (leaf 102815008776219)) (.fork (leaf 141304358510783) (leaf 4563499))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel))⟩,⟨(monoC true 5 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 54696447) (.fork (leaf 132505178579145) (leaf 58384681))) (.fork (leaf 119311307448517) (.fork (leaf 51809779796) (leaf 56630687899719)))) (.fork (.fork (leaf 55450203) (.fork (leaf 42145980485) (leaf 435992208065))) (.fork (.fork (leaf 53330676293657) (leaf 822053845287203943693542834244)) (.fork (leaf 57285435) (leaf 141304224686273))))) :=
  ⟨⟨⟨(monoC true 11 5 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(endC h 19 true (by decide))⟩⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 15 7 (by decide)),⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(incC true 3 7 3 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 119310502109321) (.fork (leaf 16079800114231795843) (leaf 56367819))) (.fork (.fork (leaf 106115691307167) (leaf 124801751244899)) (.fork (leaf 141302345441441) (leaf 54352341)))) (.fork (.fork (leaf 1242968575382764907675556429942) (.fork (leaf 476933612333) (leaf 140204578889951))) (.fork (.fork (leaf 96214717030447) (leaf 70927023808577)) (.fork (leaf 15976165094388424707) (leaf 106115288719541))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 68] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(monoC true 20 8 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [108, 128, 80] (by decide)) (by decide +kernel)),(monoC true 9 6 (by decide))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 43756789853) (.fork (leaf 94018647187587) (leaf 123708011454609))) (.fork (leaf 38790127635) (.fork (leaf 4571523) (leaf 48453926946)))) (.fork (.fork (leaf 55530505183301) (.fork (leaf 129207851573347) (leaf 990414902064831194602836918288))) (.fork (.fork (leaf 58384741) (leaf 139105067229307)) (.fork (leaf 4571585) (leaf 49796268086))))) :=
  ⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bothC h 8 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 16 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 49 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 26 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4506083) (.fork (leaf 55220799) (leaf 134702591025205))) (.fork (.fork (leaf 40132468775) (leaf 138003407790235)) (.fork (leaf 112706183635021) (leaf 70926889525313)))) (.fork (.fork (leaf 871577491081897872010833952800) (.fork (leaf 44964896879) (leaf 4489613))) (.fork (.fork (leaf 4440533) (leaf 66527500754985)) (.fork (leaf 135805190037703) (leaf 55614063))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),⟨(monoC true 14 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(monoC true 16 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53565813) (.fork (leaf 1138976170883397857448144502860) (leaf 4424177))) (.fork (leaf 57465681) (.fork (leaf 132503030849709) (leaf 107211712913411)))) (.fork (.fork (leaf 1129066605497276867736515969096) (.fork (leaf 16480603444543774819) (leaf 130307497500845))) (.fork (.fork (leaf 120407060602907) (leaf 56548065)) (.fork (leaf 7194383321030331514884) (leaf 792339658304644129070137147440))))) :=
  ⟨⟨⟨(monoC true 5 2 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 26 9 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(monoC true 21 8 (by decide))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4489697) (.fork (leaf 54663675) (leaf 732911281978543932467369525284))) (.fork (.fork (leaf 123709085573265) (leaf 1252872095844639916863203786938)) (.fork (leaf 51407077454) (leaf 47834058006599)))) (.fork (.fork (leaf 4473317) (.fork (leaf 42334217707533) (leaf 53205321))) (.fork (.fork (leaf 121510062301325) (leaf 1064685864255900868649226977326)) (.fork (leaf 141304224751841) (leaf 62125695672361))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),⟨(monoC true 11 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(monoC true 3 2 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 70] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 106115691372719) (.fork (leaf 124802288099427) (leaf 42686259806))) (.fork (.fork (leaf 70927023349823) (leaf 4489679)) (.fork (leaf 58203051) (leaf 96214716899367)))) (.fork (.fork (leaf 457201197817) (.fork (leaf 647) (leaf 53795217))) (.fork (.fork (leaf 55528894341157) (leaf 4587981)) (.fork (leaf 136905641205941) (leaf 57662313))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 17 35 7 (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(monoC true 6 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(monoC true 27 10 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4473267) (.fork (leaf 4530727) (leaf 140203907735727))) (.fork (.fork (leaf 464852542219) (leaf 99515801968661)) (.fork (leaf 141300197695649) (leaf 64328477483107)))) (.fork (.fork (leaf 48051224604) (.fork (leaf 990414902064898750246514917392) (leaf 137997233119323))) (.fork (.fork (leaf 58384725) (leaf 140204578660475)) (.fork (leaf 95115071037453) (leaf 117111747322053))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 22 44 9 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 96 [92, 80, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 61029808365639) (.fork (leaf 50601672770) (leaf 1079557465668652625655670014100))) (.fork (leaf 4972718) (.fork (leaf 53330676293663) (leaf 911196409186092210184164016208)))) (.fork (.fork (leaf 57105189) (.fork (leaf 66526426865689) (leaf 141304358969569))) (.fork (.fork (leaf 35737416622125) (leaf 4407767)) (.fork (leaf 68727060930605) (leaf 15940171481205268579))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide)) (by decide +kernel)),⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (dblC h 22 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 24 9 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) false) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56187573) (.fork (leaf 138001260109979) (leaf 45636067449))) (.fork (.fork (leaf 69823216672815) (leaf 443643552467)) (.fork (leaf 1143928535577249675705230868558) (leaf 58022805)))) (.fork (.fork (leaf 4489725) (.fork (leaf 127007083520135) (leaf 66527500738601))) (.fork (.fork (leaf 53823291506) (leaf 641)) (.fork (leaf 31339638497305) (leaf 69827109511271))))) :=
  ⟨⟨⟨(monoC true 19 8 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel)),(carry (bothC h 59 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(incC true 8 16 5 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(monoC true 29 10 (by decide))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4588017) (.fork (leaf 57613155) (leaf 132503030833297))) (.fork (leaf 4432411) (.fork (leaf 4456905) (leaf 120406926319643)))) (.fork (.fork (leaf 464449839883) (.fork (leaf 129207986053219) (leaf 448207512287))) (.fork (.fork (leaf 123709085556881) (leaf 137997098901619)) (.fork (leaf 72020360519683) (leaf 1158785629363652716749034520660))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 22 44 6 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(incC true 11 22 6 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 17, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4424133) (.fork (leaf 52212482138) (leaf 95117218521101))) (.fork (.fork (leaf 631) (leaf 121509793800269)) (.fork (leaf 68727597867061) (leaf 1228113899115946189564484649072)))) (.fork (.fork (leaf 141303956250817) (.fork (leaf 69826572574823) (leaf 16516663028424859803))) (.fork (.fork (leaf 138004481728715) (leaf 124801482776611)) (.fork (leaf 1188499817268455153417153937504) (leaf 132505178595533))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)) (by decide +kernel)),⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 17, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 931005867408065628105368862776) (.fork (leaf 58399683) (leaf 140204578824383))) (.fork (leaf 70927023611969) (.fork (leaf 85214097530891) (leaf 16079734143533146123)))) (.fork (.fork (leaf 136901614297269) (.fork (leaf 112711552868493) (leaf 53959077))) (.fork (.fork (leaf 56628540153895) (leaf 473577759523)) (.fork (leaf 83022322917507) (leaf 4538827))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(monoC true 7 4 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)) (by decide +kernel)),(incC true 28 56 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1223161534422098876556561989742) (.fork (leaf 56908557) (leaf 4424129))) (.fork (.fork (leaf 123709085196433) (leaf 55073325)) (.fork (leaf 4497955) (leaf 58384761)))) (.fork (.fork (leaf 140204713140347) (.fork (leaf 4555201) (leaf 4506001))) (.fork (.fork (leaf 101716973494325) (leaf 593)) (.fork (leaf 138003407855771) (leaf 1223161534459014884902752075886))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)) (by decide +kernel)),⟨(monoC true 23 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)) (by decide +kernel)),(monoC true 13 6 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(endC h 59 true (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4432411) (.fork (leaf 70926889525345) (leaf 85214231748619))) (.fork (.fork (leaf 16079778123998781467) (leaf 458812007165)) (.fork (leaf 871577492225609516479488393248) (leaf 665)))) (.fork (.fork (leaf 35738356211759) (.fork (leaf 141302345244833) (leaf 473846227747))) (.fork (.fork (leaf 72022508199939) (leaf 1059748007188411278803332268172)) (.fork (leaf 69827243729007) (leaf 66527500755017))))) :=
  ⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) true) (by decide +kernel)),(incC true 18 37 8 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),(incC true 28 56 10 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [17, 33, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 52883652708) (.fork (leaf 455456154355) (leaf 635))) (.fork (.fork (leaf 35737953558581) (leaf 437603017411)) (.fork (leaf 68727329169461) (leaf 1228113899115955198964373258352)))) (.fork (.fork (leaf 57449295) (.fork (leaf 106114751783085) (leaf 123709622493385))) (.fork (.fork (leaf 69826572574767) (leaf 132507057627309)) (.fork (leaf 86322065793051) (leaf 56531679))))) :=
  ⟨⟨⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),⟨(incC true 16 32 5 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(incC true 4 8 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 26 8 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(monoC true 21 7 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 80814775779332) (.fork (leaf 792339658304644129070137081888) (leaf 4424161))) (.fork (leaf 54532587) (.fork (leaf 114912858284177) (leaf 138004481663099)))) (.fork (.fork (leaf 940910596906454227163330347068) (.fork (leaf 4424165) (leaf 55401045))) (.fork (.fork (leaf 615) (leaf 434515632827)) (.fork (leaf 35737416605737) (leaf 68726792233005))))) :=
  ⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 10 6 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel)),(monoC true 15 4 (by decide))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(incC true 2 4 3 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 16516627844052246619) (.fork (leaf 139100905971885) (leaf 124801482793059))) (.fork (.fork (leaf 5014110) (leaf 54303183)) (.fork (leaf 4407759) (leaf 53331750395977)))) (.fork (.fork (leaf 58186665) (.fork (leaf 54494462076) (leaf 645))) (.fork (.fork (leaf 53778831) (leaf 29140078370853)) (.fork (leaf 4506061) (leaf 138005018599603))))) :=
  ⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) false) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(monoC true 9 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 30 9 (by decide)),⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 6 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 57645927) (.fork (leaf 68725718556749) (leaf 569))) (.fork (.fork (leaf 4587977) (leaf 132507192058031)) (.fork (leaf 1015176725534081272640691126410) (leaf 464718308107)))) (.fork (.fork (leaf 129208120270947) (.fork (leaf 54876693) (leaf 132505178546321))) (.fork (.fork (leaf 137997233119347) (leaf 1247920940039705215139034103928)) (.fork (leaf 58384717) (leaf 140204578857083))))) :=
  ⟨⟨⟨(monoC true 27 9 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel)),(incC true 22 44 8 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel)),⟨(monoC true 12 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(endC h 37 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 124808194449539) (.fork (leaf 134705812644067) (leaf 98416693764227))) (.fork (.fork (leaf 55253571) (leaf 139103322218701)) (.fork (leaf 52822711) (leaf 911196408632676376074215096368)))) (.fork (.fork (leaf 57088803) (.fork (leaf 66526426865737) (leaf 16408510665058967587))) (.fork (.fork (leaf 56171187) (leaf 138001394393243)) (.fork (leaf 45501833335) (leaf 443509318355))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 14 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(incC true 1 2 1 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 24 8 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(monoC true 19 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 58 (by decide)) (by decide +kernel)),(incC true 8 16 4 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53331750412361) (.fork (leaf 58006419) (leaf 4555181))) (.fork (leaf 4440573) (.fork (leaf 1084509830362490931464203714614) (leaf 639)))) (.fork (.fork (leaf 35737953542169) (.fork (leaf 1138976170883411369896697167948) (leaf 4530727))) (.fork (.fork (leaf 106114751766673) (leaf 53332555767885)) (.fork (leaf 136904298930377) (leaf 955748349207967563039883952259))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel)),⟨(monoC true 29 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 16480616639220310139) (.fork (leaf 4292939) (leaf 120407194820635))) (.fork (.fork (leaf 45631544647683) (leaf 46843117578)) (.fork (leaf 4588001) (leaf 448073278175)))) (.fork (.fork (leaf 114912724066449) (.fork (leaf 4522491) (leaf 51944013910))) (.fork (.fork (leaf 454248047345) (leaf 629)) (.fork (leaf 436126442177) (leaf 4456879))))) :=
  ⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) false) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel)),(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel)),(incC true 11 22 5 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel)),(carry (missingC h 42 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 15 31 7 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(incC true 3 7 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 123709622509769) (.fork (leaf 138004616012003) (leaf 461765157637))) (.fork (.fork (leaf 140200686117039) (leaf 124802288115811)) (.fork (leaf 931005867666333555936184696888) (leaf 62128917192777)))) (.fork (.fork (leaf 4407799) (.fork (leaf 58383297) (leaf 105015105904687))) (.fork (.fork (leaf 140204578889919) (leaf 70927023743073)) (.fork (leaf 85214231765019) (leaf 15971660945005240323))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel)),(incC true 20 41 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel)),⟨(monoC true 31 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) true) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 136905372803301) (.fork (leaf 55958169) (leaf 653))) (.fork (.fork (leaf 111610833232003) (leaf 53942691)) (.fork (leaf 56628003282983) (leaf 134705544077493)))) (.fork (.fork (leaf 579) (.fork (leaf 99513654485013) (leaf 4596271))) (.fork (.fork (leaf 52231030431771) (leaf 56892171)) (.fork (leaf 1109271653573455062324326301760) (leaf 129207851311203))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel)),⟨(monoC true 18 5 (by decide)),(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel)),(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [8] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel)),(monoC true 23 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 55056939) (.fork (leaf 137996964552795) (leaf 4456953))) (.fork (leaf 1054795642494563965795006758954) (.fork (leaf 841863303177095435342177665044) (leaf 139105067163771)))) (.fork (.fork (leaf 95115071070253) (.fork (leaf 4596271) (leaf 61029942616163))) (.fork (.fork (leaf 4555235) (leaf 4571537)) (.fork (leaf 452368769771) (leaf 599))))) :=
  ⟨⟨⟨(monoC true 13 5 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(incC true 14 28 4 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 911196409186092209084383756336) (.fork (leaf 4456943) (leaf 70926889394241))) (.fork (.fork (leaf 85218258313243) (leaf 56138415)) (.fork (leaf 671) (leaf 54122937)))) (.fork (.fork (leaf 53331750412365) (.fork (leaf 473980461859) (leaf 4440493))) (.fork (.fork (leaf 846815668756404478836625424406) (leaf 4473301)) (.fork (leaf 57731273269289) (leaf 455590388467))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel)),(monoC true 19 5 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel)),(monoC true 8 3 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel)),⟨(incC true 28 56 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)) (by decide +kernel)),(incC true 16 32 6 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1084509830362490931463398277174) (.fork (leaf 5218380) (leaf 53582199))) (.fork (leaf 1138976170883411369896696709196) (.fork (leaf 4456945) (leaf 470758843163)))) (.fork (.fork (leaf 1267728283084220674327277207680) (.fork (leaf 136903762026697) (leaf 89620063739907))) (.fork (.fork (leaf 1129071441495734758279361364040) (leaf 16476099295160590435)) (.fork (leaf 139104127393965) (leaf 463241732871))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel)),⟨(carry (dblC h 37 0 (by decide)) (by decide +kernel)),(monoC true 5 3 (by decide))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel)),(incC true 26 52 9 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) true) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel)),(incC true 21 42 8 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 125909315919971) (.fork (leaf 46440415236) (leaf 792339655980340863884071403552))) (.fork (.fork (leaf 4522465) (leaf 54680061)) (.fork (leaf 132505178595473) (leaf 4301323)))) (.fork (.fork (leaf 4407803) (.fork (leaf 1119161876109595754168954421316) (leaf 56630151028807))) (.fork (.fork (leaf 4506085) (leaf 4522389)) (.fork (leaf 55433817) (leaf 41877512257))))) :=
  ⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel)),⟨(carry (missingC h 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel)),(monoC true 11 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 6 (by decide)),(carry (bothC h 31 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 110510650499207) (.fork (leaf 57269049) (leaf 141304224751809))) (.fork (leaf 812149115899509319876720771140) (.fork (leaf 56351433) (leaf 54335955)))) (.fork (.fork (leaf 62128917192781) (.fork (leaf 476799378221) (leaf 70927023808625))) (.fork (.fork (leaf 15976151900248694787) (leaf 136904835915977)) (.fork (leaf 55827081) (leaf 43488321625))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel)),⟨(monoC true 25 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel)),⟨(monoC true 20 7 (by decide)),(monoC true 9 5 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel)),⟨(incC true 30 61 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(monoC true 17 8 (by decide)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 85221614641283) (.fork (leaf 440690401997) (leaf 136905641074869))) (.fork (.fork (leaf 472369652513) (leaf 38655893521)) (.fork (leaf 4538755) (leaf 132507191861423)))) (.fork (.fork (leaf 1109271653573446052925511303232) (.fork (leaf 54431396159491) (leaf 990414902064898750246649135120))) (.fork (.fork (leaf 55024167) (leaf 4276563)) (.fork (leaf 1247920940039705221737177612408) (leaf 58384727))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel)),⟨(incC true 6 13 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 27 55 10 (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 13 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel)),(endC h 42 true (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 140204578398331) (.fork (leaf 125907840344261) (leaf 61029808365607))) (.fork (.fork (leaf 452771472107) (leaf 69825498701855)) (.fork (leaf 139103053717709) (leaf 121510062301381)))) (.fork (.fork (leaf 467805692693) (.fork (leaf 66526963769417) (leaf 141304358969537))) (.fork (.fork (leaf 26941189365777) (leaf 62129722466349)) (.fork (leaf 15935667331822084195) (leaf 460288582399))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 14 28 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 24 49 9 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) true) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 138001260044443) (.fork (leaf 681) (leaf 62128917192783))) (.fork (.fork (leaf 124805778268291) (leaf 475322802985)) (.fork (leaf 4522493) (leaf 57731139051561)))) (.fork (.fork (leaf 55777923) (.fork (leaf 43085619283) (leaf 66524279119913))) (.fork (.fork (leaf 4424141) (leaf 68725987057741)) (.fork (leaf 4555265) (leaf 99513654485043))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 17 5 (by decide)),⟨(carry (bothC h 40 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4440451) (.fork (leaf 4473289) (leaf 102814740209691))) (.fork (leaf 56711925) (.fork (leaf 46732801155093) (leaf 47245819920)))) (.fork (.fork (leaf 133606032564323) (.fork (leaf 132505178579089) (leaf 137997098901611))) (.fork (.fork (leaf 58384695) (leaf 72022508003331)) (.fork (leaf 141304224768245) (leaf 1158778375661147563935220793428))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 93, 13] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 22 7 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 26 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 33, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4440517) (.fork (leaf 66528037642343) (leaf 42414448713))) (.fork (.fork (leaf 53401953) (leaf 66528306044981)) (.fork (leaf 1228113899115955196763739390064) (leaf 141303956119745)))) (.fork (.fork (leaf 136903762043081) (.fork (leaf 62129856897103) (leaf 16512158879041675419))) (.fork (.fork (leaf 138004481728683) (leaf 56498907)) (.fork (leaf 124802288148579) (leaf 133))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 4 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1188499817268455153417690808416) (.fork (leaf 131405532487823) (leaf 54483429))) (.fork (leaf 114912858316945) (.fork (leaf 931005867666333557036501631032) (leaf 478410187567)))) (.fork (.fork (leaf 131403384971311) (.fork (leaf 66526963769431) (leaf 70926889590897))) (.fork (.fork (leaf 136904835899593) (leaf 55990941)) (.fork (leaf 44025258081) (leaf 35738221977645))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩,⟨(carry (bothC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1030033819615609698666218192928) (.fork (leaf 57826173) (leaf 134702322573365))) (.fork (.fork (leaf 39192829977) (leaf 134702322065461)) (.fork (leaf 91818415939715) (leaf 466194883345)))) (.fork (.fork (leaf 4456897) (.fork (leaf 1193447346517305449837751713954) (leaf 451160662759))) (.fork (.fork (leaf 139105066262651) (leaf 4522489)) (.fork (leaf 58384765) (leaf 437737251523))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)) (by decide +kernel)),⟨(monoC true 28 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 11 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩,⟨(endC h 61 true (by decide)),(incC true 4 8 5 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 64328208916533) (.fork (leaf 1228113899115955198964373520496) (leaf 470624609051))) (.fork (leaf 97318524526737) (.fork (leaf 136904298930389) (leaf 62129856700463)))) (.fork (.fork (leaf 817101480593356630685620125706) (.fork (leaf 139104127590573) (leaf 102814874558491))) (.fork (.fork (leaf 734096635537178628) (leaf 792339658304644129070137147424)) (.fork (leaf 4456929) (leaf 1044890913106860332580175134758))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 58384657) (.fork (leaf 138004481400955) (leaf 1119166712108022117865006071876))) (.fork (.fork (leaf 51272843340) (leaf 4440549)) (.fork (leaf 4440469) (leaf 55417431)))) (.fork (.fork (leaf 4555189) (.fork (leaf 84122371432583) (leaf 57252663))) (.fork (.fork (leaf 1064700371882249584611865968686) (leaf 141304224751857)) (.fork (leaf 120406925860891) (leaf 119311039013061))))) :=
  ⟨⟨⟨(endC h 7 true (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 37 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 16512123694669062235) (.fork (leaf 56335047) (leaf 124801751228515))) (.fork (.fork (leaf 5014111) (leaf 54319569)) (.fork (leaf 4456911) (leaf 62127843418185)))) (.fork (.fork (leaf 1242968575345848894931856703606) (.fork (leaf 125906229502117) (leaf 476665144109))) (.fork (.fork (leaf 54628696190) (leaf 132506789404873)) (.fork (leaf 55810695) (leaf 43354087511))))) :=
  ⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) true) (by decide +kernel)),⟨(monoC true 20 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 62 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩,⟨(monoC true 17 7 (by decide)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 440556167885) (.fork (leaf 4538829) (leaf 139104933028021))) (.fork (.fork (leaf 123708011454621) (leaf 472235418401)) (.fork (leaf 22541666230281) (leaf 4440499)))) (.fork (.fork (leaf 99513654517813) (.fork (leaf 4505987) (leaf 1134023806189564056888371396682))) (.fork (.fork (leaf 133606166782051) (leaf 54893079)) (.fork (leaf 132506252353681) (leaf 137997233119339))))) :=
  ⟨⟨⟨(incC true 6 13 4 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1247918824308831417896466317432) (.fork (leaf 140204578791547) (leaf 50467438656))) (.fork (leaf 128108474425541) (.fork (leaf 452637237995) (leaf 134702322327605)))) (.fork (.fork (leaf 69825498701903) (.fork (leaf 4972590) (leaf 432904823479))) (.fork (.fork (leaf 53328528793617) (leaf 911196409186092210184164016176)) (.fork (leaf 467671458581) (leaf 131404458745903))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel)),⟨(incC true 14 28 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel)),⟨(carry (dblC h 22 0 (by decide)) (by decide +kernel)),(incC true 1 2 2 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(incC true 24 49 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 141304358969585) (.fork (leaf 26941189365801) (leaf 136905775325399))) (.fork (.fork (leaf 85218258280459) (leaf 62129722662957)) (.fork (leaf 16404006515675783203) (leaf 460154348287)))) (.fork (.fork (leaf 138001528610971) (.fork (leaf 679) (leaf 96216999387271))) (.fork (.fork (leaf 54155709) (leaf 1143923699357457876775989264462)) (.fork (leaf 62127843434569) (leaf 4571553))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) true) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 8 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4465183) (.fork (leaf 118210990497927) (leaf 66527500738633))) (.fork (leaf 53689057392) (.fork (leaf 455858856691) (leaf 42951385169)))) (.fork (.fork (leaf 66524816023605) (.fork (leaf 53614971) (leaf 1138976170883411369896697168012))) (.fork (.fork (leaf 4555249) (leaf 132504104607917)) (.fork (leaf 4407683) (leaf 16476112489837125755))))) :=
  ⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (missingC h 55 (by decide)) (by decide +kernel)),⟨(incC true 16 32 8 (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel)),⟨(monoC true 5 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) true) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 102814740275227) (.fork (leaf 56695539) (leaf 127008962797667))) (.fork (.fork (leaf 54712833) (leaf 132506252353741)) (.fork (leaf 137997233135739) (leaf 4456871)))) (.fork (.fork (leaf 72019286777859) (.fork (leaf 135805324288227) (leaf 42280214599))) (.fork (.fork (leaf 4440541) (leaf 53385567)) (.fork (leaf 53332555735117) (leaf 141303956250849))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 93, 13] (by decide)) (by decide +kernel)),⟨(monoC true 22 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 138004750229731) (.fork (leaf 124801482776643) (leaf 1188499817268455151218130681952))) (.fork (leaf 931005867666333557035696324664) (.fork (leaf 4456951) (leaf 478275953455)))) (.fork (.fork (leaf 70927023743041) (.fork (leaf 85214097530899) (leaf 16084238292916330507))) (.fork (.fork (leaf 132506789388489) (leaf 55974555)) (.fork (leaf 57809787) (leaf 78624276406403))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 33, 113] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,⟨(monoC true 28 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 88521223397525) (.fork (leaf 47830836387863) (leaf 1109252612881106658073752371264))) (.fork (.fork (leaf 881482221023039860632889884708) (leaf 133605898084451)) (.fork (leaf 451026428647) (leaf 4473337)))) (.fork (.fork (leaf 58384753) (.fork (leaf 841863304062557166928214507588) (leaf 139105067032699))) (.fork (.fork (leaf 124807791796355) (leaf 65427989127267)) (.fork (leaf 50064736314) (leaf 85222151577731))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩,⟨(incC true 13 26 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(endC h 55 true (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 28 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 55237185) (.fork (leaf 53332690001999) (leaf 40266702889))) (.fork (.fork (leaf 52642485) (leaf 35736342749209)) (.fork (leaf 911196409186092210183895384112) (leaf 57072417)))) (.fork (.fork (leaf 66526963769429) (.fork (leaf 1163730740281207899548793618518) (leaf 70926621089889))) (.fork (.fork (leaf 114912455614661) (leaf 56154801)) (.fork (leaf 45099130993) (leaf 35738356146207))))) :=
  ⟨⟨⟨(monoC true 14 5 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 0 1 1 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,⟨(carry (bothC h 55 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 62127843434573) (.fork (leaf 4489633) (leaf 57990033))) (.fork (.fork (leaf 76424849481731) (leaf 4489645)) (.fork (leaf 1257824460501553204927940493436) (leaf 4522453)))) (.fork (.fork (leaf 66528037642341) (.fork (leaf 53286355050) (leaf 55630449))) (.fork (.fork (leaf 5218508) (leaf 66524279136309)) (.fork (leaf 4489713) (leaf 107212249784323))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel)),⟨(carry (missingC h 52 (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩⟩,⟨⟨(carry (dblC h 37 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 46574649350) (.fork (leaf 4538849) (leaf 123709085556937))) (.fork (leaf 70926084087889) (.fork (leaf 4440571) (leaf 121510330671253)))) (.fork (.fork (leaf 4555237) (.fork (leaf 454113813233) (leaf 625))) (.fork (.fork (leaf 767577834835439091427274276902) (leaf 1178586625400023222798062420060)) (.fork (leaf 53221707) (leaf 822053844696854088489839919116))))) :=
  ⟨⟨⟨(carry (missingC h 2 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [40, 48, 56, 64] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 74] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel)),⟨(incC true 15 31 6 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 141304224686305) (.fork (leaf 62126769446957) (leaf 136903762043093))) (.fork (.fork (leaf 16084304263614980227) (leaf 673482905652448238364382052364)) (.fork (leaf 2163392811492445440261135065858036871672676356) (leaf 53331750395921)))) (.fork (.fork (leaf 58219437) (.fork (leaf 140204578889967) (leaf 70927023808609))) (.fork (.fork (leaf 15971647750865510403) (leaf 457335431929)) (.fork (leaf 4571575) (leaf 649))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 30 11 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 139104664461493) (.fork (leaf 40134926082057) (leaf 577))) (.fork (.fork (leaf 141303956119769) (leaf 4563499)) (.fork (leaf 4522395) (leaf 56875785)))) (.fork (.fork (leaf 46734412161093) (.fork (leaf 133606435217507) (leaf 990414902064898750246649167888))) (.fork (.fork (leaf 55040553) (leaf 137996964618331)) (.fork (leaf 1247920940039705221737177874552) (leaf 58384737))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 13 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 138005018534011) (.fork (leaf 97318389293101) (leaf 125908377215173))) (.fork (.fork (leaf 4440501) (leaf 53025075)) (.fork (leaf 53332287234073) (leaf 141304358904033)))) (.fork (.fork (leaf 62125695688749) (.fork (leaf 86322064891931) (leaf 106115557138605))) (.fork (.fork (leaf 46173003905) (leaf 443777786579)) (.fork (leaf 124806046703747) (leaf 58039191))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel)),(monoC true 2 2 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 63 (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 643) (.fork (leaf 66524279119897) (leaf 53762445))) (.fork (leaf 4440525) (.fork (leaf 138005287166179) (leaf 57629541)))) (.fork (.fork (leaf 4465183) (.fork (leaf 4506057) (leaf 120406926254107))) (.fork (.fork (leaf 464584073995) (leaf 47380054034)) (.fork (leaf 125909316690019) (leaf 54843921))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 22 44 7 (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 132506252353737) (.fork (leaf 137997098901595) (leaf 836910939368709853920291733522))) (.fork (.fork (leaf 58384705) (leaf 72020360585219)) (.fork (leaf 1158785629363652716749034913876) (leaf 62129454243913)))) (.fork (.fork (leaf 633) (.fork (leaf 437468783299) (leaf 112713163448397))) (.fork (.fork (leaf 66528305913909) (leaf 1228113899115955198962762645616)) (.fork (leaf 57432909) (leaf 141303419248833))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 31 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [9, 17, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel)),⟨(incC true 4 8 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 99517815234611) (.fork (leaf 89619258433539) (leaf 1129071441495734758279226654792))) (.fork (.fork (leaf 62129856897071) (leaf 16408563441617887363)) (.fork (leaf 132507057823917) (leaf 56515293)))) (.fork (.fork (leaf 1105924) (.fork (leaf 1188490447982663666200514658400) (leaf 54499815))) (.fork (.fork (leaf 931005867666333557036501762104) (leaf 7129)) (.fork (leaf 70926889590881) (leaf 458677773053))))) :=
  ⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩⟩⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel)),(limitC h true)⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 871577492225609516479219892256) (.fork (leaf 657) (leaf 980510172086854270676569718796))) (.fork (.fork (leaf 53975463) (leaf 1030033818471898054197563752480)) (.fork (leaf 473711993635) (leaf 585)))) (.fork (.fork (leaf 138003542139035) (.fork (leaf 109410601984131) (leaf 56924943))) (.fork (.fork (leaf 4489665) (leaf 49259331630)) (.fork (leaf 4456849) (leaf 841863304062557166928214392852))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 9 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel)),(carry (missingC h 22 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588025) (.fork (leaf 4522433) (leaf 39729766433))) (.fork (leaf 138003676356763) (.fork (leaf 466329117457) (leaf 70926889590849)))) (.fork (.fork (leaf 85214231748627) (.fork (leaf 16084282273381965851) (leaf 56007327))) (.fork (.fork (leaf 136902151184565) (leaf 871577492225609516479488327712)) (.fork (leaf 44562194537) (leaf 68723570810925))))) (.fork (.fork (.fork (leaf 56628540203047) (.fork (leaf 57842559) (leaf 72022508068867))) (.fork (.fork (leaf 130303738880045) (leaf 141304224768221)) (.fork (leaf 62129454243881) (leaf 52615184480)))) (.fork (.fork (leaf 55597677) (.fork (leaf 42548682827) (leaf 53418339))) (.fork (.fork (leaf 68727329300533) (leaf 1228109365533442170262822191216)) (.fork (leaf 107211444477955) (leaf 1129071441495734758279360872520)))))) (.fork (.fork (.fork (.fork (leaf 69826572574799) (.fork (leaf 16404059292234702979) (leaf 139104396091565))) (.fork (leaf 86322065858587) (.fork (leaf 9328181252) (leaf 792339658304644127970357018656)))) (.fork (.fork (leaf 1188499817268455153417691201632) (.fork (leaf 54516201) (leaf 931005867666333557036501762136))) (.fork (.fork (leaf 138005018271867) (leaf 130303738617901)) (.fork (leaf 125908377247941) (leaf 65427854876711))))) (.fork (.fork (.fork (leaf 51004375112) (.fork (leaf 1198399711211152762293703704676) (leaf 1000319630567095617528907464724))) (.fork (.fork (leaf 41233498071043) (leaf 41206341687)) (.fork (leaf 434381398715) (leaf 114912724033677)))) (.fork (.fork (leaf 66526963769369) (.fork (leaf 141304358904001) (leaf 59930162339885))) (.fork (.fork (leaf 141303956250857) (leaf 56318661)) (.fork (leaf 103915996946589) (leaf 689))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113811198713999) (.fork (leaf 124806583574659) (leaf 475457037097))) (.fork (leaf 54225993848) (.fork (leaf 55794309) (leaf 43219853397)))) (.fork (.fork (leaf 440421933773) (.fork (leaf 4489677) (leaf 66528440279127))) (.fork (.fork (leaf 472101184289) (leaf 1074605100974805312646807699506)) (.fork (leaf 38118957065) (leaf 4473219))))) (.fork (.fork (.fork (leaf 4538825) (.fork (leaf 120409073868827) (leaf 56728311))) (.fork (.fork (leaf 125909316427875) (leaf 54860307)) (.fork (leaf 95119231787051) (leaf 123709085524113)))) (.fork (.fork (leaf 1247920940039696207939779362936) (.fork (leaf 58384713) (leaf 4440491))) (.fork (.fork (leaf 139105066770555) (leaf 130307766132963)) (.fork (leaf 452503003883) (leaf 601)))))) (.fork (.fork (.fork (.fork (leaf 52828443) (.fork (leaf 53328528793625) (leaf 911196409186092210184163819568))) (.fork (.fork (leaf 467537224469) (leaf 70926621089857)) (.fork (leaf 85218258280467) (leaf 673)))) (.fork (.fork (leaf 69823350956079) (.fork (leaf 54139323) (leaf 1143928535577249675705230409806))) (.fork (.fork (leaf 89618989211651) (leaf 4506029)) (.fork (leaf 4538837) (leaf 113812943986823))))) (.fork (.fork (.fork (leaf 62129454227529) (.fork (leaf 455724622579) (leaf 25840603766799))) (.fork (.fork (leaf 42817151055) (leaf 35737953542185)) (.fork (leaf 53598585) (leaf 1138971334737397541162416439372)))) (.fork (.fork (leaf 4506097) (.fork (leaf 470893077275) (leaf 67626072629275))) (.fork (.fork (leaf 107213323526147) (leaf 102815008776219)) (.fork (leaf 141304358510783) (leaf 4563499)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 54696447) (.fork (leaf 132505178579145) (leaf 58384681))) (.fork (leaf 119311307448517) (.fork (leaf 51809779796) (leaf 56630687899719)))) (.fork (.fork (leaf 55450203) (.fork (leaf 42145980485) (leaf 435992208065))) (.fork (.fork (leaf 53330676293657) (leaf 822053845287203943693542834244)) (.fork (leaf 57285435) (leaf 141304224686273))))) (.fork (.fork (.fork (leaf 119310502109321) (.fork (leaf 16079800114231795843) (leaf 56367819))) (.fork (.fork (leaf 106115691307167) (leaf 124801751244899)) (.fork (leaf 141302345441441) (leaf 54352341)))) (.fork (.fork (leaf 1242968575382764907675556429942) (.fork (leaf 476933612333) (leaf 140204578889951))) (.fork (.fork (leaf 96214717030447) (leaf 70927023808577)) (.fork (leaf 15976165094388424707) (leaf 106115288719541)))))) (.fork (.fork (.fork (.fork (leaf 43756789853) (.fork (leaf 94018647187587) (leaf 123708011454609))) (.fork (leaf 38790127635) (.fork (leaf 4571523) (leaf 48453926946)))) (.fork (.fork (leaf 55530505183301) (.fork (leaf 129207851573347) (leaf 990414902064831194602836918288))) (.fork (.fork (leaf 58384741) (leaf 139105067229307)) (.fork (leaf 4571585) (leaf 49796268086))))) (.fork (.fork (.fork (leaf 4506083) (.fork (leaf 55220799) (leaf 134702591025205))) (.fork (.fork (leaf 40132468775) (leaf 138003407790235)) (.fork (leaf 112706183635021) (leaf 70926889525313)))) (.fork (.fork (leaf 871577491081897872010833952800) (.fork (leaf 44964896879) (leaf 4489613))) (.fork (.fork (leaf 4440533) (leaf 66527500754985)) (.fork (leaf 135805190037703) (leaf 55614063))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53565813) (.fork (leaf 1138976170883397857448144502860) (leaf 4424177))) (.fork (leaf 57465681) (.fork (leaf 132503030849709) (leaf 107211712913411)))) (.fork (.fork (leaf 1129066605497276867736515969096) (.fork (leaf 16480603444543774819) (leaf 130307497500845))) (.fork (.fork (leaf 120407060602907) (leaf 56548065)) (.fork (leaf 7194383321030331514884) (leaf 792339658304644129070137147440))))) (.fork (.fork (.fork (leaf 4489697) (.fork (leaf 54663675) (leaf 732911281978543932467369525284))) (.fork (.fork (leaf 123709085573265) (leaf 1252872095844639916863203786938)) (.fork (leaf 51407077454) (leaf 47834058006599)))) (.fork (.fork (leaf 4473317) (.fork (leaf 42334217707533) (leaf 53205321))) (.fork (.fork (leaf 121510062301325) (leaf 1064685864255900868649226977326)) (.fork (leaf 141304224751841) (leaf 62125695672361)))))) (.fork (.fork (.fork (.fork (leaf 106115691372719) (.fork (leaf 124802288099427) (leaf 42686259806))) (.fork (.fork (leaf 70927023349823) (leaf 4489679)) (.fork (leaf 58203051) (leaf 96214716899367)))) (.fork (.fork (leaf 457201197817) (.fork (leaf 647) (leaf 53795217))) (.fork (.fork (leaf 55528894341157) (leaf 4587981)) (.fork (leaf 136905641205941) (leaf 57662313))))) (.fork (.fork (.fork (leaf 4473267) (.fork (leaf 4530727) (leaf 140203907735727))) (.fork (.fork (leaf 464852542219) (leaf 99515801968661)) (.fork (leaf 141300197695649) (leaf 64328477483107)))) (.fork (.fork (leaf 48051224604) (.fork (leaf 990414902064898750246514917392) (leaf 137997233119323))) (.fork (.fork (leaf 58384725) (leaf 140204578660475)) (.fork (leaf 95115071037453) (leaf 117111747322053))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 61029808365639) (.fork (leaf 50601672770) (leaf 1079557465668652625655670014100))) (.fork (leaf 4972718) (.fork (leaf 53330676293663) (leaf 911196409186092210184164016208)))) (.fork (.fork (leaf 57105189) (.fork (leaf 66526426865689) (leaf 141304358969569))) (.fork (.fork (leaf 35737416622125) (leaf 4407767)) (.fork (leaf 68727060930605) (leaf 15940171481205268579))))) (.fork (.fork (.fork (leaf 56187573) (.fork (leaf 138001260109979) (leaf 45636067449))) (.fork (.fork (leaf 69823216672815) (leaf 443643552467)) (.fork (leaf 1143928535577249675705230868558) (leaf 58022805)))) (.fork (.fork (leaf 4489725) (.fork (leaf 127007083520135) (leaf 66527500738601))) (.fork (.fork (leaf 53823291506) (leaf 641)) (.fork (leaf 31339638497305) (leaf 69827109511271)))))) (.fork (.fork (.fork (.fork (leaf 4588017) (.fork (leaf 57613155) (leaf 132503030833297))) (.fork (leaf 4432411) (.fork (leaf 4456905) (leaf 120406926319643)))) (.fork (.fork (leaf 464449839883) (.fork (leaf 129207986053219) (leaf 448207512287))) (.fork (.fork (leaf 123709085556881) (leaf 137997098901619)) (.fork (leaf 72020360519683) (leaf 1158785629363652716749034520660))))) (.fork (.fork (.fork (leaf 4424133) (.fork (leaf 52212482138) (leaf 95117218521101))) (.fork (.fork (leaf 631) (leaf 121509793800269)) (.fork (leaf 68727597867061) (leaf 1228113899115946189564484649072)))) (.fork (.fork (leaf 141303956250817) (.fork (leaf 69826572574823) (leaf 16516663028424859803))) (.fork (.fork (leaf 138004481728715) (leaf 124801482776611)) (.fork (leaf 1188499817268455153417153937504) (leaf 132505178595533))))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867408065628105368862776) (.fork (leaf 58399683) (leaf 140204578824383))) (.fork (leaf 70927023611969) (.fork (leaf 85214097530891) (leaf 16079734143533146123)))) (.fork (.fork (leaf 136901614297269) (.fork (leaf 112711552868493) (leaf 53959077))) (.fork (.fork (leaf 56628540153895) (leaf 473577759523)) (.fork (leaf 83022322917507) (leaf 4538827))))) (.fork (.fork (.fork (leaf 1223161534422098876556561989742) (.fork (leaf 56908557) (leaf 4424129))) (.fork (.fork (leaf 123709085196433) (leaf 55073325)) (.fork (leaf 4497955) (leaf 58384761)))) (.fork (.fork (leaf 140204713140347) (.fork (leaf 4555201) (leaf 4506001))) (.fork (.fork (leaf 101716973494325) (leaf 593)) (.fork (leaf 138003407855771) (leaf 1223161534459014884902752075886)))))) (.fork (.fork (.fork (.fork (leaf 4432411) (.fork (leaf 70926889525345) (leaf 85214231748619))) (.fork (.fork (leaf 16079778123998781467) (leaf 458812007165)) (.fork (leaf 871577492225609516479488393248) (leaf 665)))) (.fork (.fork (leaf 35738356211759) (.fork (leaf 141302345244833) (leaf 473846227747))) (.fork (.fork (leaf 72022508199939) (leaf 1059748007188411278803332268172)) (.fork (leaf 69827243729007) (leaf 66527500755017))))) (.fork (.fork (.fork (leaf 52883652708) (.fork (leaf 455456154355) (leaf 635))) (.fork (.fork (leaf 35737953558581) (leaf 437603017411)) (.fork (leaf 68727329169461) (leaf 1228113899115955198964373258352)))) (.fork (.fork (leaf 57449295) (.fork (leaf 106114751783085) (leaf 123709622493385))) (.fork (.fork (leaf 69826572574767) (leaf 132507057627309)) (.fork (leaf 86322065793051) (leaf 56531679)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 80814775779332) (.fork (leaf 792339658304644129070137081888) (leaf 4424161))) (.fork (leaf 54532587) (.fork (leaf 114912858284177) (leaf 138004481663099)))) (.fork (.fork (leaf 940910596906454227163330347068) (.fork (leaf 4424165) (leaf 55401045))) (.fork (.fork (leaf 615) (leaf 434515632827)) (.fork (leaf 35737416605737) (leaf 68726792233005))))) (.fork (.fork (.fork (leaf 16516627844052246619) (.fork (leaf 139100905971885) (leaf 124801482793059))) (.fork (.fork (leaf 5014110) (leaf 54303183)) (.fork (leaf 4407759) (leaf 53331750395977)))) (.fork (.fork (leaf 58186665) (.fork (leaf 54494462076) (leaf 645))) (.fork (.fork (leaf 53778831) (leaf 29140078370853)) (.fork (leaf 4506061) (leaf 138005018599603)))))) (.fork (.fork (.fork (.fork (leaf 57645927) (.fork (leaf 68725718556749) (leaf 569))) (.fork (.fork (leaf 4587977) (leaf 132507192058031)) (.fork (leaf 1015176725534081272640691126410) (leaf 464718308107)))) (.fork (.fork (leaf 129208120270947) (.fork (leaf 54876693) (leaf 132505178546321))) (.fork (.fork (leaf 137997233119347) (leaf 1247920940039705215139034103928)) (.fork (leaf 58384717) (leaf 140204578857083))))) (.fork (.fork (.fork (leaf 124808194449539) (.fork (leaf 134705812644067) (leaf 98416693764227))) (.fork (.fork (leaf 55253571) (leaf 139103322218701)) (.fork (leaf 52822711) (leaf 911196408632676376074215096368)))) (.fork (.fork (leaf 57088803) (.fork (leaf 66526426865737) (leaf 16408510665058967587))) (.fork (.fork (leaf 56171187) (leaf 138001394393243)) (.fork (leaf 45501833335) (leaf 443509318355))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53331750412361) (.fork (leaf 58006419) (leaf 4555181))) (.fork (leaf 4440573) (.fork (leaf 1084509830362490931464203714614) (leaf 639)))) (.fork (.fork (leaf 35737953542169) (.fork (leaf 1138976170883411369896697167948) (leaf 4530727))) (.fork (.fork (leaf 106114751766673) (leaf 53332555767885)) (.fork (leaf 136904298930377) (leaf 955748349207967563039883952259))))) (.fork (.fork (.fork (leaf 16480616639220310139) (.fork (leaf 4292939) (leaf 120407194820635))) (.fork (.fork (leaf 45631544647683) (leaf 46843117578)) (.fork (leaf 4588001) (leaf 448073278175)))) (.fork (.fork (leaf 114912724066449) (.fork (leaf 4522491) (leaf 51944013910))) (.fork (.fork (leaf 454248047345) (leaf 629)) (.fork (leaf 436126442177) (leaf 4456879)))))) (.fork (.fork (.fork (.fork (leaf 123709622509769) (.fork (leaf 138004616012003) (leaf 461765157637))) (.fork (.fork (leaf 140200686117039) (leaf 124802288115811)) (.fork (leaf 931005867666333555936184696888) (leaf 62128917192777)))) (.fork (.fork (leaf 4407799) (.fork (leaf 58383297) (leaf 105015105904687))) (.fork (.fork (leaf 140204578889919) (leaf 70927023743073)) (.fork (leaf 85214231765019) (leaf 15971660945005240323))))) (.fork (.fork (.fork (leaf 136905372803301) (.fork (leaf 55958169) (leaf 653))) (.fork (.fork (leaf 111610833232003) (leaf 53942691)) (.fork (leaf 56628003282983) (leaf 134705544077493)))) (.fork (.fork (leaf 579) (.fork (leaf 99513654485013) (leaf 4596271))) (.fork (.fork (leaf 52231030431771) (leaf 56892171)) (.fork (leaf 1109271653573455062324326301760) (leaf 129207851311203)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55056939) (.fork (leaf 137996964552795) (leaf 4456953))) (.fork (leaf 1054795642494563965795006758954) (.fork (leaf 841863303177095435342177665044) (leaf 139105067163771)))) (.fork (.fork (leaf 95115071070253) (.fork (leaf 4596271) (leaf 61029942616163))) (.fork (.fork (leaf 4555235) (leaf 4571537)) (.fork (leaf 452368769771) (leaf 599))))) (.fork (.fork (.fork (leaf 911196409186092209084383756336) (.fork (leaf 4456943) (leaf 70926889394241))) (.fork (.fork (leaf 85218258313243) (leaf 56138415)) (.fork (leaf 671) (leaf 54122937)))) (.fork (.fork (leaf 53331750412365) (.fork (leaf 473980461859) (leaf 4440493))) (.fork (.fork (leaf 846815668756404478836625424406) (leaf 4473301)) (.fork (leaf 57731273269289) (leaf 455590388467)))))) (.fork (.fork (.fork (.fork (leaf 1084509830362490931463398277174) (.fork (leaf 5218380) (leaf 53582199))) (.fork (leaf 1138976170883411369896696709196) (.fork (leaf 4456945) (leaf 470758843163)))) (.fork (.fork (leaf 1267728283084220674327277207680) (.fork (leaf 136903762026697) (leaf 89620063739907))) (.fork (.fork (leaf 1129071441495734758279361364040) (leaf 16476099295160590435)) (.fork (leaf 139104127393965) (leaf 463241732871))))) (.fork (.fork (.fork (leaf 125909315919971) (.fork (leaf 46440415236) (leaf 792339655980340863884071403552))) (.fork (.fork (leaf 4522465) (leaf 54680061)) (.fork (leaf 132505178595473) (leaf 4301323)))) (.fork (.fork (leaf 4407803) (.fork (leaf 1119161876109595754168954421316) (leaf 56630151028807))) (.fork (.fork (leaf 4506085) (leaf 4522389)) (.fork (leaf 55433817) (leaf 41877512257))))))) (.fork (.fork (.fork (.fork (.fork (leaf 110510650499207) (.fork (leaf 57269049) (leaf 141304224751809))) (.fork (leaf 812149115899509319876720771140) (.fork (leaf 56351433) (leaf 54335955)))) (.fork (.fork (leaf 62128917192781) (.fork (leaf 476799378221) (leaf 70927023808625))) (.fork (.fork (leaf 15976151900248694787) (leaf 136904835915977)) (.fork (leaf 55827081) (leaf 43488321625))))) (.fork (.fork (.fork (leaf 85221614641283) (.fork (leaf 440690401997) (leaf 136905641074869))) (.fork (.fork (leaf 472369652513) (leaf 38655893521)) (.fork (leaf 4538755) (leaf 132507191861423)))) (.fork (.fork (leaf 1109271653573446052925511303232) (.fork (leaf 54431396159491) (leaf 990414902064898750246649135120))) (.fork (.fork (leaf 55024167) (leaf 4276563)) (.fork (leaf 1247920940039705221737177612408) (leaf 58384727)))))) (.fork (.fork (.fork (.fork (leaf 140204578398331) (.fork (leaf 125907840344261) (leaf 61029808365607))) (.fork (.fork (leaf 452771472107) (leaf 69825498701855)) (.fork (leaf 139103053717709) (leaf 121510062301381)))) (.fork (.fork (leaf 467805692693) (.fork (leaf 66526963769417) (leaf 141304358969537))) (.fork (.fork (leaf 26941189365777) (leaf 62129722466349)) (.fork (leaf 15935667331822084195) (leaf 460288582399))))) (.fork (.fork (.fork (leaf 138001260044443) (.fork (leaf 681) (leaf 62128917192783))) (.fork (.fork (leaf 124805778268291) (leaf 475322802985)) (.fork (leaf 4522493) (leaf 57731139051561)))) (.fork (.fork (leaf 55777923) (.fork (leaf 43085619283) (leaf 66524279119913))) (.fork (.fork (leaf 4424141) (leaf 68725987057741)) (.fork (leaf 4555265) (leaf 99513654485043)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440451) (.fork (leaf 4473289) (leaf 102814740209691))) (.fork (leaf 56711925) (.fork (leaf 46732801155093) (leaf 47245819920)))) (.fork (.fork (leaf 133606032564323) (.fork (leaf 132505178579089) (leaf 137997098901611))) (.fork (.fork (leaf 58384695) (leaf 72022508003331)) (.fork (leaf 141304224768245) (leaf 1158778375661147563935220793428))))) (.fork (.fork (.fork (leaf 4440517) (.fork (leaf 66528037642343) (leaf 42414448713))) (.fork (.fork (leaf 53401953) (leaf 66528306044981)) (.fork (leaf 1228113899115955196763739390064) (leaf 141303956119745)))) (.fork (.fork (leaf 136903762043081) (.fork (leaf 62129856897103) (leaf 16512158879041675419))) (.fork (.fork (leaf 138004481728683) (leaf 56498907)) (.fork (leaf 124802288148579) (leaf 133)))))) (.fork (.fork (.fork (.fork (leaf 1188499817268455153417690808416) (.fork (leaf 131405532487823) (leaf 54483429))) (.fork (leaf 114912858316945) (.fork (leaf 931005867666333557036501631032) (leaf 478410187567)))) (.fork (.fork (leaf 131403384971311) (.fork (leaf 66526963769431) (leaf 70926889590897))) (.fork (.fork (leaf 136904835899593) (leaf 55990941)) (.fork (leaf 44025258081) (leaf 35738221977645))))) (.fork (.fork (.fork (leaf 1030033819615609698666218192928) (.fork (leaf 57826173) (leaf 134702322573365))) (.fork (.fork (leaf 39192829977) (leaf 134702322065461)) (.fork (leaf 91818415939715) (leaf 466194883345)))) (.fork (.fork (leaf 4456897) (.fork (leaf 1193447346517305449837751713954) (leaf 451160662759))) (.fork (.fork (leaf 139105066262651) (leaf 4522489)) (.fork (leaf 58384765) (leaf 437737251523))))))) (.fork (.fork (.fork (.fork (.fork (leaf 64328208916533) (.fork (leaf 1228113899115955198964373520496) (leaf 470624609051))) (.fork (leaf 97318524526737) (.fork (leaf 136904298930389) (leaf 62129856700463)))) (.fork (.fork (leaf 817101480593356630685620125706) (.fork (leaf 139104127590573) (leaf 102814874558491))) (.fork (.fork (leaf 734096635537178628) (leaf 792339658304644129070137147424)) (.fork (leaf 4456929) (leaf 1044890913106860332580175134758))))) (.fork (.fork (.fork (leaf 58384657) (.fork (leaf 138004481400955) (leaf 1119166712108022117865006071876))) (.fork (.fork (leaf 51272843340) (leaf 4440549)) (.fork (leaf 4440469) (leaf 55417431)))) (.fork (.fork (leaf 4555189) (.fork (leaf 84122371432583) (leaf 57252663))) (.fork (.fork (leaf 1064700371882249584611865968686) (leaf 141304224751857)) (.fork (leaf 120406925860891) (leaf 119311039013061)))))) (.fork (.fork (.fork (.fork (leaf 16512123694669062235) (.fork (leaf 56335047) (leaf 124801751228515))) (.fork (.fork (leaf 5014111) (leaf 54319569)) (.fork (leaf 4456911) (leaf 62127843418185)))) (.fork (.fork (leaf 1242968575345848894931856703606) (.fork (leaf 125906229502117) (leaf 476665144109))) (.fork (.fork (leaf 54628696190) (leaf 132506789404873)) (.fork (leaf 55810695) (leaf 43354087511))))) (.fork (.fork (.fork (leaf 440556167885) (.fork (leaf 4538829) (leaf 139104933028021))) (.fork (.fork (leaf 123708011454621) (leaf 472235418401)) (.fork (leaf 22541666230281) (leaf 4440499)))) (.fork (.fork (leaf 99513654517813) (.fork (leaf 4505987) (leaf 1134023806189564056888371396682))) (.fork (.fork (leaf 133606166782051) (leaf 54893079)) (.fork (leaf 132506252353681) (leaf 137997233119339))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1247918824308831417896466317432) (.fork (leaf 140204578791547) (leaf 50467438656))) (.fork (leaf 128108474425541) (.fork (leaf 452637237995) (leaf 134702322327605)))) (.fork (.fork (leaf 69825498701903) (.fork (leaf 4972590) (leaf 432904823479))) (.fork (.fork (leaf 53328528793617) (leaf 911196409186092210184164016176)) (.fork (leaf 467671458581) (leaf 131404458745903))))) (.fork (.fork (.fork (leaf 141304358969585) (.fork (leaf 26941189365801) (leaf 136905775325399))) (.fork (.fork (leaf 85218258280459) (leaf 62129722662957)) (.fork (leaf 16404006515675783203) (leaf 460154348287)))) (.fork (.fork (leaf 138001528610971) (.fork (leaf 679) (leaf 96216999387271))) (.fork (.fork (leaf 54155709) (leaf 1143923699357457876775989264462)) (.fork (leaf 62127843434569) (leaf 4571553)))))) (.fork (.fork (.fork (.fork (leaf 4465183) (.fork (leaf 118210990497927) (leaf 66527500738633))) (.fork (leaf 53689057392) (.fork (leaf 455858856691) (leaf 42951385169)))) (.fork (.fork (leaf 66524816023605) (.fork (leaf 53614971) (leaf 1138976170883411369896697168012))) (.fork (.fork (leaf 4555249) (leaf 132504104607917)) (.fork (leaf 4407683) (leaf 16476112489837125755))))) (.fork (.fork (.fork (leaf 102814740275227) (.fork (leaf 56695539) (leaf 127008962797667))) (.fork (.fork (leaf 54712833) (leaf 132506252353741)) (.fork (leaf 137997233135739) (leaf 4456871)))) (.fork (.fork (leaf 72019286777859) (.fork (leaf 135805324288227) (leaf 42280214599))) (.fork (.fork (leaf 4440541) (leaf 53385567)) (.fork (leaf 53332555735117) (leaf 141303956250849))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138004750229731) (.fork (leaf 124801482776643) (leaf 1188499817268455151218130681952))) (.fork (leaf 931005867666333557035696324664) (.fork (leaf 4456951) (leaf 478275953455)))) (.fork (.fork (leaf 70927023743041) (.fork (leaf 85214097530899) (leaf 16084238292916330507))) (.fork (.fork (leaf 132506789388489) (leaf 55974555)) (.fork (leaf 57809787) (leaf 78624276406403))))) (.fork (.fork (.fork (leaf 88521223397525) (.fork (leaf 47830836387863) (leaf 1109252612881106658073752371264))) (.fork (.fork (leaf 881482221023039860632889884708) (leaf 133605898084451)) (.fork (leaf 451026428647) (leaf 4473337)))) (.fork (.fork (leaf 58384753) (.fork (leaf 841863304062557166928214507588) (leaf 139105067032699))) (.fork (.fork (leaf 124807791796355) (leaf 65427989127267)) (.fork (leaf 50064736314) (leaf 85222151577731)))))) (.fork (.fork (.fork (.fork (leaf 55237185) (.fork (leaf 53332690001999) (leaf 40266702889))) (.fork (.fork (leaf 52642485) (leaf 35736342749209)) (.fork (leaf 911196409186092210183895384112) (leaf 57072417)))) (.fork (.fork (leaf 66526963769429) (.fork (leaf 1163730740281207899548793618518) (leaf 70926621089889))) (.fork (.fork (leaf 114912455614661) (leaf 56154801)) (.fork (leaf 45099130993) (leaf 35738356146207))))) (.fork (.fork (.fork (leaf 62127843434573) (.fork (leaf 4489633) (leaf 57990033))) (.fork (.fork (leaf 76424849481731) (leaf 4489645)) (.fork (leaf 1257824460501553204927940493436) (leaf 4522453)))) (.fork (.fork (leaf 66528037642341) (.fork (leaf 53286355050) (leaf 55630449))) (.fork (.fork (leaf 5218508) (leaf 66524279136309)) (.fork (leaf 4489713) (leaf 107212249784323)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46574649350) (.fork (leaf 4538849) (leaf 123709085556937))) (.fork (leaf 70926084087889) (.fork (leaf 4440571) (leaf 121510330671253)))) (.fork (.fork (leaf 4555237) (.fork (leaf 454113813233) (leaf 625))) (.fork (.fork (leaf 767577834835439091427274276902) (leaf 1178586625400023222798062420060)) (.fork (leaf 53221707) (leaf 822053844696854088489839919116))))) (.fork (.fork (.fork (leaf 141304224686305) (.fork (leaf 62126769446957) (leaf 136903762043093))) (.fork (.fork (leaf 16084304263614980227) (leaf 673482905652448238364382052364)) (.fork (leaf 2163392811492445440261135065858036871672676356) (leaf 53331750395921)))) (.fork (.fork (leaf 58219437) (.fork (leaf 140204578889967) (leaf 70927023808609))) (.fork (.fork (leaf 15971647750865510403) (leaf 457335431929)) (.fork (leaf 4571575) (leaf 649)))))) (.fork (.fork (.fork (.fork (leaf 139104664461493) (.fork (leaf 40134926082057) (leaf 577))) (.fork (.fork (leaf 141303956119769) (leaf 4563499)) (.fork (leaf 4522395) (leaf 56875785)))) (.fork (.fork (leaf 46734412161093) (.fork (leaf 133606435217507) (leaf 990414902064898750246649167888))) (.fork (.fork (leaf 55040553) (leaf 137996964618331)) (.fork (leaf 1247920940039705221737177874552) (leaf 58384737))))) (.fork (.fork (.fork (leaf 138005018534011) (.fork (leaf 97318389293101) (leaf 125908377215173))) (.fork (.fork (leaf 4440501) (leaf 53025075)) (.fork (leaf 53332287234073) (leaf 141304358904033)))) (.fork (.fork (leaf 62125695688749) (.fork (leaf 86322064891931) (leaf 106115557138605))) (.fork (.fork (leaf 46173003905) (leaf 443777786579)) (.fork (leaf 124806046703747) (leaf 58039191))))))) (.fork (.fork (.fork (.fork (.fork (leaf 643) (.fork (leaf 66524279119897) (leaf 53762445))) (.fork (leaf 4440525) (.fork (leaf 138005287166179) (leaf 57629541)))) (.fork (.fork (leaf 4465183) (.fork (leaf 4506057) (leaf 120406926254107))) (.fork (.fork (leaf 464584073995) (leaf 47380054034)) (.fork (leaf 125909316690019) (leaf 54843921))))) (.fork (.fork (.fork (leaf 132506252353737) (.fork (leaf 137997098901595) (leaf 836910939368709853920291733522))) (.fork (.fork (leaf 58384705) (leaf 72020360585219)) (.fork (leaf 1158785629363652716749034913876) (leaf 62129454243913)))) (.fork (.fork (leaf 633) (.fork (leaf 437468783299) (leaf 112713163448397))) (.fork (.fork (leaf 66528305913909) (leaf 1228113899115955198962762645616)) (.fork (leaf 57432909) (leaf 141303419248833)))))) (.fork (.fork (.fork (.fork (leaf 99517815234611) (.fork (leaf 89619258433539) (leaf 1129071441495734758279226654792))) (.fork (.fork (leaf 62129856897071) (leaf 16408563441617887363)) (.fork (leaf 132507057823917) (leaf 56515293)))) (.fork (.fork (leaf 1105924) (.fork (leaf 1188490447982663666200514658400) (leaf 54499815))) (.fork (.fork (leaf 931005867666333557036501762104) (leaf 7129)) (.fork (leaf 70926889590881) (leaf 458677773053))))) (.fork (.fork (.fork (leaf 871577492225609516479219892256) (.fork (leaf 657) (leaf 980510172086854270676569718796))) (.fork (.fork (leaf 53975463) (leaf 1030033818471898054197563752480)) (.fork (leaf 473711993635) (leaf 585)))) (.fork (.fork (leaf 138003542139035) (.fork (leaf 109410601984131) (leaf 56924943))) (.fork (.fork (leaf 4489665) (leaf 49259331630)) (.fork (leaf 4456849) (leaf 841863304062557166928214392852)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h ori sub fit,bLLLLLR h ori sub fit⟩,⟨bLLLLRL h ori sub fit,bLLLLRR h ori sub fit⟩⟩,⟨⟨bLLLRLL h ori sub fit,bLLLRLR h ori sub fit⟩,⟨bLLLRRL h ori sub fit,bLLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h ori sub fit,bLLRLLR h ori sub fit⟩,⟨bLLRLRL h ori sub fit,bLLRLRR h ori sub fit⟩⟩,⟨⟨bLLRRLL h ori sub fit,bLLRRLR h ori sub fit⟩,⟨bLLRRRL h ori sub fit,bLLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h ori sub fit,bLRLLLR h ori sub fit⟩,⟨bLRLLRL h ori sub fit,bLRLLRR h ori sub fit⟩⟩,⟨⟨bLRLRLL h ori sub fit,bLRLRLR h ori sub fit⟩,⟨bLRLRRL h ori sub fit,bLRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h ori sub fit,bLRRLLR h ori sub fit⟩,⟨bLRRLRL h ori sub fit,bLRRLRR h ori sub fit⟩⟩,⟨⟨bLRRRLL h ori sub fit,bLRRRLR h ori sub fit⟩,⟨bLRRRRL h ori sub fit,bLRRRRR h ori sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h ori sub fit,bRLLLLR h ori sub fit⟩,⟨bRLLLRL h ori sub fit,bRLLLRR h ori sub fit⟩⟩,⟨⟨bRLLRLL h ori sub fit,bRLLRLR h ori sub fit⟩,⟨bRLLRRL h ori sub fit,bRLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h ori sub fit,bRLRLLR h ori sub fit⟩,⟨bRLRLRL h ori sub fit,bRLRLRR h ori sub fit⟩⟩,⟨⟨bRLRRLL h ori sub fit,bRLRRLR h ori sub fit⟩,⟨bRLRRRL h ori sub fit,bRLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h ori sub fit,bRRLLLR h ori sub fit⟩,⟨bRRLLRL h ori sub fit,bRRLLRR h ori sub fit⟩⟩,⟨⟨bRRLRLL h ori sub fit,bRRLRLR h ori sub fit⟩,⟨bRRLRRL h ori sub fit,bRRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h ori sub fit,bRRRLLR h ori sub fit⟩,⟨bRRRLRL h ori sub fit,bRRRLRR h ori sub fit⟩⟩,⟨⟨bRRRRLL h ori sub fit,bRRRRLR h ori sub fit⟩,⟨bRRRRRL h ori sub fit,bRRRRRR h ori sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [185757470720,984185451792022408108281879,120139825651606370488345,116625237942229667877,7965368879938465386237628457,8151543455005983469279744059,58576896377507881688371705185144894,14183886583664705,116589481824094392414,3961659608259595000986059673696,116985798591302996065,14383355602767970,127596536630518583401,197074241991951698435870827,116292382422731106390124,8451416384296620163979120751,8451416384296690532723298417,559878120757257931113495510918467729,65212629745312468013105264332951,8212023098997335974059544746,8151540208379026496398659755,3822993396831870252159535780012,4001278522268382470115626193070,4476666848432088471460022194351,4476647504438383016675815592112,36775956657,38923702450,39460638899,41071448244,43219194037,44830003382,45366939831,49125494968,51810177209,52884050106,53420986555,53957923004,54494859453,55568732350,56105668799,56642605248,57179541697,57716478146,58253414595,59327287492,60401160389,62548906182,64159715527,64696651976,66307461321,66844397770,68992143563,170744811724,8653571245969781760964746436682851122103324877,118212059720505757902,1901354979536,1907260625105,127989809984170758355,15624128417435870,15575371702440159,1038482444534174224814306,8451416384314775299976958206,303476245283290184458277123,7824191961460051535909196036,14334971185565957,294730552366121048342530686474614192995597127953,1761687081234,120540664084,146312696085,125911208214,170726461719,150605435160,145238757659,133428187421,146312433950,162678575391,54766539040,7962947747192720407858614565,64115557365764052092416054890791,129132171561,118260847290719539500,117432083801528930624,36707420012992341563356679937088109001412957,1344012992422486294958008871585589908982561201649193321,244597424051107799771622916636940865899,252573684006177816238196290913606439276,8153984033592630577723019631,8560440773122258826367439220,148461097336,146850484601,91719977986751634469926901208583196203020626432384,1840079802754,1526123750101381,8119168679053006666203271565,3644632100508856551023087980942,328339924373105307060460657119346495887,15324652449206678,1797660381593,1803565961626,15320253865824667,1031704150026294503215518,1798198038947,311057201673539447808240220712296157610,148997968299,126769088193474859437,1846523040175,1852427899313,121503641340619854258,1834710438323,15478992077164985,1028742545615871454319036,1025495918658898573234621,1022249291701925692150206,15223485031092671,1786386158016,14682447462109634,145239019971,337644682622688423273093138116352283077,121467801659600867782,15474204284391879,15421421283807688,148459786702,123125328636371276239,15131114779873747,69235813989854400959545846600149,126764729727234609622,38682501290526603175637321275183071092642268,4721985020816235739213540194724495856096,32129357318943664109058115315831265,88066000847858773580431274631656733483131696583138,3268289863133344097525284803043,730416145139295392617681729139864373028979547398476260,70581075010332554258768285503976,1051739546661867618931180,567179788214572678761046820105851380,147386044917,1051739511868956834992631,123954087878666981880,133428318713,15175076990783994,8589240431544446772263064063]
def s1 := Replay.carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 1765631981097578564351504686159722964207442640275992303385928472546661789284532169087282428167660733163561548564260785170130751728819123386684296973037688979766761220455273984405673594478180379972123261359490478731227004855373426489905055057828772344205859651340586326254019814342490218510890214535384087634168843405209981662343536954144951324853099444054535540383000017388044721009042282129338027703235846044488365797477021046010799045473609237084928125210056925865368520160453921766663000258451911291622633060933881667508951985411653300549887521059212555691625126264736181974602727635570958195070882314103375898945988459256196150096910691807273451605304888908943887815926258626455772994222696934103639666789509196988450069675175601062204625964255052258472091467033941989449679853870658356966330639788737347008989400192410278683963209744227686033886588750744369465882946930294095435497036568393697084750856795179820882533827938750268977412346519720903885409326159583482340075777577140094819598223354506237741964345448965425097247096116990477115510922321258632915113421609210101761912489637229122202420832797967995044210038605757556514625135469847506436201444243907784439258960660930702216923330177578364249612473212331110203475848970563163555278272688296269954399018444417358917007139942134965323728099142827008685411320523387459115190673363980774276300797674238631227232182111273365175447126260100231437297749326455746620115215278744612558282910609739283770159923921493206257957037595391638909827157426062827062144057989017522832532939955112541602729317971348852817729497186656674276744310714043802495053654152383981453012192519734362141150314141529764696944818878007178598936615371961224195757040756355423222210525019477480306621460527476700329155980277377684062027136048885153767487018643661785903493994395977989350708138286948330713868683250565344520521853339157136295088140773395730129002085000564310304097508573020690414711520648171283893202788764906429447327993824480454553794817518898597473185470486895668961357239492729700195035528620202707146730161523610176749621905657958300946049959678820455878810770047054006747772485211768176177526514438448301212469197378831160807452775571928145011065322677468457417298057171068706820353798281078810739877140477214803870682844635910935831111702204477752770255737818964975382956510898896824870106652921619384130745012393046626832037701154440414400748927055397627358147549894032551952653734226692755185005733590398629724929981650240742258898687431821928558028578472563674734941845276335871210556421627430739809962374052211185754321233308380290646272058239504550427085289100934108321807076092785278218083541761094416324348296780771726223807393059912507935821932929202083418077905233117201920023525612513145678054836857376978851019412004338135054878567571169440462945146497623698628943628393732948038644382048684367097783456970196120826561200576747088203740217190807138885043613275478387079763307019693900928981765403739866907442935523854441750997946228371672147023791094113183057846865654890293167005845436458193024368257746290059684470002352981804427533579925422870042389412001866405157516602762226580820206962377615846874878856299034266559494287884986779573788896494282197120958090062417519929104896557748605740792157539816044009557063637496976420027368153030352227367639486736326481287303592944370279122118)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [5070913132336882697309108834821,129132630538,122296565148254540302,127161046494980149776,1051739115552189626389009,8398524109233535368553402898,126372767029025149460,8371927150906203168004215317,305740289611161949215212099532488086040,8451413137669663191098036787,125911339573,45110495644783211040979675639321143,38944454999495923014058473184825917,1041729071504341245628992,121503834854666342978,126764681347112178243,123918058929422537285,4971874301383395579727426818630,124314230557874655815,8451413137669733559842214473,121936281575574475339,150607008332,127161042247548441165,3367337155829698736964179202638,90989004122520579011160741663113041916900956967505,20402606679,8533844405090736984523903576,1870148244057,70581075010332608579074835452511,15623750214062690,14981562944295530,69235813991036703948119510979183,133427139186,14730843690865267,135576195700,69235815202176403069772645077622,69235818830280045900932190638713,147387617925,36348306535165232635871158169145993,15623756119839374,121900248380509000335,54762345104,46710264471,148457951901,1038482426519775446143696,36347989618887512621907166960292562,244597423575720690355786573903255999188,24015571421208787734643801228251866,36997412994932236559293698757726941,1798197318366,1785849221856,1845984662283,1038482372476579113145100,1845986104078,1857798705935,1031694024579704590013207,301819652241779611036573086726936568419827421991,4391787066999378865508989894490123768621,30506011840789485154589468643824432,8451637450077511537241461562,14836409692427067,249914984625687902164601470992006288192,25151445798269497118827035401327431,187405197771243785835090764,14232080120681296,528804518390428332229101532410385236,7882215677282149362043032406,7991019001047465987766588251,14183886561088351,7882215676705688609739608935,128386078372599272298,36957490333646312249040965513386458746033013,8183255918123063861530694543,8156659550091542019687158672,4583190705857775477251884699963778765720,36707085047537403764556708177708918354580379,15276268031677340,8345251977951424170941322148,8318655609919902329097786277,8292059241888380487254250406,8265462873856858645410714535,8238866505825336803567178664,14735224557114283,1377623211850386526378156541195948244702130,283144549279841255679351079270186554291,4575714142308998702820921643956,5358039045545741793034449818550,3169205088571114717585278276536,123161357585078850489,36957532869591214473665751888778699758212046,4338039321449963725856814863311,4912455596463784758257938600922,303467979844908465599124447,1535223380142029082566175331296,69235813991036703948121926898657,8451637449356935600889205730,150883199098559647361244460374883931107,38682441475266792854423040459743572257477604,2931588308253025844315112641510,29857420400348812579478538015904743,27585869709377320450984302746440682,30506536735829361033118351235912683,2069083619378608670623304015164262036444140,32778473654423031971094801163097069,40891873363221060489675868710015982,37970849813664483375029323816408047,29857420399141067405525622757692400,36348603640773775629367404450026481,24015403004543931401038843736167410,25962752096817538778953089885311987,36348613544294089912409603643020276,38620193939783666787487944146785270,25962742118342495460176383590798327,3961659608259324778411347678200,4912437462133768681051288769529,321692972949234104031969997296585806842,2693854246634682870958395888635,236621000826574076888484617188686304252,3644650234838908665829292250109,3248480404358026903089244673022,3486193907448908483640414966783]
def s2 := Replay.carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 43715289160481226163972337006282847421727909737329002336493992826415615046829073892611553382577244028868644140320098583990518909897172199983162357333553585243630993373987477809542905257004233969911518475451775006088202295124851259547966447350292556283767597326114137965617826101029327766540224126594571281481317752433510498276551701809724624212842650829521700777029874686914882441447855841575401874266438245157787313147674830281123042321629275816285872382490728094965787931630380195484912039768790250895599300430040812756156089581914403257809506510476094761245753791617827754428553747809436953375386115329202776942820852342857767731909313770585188059656015178322452348136355354433003022748947091891995398798988589022162863913153388330699345592631546071272875119950438693027675764931129476922947594100034581150359199082487851609614316327346352502546759060934600752008102428709246709155315071242794624040078082915471752899320733128747591610671764242696077940675883524835953075811271800956109219423584718606419537520052158349894977525111812792554543393417143929483787364282873181981336322716931395071058254873273497490946852122947729127832493310841363310511831181953852143501214172507170423307612796924515576000269017173598356365031606448549524161526016555938590803284189312447988001102174297643807362997691676442798768877758082380957052971329205955454417894195772594556103928151821723583076680105411257534297426945108255276856315397433087285293171721070977565602694685217925355726042466626349632452481212286604346395084356019135802930167169785672833469353355233660520060375262302892426055834066019129466720432300198298533549832700744236326061917897038704397011234845267082828470975431239581621131946937232809294787343730143155600425547984928355931448905563001855750302524506656677235365173314844031954594224442336589286080014486439638734302107056966378405558595605569401750739233486456262457670912822376723280269343351052167146899260926293162768243233376058531459281085320761115702944819071161860839196842798485842292038751548374153711064767396050310853928960133786621458201224866731812165065050686059795864627820873167843726027329836950419825415179869250704148486726187419361103133047293082271890973750922228296700272059814185104031437001488914128222275064537474439274693486224247438796298823241388635000414001323184041692020158858103252032821033253202381346551079243910918940247401658047376463812877908107036233145584039735086064981600592956797594963516285516444622308147767907035163467184288511748933186739392891535695048080193190704451498196695185223505985599015583600955943562952335214414718420826242690104907664368623512139445991575383596614871024985294615120611907722919489903632664083707572965474810972171370303987166561754164453132267483936466230414810297557743701351074929558215468381235928469037853223884913641158807404427610592224318675216669727786547433737457483378187467094938739460878466953401463093126287443748469295196336423034549544726807668594272113363647953753908458090572025659282788929178946725360740501005024204857897025545723237611783048996493711556856277857560728613584703279747616691395666734091635196020494399912134683184873973485142202538645433359662188967339406957736068109453710034515595987882483440278987100532036192027667672991720892231138794662107780205449697288203126743335317608343513218626982566541739172490058528260086359043785613483018243281133272591085000912041204020012250464804574438483083820803753440874947065021321)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [3644650234838872628229737812992,3644650234838908665822849799169,3723869935610413541557664486402,3486156430305742534773857850372,3486193907448908474844321944581,4991683760158784831759117456391,4991683760158820886948710454280,3723878398533908756920509666314,4516285765982939033117443494923,4516285765982939033116906624013,4654922961124831598195174478862,4753961791930654664802058638351,4753999269073820604872522732560,4753999269073820613670763238417,4635142517454610866996138087442,4991675297235325671585865274387,3961659608259595000986596545557,3961659608259595000986596676630,4120135278462438794664872776727,4575694797429831507103957062680,4575714142308998702820923479065,4753999269073820613668615754778,4753999269073820613670764811291,4912455596463820795857493038108,4912455596463820787054957564957,4912455596463820795857494086686,4912455596463820795851050587167,3387146614605051960198850876448,4753961791930654664802059719713,29856945013239396743135804331037730,11107018054345552226680508951688139331301643302,1762224018475,1774036620332,1810011362349,1810548298798,1834173502511,1881960846384,5486784809631421341623958737970,44461379309302662587322272380752948,44786076203709068153779755927016501,38803245693227757678421519636638503999542326,146312172599,146312959032,5397653126802873961831221793850,44217990394058842542234905365320764,44218069622222537542325996582736958,44218168734806821381909232891008064,7883151592712914041070687299,145240069188,43893650181148394655126076870431814,150606681159,150605960264,5556109451831402637018309694538,5437267208060006130627993769036,148459918413,5476881289317138299424765744207,44867027501375695995801217406473297,44867086978116139380684467528078419,148998493268,45029366006368604359283886634177623,45029346254945352744076045538366553,547221897164575450549104420306555995,125539552712201344093,126332283006326477918,69235813992955435547764557419617,123125328637445149795,36962998660951939142250800645802330245305446,558093268712135992523297119877665896,8615846824533484254498002026,123125280256248845420,36843219267795729181776880734129774940722288,36843219267795768795858137866298572786439284,554523564621892117937061686239761526,554523564621893003380777224298435704,37202557447264359055945085551459665806038139,124710789224084608126,125539504332078912640,4586521565243464228630873813984763253891,125539552713275217029,4586521565253371375722615702271308928136,127125013299914675338,127989761602974454923,118296880485785015439,119053577583770801297,119089610778836276371,120710959421247788180,120674974607915553942,120711007802981029016,543652193074331871110774166021543066,36472992052585609469737219363277668569781406,2940201835161286643497656928876364601332896,2967424424514961720574726897470906058249379,2989202495997901782236382872346539223782566,3010980567480841843898038847222172389315753,3021869603222311874728866834659988972082348,4476665639506340921022762554542,4476666850645913939685159310512,364225023004801158614092292968160859314,366884128112706469727761943774568813748,362231830127459264172598619063587607735,961889436930902973355195,304413576891686011279253352534727824577,40080557174451183692190109838808259,40080557174451331428278888808518852,36348613544294975410179333151954118,34238985495089327314007140776121544,25962752021863695240988312292725962,25962752021862809743218582783792334,40729594281769365617581106337092819,40729594281769217737377141439010004,3723878398533656487157964772565,3005544026357473576047363135114132470994135,2983765954874533514385707160238499305460953,38803229741518084215638617454737763683701979,2967429076082324593615180072895991424292062,362234994638955640049776236956856423649,2967432401262328468139465179081774431311076,1366734175297402195261932015607700364072166,64571128972070332802779479938291,88065688626536958410237262300772928968253761656053,730416145139295399929084812394907570286338637953078521,4363867356515356267291932000070494459137,10125333306814496430296349152611548627290133766,10125382307475657890873832532196197473389221130,220668399459952862018772237913366631692,20051239430799757416204888411770571924323220872514082062,8533844406189608695457748243,8262787652649976369115895060,1051738321682768973370653,8151546701669182551683339554,69909257002875334939249959605540,8615847119681389467405227301,38803229740869007490613434010052008860882214,29856974733472189069246165476152616,317876058045839865010221306329915910777189340457,37676166691284854024909020172419562213578029,565232676908339335781865885956937033,2463651767855367832768327974653735410731239621104976,117417871476646876497,7965365632176601307259180371,298831003892832221594435920787456339693057185111,1051739150345117590459737,8534839054684247048303482205,4393627411786530683579462106772681102690,28558900526089675608296515823441251,8533626586927744031986619748,70580908382810644895949970019687,40242687687381390667784776989447529,559878120758468183801602772959040879,1393962083591657975272665940582864705295729,366887455121130308600791643515655132531,36472992052585668895694808339989382037312888,559878120776602071095822210579633529,297767842768886324823196557418796848506,372864193572079029794334158469558539647,8425041082045989695397926272,565394975812547989158280073147684227,3010980567156293577258751758876491555902853,8424816769656296485252339078,8478009210553350222332925321,22068053987224314990913578076607883,35502558575447011866195116808887664082261389,4645012186074787019535572800912,1041729107541934894618001,8533844848983537246489580947,96083385616087897980339327034881109048301046115958636043090860176151967,25962752021862366913267822138201505,1048517509358860717888930,69909257002875335211928843457956,294851344444254284913970166308537806759837930917,576495772315336434556851234006439334,8507248038050211569595913641,25962752021862809743211984640284074,8507248038050141200851735980,38803245693227757678420338630653635521320366,29856826167367962137818616701556143,37403100767231881279788628933219760,69909257002873137187027163321777,8533844848983537250784548274,37402942344762236603158800780400051,1236035168962828963710022857536472791225786,40242836263157024156127160406873531,27585225986601521151303505958016447,1341085603037057392298968837534886300548231317315655104,25962752021862366913267822138004930,308768000409546273543840592496211931698878584262,69909260629505039838295317288393,8533844848983537250785596875,11023299313171711244550133641122804359424624700398495139251316626892,32535520538807575872707520401249741,38803245692984348953718776250015560152552913,570911811031784087796875900380321236,129130599893,38803245692984348953718776664379711219471830,4736724327756878534389210805982197093850,368199765975164748620282482961357054984145864870696413,2967432401262328474184832146917868686906847,1048517509020203082028512,570911811031785120832488057880516067,570911811031784087796805531636143590,3169280043742926342063968490984,570911751599765191739505286534174187,38803245692984348947671785824559403101492716,8533845291507447745933612526,4763902791749539125270043694575,28558890615315806443577757421016561,29856964820279730161315023364265459,110286863767395481951131259870591673875404556661211986279437812,9220594721159850573545512833544037281847780922479733020150,5546280894216463989604055258615,38803229741518044597930287319503132826179064,68560159847232593332187723306489,25962128087993308903481781278217722,40242836246230733993472114470327804,7882217890008741476854535677,8151539913789796376506340863]
def s3 := Replay.carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 11479602133104841732794727203723707179643966229899033003658815378990598374314783583020712438638402679407670813687705042367869584820141746010395838742864613428543689832002854663806116649746133645678008330551291847842113236525125665174905457975630837278615249413274976581337758671052041144667851415656673692383267452687244095348919839946034251410680032229390384625170504114695465201962073393514717485794758987121488024043019074733783641725528670057186370267331228554576486647475011408428114143070697304265646106575620354354191992236055537397538286908335884482040050442752621918775072128654596147708034479681067796552176014197156764794204682729236958325183752009583983142877619949539901836408379229014939244657226395502211380518252776806413008693054372230779585068345365292429298316813736270677035784229440693212342337733782540982787508107610680270508140262278443805917820105546868489125014883335463408731036803368743702021409860189911933393366719807615663823772384957019535505685492069086194564148844463838002647972722437336860343085895925042301319945867904916004315334405554955842901135289510598843233288506015842003870381777012597108357631621045136806430495146152577920765485292443752518527287624229493843355782065500945977555679493159673634030017465882528149391737426533742408321619076806260915787848086304550047649552876799422155001186912593565941999465744433579716872752754967643925894354074175096332641147627952302872658599344510288570366102150856294033382634585529839116495250425590367568732162361908769299241256915195477556595604050353288400492665399410356597637392668270801451219621133266257517190801128633847515207979212734065572621669726965503803711264841650597416557607387574883526865223066477772615188566024671785974194705523561286787230051422619582729704061176191177202221954345989314556564716970315987688665625823072065855756417347814517107831607899916264627252888208121889070347352968998801055064684029934634261106492093023696549463620798357924331285411260037615784867038920789571661050223883343374092505370226202310810614418443405609074479657843936179287726269976449811393100255126400964686170787058659130867182233763366631758343722647353089440160226573786158581318128495959027823467790493512318795922339084917328219718380367019292256668311856271515010650929591474536907006618039720520035190978806081795221940590584075261572527873506345309916983743056967715677120082094692392031149579808823327481276348024989736228487831107504249851248554826079572070115037085245251033164727943804095700307159910499988883061743113425147307338640894490081914742743509684750429012981491682349032561869589885126638845632278862412312647030318065962686354427863133622508660777036242206209950527429769043401519184120070056617556076474911029996683742062141260514376332805094621352867165728420219378137780803234654187021965972587297277252435185824982246517611713907921614073134029135916592340836545491453762417706887174686552383807640806677928559489538671054456702310245333574340438960355807486458539190278218621266426669598532432339394158695991602233383031976279105302629390944303194499814447643331088357852465866685644009478323990398288817896440984691517200054846442831527986000310164211978203233217457287629612087441281146019651468027177024876486365765127293362144850883919110886965334575259893050274488549959432552920440441769930640147498921279440310862278062528564816625715823852140570176802420775899413357898937538440872536245805237506251398036633309085454996951847336346684374874723850133250137779358689866999891451453371445573463382545831593033942539654436718071373791903032408433580505996699350552612294244810488338102317785245966235474199047031264416839395218273636469264267069347774096661138993790043607716402763735761030)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [2967429076082324603288062675563905038325248,3021869602897763608088399082635996689438215,8615833542823565050775148062,24442667655830204066883591045527278270003287596,20319920428833189538536718428009602127075927139054360113,249905248999747462386396920533100566078,10036544168538689155806609279304200247447066180,64558970806875391526480518420038,86238410063006605020699875495496520459366093428309,8451637450077722649916708464,69909260629505039908664060515955,5387824571549370783819202303604,1355845140935403475401934685164535746664055,21128776455212704678148909593861314314544739547270780539,1390409297976700608254280184514043655122029359994021893292267135,8533844848983805534307718794,32453915510864520979688439368881806,40729594281769365617587703406859919,29856974723800339592255804840253073,13364714111732348604591701054101844184423554263557134718610,307072032952570814113705351774661449364,3169281252668745956693143197333,2579199288339713026758921670122583612676315926238876,3169205088866370713557492831901,40242836246231324739686424162866846,2967430406040942752696154964602677319800479,2967419105087613117273942953059006972073632,70582467867895782967491987019425,70582467867895782967491987019426,11728928908287420506568907563701449317513358507419541503775689676460,1484768754816504717323338069876897941537990040939370158,4736724327786591513478630894235364529839,3971621164245460279932369245872,11246723358898604008595464610696092990662836096773993580103936874166,367550121552175152984178522314863154872,2510084923373220425679951425082609582053051,6277859095411165738428906736566172373154893040637814347452,36961719273163939066207462429115052703454909,1404068271352890698958697547801327458686014534247773298915120831,1413308165107379893043063829832289143650517201462024357718103746,7879797824778228975238485706,559878120757253355600389289494288079,4453598765664889211439053914544022591195,161562561265186265542407555804669140926281037403345073051361,161023122834801472664265417651112232093647241232336445085410,1309861528508227855077972652778681652700808411699532252001179364,171934491085766601335776848484422433481012663782283692578545,11169730536720775407938153789470380223814539068340759838492928874231,570896480361783624690214555511232250,64551332811331583513064592480005,36348613619248818948144110744540934,29856945022911246220119567628670728,36348544258338844324355649970378506,244591987919657471765626490882205587242,4736722380605930410362078749169836005214,1431386218105313994665833536011982074516550013104355960170846052,10878094583687169101751855383866342434297934249698913983288098002791,562238000835905318838965950460290813302782853995946295999034007581211198171650141899472675326069074663418,428542476233915149551116881220281296314840002649043998236369308160571966445224345049087]
def s4 := Replay.carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 93740192342026081232547023879031740851699576470329555868548739753844794186365863780715677305782464678738844873392302211211838615122598674162484456842326721086845863916327725878714449617953258583648840429441372567655670522012684904144305258532821150598168222335552353948227748352694267069436861537039866447156369860153714601438529006318308114425778498785773145456228123799731626615586822837385395279647308950270011614445938200103875372288060594649728699930111133827786287482151250213075155816462503754234794281353950766554512568289901267550452880379039752294751631775129845032370019583828217820836872169221196944094302764846106701752100023328839913519338379437072252292272298286068220453405314945709143352572377591628841534341984449356255695752309022405988880210941892642736750961696714999007913793822356817619132673373716684453955812896789609424616832996482133993416216209711372860159904106698398425960313841189937440556429879611737013873471162421668807325782511402595884730606650553006331840403040426151738480537723075062179039033543974133173121718223532500421517684427412575278236527864362478378068954118668229832106351896437371392597996318200502548051279531079051529371998304970345971576346976239686672804417010243403742823113387031185502158808188041036315190444507703151315206139743978685458058957602662561631924114500730548576699612927586900434968013540756887124091552278416932953221681044323935885824032476662327299154963409121315083752985920717406031930027508100683178678193038028246038627398849766749209843108848024944611272043527066551496523948481471506720309094578388885762455503873056181086450190585862199527271961429490604922341906178821710836697041900712683606253210669052456138081164764332488337980030106205679097161748277779388434002093541250543350519790602336476318305136870072334535299957267648439013562138124318257553788223370494899852248500191829798971331490245571625486599099878059032501862947750923225228977154243779312329581379526541947649358894985925801115684472471388284041012070885701092958369704751530947707053228876969074500064833077648039725905669473546322443316004263459359658307725881065215379011622982625310284693198781819676809771804913483915504913731023176412935783910859585247899828627896520677756284450147489905585107925249311210664467193674890301764703486933658417060737521990804883825847437700198481766092945638984246707752982996844977682988155875740226539557325624929226572625879005864854637405428548753381472346201387646706260313217337023648957738969575164123173383173298625469757331974374051470343502660585347817932775155841649511437377927548157946079701295331213109425882789177519157855327264264170173041053999706027652326345069427447471085081039894089474640451269340316959467923820766435517984848074347632739207603759006515615852049048164442944501289970092907315527801945096311729634867182504956966720843671327743521829611519808257563259151876606500210394117877656085598564255359374318844473228419680800749709359195559601527814626742746665586741182861887825417242759385351408624462617124793352152358926679154799761573516006019974)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [8377999079761506978244112289419084677464352463058301485818802906855134283453853108237910585481224,2504645057800341886315318076258040196667403,428542476252913173477904245789505128611463253794788004833838151091900550039376127694919,1484768754816504719983741172768680247706303097623517342,2579198217903943497289010876413714335751172319910047,15156422944124790867848866148142466978398042343144258010227936171337142671905022848560430528077097861224800,68632568461414223491032824132551171411906948167656372748967368690390826762295080151323972086198802867,1923702365876184634818069539740980904986728213167757122354443903391451501030802076242867187960883812799,32453915510862602248077800548440513,4631592002555390491885306463605805291991,2931688651753285738270402320856,4605900743229222405596328212805582065132650971014086183848212575066204499111991249961887534429033903656376831]
def s5 := Replay.carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 10129984274549392968055955521518980657385391790213596119439004555964200994647884233365515730967528021435130326692277399464306854365707577099629738323493721146707226502461062535938526722642485571791104134482674527773432982172998649452695771035284491754166774120990795783582646831973727372593719276426279076219033299619449393493746836143632997692530642608025350284763191379242617753674166953461092653620328296427154043275190992941476955715976231935433586627570500009666571700059873570234854580559778523457860514534028642588859017670365998150247111076873738333147051643352128797584262166293133664513152004174863945197583279289896521396163825459682313422230955863183725422611927157238135069353614609863146563656703018246205689989361964907844834875176609928783619258306651806908989524551365406739612027194519834475356867582444545955869875005700897211227898357717552160015006286283415722654208325872133600175484049459270336401875833787110211937698224787426437243630632567014247935849813143213422574998893941507095379579430193545102194706735316817389076056581606932600222583916745409269127101622628423963196512446722168432399278554708837134022840800324746584108417837313655371874931218824625108126862618719732562217110886764265790523691605544476373098166243773192216312829706242982315704257918824447526516564218771633773271572604507931722044719817888126146761365789250685523288181818196234740863708244538899192060376185560025868560172849189409436409307319505329013612792530008495317289939528162430232346272949086174944733125051187068483860411480738790769266746443602300875101307008288166758747477529083318622597540349811563753515558676167586384714536793848828036912397253041612605321623615335970898261724307736725596525132477637953428507374027283785772682957722097237891807289004640287884552655936472664823096716507071336763699388687776786859784438203517585629786291370455650244187130452077114852674418740439261097033275392357860304125906572507314738825583803900401876322990389916610668798851314458838407344787397668692708025723984941213880405658249795737998152111690803449130457461090603550568112189991513877907844640993235542545916778851225682096387104784301974756396384980954111766774715233568276193253363726013751119893983541607802863776711729851703543892266280052780361407512090859232606996760633958977133843368961594596233603645383871278718883024844161189973238323119422511914184692495723009579730953113543826196432591002030116929159025756577506422784775515382064649491263976581674291327975624454058188940358927566186921742272924819512837604233468337386113559430520197858867852960531216843051862075877861044593870773085875643783919602588584745649845937351432124371954805635914534224905053188831134828537656924571723559332899435274116384419109066422247644517356105016286002685789355227762020802)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [69909253371225737901083247811165,27569369745625704135956518483257577863271899682497867194546016910274561115513929579619684555393,68633002366374962699079526007718934662174271646061169608894277397686064349635073031662397137421966113,27585275504202649700521749582060323,428542476233915149551116882425730082673880628389614631427219469577533784010377333414696,37731153533728655724638160696630242837037549447833398675660908973296132951037034512862030369720937620573006175060,3331583600200709720242134784903393106313198961078764793490770669392866067856711212490398681,1327738714250609121893376981055977086653867920005365822293908462,794041491316354687868770635833207497132504591833241869988202752070507607128387491505546867325206613287375961992476776411419673237972388495290248873629546706039315455]
def s6 := Replay.carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 5912390416677290545763501602593300738312339291338509439323322927626948021542531369468028077981843406667383005145498676611299763246507601581205066754161818186235075203191635492725420070672778112886886149306129053325622636268908412868773704230527574195423331557369673192547418373942004196886434106777065780408268435000058127081553887088355514426042280777453988110004346670388341354495655721302576184331872790616312083185781369236642891440737710956648080006280881827810966978529317678506437198989958786916064449466147291555561752740349695615090995520085316209681662936740554907512048878279678812574141522745544881610885173017630168244419335729536582781956323960638470109151240548345297138350624561983162854100307960317964656998846808426804640707724116020555647427881273576454142599402480484150096629808143565313912648105217100809395922648380355957067568482029003691701520140184816589237909905558549567703717579121451738664542604982363105602944925363326819404675263787294554812010088443334103335049533148973398403343976954500079734275651740229558345929801243339245697715853859932995758921726643839565512024503635043393025388377748600997232803421625943249691505919721124678646111877279277039466901419017453054628255138987485753106365316301671010347049750051190056508428294513959180568487947146337497079999238101126050019411794422229632292843193617394315518318715490302649521967041115811222350560626637736377334387760023859532492325344570062992769307066428441677865211855980684222113306171426939599641094498462335984921364356269357510528938404647003085108353262607596627328420637996691806160151756284057059333324489031200704898043800561819647096872917456865326551482562695627797818724105416123393813097855001722678436064620982927873110082939974941788094348057075666117347780157054187601605406887105019863433503705089049161842997064079456719840350098521372075254919375212722993951358316177247433242746239950864945748922188243991673134873724394917293588858739263138321602646589215697862355304214654619068507787611940910666394552623539420104746951072730996322483982809258594537573400200853182195883462796123641056854779639764217211108911388445569398032126516986671343576152172005510136806382256251796898049217155510229766526570828397610767524404042862788402163487011799829264786599585934036612038468023605939994434307619771015075929192271759765937877065473428016510706641283043994883027023330960187206090338778020908779992845416714620624047774574459310621412196647874931997519029454609792520818443807065468529257116504789848975912529221430730837760947226111128162847127309607753970228200194010105945783594944874654721739973325789882647747076357683138347542776135565186548729803243354318837384124484367501897683318297342710776550237036159153891169)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [8377999079762478312680276259312215988278091626409465730559269350133443770021988119206404932345110,93547300988429537395477800245157857901844151508252,2521466896135075062695689343867439253848588708322590,50423664707686801003045281703829149028404971103978417768471839,318621264922248567696880432822083945693542895452610603458721878263815706034567130364470981559772627335110816962974032487762731347700981247]
def s7 := Replay.carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 5567867993003501558718169100135473591024314914659742246300200691157184689687507782717451388987213646597677061895652091898944109810013929649999621893207784558303888224718932928251135231703534445197420724416981635082875783410732974678320903010075652412057010742400796295500294483651626159059792265850657784478140130475963087037502274756317238885070614492291185760930602521014969592740862960018865135524251484197012318801930139581710643021820502767879754743407231510488362413243971845571504288025166141386805348435953901390390198999832383240126110272827018571242287262093373087673559990461014712927286588816149503335310158766562567127906584030099954133130711163044342967942274523977899850905218856853509851644228068368102547861529064404325625843777006324151109464848492804819301328048648657610874042350455866048506465534771321879812699616463860999869909475440619898449262437205217284917801812482411984708477296555425377171234980797616639603507392955310804179227319330291105403725221933011082870898734236750857569195272512325306330734804986477613292827268496182909329034114314771279408408171542427616110884156917601176690637751770668611481028205966236829910640540899751807530691495806479250258514622461901261256764064655450789284756684367087561424618490025998316245006855793847164648281355980798035042356597633536832308305580173845930773408744984005231626255453397906768358717211166987704436631491578660959550528023627556237555209399922865725954818416751949515484985744387057309757840086107445177718292332848196731051062570348478616322186547010480490985299822056141475384427362361801986115166080412585440631156389225981587914873560899507687595996688779714851377268796991046486121848469549999315844363399697705927136511086595403575723259787904567201978505516952335102649421753812615369217541007614900919128883305500831968723238490505995170434890773106471599042718925108554510461197007551105893426091362800297265756709489985756183434890411290577785229551710640229694085163045691626157524321528830020566295041976207235051961996237974681462749675955913240982215172059060753481190788195068235745487816108855783409781523037054055451410902480340993633161714851181381951284676426782732151978101546542557052389801079162461298499338832816284081622787333435430217426478998736754729330688144968978936656894422734981358645933438973273257091004158431765809298089277225833765621295615532729036764128228295066228042793355664942840327616003222295103318376096380224242443879197268918464606460448544131265090723134279573554354477122520135370133107121499010282445647932907129060799962923543732032829117304192489955698619183173864954477806714912075620385254641308112387649141205645458135693376049609851731931505230634500681150912383962898844506331261422589236629349968613250960536)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [1831557453721295358755118830063693325760745847126696989587338455772574062559442670779780357792739729091,122913740066140748343341250155624549699377496505596253212071410801982802625645644624696131392251134609583087483,15004118660417571817266048548260577842952909490418633130237922297433935078899099676832098446239547336531862,15004118660417571815276087713843471441101074430486540591378183806412009861842640285609201906276593014251441,15004118660417571815276512769009903058197515565092996829972767393389662691697087292708243095153763183337407,249909548930010604531152761171725688773,28758998755805043982288482334699276658173296768149590398273347296408260610387781961728087138252,38394919311078050023200497979054444317116356858523435804749276153870367617758276543601720436950334497024692678687827796920970665631718,2610145401621889655296126312987711589881447389037499264622165147215215920991532264113479107658381994579408333216207860752235287115089867546623]
def s8 := Replay.carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 19961040818745924867952208900735072742698343890184932721466975366919907862427509058075774755228944407980406758918591953691782330723254102819994890702570945627216181705448784308096694766148719861197650285588514329812804752436051509674771576587382606503210476806861583799006192094678467811030393955978987219054776274156619219928732132315497492397377736040510096672596650965508206010336368603922710913237438331637622679393717156121332029226109297215060262365628229880781652664527031132675138500912629157530478312500163704140543585047597081846309153634088169582486721456341643868839246630058184329006727578364425440374458206213840006013946360778576681587394717860158307916537759255417523123026144975192734277460201923414967125115878946315180502442498053947123527074696869757114503426763158357937540359823926054993191699526264507732934203416904635745822493915755005219861454612430862903501036082838091119469280802478135271897687147543051679828839269081268123858334982791418672759942829343523241683886043039113204794681168464155911946728014683343307512722509021432849138152019974639845913531208927152439745687146290845121767891047475411136639109879766187710300466258081720324954819621489025648320650010966431409056544668907293952852647484432023508092710108287826853164430015553457279423541030450285204112229042315361844976438478462642124517559372794809125071152566803714884775609269837170337519930597366959461275248631644919759961249781983808470903803804785890455106086237740106708721370026103099344238104971856408384949999183027826551999675014495398787661280302811081938865206899369835975189384292086309363312174671148466561037759677566215832254030083722038269409152243902584623634732156060612707794839994210570987300429495571809502905985541353253772028529767355560624385815881157059890993690716225039673387787467670257181607892679901942875055977002314065053848927433399169560183582409019885303675862437934531764884102457046951251860793906667586639701070630023016541885835941098761675496180097900856087604368298287050745785446355256986546964202270524913811897139706167581624982230735103319596964931391550904855200071405899704863364947431503038072518363652602776372760497276866357985759033378465983238356261403825641342555594029314961201381431920071825433041719970776713224776498557400898134769783338791479399132889622306474490759530859155557044484192955819670165387318449008105168826113576312089609879645283046248797643942967690201353895360588388161173705875722671428858323383799992107686759077820735983646434238528494730046541641334837566154126903457414592766292355895833085720185982170337616863410838765653335448456779981204844698216247902090736607728056550813132012640014052139294153655750479096850251781340615308377)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [4736724327756878534389499069343697641669,40242836246230734317731287641006278,294861819739838949280120990842162060450134335698,28391565409091353550478932846920999616036886383806126174217014820940672660294162344749660479699,1220730338108886821747538891139738698458815316750019104576951109898692961328128272819195698807007975940309,1211771359140175604905309122017464921346328734761080506437351153494837793843407629037672188833921547477206,1236408551304131451221440987103717808405666835230661651321251033605439504426389399436861841259909225750743,11577820488878606718251492012637925490716357767545755975438752129242,28115295387283383432498197464824848828122560739784227853180986848659218421384858675432891982047,230320499812625477079025233631845161599980017487524578622394279793463073541824069289309067557314786,1309861528508204836427184691057719944664693130241972671063630051,234853190056942760547787452531278933601580697753751012205773951103749896923721967417127052955984100,3644646609242095474844290687213,230320503898633369547040931742566112723335805071116918806530400155890126128456077910155140398162164,362235157135993127840170233060392804599,69691383182590831029883487756536,30506536734620435123429530490544377,29856964820279730161315023095767290,165927108565573744389378581530130221339973490684873507184893,126764632968600559870,2967429076082324593615475382930757362557189,4333295842650173814526793290686203535622,3383846867399873077394668214054341439169929803397828374101772294267144,24665952812126450893228683673956215909283635466,28115295387526239276107547163399302892104625265444316017586913761603291575943187750496231334162,40242836246231324739649037546201365,15456547098571144428501129203546196349783025387795315580778011268935560446895631445344697743650187863236890,40242836246231619959664596085023017,94845505443688367438166588516056568775631711828946401034004044428976426,15456547098838195797288037636674174077805786890103900609175095302250354722271820643903935214746317583655216,89103036802177444722801615743689059111738676499249894653023389952876860,5979603578744321041770011329923487926217631645539493293812385825231410932326720,88482958028832980007519524159445465976073615485439478507296236725444933,25962752060549764136457824438821191,11280538137644085665926741493128881300747168591691749171546,362234426345247027546482342635132526940,1393966071032206892333433952576040139661666,2967427747260402916223941404964564476469604,11010178381725551038460144660317675635588444486701069476197,432609939227008573774254669645824989336601638102031119406095955105957784613791035662694,329669233399483757972621903179025916265,2967430405716394486055687212578685037158763,24309140885626566414948165253199162035877814636,1631361387635002802742304345586505555779840617553240429,2967432401262328468137103725624361966477678,413069857595534067404162208682829917801156023095132199870181515631,13364040621813469770232296709128236600311386590102723600752,11135179762640362405217162570377715181505256472977891223065795338609,11465926178686525563538703447413241257794725000179762414133518115186,2497277366901373131660078072004266878069976808399220,11135179762640374377838575585134421106131020166025520413261959373173,13265960907198052883297362499390616812559787286282973061494,13462120336428886657167230918865856388062985893922474140023,25022672125988060063315674021856181587875570040,166460788165058877207672746437841137469388738477575064625529,1363492497134343767141147145273522306484783100990095569564311930,36348613619257083251618719209005435,196734181878692968323995854476166865276,11107018054346282472654402926087739025891893629,11010205320123730321662732990636512262117062784849701609854,51428001000315908326980150339729829528811270241782253816881539,8377999060861584578722163990670980363425678439225888194537525497987342624247998321121453737615749,230320499823567134996583721351437001209268661137063795804005311132233725648793100834614655464874383,28115295387344114067461385063000603338339920367946590376425775681485934162530165473758243037593,230320512047276055463963382463570128548852420518595606474019231235724418875166767509713989557920162,1886785534465006522846408455831660368211727504182925590260267976350619929403095822911680308691498803621,1886785734811602688554632427424673653847618082848999419798115903934598379148840894639091224945692352935,24309206231140994731761874490338382261711118761,3432042894074064954918480903929943982808037334875396788926971087634192520938530536700354987,93547390332982419612670688378171710177963742699950,329669314529127011824483075406943396272,28115295388558282125102465732325267030521467451179676181374362717092813225404150459294982185398,362233777308130038105880238570134938040,38803199170247925010986973952662101699305919,28272963882778205114637059206242097507114417593229452390200580731978228166,36348613544294089948449396315562439,4391782442609989233370855092285859799497,528966688551306543239153372666929610,197077783118341684353704399,28558900526089675536214732529705426,4437086614293694133112160035283,297767599320549960002950986585326658005,3005544026357473582090368649492814261756376,8589247504806682855256203738,69691375925493147428529279967709,38313243082525698025324901408893797280096734,38313243082525767351176026633343068502335967,413067245340319210650258639605866178604840251909838149628360499680,3424327944300338958280213930903537140548289198556735069118520912617953,38313239094111395236626066630860337257161186,3464766216787320116954392808973633357455809147004474733695306601439715,28383364849567230170773875009931970732806419565887055836627860065454498276,227086119652541363192681033483231946661593357955082066233939105732117930287589,38313243082525767351178093281168873294504422,418008782263162087922671898344323134768408916042031398041078047207,570911791224741243513593725497483753,15761153204293804737033906649912291028542508484699521345583684558778209421878951905262618551244083672752622,24309206231140994810961018652428933074285666799,413068853259160615794703050917300617143640651628824970618701193714,910014845769488185861762378859000946937781822781404401888141615606,2464382563101287144425359231030335517925975512949243,36467488378227183187161895024824635350950399]
def s9 := Replay.carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 417035900054361234660288615306604661284662141012368254435010909261793119594147388052740349106991721723699843520006179674041782981729466021865784328526567543503452085904802696312441359260790489412282086699056395041979312555746247091954794048341506983706884811571846628868963244851638009600601474852196643819648952912530131397221298014605511983828273308358691552836433329971027258400567433101894268743684065426978468385888705643222139966846252537447946088420004708354708878452979455753306401271271287782990188259546993600569807527608437428346952914445960522861137209691758004451542911405881288041025208447701000564345605823292261132877517482857402729254179548547004304647631765807491696755443031874965402814427814175834565446943034676995592244763086968298288081225772651942796832072799189968641879165747544476980738366383561390585731640038597300790186751980166954507725962947945996222871897747870658920520076227905935207215797520288154961424756888686891792876863991620909718552560504340862158666406274218227131625698509849019222865666066369575141818565765421800600747839826974631905620710930822801976326295462383554171204307251615388687457144710991605641868407584850196685091635138451532246707570627449480792819907337186845967408496481166670954680525080827444670572214692507689880294283091190525741187258000303766148114761887575746384269742521643107406253768624372887345879943915384063642346763487276017450003259477064349901889862383878853847160045249761897160990498389874333389363141107523809727460948573229219192245744469163862623786527530528893386603402826994086258711692052497841919336819753609955258350015704690601504679811433616326574268812221431277006300904737247595838809829959020834690391303391674800100127383856052386167548219024469336898543817207362869401362568625138351066508849457219751546208858949563261844745234720247025964999790419645431721737871064806569347479682375681808130359002927762878985092626084567674402673656591217863414771214254549107361563156830317379765111435634210096509531222770880772363030299115742694126631439500920942595477842626655622523494822499118345754438945935111841731016733447194140680592767657055677089459618516366048871124428679300857631068539295121810026958418277776598581260866017218461071053308895396640935594474106245703992610555286286067213211581378006820226191748206158902765151279698344485644582007561647861708653627799830150224733547797555740420407584587713355804696252359386732250613400913967124442148187966398968814761226899923184418448579998888984580340972468116240913492511018255633329730864611386326389796431060076316913818320356194867635103713867130101085319257464215602719490148091267516667359135998461012670407653749076846806200592676403957116528470173476365841258776564058377320651781085091981515964813134192986187250711344792870953150089964606898110137984355084799653675500261627237639434159011453118163263473073697708955224436983288977010524849982998026112045007797646790568313974825290915418315600923751644965846439533078008861519502376752730135206289812177171273168072421107075020346140577816580803859593307666993732553771164316902071178717521522904727540360813426742119677402541003434078017619738651819697950844681371452891077345824247664289483628289815337403474056838057540569484964671324382179962861913685955306748403253468)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [40242836246230734317731287372571139,3432042894014779405228975011873075638483589126054522556778163118845990237926479014324707878,232589986038288833520944180268818377663236016155458726108111679302623735940881676849549135677858355,3432042893962904549250657356323315837199696943336257603647956146156313240290933932246016715,562237999567487802317962997044683562214541347588567279961435818501399808665188574893207386610796974940876,562237999567487802317963034107198706438180385732156079549428011759577745845227131888806481873652387259085,562237999567487802317963034107198706411213856845810762813651463646053336875402900763771540694779415339726,562237999567487802317962997051921451323245785663307841297140204410772811529874351160275434866315909767887,8377999060861584578722163990684466925606969735041254390866284009205292839084118124985135378047697,1022704963484080148769795409047073543979217549354813348202144586763109701510312868347155423954,68632568306578100868891971936914012444163133105259031401390586408446234593527453105883590493430981332,3353359825909172148805004357639323576146269795547134299357557446058669224457540276553097941,27292332852843939804509875500774161492250064141762436057600038897363772117743787502018920293078,225106918094874838534235577089334574600239594901600473405482106918601969958727542692824824097645271,536331926718801954294364326116598488,124841914487802752535375416143441594724025579755220794276336298531462552045530641359545049,18423923124434522498286214412772306390309470266370265736756861524732057545405761432632949274157791,3354354593798797486197382054601986394296402372999156435551158452250731152133083168629695200,1643325236068219889509982372462799930590736721677230818,8377999060861584578722164211796499136129448254643979516648839558683767995512153670956747363295972,68632568306578100868891969223036853523305772225443996090700492455528389621932123551851250014694253286,8377999060861584578722164543080294162190175453359044051649971346531003742657718372423564817179367,3054525405436256671112263220564806598763240,1022704963484080148769795462970257887395160504687726290546369470281316749394084861180953862889,27292332852844013911446987383139232577680469704215893012348167529615416905418158282797836509931,234859472263954800483488890831663965055480041580829220491995268800183237246991705724652483795591917,8377999060861584578722164211796499138138218895661701128653164579890142932453485227859327366308591,8377999060861584578722164432652382235436260093584850206838079922742799186000893804504586830062320,1886785534517995819641081284431564678354401893019475124453734089608018788114090004581756354336334652149,35992595756868471625875442305629406367949558,562237999567487802317963034110818313654535127779482438470932625341563437807669552493568197724729078031095,8377999060861584578722163990684466925606969735041254390877175703646143354990511965124439536935672,10128652132228431860511894777420723403301328455157754793960328407260340066268792757292733438775396068627686140,1905377165625662124203574724762491420145447012258782797361833855073290102485524922410337059824067519230,68632568306578100868891967411576671189843722761598567623430828317637183901396098863308102435671745282,230320499819588549105305428214193943224094094416260146597626529392710013833647824858514388460610312,81324158847244926374808227875026534623828816870432343058590221470537977529415053011902981715905367960888757297931,1037271408925631842938732322879283035059252802644714340005191396546918718803386229708446900727281922491291174806286,230320499812622866558399469705972754061053177969546157209975145011220371977366688710017147438474017,1037275812442974543876034615655401866846876822575260544605386552889720411674171830163403845117891706433787794662197,230320499823567620708294460318960479969592038116456502752653443744355223432617762641476205903192886,11098978662379295872289753248361453470395636283933952466072125940535,6277832153358697105899345533033325713767465184961798579000,5980295851833525713309523677822884899922154040084167528369699245925961451021117,315253781128394597528240594554023132716089854781897763423548677792786933882369344558203473184876663789493066418725698,109478932124239123687034596447478268451062132796759971270665027,24264604741408547612135159996686886344465261384,315253780981595007344834709023213945547724325645703271072762430293175840760118795865865020918214687781203682537874258,28668602301872843658211441460544675045939886085344693504303529922052868517061976136790602523475,68632568306578100868891967412681018015073725205480236716524411136365631080044108478584486696952374101,13364785950749874492047203013352335110977574361691255055197,15608849740805424121475684145248900855274722490621045567536523105884295016950643700988298704618864492258147,1905377165625662124203574724762491420145447012258782809053846953720513448115003584140601217071527863140,536106185847743524165763277730718568,543245594028228912154992710183396201,15608849740805424121475684145254329824394267889579782240101472782021226082593505085974911458372499934389098,3399105550149692088750881981688465446420021861492279199286554968206649725202516875617084272,6155181595021630154168847359553965745113180062035780674420,562237999567487802317963011875117572873464282187332236042909872099898264528853688566241619826314414498678,68632568306578100868891971032288207416451324208086354687277782445974973281881621561536404987148608375,13339607527187464409825809647163978699686888869453733798782,2532105934826584532517693839646652457233207260560381845868743889053198992979470141918541598680718587018822387640641364946,28115298372679929583794103136200465628067466263994024731276225808422129689585607464652315403219,562237999567487802317963034107198706357292317203434091052006372527315475458733905819004592843353009267669,1057713031819425396582687458726649229422957837704554851564511934322292000927525566677400591920867506356783637701592,28115298372679981458650081453856015387868750156176742996229356015394819366583243009734394094576,3432042893955452241873733247905563623628839276723776724646046989380546299187312303378899956,28115298372679825803324872797227251699078855586695862677845125717665975512609415622386232959991,1886785734811591744650459499946172376429397489354895524215926788123186966146682385572083802945337009151]
def s10 := Replay.carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 65220975974729865424966099406468444900672883251861963350994084276979674556363261051322434822467975955770666322014995218244234048470905823771886963184095264037169023208274051226070407805212615229215028142740244620698383924005020594457961153132982701029599143390207020859409422040169290194922802047773887793776445009182326517379061723880941176479364410522843753386946195188737884619579706480719656273392243806837042377869498453112458954325817625321727934299074663821315577105930507644415209282697382463384904677096371239417914559450211641823263904903837216418734785174116449726928957222960667158573833475863886948212892673543522257916283673715867496023156534482955377457972164662831134679841970179139065260120237537445745528696265850747494051536715698297981226633055598137501887969008562928530065945776591777057690947231637221017646538732042188136254803012253387452239446410797873141880782347431900600608807338244053052191785456208360746343031684063540222581793324762306628655102596810018324921584920958363796971676164605398286957503433768674771157194792698338336245522383505425167627804908047740665118330184355309830952580319100029962133599852532364699101858852253546848641785413826870281514180778482961422938676279014747593341617696024561299382549889158647663519447079511836827582091463957336683512800274003481714574698138785603367156056763067758408058502786325704138967114753967075235492085576089894879178837759800387149520279042511696153421195101141884044207765660471133581916716328366014880567243143656450751377669129154651102554001944022953204038956165011641876773027095215287012263060091180024132593363648307366174435813922218100409795531623102847676257114343534063355418671658269039521818272941295521927827308283356080338643173380202445439945908511163596936506242176708548883648777741781486409938125163825086829565197756234008535037190707612504201375398972013204320686379846940859735985960148134715358915126173020246218849463356924561399092671309424682471410646153349905744539483354865046921900137471048526967523347600294007234747477341101280888328260994662513731837518799968170819038358408213309606491000559707234863025312925607626507091420897981255971646662588618429028915290746471836526304859769182954863061619318809787414199455607477303660855421336005302684359400558492400411664607484810243269888283924086463039736067620781339549959664452652159936658191371653811487121781275582953314290140745037990532524533294095091652727458473048541583665731980447654533224603004134889639056570177287929605098848857967381092512303905725604953115108021693636062311461758588965088890696451970530229589193495985077743187205205672099899365317650652376102128998393385658332112520185981487354548391872078246363188425514565070387223570875258513992985087232399718197327708523537960701062599767812440947301368857335339652458206174943220619584090725163514714027521128831267774494956741895728458908266105414448673500714919988484631503123607964078658541728814479602026134848458437005790918571371454708248419610524099140113176440533769340980876983588787465469729765901419140668614008125842419975386695757723868397529547586475693183712093079635710102525215212771353057787684170119583727314404676638742458147135359291088150308602071810959635950152841810459217666150779144)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [28115298372679825792468480765017455464794362183639112817071663073902731708099804140492262843396,3432042893955473049148434289562342121247772168625205940178985542768937114879801070058579092,2967432401262328450003216431404924345885845,121280769051554549021782527695862173495108121660802910312237534688567775502028374970018027781057625809062306974,129130254632876104209235382071760576489020185067639241334814274407047594147739323935996382613724890388553114784,28115295388618990527984519765791500214692851644852552693551890956429577575385291488498886485283,28115295388618990567788934107330345304870091304465784429635558521214016887908148031338936640851,230320499812622866558399469705972770516902269339381295265816913626789670123579715351670712841643427,28115295388618990538840911798001296448977345052293807466318062354803875878043752029360654230999,28115295388618990527984740864353611233893971471166537510630565985938744642235307926293313594879]
def s11 := Replay.carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 29662555892212784236341015857167514966684839304299489432395942622711779629515077363014375966531084414671372545650836973112885339945583706831393712425409365803424252693522922247057133269784536204919663355391176082843651607864771952016384366915494339497900991387130811906929580283144101265727160277357106289333129542286245118930200380388918244817137679896969792684044884096080216746976478984433940389876656615244476296014046696785747533767065702156433470810776237355145120684730074555532356786623736132544181965992758255894734604361703039236704091628541539312686532854725104171454189384571913077465354008411433662821551734226598591865460614159518512653678700591317760830362840270926965933288616991411017782710758451328724987570082049376863050606929782559926311795825054011738059200240643528730273821616641990496115847371990143804634330418549369219956650862390494026043443442459382627662805839859145876660768452140173811224009716670268814480729430609372960828730353291880809875261635175162063305141584282879819449985510526186772575651316707285770598643748980470466347081688611703559048035526896197966235252282559642202456017547836014551636605958106511607834952494953906758483159743243992412151820552037020493312980685988018384579264311310658842423344155248860517084111043674210031802227312829690611107537005849937871423528520896442202139118257533194036907424907653854068435019061410603293955148075844237132355215428674787104458715569943370607554761908918494800673614703788949274957218392498992300679297447421466657607428885177903177782480327846639591905473844464078169089019787620545079909533518160497215771423785429995763692401052316428654937332383531060288169436410430744336824092331865820228684168558174419860476169512723639298740417844829343257313418806502804450100717740500487881079177164902929445249622611530725671470573250104538481758521636278381661070823345670962604948834098383382143138083862888779374583920399735803226878232463158270725615615694469966728763174338217417621175483399658185211347412082661225560273146699036452349326195721975449070091744440443753740095399298065307035522444219713173062657994973946171247350908767592174203921011108976651133897039693012154526310935804736905926615723500973842281654247662985619642131868670824450574795344737521057750347333182353130814534031417088832697719276719030602645319312239227476985873693990003287208049834063612680745069116875375580735247558755042215915923539590416019316809393176889785316655873707013358909384870816538800822775432537762086028489062674384641090955131013109207292518466610821687739260192263539906254233971723357303456329311143833725207707606098314405873410900630805010250531618539340177184022792641135032166488454393639161352744930805233482494874933245119339615687520842343486197598160543389749514732037986855734956819314997033755222969427309176105746099895209930655933732263968186519246834296852432)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [1860289491531293876996270062622813670665130607799767332979112225536602156168226560]
def s12 := Replay.carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 257 s11 9728 (Replay.Compact.unpack 257 9728 9159812794121436511183630508520264283840062024279075015957938936496074556771685756139273684096641403684057149979698549427334181637758511629488392909756072929341435879477960016923399948318692224443878227050406134424456336071268229305245185957424992949617883578006046935729584592030663374676101132660036073710230559929972343018674789651065038790976104591915894779292608169582397475697046447475659297924203492983877741930368433666274696915103604307130719926858987157619144724205901845802388784740645216861694384867417158948233796039004576955824521015696397789589910033755927610943827891184352665542369689093093737436194698902445111939285443189853751188904363398654323818016179274150131959232269861539463866494686234397787299084447487664349423285125790478794644738587326805635906382795064079700672213516507114712261479614550109847998815738755394586860757632044474796073532909090708819660991728830264526325160263369246555179914592824776574966005986144837030506894115266762449792744228288486479488731562404883534549754573431819146209078148560100346849010330002111716014850636865825871509371580185405124490262183806391083445175146371393179638009644447329765581335830206830958484571643525845516190521727904555218713545849290216833160160035028396531598160704005896220446518300320645408708181501746460310149313280991908411871817222451623352318860359466966279495811045390418342292723970205264037987571634810)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 3618503004345704444194788602606434537944638514841555524368222196703657198168 := by
  have h := step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))) 9984
  rw [show get s12 9984 = 3618503004345704444194788602606434537944638514841555524368222196703657198168 by decide +kernel] at h
  exact h
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
theorem unit27 {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
set_option maxHeartbeats 2000000 in
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 3618503004345704444194788602606434537944638514841555524368222196703657198168)
    (b1 : f 1 = true)
    (b2 : f 2 = false)
    (b3 : f 3 = false)
    (b4 : f 4 = true)
    (b12 : f 12 = true)
    (b13 : f 13 = true)
    (b15 : f 15 = true)
    (b20 : f 20 = true)
    (b22 : f 22 = true)
    (b26 : f 26 = true)
    (b29 : f 29 = false)
    (b49 : f 49 = true)
    (b51 : f 51 = true)
    (b61 : f 61 = true)
    (b65 : f 65 = true)
    (b77 : f 77 = true)
    (b86 : f 86 = true)
    (b90 : f 90 = true)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 258 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 3618503004345704444194788602606434537944638514841555524368222196703657198168 < 2^258 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 258, (3618503004345704444194788602606434537944638514841555524368222196703657198168 : Nat).testBit z.val → z.val=3 ∨ z.val=4 ∨ z.val=6 ∨ z.val=9 ∨ z.val=25 ∨ z.val=27 ∨ z.val=31 ∨ z.val=41 ∨ z.val=45 ∨ z.val=53 ∨ z.val=58 ∨ z.val=99 ∨ z.val=103 ∨ z.val=123 ∨ z.val=131 ∨ z.val=155 ∨ z.val=173 ∨ z.val=181 ∨ z.val=227 ∨ z.val=251 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b2,b3,b4,b12,b13,b15,b20,b22,b26,b29,b49,b51,b61,b65,b77,b86,b90,b113,b125] at ok
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1.H3 := by
  intro d mem z inj adj ends l holes seen dbl _s _n orient j0 j1 j2 j3 j4 j5 j6 j7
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
  have result := Reuse27.last (plus l z d) (Reuse27.link hp orient incl fit)
  have b1 : plus l z d 1 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 0 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 0 0) (portPin (p:=z) (d:=d) (t:=l) hp 0 0 ins (by decide))
  have b2 : plus l z d 2 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 2 = true ↔ (∃ i,(z i).2.val=1 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 1 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j4.mp (eq.mp a))
  have b3 : plus l z d 3 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 3 = true ↔ (∃ i,(z i).2.val=2 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 2 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j2.mp (eq.mp a))
  have b4 : plus l z d 4 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 4 = true ↔ (∃ i,(z i).2.val=3 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 3 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j1.mpr trivial)
  have b12 : plus l z d 12 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 12 = true ↔ (∃ i,(z i).2.val=11 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 11 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j3.mpr trivial)
  have b13 : plus l z d 13 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 12 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 12 0) (portPin (p:=z) (d:=d) (t:=l) hp 12 0 ins (by decide))
  have b15 : plus l z d 15 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 15 = true ↔ (∃ i,(z i).2.val=14 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 14 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j6.mpr trivial)
  have b20 : plus l z d 20 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 20 = true ↔ (∃ i,(z i).2.val=19 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 19 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j5.mpr trivial)
  have b22 : plus l z d 22 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 21 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 21 0) (portPin (p:=z) (d:=d) (t:=l) hp 21 0 ins (by decide))
  have b26 : plus l z d 26 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 25 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 25 0) (portPin (p:=z) (d:=d) (t:=l) hp 25 0 ins (by decide))
  have b29 : plus l z d 29 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 29 = true ↔ (∃ i,(z i).2.val=28 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j7.mp (eq.mp a))
  have b49 : plus l z d 49 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 48 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 48 0) (portPin (p:=z) (d:=d) (t:=l) hp 48 0 ins (by decide))
  have b51 : plus l z d 51 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 51 = true ↔ (∃ i,(z i).2.val=50 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 50 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j0.mpr trivial)
  have b61 : plus l z d 61 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 60 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 60 0) (portPin (p:=z) (d:=d) (t:=l) hp 60 0 ins (by decide))
  have b65 : plus l z d 65 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 0 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 0 1) (portPin (p:=z) (d:=d) (t:=l) hp 0 1 ins (by decide))
  have b77 : plus l z d 77 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 12 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 12 1) (portPin (p:=z) (d:=d) (t:=l) hp 12 1 ins (by decide))
  have b86 : plus l z d 86 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 21 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 21 1) (portPin (p:=z) (d:=d) (t:=l) hp 21 1 ins (by decide))
  have b90 : plus l z d 90 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 25 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 25 1) (portPin (p:=z) (d:=d) (t:=l) hp 25 1 ins (by decide))
  have b113 : plus l z d 113 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 48 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 48 1) (portPin (p:=z) (d:=d) (t:=l) hp 48 1 ins (by decide))
  have b125 : plus l z d 125 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 60 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 60 1) (portPin (p:=z) (d:=d) (t:=l) hp 60 1 ins (by decide))
  exact block27 (plus l z d) result b1 b2 b3 b4 b12 b13 b15 b20 b22 b26 b29 b49 b51 b61 b65 b77 b86 b90 b113 b125
