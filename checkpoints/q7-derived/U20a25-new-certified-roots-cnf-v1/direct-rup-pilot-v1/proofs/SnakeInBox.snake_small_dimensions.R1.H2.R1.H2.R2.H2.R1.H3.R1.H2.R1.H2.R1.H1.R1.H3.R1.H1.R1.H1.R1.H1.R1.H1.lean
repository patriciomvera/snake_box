import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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


namespace Q7RupNew
open ReplayFast
def Bad (f : Nat → Bool) (m : Nat) := ∀ i, m.testBit i = true → f (i/2) ≠ (i%2 == 0)
def outside (m a : Nat) : Nat := m ^^^ (m &&& a)
def other (k : Nat) : Nat := if k%2=0 then k+1 else k-1
def augment (a k : Nat) := a ||| 2^(other k)
theorem bad_of_not_sat {f : Nat → Bool} {m : Nat} (h : ¬ Replay.Sat f m) : Bad f m := by
  intro i hi he
  exact h ⟨i,hi,he⟩
theorem bad_extend {f : Nat → Bool} {a : Nat} (h : Bad f a) {k : Nat}
    (trueLit : f (k/2) = (k%2 == 0)) : Bad f (augment a k) := by
  intro i hi he
  simp only [augment,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true] at hi
  rcases hi with hOld|hNew
  · exact h i hOld he
  · have hh := of_decide_eq_true hNew
    subst i
    unfold other at he
    split at he
    · have eq : (k+1)/2 = k/2 := by omega
      have mod : (k+1)%2 = 1 := by omega
      rw [eq,mod] at he
      simp_all
    · have eq : (k-1)/2 = k/2 := by omega
      have mod : (k-1)%2 = 0 := by omega
      rw [eq,mod] at he
      simp_all
theorem outside_bit {m a i : Nat} (hm : m.testBit i = true) (ha : a.testBit i = false) :
    (outside m a).testBit i = true := by
  simp [outside,Nat.testBit_xor,Nat.testBit_and,hm,ha]
theorem conflict {f : Nat → Bool} {m a : Nat} (hs : Replay.Sat f m) (hb : Bad f a)
    (eq : outside m a = 0) : False := by
  obtain ⟨i,hi,he⟩ := hs
  cases b : a.testBit i
  · have t := outside_bit hi b
    simp [eq] at t
  · exact hb i b he
theorem unit {f : Nat → Bool} {m a k : Nat} (hs : Replay.Sat f m) (hb : Bad f a)
    (eq : outside m a = 2^k) : f (k/2) = (k%2 == 0) := by
  obtain ⟨i,hi,he⟩ := hs
  cases b : a.testBit i
  · have z := outside_bit hi b
    rw [eq,Nat.testBit_two_pow] at z
    have h := of_decide_eq_true z
    subst i; exact he
  · exact False.elim (hb i b he)

theorem strip_sound {f : Nat → Bool} {m a : Nat} (h : Replay.Sat f m) (hb : Bad f a) :
    Replay.Sat f (outside m a) := by
  obtain ⟨i,hi,he⟩ := h
  cases b : a.testBit i
  · exact ⟨i,outside_bit hi b,he⟩
  · exact False.elim (hb i b he)
def rup : Nat → Store4 → Nat → Nat → Bool
 | 0,_,_,_ => false
 | n+1,s,a,code =>
   let m := get4 s (code%32768)
   let d := outside m a
   if d=0 then true
   else let k := d.log2
        d == 2^k && rup n s (augment a k) (code/32768)
theorem rup_bad {f : Nat → Bool} (n : Nat) (s : Store4) (h : Good4 f s)
    (a code : Nat) (bad : Bad f a) (ok : rup n s a code = true) : False := by
  induction n generalizing a code with
  | zero => simp [rup] at ok
  | succ n ih =>
    simp only [rup] at ok
    split at ok
    · rename_i z
      exact conflict (h _) bad z
    rename_i nz
    obtain ⟨eq,rest⟩ := Bool.and_eq_true_iff.mp ok
    have t := unit (h (code%32768)) bad (beq_iff_eq.mp eq)
    exact ih _ _ (bad_extend bad t) rest
theorem rup_sound {f : Nat → Bool} (n : Nat) (s : Store4) (h : Good4 f s)
    (a code : Nat) (ok : rup n s a code = true) : Replay.Sat f a := by
  apply Classical.byContradiction
  intro no
  exact rup_bad n s h a code (bad_of_not_sat no) ok


structure Step where
  slot : Nat
  word : Nat
  count : Nat
  code : Nat
def val (word : Nat) := Replay.readBits 64 word
def run : Nat → Store4 → List Step → Bool × Store4
  | _, s, [] => (true, s)
  | depth, s, t::ts =>
    if rup t.count s (val t.word) t.code = true then
      run depth (put4 depth s t.slot (val t.word)) ts
    else (false, s)
theorem run_good {f : Nat → Bool} (depth : Nat) (s : Store4) (h : Good4 f s)
    (ts : List Step) (ok : (run depth s ts).1 = true) :
    Good4 f (run depth s ts).2 := by
  induction ts generalizing s with
  | nil => simpa [run] using h
  | cons t ts ih =>
    by_cases he : rup t.count s (val t.word) t.code = true
    · simp only [run, he, if_true] at ok ⊢
      exact ih _ (put4_sound depth h t.slot (rup_sound t.count s h (val t.word) t.code he)) ok
    · simp [run, he] at ok
end Q7RupNew

namespace Q7.VReach.U20a25RupPilot
open CertV Q7.Orbit001247 Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 40 v)
private def stLLLLL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x7e83741aa09d)) (.fork (leaf 0x2f81640ae053) (leaf 0x34ada41))) (.fork (.fork (leaf 0x9302980cc036017009c044006) (leaf 0xab01fa07d)) (.fork (leaf 0x43c183) (leaf 0x37ae137)))) (.fork (.fork (.fork (leaf 0x8802400a0030010004401c008) (leaf 0x4481fd)) (.fork (leaf 0x35818c09602b) (leaf 0x6c83612311))) (.fork (.fork (leaf 0x3c80e406a019) (leaf 0x65db2be2c3)) (leaf 0x7882c415e091)))) (.fork (.fork (.fork (.fork (leaf 0x414105) (leaf 0xf403e01d20e60720320150068)) (.fork (leaf 0x41c163) (leaf 0x358dab1))) (.fork (.fork (leaf 0x1f80bc056027) (leaf 0xbf019804c)) (leaf 0x6d82ec13601b))) (.fork (.fork (.fork (leaf 0x410119) (leaf 0x9b817e03f)) (.fork (leaf 0x3c81dc0ae037) (leaf 0x6df36ca321))) (.fork (.fork (leaf 0xa603300d805c028013408800c) (leaf 0x33f99e7)) (leaf 0x748364192089)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0,20,40,48,25] ⊆ d) (fit : Fit [0,20,40,48,25] [(12,26),(12,37),(12,38),(12,60),(26,31),(31,47)] d)
    (bad : Q7RupNew.Bad (plus t p d) 0x100000001000000000100004000000001000000010000000000000000) : Claims (plus t p d) stLLLLL :=
  ⟨⟨⟨⟨⟨(Q7RupNew.strip_sound (carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (monoC true 14 5 (by decide)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (bothC h 61 (by decide)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (endC h 26 true (by decide)) bad)⟩⟩⟩,⟨⟨⟨(Q7RupNew.strip_sound (carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 37, 21] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (incC true 23 47 7 (by decide +kernel)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (incC true 4 8 3 (by decide +kernel)) bad)⟩,(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 72, 120] (by decide)) (by decide +kernel)) bad)⟩⟩⟩,⟨⟨⟨⟨(Q7RupNew.strip_sound (carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (monoC true 19 6 (by decide)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (missingC h 37 (by decide)) (by decide +kernel)) bad)⟩,(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel)) bad)⟩⟩,⟨⟨⟨(Q7RupNew.strip_sound (carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (bothC h 30 (by decide)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (incC true 27 55 9 (by decide +kernel)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (monoC true 10 4 (by decide)) bad)⟩,(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 100 [108, 116, 68] (by decide)) (by decide +kernel)) bad)⟩⟩⟩⟩
private def stLLLLR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x45820c016003) (leaf 0x7683a41ca0e3)) (.fork (leaf 0x3d816c0a601b) (leaf 0x6a1b4de2f3))) (.fork (.fork (leaf 0x5580ec05a02b) (leaf 0x56c006)) (leaf 0x438189))) (.fork (.fork (.fork (leaf 0xf806402e007) (leaf 0x49609a)) (.fork (leaf 0xb803c010007103701a00a0030) (leaf 0x6d3b66e317))) (.fork (.fork (leaf 0x2b812408e007) (leaf 0x66e33422cf)) (leaf 0x5f82ec15609b)))) (.fork (.fork (.fork (.fork (leaf 0x15803c016003) (leaf 0x7c83d41aa0b5)) (.fork (leaf 0x3c81a40ce029) (leaf 0x35e9adf))) (.fork (.fork (leaf 0x5a81d406a025) (leaf 0x32602b7)) (leaf 0x5782b415602b))) (.fork (.fork (.fork (leaf 0x8e02700b803c010007402800c) (leaf 0x289)) (.fork (leaf 0x428179) (leaf 0x377dba9))) (.fork (.fork (leaf 0x69816c0ae053) (leaf 0x344da11)) (leaf 0x79835c1a6053)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0,20,40,48,25] ⊆ d) (fit : Fit [0,20,40,48,25] [(12,26),(12,37),(12,38),(12,60),(26,31),(31,47)] d)
    (bad : Q7RupNew.Bad (plus t p d) 0x100000001000000000100004000000001000000010000000000000000) : Claims (plus t p d) stLLLLR :=
  ⟨⟨⟨⟨⟨(Q7RupNew.strip_sound (carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (incC true 16 32 7 (by decide +kernel)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 21 [22, 29, 85] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (missingC h 2 (by decide)) (by decide +kernel)) bad)⟩,(Q7RupNew.strip_sound (carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 1 0 (by decide)) (by decide +kernel)) bad)⟩⟩,⟨⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (dblC h 12 1 (by decide)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (incC true 25 50 8 (by decide +kernel)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (incC true 7 14 3 (by decide +kernel)) bad)⟩,(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 85, 77] (by decide)) (by decide +kernel)) bad)⟩⟩⟩,⟨⟨⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 21] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (monoC true 21 7 (by decide)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 58, 90] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (incC true 1 2 1 (by decide +kernel)) bad)⟩,(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 21] (by decide)) (by decide +kernel)) bad)⟩⟩,⟨⟨⟨(Q7RupNew.strip_sound (carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (monoC true 30 9 (by decide)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 105] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (monoC true 12 3 (by decide)) bad)⟩,(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 105 [107, 121, 41] (by decide)) (by decide +kernel)) bad)⟩⟩⟩⟩
private def stLLLRL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x34) (leaf 0x7583941c6063)) (.fork (leaf 0x3c81640ae019) (leaf 0x69b34aa2f1))) (.fork (.fork (leaf 0x9402a00d003801800a404c024) (leaf 0x9c04ce24a)) (.fork (leaf 0x45c183) (leaf 0x37ae171)))) (.fork (.fork (.fork (leaf 0x298054026003) (leaf 0x23d)) (.fork (leaf 0x3881bc0ce04f) (leaf 0x3671b23))) (.fork (.fork (leaf 0x31814c086003) (leaf 0x334198b)) (leaf 0x45c1b1)))) (.fork (.fork (.fork (.fork (leaf 0x2480a4012007) (leaf 0x4381f1)) (.fork (leaf 0x37819c0c6027) (leaf 0x35bdac9))) (.fork (.fork (leaf 0x3880c405a011) (leaf 0xc681d406a)) (leaf 0x4581a7))) (.fork (.fork (.fork (leaf 0x4d80ec03e01b) (leaf 0x9e819604b)) (.fork (leaf 0x4081e40d2039) (leaf 0x6e536fa323))) (.fork (.fork (leaf 0x288134092011) (leaf 0x34259fd)) (leaf 0x4601cd)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0,20,40,48,25] ⊆ d) (fit : Fit [0,20,40,48,25] [(12,26),(12,37),(12,38),(12,60),(26,31),(31,47)] d)
    (bad : Q7RupNew.Bad (plus t p d) 0x100000001000000000100004000000001000000010000000000000000) : Claims (plus t p d) stLLLRL :=
  ⟨⟨⟨⟨⟨(Q7RupNew.strip_sound (carry (portPin h 25 0 (sub (by decide)) (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (incC true 15 31 5 (by decide +kernel)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (pc (p:=p) (t:=t) fit [26] [12, 31] (by decide +kernel)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (endC h 55 true (by decide)) bad)⟩⟩⟩,⟨⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 1, 41] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (pc (p:=p) (t:=t) fit [5] [] (by decide +kernel)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (monoC true 24 8 (by decide)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (monoC true 6 2 (by decide)) bad)⟩,(Q7RupNew.strip_sound (carry (bitC h (total t) (fun {_ _} b => beforeF b) 23 1 5 (by decide)) (by decide +kernel)) bad)⟩⟩⟩,⟨⟨⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (monoC true 20 7 (by decide)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (missingC h 52 (by decide)) (by decide +kernel)) bad)⟩,(Q7RupNew.strip_sound (carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 4 (by decide)) (by decide +kernel)) bad)⟩⟩,⟨⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (bothC h 36 (by decide)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 60 [64, 52, 28] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (incC true 28 56 10 (by decide +kernel)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (monoC true 11 4 (by decide)) bad)⟩,(Q7RupNew.strip_sound (carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)) bad)⟩⟩⟩⟩
private def stLLLRR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x6802400a003) (leaf 0x7883a41ca0c9)) (.fork (leaf 0x7181cc0ce063) (leaf 0x6a7b50e2f9))) (.fork (.fork (leaf 0x5581ac05600b) (leaf 0xb60150028)) (leaf 0x69826c126083))) (.fork (.fork (.fork (leaf 0x2c80e4032009) (leaf 0x257)) (.fork (leaf 0x3c81d40ca035) (leaf 0x36cdb51))) (.fork (.fork (leaf 0xa403200d0058028012408c044) (leaf 0x675337a2d3)) (leaf 0x4481c1)))) (.fork (.fork (.fork (.fork (leaf 0xf804401e007) (leaf 0x4401f9)) (.fork (leaf 0x3c81c40d2049) (leaf 0x3615af5))) (.fork (.fork (leaf 0x5b80dc04e017) (leaf 0x32bd949)) (leaf 0x7582ec15602b))) (.fork (.fork (.fork (leaf 0x1a80b4052025) (leaf 0xa801e2071)) (.fork (leaf 0xbf03f810007f03d01d80dc03e) (leaf 0x6f6378232f))) (.fork (.fork (leaf 0x6d834c0b6053) (leaf 0x3481a2b)) (leaf 0x7c83641ae0c9)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0,20,40,48,25] ⊆ d) (fit : Fit [0,20,40,48,25] [(12,26),(12,37),(12,38),(12,60),(26,31),(31,47)] d)
    (bad : Q7RupNew.Bad (plus t p d) 0x100000001000000000100004000000001000000010000000000000000) : Claims (plus t p d) stLLLRR :=
  ⟨⟨⟨⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (incC true 17 35 8 (by decide +kernel)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 21 [5, 53, 85] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (missingC h 19 (by decide)) (by decide +kernel)) bad)⟩,(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel)) bad)⟩⟩,⟨⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 12 [4, 28, 44] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (monoC true 26 9 (by decide)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (incC true 8 16 6 (by decide +kernel)) bad)⟩,(Q7RupNew.strip_sound (carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel)) bad)⟩⟩⟩,⟨⟨⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (monoC true 22 7 (by decide)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 27 [19, 11, 91] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (monoC true 3 2 (by decide)) bad)⟩,(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 85 [93, 117, 21] (by decide)) (by decide +kernel)) bad)⟩⟩,⟨⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (bothC h 55 (by decide)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59, 55, 31, 127] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (incC true 31 62 11 (by decide +kernel)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 45, 105, 109] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (monoC true 13 5 (by decide)) bad)⟩,(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel)) bad)⟩⟩⟩⟩
private def stLLRLL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x4481e1)) (.fork (leaf 0x3b815c0a6047) (leaf 0x34b5a45))) (.fork (.fork (leaf 0x42c127) (leaf 0xac0202081)) (.fork (leaf 0x44c183) (leaf 0x37ae14f)))) (.fork (.fork (.fork (leaf 0x410111) (leaf 0x4581ff)) (.fork (leaf 0x3e81c40da04d) (leaf 0x6c9361a311))) (.fork (.fork (leaf 0x3d80ec05601b) (leaf 0x3319977)) (leaf 0x7882c4152091)))) (.fork (.fork (.fork (.fork (leaf 0x148044012007) (leaf 0x7d83ac1c60ab)) (.fork (leaf 0x34819c0c6047) (leaf 0x3595ab5))) (.fork (.fork (leaf 0x3880c405e029) (leaf 0xc281b405a)) (leaf 0x45c19b))) (.fork (.fork (.fork (leaf 0x42c119) (leaf 0x9d018a045)) (.fork (leaf 0x4081e40ee069) (leaf 0x6e036d2321))) (.fork (.fork (leaf 0x41814f) (leaf 0x34019eb)) (leaf 0x68833c19a0cb)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0,20,40,48,25] ⊆ d) (fit : Fit [0,20,40,48,25] [(12,26),(12,37),(12,38),(12,60),(26,31),(31,47)] d)
    (bad : Q7RupNew.Bad (plus t p d) 0x100000001000000000100004000000001000000010000000000000000) : Claims (plus t p d) stLLRLL :=
  ⟨⟨⟨⟨⟨(Q7RupNew.strip_sound (carry (portPin h 40 0 (sub (by decide)) (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 43 [41, 35, 59] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (monoC true 14 7 (by decide)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 5 (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (bothC h 63 (by decide)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (endC h 38 true (by decide)) bad)⟩⟩⟩,⟨⟨⟨(Q7RupNew.strip_sound (carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 4 (by decide)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 38] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (incC true 23 47 9 (by decide +kernel)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (monoC true 5 3 (by decide)) bad)⟩,(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 88 [84, 72, 120] (by decide)) (by decide +kernel)) bad)⟩⟩⟩,⟨⟨⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (monoC true 19 8 (by decide)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 20, 56] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (missingC h 44 (by decide)) (by decide +kernel)) bad)⟩,(Q7RupNew.strip_sound (carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel)) bad)⟩⟩,⟨⟨⟨(Q7RupNew.strip_sound (carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (bothC h 33 (by decide)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (incC true 27 55 11 (by decide +kernel)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 2 (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (monoC true 10 6 (by decide)) bad)⟩,(Q7RupNew.strip_sound (carry (cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)) (by decide +kernel)) bad)⟩⟩⟩⟩
private def stLLRLR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x41a20b) (leaf 0x7c83a41ce0c9)) (.fork (leaf 0x71819c0ca063) (leaf 0x6a6b5062f9))) (.fork (.fork (leaf 0x5580bc05600b) (leaf 0x590018)) (leaf 0xc60330138090046822810800c))) (.fork (.fork (.fork (leaf 0x2b806402e007) (leaf 0x24f)) (.fork (leaf 0x3b81cc0c6053) (leaf 0x6d4b676317))) (.fork (.fork (leaf 0xa403200d0058028012408c008) (leaf 0x66f334a2cf)) (leaf 0xdf03f817e0ba05b02b813c03e)))) (.fork (.fork (.fork (.fork (leaf 0x16804401a005) (leaf 0xfc04001f20f60740360170078)) (.fork (leaf 0x3881a40ca029) (leaf 0x35f1ae3))) (.fork (.fork (leaf 0x40c135) (leaf 0x3291933)) (leaf 0x5d82bc15602b))) (.fork (.fork (.fork (leaf 0xf806c02e00f) (leaf 0xa601d2069)) (.fork (leaf 0xbe03f010007d03d01b00b803c) (leaf 0x6f0b75632d))) (.fork (.fork (leaf 0x69816c0a6013) (leaf 0x345da19)) (leaf 0x79834c126053)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0,20,40,48,25] ⊆ d) (fit : Fit [0,20,40,48,25] [(12,26),(12,37),(12,38),(12,60),(26,31),(31,47)] d)
    (bad : Q7RupNew.Bad (plus t p d) 0x100000001000000000100004000000001000000010000000000000000) : Claims (plus t p d) stLLRLR :=
  ⟨⟨⟨⟨⟨(Q7RupNew.strip_sound (carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (incC true 17 35 6 (by decide +kernel)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 21 [23, 5, 85] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (missingC h 11 (by decide)) (by decide +kernel)) bad)⟩,(Q7RupNew.strip_sound (carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel)) bad)⟩⟩,⟨⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (pc (p:=p) (t:=t) fit [14] [] (by decide +kernel)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 41] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (incC true 25 50 10 (by decide +kernel)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (incC true 7 14 5 (by decide +kernel)) bad)⟩,(Q7RupNew.strip_sound (carry (low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide)) (by decide +kernel)) bad)⟩⟩⟩,⟨⟨⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (monoC true 21 9 (by decide)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (monoC true 2 2 (by decide)) bad)⟩,(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 85 [87, 93, 21] (by decide)) (by decide +kernel)) bad)⟩⟩,⟨⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (bothC h 51 (by decide)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (low h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54, 46, 30, 126] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (incC true 30 61 11 (by decide +kernel)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 41 [45, 9, 105] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (monoC true 12 7 (by decide)) bad)⟩,(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 105 [121, 73, 41] (by decide)) (by decide +kernel)) bad)⟩⟩⟩⟩
private def stLLRRL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x41804c00a003) (leaf 0x7983ac1c6063)) (.fork (leaf 0x3c8164092019) (leaf 0x69c34b22f1))) (.fork (.fork (leaf 0x414129) (leaf 0x85)) (leaf 0x3100c80480224108008))) (.fork (.fork (.fork (leaf 0x1a806402a005) (leaf 0x241)) (.fork (leaf 0x3f81bc09e02f) (leaf 0x6cf364a315))) (.fork (.fork (leaf 0x32812408a005) (leaf 0x669331a2cd)) (leaf 0x5c82dc16a0a9)))) (.fork (.fork (.fork (.fork (leaf 0x148064012005) (leaf 0x7b83cc1c60d3)) (.fork (leaf 0x3c81c40d2067) (leaf 0x6b8b596305))) (.fork (.fork (leaf 0x5a81d4072035) (leaf 0xcb01f807c)) (leaf 0x7883a41620a9))) (.fork (.fork (.fork (leaf 0x10807403600d) (leaf 0x4fe0ce)) (.fork (leaf 0xbc03e010007903b01d00b0038) (leaf 0x3755b95))) (.fork (.fork (leaf 0x69815c0aa053) (leaf 0x342da01)) (leaf 0x6d83541a6053)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0,20,40,48,25] ⊆ d) (fit : Fit [0,20,40,48,25] [(12,26),(12,37),(12,38),(12,60),(26,31),(31,47)] d)
    (bad : Q7RupNew.Bad (plus t p d) 0x100000001000000000100004000000001000000010000000000000000) : Claims (plus t p d) stLLRRL :=
  ⟨⟨⟨⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (incC true 15 31 7 (by decide +kernel)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel)) bad)⟩,(Q7RupNew.strip_sound (carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)) (by decide +kernel)) bad)⟩⟩,⟨⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (incC true 24 49 10 (by decide +kernel)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (incC true 6 13 4 (by decide +kernel)) bad)⟩,(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel)) bad)⟩⟩⟩,⟨⟨⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 105] (by decide)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (incC true 20 41 9 (by decide +kernel)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (missingC h 61 (by decide)) (by decide +kernel)) bad)⟩,(Q7RupNew.strip_sound (carry (cycle h (total t) (fun {_ _} b => beforeF b) [84, 88, 116, 120] (by decide)) (by decide +kernel)) bad)⟩⟩,⟨⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (dblC h 38 1 (by decide)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (monoC true 29 10 (by decide)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 105] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (monoC true 11 6 (by decide)) bad)⟩,(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 41] (by decide)) (by decide +kernel)) bad)⟩⟩⟩⟩
private def stLLRRR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 0xa803400a003) (leaf 0x7483941920a9)) (.fork (leaf 0x73838c0ce063) (leaf 0x6acb5362fd))) (.fork (.fork (leaf 0x1e80c405a02b) (leaf 0xba817403a)) (leaf 0x5d827413601b))) (.fork (.fork (.fork (leaf 0x4600b0038010006402c014) (leaf 0x261)) (.fork (leaf 0x3a81940aa035) (leaf 0x36d5b55))) (.fork (.fork (leaf 0xa503280d405a026012c08400a) (leaf 0x33d19d3)) (leaf 0xe203901a80c80628308108044)))) (.fork (.fork (.fork (.fork (leaf 0x87023809c02e00f003c014006) (leaf 0xfd03f81f80fb07903a81b40ba)) (.fork (leaf 0x4081e40e2069) (leaf 0x361daf9))) (.fork (.fork (leaf 0x1c80dc06a019) (leaf 0x658b2962c1)) (leaf 0xd603b01780b0056829011802c))) (.fork (.fork (.fork (leaf 0x1b80bc052027) (leaf 0xaa01f2079)) (.fork (leaf 0x49822c106003) (leaf 0x37ae119))) (.fork (.fork (leaf 0x2e81640aa053) (leaf 0x3489a2f)) (leaf 0x4601d9)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0,20,40,48,25] ⊆ d) (fit : Fit [0,20,40,48,25] [(12,26),(12,37),(12,38),(12,60),(26,31),(31,47)] d)
    (bad : Q7RupNew.Bad (plus t p d) 0x100000001000000000100004000000001000000010000000000000000) : Claims (plus t p d) stLLRRR :=
  ⟨⟨⟨⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 10] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (incC true 18 37 7 (by decide +kernel)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 30] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (missingC h 28 (by decide)) (by decide +kernel)) bad)⟩,(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)) (by decide +kernel)) bad)⟩⟩,⟨⟨⟨(Q7RupNew.strip_sound (carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (pc (p:=p) (t:=t) fit [23] [] (by decide +kernel)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (monoC true 26 11 (by decide)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (monoC true 9 5 (by decide)) bad)⟩,(Q7RupNew.strip_sound (carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel)) bad)⟩⟩⟩,⟨⟨⟨⟨(Q7RupNew.strip_sound (carry (low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (monoC true 22 9 (by decide)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (incC true 3 7 4 (by decide +kernel)) bad)⟩,(Q7RupNew.strip_sound (carry (low h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 94, 70, 118, 22] (by decide)) (by decide +kernel)) bad)⟩⟩,⟨⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (bothC h 59 (by decide)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (endC h 11 true (by decide)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (monoC true 13 7 (by decide)) bad)⟩,(Q7RupNew.strip_sound (carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 5 (by decide)) (by decide +kernel)) bad)⟩⟩⟩⟩
private def stLRLLL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x2a) (leaf 0x7f837c1ae09f)) (.fork (leaf 0x3b81640ae053) (leaf 0x34b1a43))) (.fork (.fork (leaf 0x410127) (leaf 0xab81fe07f)) (.fork (leaf 0x444183) (leaf 0x37ae149)))) (.fork (.fork (.fork (leaf 0x8802400600200088038018008) (leaf 0x4601fd)) (.fork (leaf 0x3881b40ca04d) (leaf 0x6c8b616311))) (.fork (.fork (leaf 0x1f80ec05601b) (leaf 0x65e32c22c3)) (leaf 0x7882c415a0a9)))) (.fork (.fork (.fork (.fork (leaf 0x13805c00e003) (leaf 0x7683ac1c60ab)) (.fork (leaf 0xb203900e806c0340194088024) (leaf 0x3591ab3))) (.fork (.fork (leaf 0x3780bc056027) (leaf 0xc101a8054)) (leaf 0x44819b))) (.fork (.fork (.fork (leaf 0x420119) (leaf 0x271)) (.fork (leaf 0x4081fc0f2077) (leaf 0x6dfb6ce321))) (.fork (.fork (leaf 0x40c14d) (leaf 0x33fd9e9)) (leaf 0x4441c9)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0,20,40,48,25] ⊆ d) (fit : Fit [0,20,40,48,25] [(12,26),(12,37),(12,38),(12,60),(26,31),(31,47)] d)
    (bad : Q7RupNew.Bad (plus t p d) 0x100000001000000000100004000000001000000010000000000000000) : Claims (plus t p d) stLRLLL :=
  ⟨⟨⟨⟨⟨(Q7RupNew.strip_sound (carry (portPin h 20 0 (sub (by decide)) (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 59] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (monoC true 14 6 (by decide)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (bothC h 62 (by decide)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (endC h 35 true (by decide)) bad)⟩⟩⟩,⟨⟨⟨(Q7RupNew.strip_sound (carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 38] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (incC true 23 47 8 (by decide +kernel)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 29 [31, 21, 13] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (incC true 4 8 4 (by decide +kernel)) bad)⟩,(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)) bad)⟩⟩⟩,⟨⟨⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 85] (by decide)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (monoC true 19 7 (by decide)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 55] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (missingC h 41 (by decide)) (by decide +kernel)) bad)⟩,(Q7RupNew.strip_sound (carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel)) bad)⟩⟩,⟨⟨⟨(Q7RupNew.strip_sound (carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (dblC h 31 0 (by decide)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (cycle h (total t) (fun {_ _} b => beforeF b) [59, 60, 63, 64] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (incC true 27 55 10 (by decide +kernel)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (monoC true 10 5 (by decide)) bad)⟩,(Q7RupNew.strip_sound (carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel)) bad)⟩⟩⟩⟩
private def stLRLLR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x40a203) (leaf 0x7883a41ce0c9)) (.fork (leaf 0x3f817c09e01f) (leaf 0x3531a83))) (.fork (.fork (leaf 0x5581ac05a02b) (leaf 0xb00120010)) (leaf 0x55826c116083))) (.fork (.fork (.fork (leaf 0x2b807c032017) (leaf 0x24d)) (.fork (leaf 0x41c171) (leaf 0x6d43672317))) (.fork (.fork (leaf 0x28813c092047) (leaf 0x66eb3462cf)) (leaf 0x7d82ec15609b)))) (.fork (.fork (.fork (.fork (leaf 0x2580ac016003) (leaf 0x7c83dc1ce0d7)) (.fork (leaf 0x3c81c40d2065) (leaf 0x35edae1))) (.fork (.fork (leaf 0x5c82d4072035) (leaf 0x328d931)) (leaf 0x5682ac11602b))) (.fork (.fork (.fork (leaf 0x10807c036017) (leaf 0x28d)) (.fork (leaf 0x4081f40da05d) (leaf 0x6f0375232d))) (.fork (.fork (leaf 0x69815c0a6013) (leaf 0x3455a15)) (leaf 0x79836c1a6053)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0,20,40,48,25] ⊆ d) (fit : Fit [0,20,40,48,25] [(12,26),(12,37),(12,38),(12,60),(26,31),(31,47)] d)
    (bad : Q7RupNew.Bad (plus t p d) 0x100000001000000000100004000000001000000010000000000000000) : Claims (plus t p d) stLRLLR :=
  ⟨⟨⟨⟨⟨(Q7RupNew.strip_sound (carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (monoC true 17 5 (by decide)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 21 [22, 53, 85] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (missingC h 7 (by decide)) (by decide +kernel)) bad)⟩,(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)) bad)⟩⟩,⟨⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (pc (p:=p) (t:=t) fit [13] [] (by decide +kernel)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (incC true 25 50 9 (by decide +kernel)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (incC true 7 14 4 (by decide +kernel)) bad)⟩,(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)) (by decide +kernel)) bad)⟩⟩⟩,⟨⟨⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 21, 37] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (monoC true 21 8 (by decide)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (monoC true 2 1 (by decide)) bad)⟩,(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 85 [86, 69, 21] (by decide)) (by decide +kernel)) bad)⟩⟩,⟨⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 62 [64, 54, 46] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (incC true 30 61 10 (by decide +kernel)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 41 [43, 9, 105] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (monoC true 12 5 (by decide)) bad)⟩,(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 105 [109, 121, 41] (by decide)) (by decide +kernel)) bad)⟩⟩⟩⟩
private def stLRLRL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x41801c00a003) (leaf 0x75839c1c6063)) (.fork (leaf 0x2c8154092019) (leaf 0x69bb4ae2f1))) (.fork (.fork (leaf 0x408129) (leaf 0x4fe267)) (.fork (leaf 0x6482a4122089) (leaf 0x37ae17d)))) (.fork (.fork (.fork (leaf 0x29806c026003) (leaf 0x23f)) (.fork (leaf 0x3f81c40de02f) (leaf 0x3675b25))) (.fork (.fork (leaf 0x328154092045) (leaf 0x668b3162cd)) (leaf 0x4581b7)))) (.fork (.fork (.fork (.fork (leaf 0x148044012005) (leaf 0x4581f1)) (.fork (leaf 0x3b819c0c6027) (leaf 0x35c1acb))) (.fork (.fork (leaf 0x5a80f4072035) (leaf 0xc881e4072)) (leaf 0x7482c4152089))) (.fork (.fork (.fork (leaf 0x4d816c07601b) (leaf 0x4fa04c)) (.fork (leaf 0xbc03e010007903b01a00b0038) (leaf 0x6e5b6fe323))) (.fork (.fork (leaf 0x388144092011) (leaf 0x34299ff)) (leaf 0x688334192091)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0,20,40,48,25] ⊆ d) (fit : Fit [0,20,40,48,25] [(12,26),(12,37),(12,38),(12,60),(26,31),(31,47)] d)
    (bad : Q7RupNew.Bad (plus t p d) 0x100000001000000000100004000000001000000010000000000000000) : Claims (plus t p d) stLRLRL :=
  ⟨⟨⟨⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (incC true 15 31 6 (by decide +kernel)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (pc (p:=p) (t:=t) fit [26, 38] [] (by decide +kernel)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (endC h 61 true (by decide)) bad)⟩⟩⟩,⟨⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (monoC true 24 9 (by decide)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (incC true 6 13 3 (by decide +kernel)) bad)⟩,(Q7RupNew.strip_sound (carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel)) bad)⟩⟩⟩,⟨⟨⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (monoC true 20 8 (by decide)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (missingC h 56 (by decide)) (by decide +kernel)) bad)⟩,(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 84 [88, 68, 116] (by decide)) (by decide +kernel)) bad)⟩⟩,⟨⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 13 [29, 45, 77] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (dblC h 37 0 (by decide)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (incC true 28 56 11 (by decide +kernel)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (monoC true 11 5 (by decide)) bad)⟩,(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel)) bad)⟩⟩⟩⟩
private def stLRLRR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x12802400a003) (leaf 0x7c83a41ca0c9)) (.fork (leaf 0xb101c80d4066032018c084022) (leaf 0x3561a9b))) (.fork (.fork (leaf 0x5d82ac07602b) (leaf 0xb7815c02e)) (leaf 0x438199))) (.fork (.fork (.fork (leaf 0x4600b0038010006402c008) (leaf 0x259)) (.fork (leaf 0x3e81d40ca035) (leaf 0x36d1b53))) (.fork (.fork (leaf 0x41c149) (leaf 0x33cd9d1)) (leaf 0x45c1c1)))) (.fork (.fork (.fork (.fork (leaf 0x17807c02200f) (leaf 0x4601f9)) (.fork (leaf 0x3881a4092029) (leaf 0x3619af7))) (.fork (.fork (leaf 0x5b81dc06e017) (leaf 0x32c194b)) (leaf 0xd503a81740ae05602ac14408a))) (.fork (.fork (.fork (leaf 0x3280d4052025) (leaf 0xa981ee077)) (.fork (leaf 0x4081fc0f2071) (leaf 0x37ae105))) (.fork (.fork (leaf 0x404153) (leaf 0x3485a2d)) (leaf 0x3b00f806c8350190058)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0,20,40,48,25] ⊆ d) (fit : Fit [0,20,40,48,25] [(12,26),(12,37),(12,38),(12,60),(26,31),(31,47)] d)
    (bad : Q7RupNew.Bad (plus t p d) 0x100000001000000000100004000000001000000010000000000000000) : Claims (plus t p d) stLRLRR :=
  ⟨⟨⟨⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 18] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (monoC true 18 6 (by decide)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 29, 85, 93] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (missingC h 22 (by decide)) (by decide +kernel)) bad)⟩,(Q7RupNew.strip_sound (carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel)) bad)⟩⟩,⟨⟨⟨(Q7RupNew.strip_sound (carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (monoC true 26 10 (by decide)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (monoC true 9 4 (by decide)) bad)⟩,(Q7RupNew.strip_sound (carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)) bad)⟩⟩⟩,⟨⟨⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (monoC true 22 8 (by decide)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 27 [11, 59, 91] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (monoC true 3 3 (by decide)) bad)⟩,(Q7RupNew.strip_sound (carry (low h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 81, 93, 69, 117] (by decide)) (by decide +kernel)) bad)⟩⟩,⟨⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 26, 50] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (bothC h 58 (by decide)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (endC h 1 true (by decide)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (monoC true 13 6 (by decide)) bad)⟩,(Q7RupNew.strip_sound (carry (low h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100, 124, 76, 44] (by decide)) (by decide +kernel)) bad)⟩⟩⟩⟩
private def stLRRLL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x4601e1)) (.fork (leaf 0x3c81640ae049) (leaf 0x34d5a55))) (.fork (.fork (leaf 0x9402a00d003801800a404c008) (leaf 0x9c04cc24a)) (.fork (leaf 0x454183) (leaf 0x37ae161)))) (.fork (.fork (.fork (leaf 0x41c111) (leaf 0x239)) (.fork (leaf 0x4081f40e206d) (leaf 0x366db21))) (.fork (.fork (leaf 0x3e80f406a01d) (leaf 0x331d979)) (leaf 0x6c01620ae05602a0120030)))) (.fork (.fork (.fork (.fork (leaf 0x148064012007) (leaf 0xf804001e20ee0740340160070)) (.fork (leaf 0x3b81bc0ce063) (leaf 0x35b9ac7))) (.fork (.fork (leaf 0x1880b4052011) (leaf 0xc501c8064)) (leaf 0x7182ac146083))) (.fork (.fork (.fork (leaf 0x4d80ec03a01b) (leaf 0x9e0192049)) (.fork (leaf 0x3c81d40d2059) (leaf 0x6e4b6f6323))) (.fork (.fork (leaf 0x38814409e011) (leaf 0x680b3d62dd)) (leaf 0xe603b01b80d0066831011804c)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0,20,40,48,25] ⊆ d) (fit : Fit [0,20,40,48,25] [(12,26),(12,37),(12,38),(12,60),(26,31),(31,47)] d)
    (bad : Q7RupNew.Bad (plus t p d) 0x100000001000000000100004000000001000000010000000000000000) : Claims (plus t p d) stLRRLL :=
  ⟨⟨⟨⟨⟨(Q7RupNew.strip_sound (carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (monoC true 15 4 (by decide)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (pc (p:=p) (t:=t) fit [] [12, 26, 31] (by decide +kernel)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (endC h 47 true (by decide)) bad)⟩⟩⟩,⟨⟨⟨(Q7RupNew.strip_sound (carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (cycle h (total t) (fun {_ _} b => beforeF b) [54, 56, 62, 64] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (monoC true 24 7 (by decide)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 14, 62] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (monoC true 5 4 (by decide)) bad)⟩,(Q7RupNew.strip_sound (carry (low h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84, 96, 72, 24] (by decide)) (by decide +kernel)) bad)⟩⟩⟩,⟨⟨⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (monoC true 20 6 (by decide)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (missingC h 49 (by decide)) (by decide +kernel)) bad)⟩,(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel)) bad)⟩⟩,⟨⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 29, 77] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (bothC h 35 (by decide)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 60 [58, 52, 44] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (incC true 28 56 9 (by decide +kernel)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (incC true 10 21 7 (by decide +kernel)) bad)⟩,(Q7RupNew.strip_sound (carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)) bad)⟩⟩⟩⟩
private def stLRRLR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x42a213) (leaf 0x74839c1920a9)) (.fork (leaf 0x7181cc0ca063) (leaf 0x6a7350a2f9))) (.fork (.fork (leaf 0x5580ec05600b) (leaf 0xb3813c01e)) (leaf 0x788344162091))) (.fork (.fork (.fork (leaf 0x10807c032017) (leaf 0x251)) (.fork (leaf 0x39818c0a6033) (leaf 0x36c9b4f))) (.fork (.fork (leaf 0xa403200d00500248118088008) (leaf 0x67433722d3)) (leaf 0x4381c1)))) (.fork (.fork (.fork (.fork (leaf 0x16807402200d) (leaf 0xfc04001f20f607a03a01b0078)) (.fork (leaf 0x3c81a40ca029) (leaf 0x3611af3))) (.fork (.fork (leaf 0x5b81dc07e037) (leaf 0x652b2662bb)) (leaf 0x7582bc15602b))) (.fork (.fork (.fork (leaf 0x108074032011) (leaf 0xa701da06d)) (.fork (leaf 0xbf03f80fe07a03b01b80bc03e) (leaf 0x6f5b77e32f))) (.fork (.fork (leaf 0x6a834c0aa053) (leaf 0x347da29)) (leaf 0x4601d3)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0,20,40,48,25] ⊆ d) (fit : Fit [0,20,40,48,25] [(12,26),(12,37),(12,38),(12,60),(26,31),(31,47)] d)
    (bad : Q7RupNew.Bad (plus t p d) 0x100000001000000000100004000000001000000010000000000000000) : Claims (plus t p d) stLRRLR :=
  ⟨⟨⟨⟨⟨(Q7RupNew.strip_sound (carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (incC true 17 35 7 (by decide +kernel)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 21 [29, 5, 85] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (missingC h 14 (by decide)) (by decide +kernel)) bad)⟩,(Q7RupNew.strip_sound (carry (cycle h (total t) (fun {_ _} b => beforeF b) [72, 88, 104, 120] (by decide)) (by decide +kernel)) bad)⟩⟩,⟨⟨⟨(Q7RupNew.strip_sound (carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 57 [49, 41, 25] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (monoC true 26 8 (by decide)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (incC true 8 16 4 (by decide +kernel)) bad)⟩,(Q7RupNew.strip_sound (carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)) bad)⟩⟩⟩,⟨⟨⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (monoC true 22 6 (by decide)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 27 [31, 59, 91] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (incC true 2 4 3 (by decide +kernel)) bad)⟩,(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 85 [87, 117, 21] (by decide)) (by decide +kernel)) bad)⟩⟩,⟨⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (bothC h 53 (by decide)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (low h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (incC true 31 62 10 (by decide +kernel)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 105, 106] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (monoC true 13 4 (by decide)) bad)⟩,(Q7RupNew.strip_sound (carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 5 (by decide)) (by decide +kernel)) bad)⟩⟩⟩⟩
private def stLRRRL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x41804c00e003) (leaf 0x4441e3)) (.fork (leaf 0x2f816c0a601b) (leaf 0x3509a6f))) (.fork (.fork (leaf 0x428129) (leaf 0x49802800c004)) (leaf 0x5882a4122089))) (.fork (.fork (.fork (leaf 0x1a807402a005) (leaf 0x247)) (.fork (leaf 0x4081c40a2031) (leaf 0x6d3366a317))) (.fork (.fork (leaf 0x33813c092047) (leaf 0x336d9a1)) (leaf 0x7c82e416a0a9)))) (.fork (.fork (.fork (.fork (leaf 0x2480a4012005) (leaf 0x79838c1a60b3)) (.fork (leaf 0x3881a40ce029) (leaf 0x35e5add))) (.fork (.fork (leaf 0x5a81d407a035) (leaf 0x32342b5)) (leaf 0x4581a9))) (.fork (.fork (.fork (leaf 0x2e808403a01b) (leaf 0x281)) (.fork (leaf 0xbc03e010007903b01d00d0058) (leaf 0x3759b97))) (.fork (.fork (leaf 0x6981cc0aa053) (leaf 0x3431a03)) (leaf 0x6a834c126053)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0,20,40,48,25] ⊆ d) (fit : Fit [0,20,40,48,25] [(12,26),(12,37),(12,38),(12,60),(26,31),(31,47)] d)
    (bad : Q7RupNew.Bad (plus t p d) 0x100000001000000000100004000000001000000010000000000000000) : Claims (plus t p d) stLRRRL :=
  ⟨⟨⟨⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 41, 13] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (monoC true 16 6 (by decide)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)) bad)⟩,(Q7RupNew.strip_sound (carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 84, 88] (by decide)) (by decide +kernel)) bad)⟩⟩,⟨⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 56 [64, 40, 24] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (incC true 25 50 7 (by decide +kernel)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (monoC true 7 2 (by decide)) bad)⟩,(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)) bad)⟩⟩⟩,⟨⟨⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 121 [113, 105, 89] (by decide)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (monoC true 21 6 (by decide)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (incC true 0 1 1 (by decide +kernel)) bad)⟩,(Q7RupNew.strip_sound (carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)) bad)⟩⟩,⟨⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (monoC true 29 11 (by decide)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 41 [42, 57, 105] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (monoC true 11 7 (by decide)) bad)⟩,(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 105 [106, 73, 41] (by decide)) (by decide +kernel)) bad)⟩⟩⟩⟩
private def stLRRRR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x408105) (leaf 0x7c83c41d20a9)) (.fork (leaf 0x40c163) (leaf 0x6ad353a2fd))) (.fork (.fork (leaf 0x3680f405a02b) (leaf 0xbc8184042)) (leaf 0x5d827c13601b))) (.fork (.fork (.fork (leaf 0x46007002000c8058028008) (leaf 0x4ce036)) (.fork (leaf 0x3c81dc0ce057) (leaf 0x36f5b65))) (.fork (.fork (leaf 0x41814b) (leaf 0x33d59d5)) (leaf 0x7483641920c7)))) (.fork (.fork (.fork (.fork (leaf 0x41810f) (leaf 0xfe04001fa0fa07a037017807c)) (.fork (leaf 0x3781ac0c602b) (leaf 0x363db09))) (.fork (.fork (leaf 0x1c80d4052019) (leaf 0x65d32ba2c3)) (leaf 0x5882bc152091))) (.fork (.fork (.fork (leaf 0x3380dc052027) (leaf 0x55607a)) (.fork (leaf 0x434183) (leaf 0x37ae129))) (.fork (.fork (leaf 0x3a81640aa053) (leaf 0x34a9a3f)) (leaf 0x6f836c1a609b)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0,20,40,48,25] ⊆ d) (fit : Fit [0,20,40,48,25] [(12,26),(12,37),(12,38),(12,60),(26,31),(31,47)] d)
    (bad : Q7RupNew.Bad (plus t p d) 0x100000001000000000100004000000001000000010000000000000000) : Claims (plus t p d) stLRRRR :=
  ⟨⟨⟨⟨⟨(Q7RupNew.strip_sound (carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 0 (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (incC true 18 37 8 (by decide +kernel)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 54] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (missingC h 32 (by decide)) (by decide +kernel)) bad)⟩,(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel)) bad)⟩⟩,⟨⟨⟨(Q7RupNew.strip_sound (carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (dblC h 26 0 (by decide)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (monoC true 27 8 (by decide)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (monoC true 9 6 (by decide)) bad)⟩,(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 116] (by decide)) (by decide +kernel)) bad)⟩⟩⟩,⟨⟨⟨⟨(Q7RupNew.strip_sound (carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 2 (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (low h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122, 110, 94, 62] (by decide)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 21] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (monoC true 23 6 (by decide)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (incC true 4 8 2 (by decide +kernel)) bad)⟩,(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 84, 72] (by decide)) (by decide +kernel)) bad)⟩⟩,⟨⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (dblC h 60 0 (by decide)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (endC h 19 true (by decide)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 58] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (monoC true 14 4 (by decide)) bad)⟩,(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 105, 77] (by decide)) (by decide +kernel)) bad)⟩⟩⟩⟩
private def stRLLLL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x4381dd)) (.fork (leaf 0x2c815c0a6047) (leaf 0x695b47e2eb))) (.fork (.fork (leaf 0x404127) (leaf 0x2ad)) (.fork (leaf 0x44221f) (leaf 0x37ae141)))) (.fork (.fork (.fork (leaf 0x8802400a0030010004401c00c) (leaf 0x4501fd)) (.fork (leaf 0x3e81c40da065) (leaf 0x3645b0d))) (.fork (.fork (leaf 0x1e80ec05601b) (leaf 0x32f1963)) (leaf 0x5882b4152091)))) (.fork (.fork (.fork (.fork (leaf 0xb802400e003) (leaf 0x4441e9)) (.fork (leaf 0x3481940c6045) (leaf 0x6b1b55e2ff))) (.fork (.fork (leaf 0x1780ac04e00f) (leaf 0xbf819c04e)) (leaf 0x43419b))) (.fork (.fork (.fork (leaf 0x414119) (leaf 0x26f)) (.fork (leaf 0xbb03d80fc07703901980ac036) (leaf 0x36fdb69))) (.fork (.fork (leaf 0xa603300b8050026812808800c) (leaf 0x67f33ca2dd)) (leaf 0x4381c9)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0,20,40,48,25] ⊆ d) (fit : Fit [0,20,40,48,25] [(12,26),(12,37),(12,38),(12,60),(26,31),(31,47)] d)
    (bad : Q7RupNew.Bad (plus t p d) 0x100000001000000000100004000000001000000010000000000000000) : Claims (plus t p d) stRLLLL :=
  ⟨⟨⟨⟨⟨(Q7RupNew.strip_sound (carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (incC true 14 28 5 (by decide +kernel)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (pc (p:=p) (t:=t) fit [61] [] (by decide +kernel)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (endC h 31 true (by decide)) bad)⟩⟩⟩,⟨⟨⟨(Q7RupNew.strip_sound (carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 62] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (monoC true 23 8 (by decide)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 29 [30, 21, 13] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (monoC true 4 4 (by decide)) bad)⟩,(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel)) bad)⟩⟩⟩,⟨⟨⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (incC true 19 38 6 (by decide +kernel)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 7] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (missingC h 38 (by decide)) (by decide +kernel)) bad)⟩,(Q7RupNew.strip_sound (carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel)) bad)⟩⟩,⟨⟨⟨(Q7RupNew.strip_sound (carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (low h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 51, 43, 27, 123] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (monoC true 27 10 (by decide)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (incC true 10 21 4 (by decide +kernel)) bad)⟩,(Q7RupNew.strip_sound (carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel)) bad)⟩⟩⟩⟩
private def stRLLLR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x49820c026003) (leaf 0x7c83c41d20e7)) (.fork (leaf 0x3e81740aa01d) (leaf 0x6a234e22f3))) (.fork (.fork (leaf 0x5580b405600b) (leaf 0xae811400a)) (leaf 0x558234116083))) (.fork (.fork (.fork (leaf 0x1b807c032017) (leaf 0x93013a01d)) (.fork (leaf 0xb803c00e206e03601a00a0030) (leaf 0x36a1b3b))) (.fork (.fork (leaf 0x33812408e007) (leaf 0x33759a5)) (leaf 0x5d82cc15609b)))) (.fork (.fork (.fork (.fork (leaf 0x15806c016003) (leaf 0x7e83d41aa0b5)) (.fork (leaf 0x34819c092029) (leaf 0x6bd35ba307))) (.fork (.fork (leaf 0x9a01d007803801a80c8048014) (leaf 0x64cb2362b7)) (leaf 0x5d82b415602b))) (.fork (.fork (.fork (leaf 0x40c11d) (leaf 0xa301ba05d)) (.fork (leaf 0x7d81fc0fa07b) (leaf 0x3781bab))) (.fork (.fork (leaf 0x6981cc0ae053) (leaf 0x3451a13)) (leaf 0x6b834c126053)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0,20,40,48,25] ⊆ d) (fit : Fit [0,20,40,48,25] [(12,26),(12,37),(12,38),(12,60),(26,31),(31,47)] d)
    (bad : Q7RupNew.Bad (plus t p d) 0x100000001000000000100004000000001000000010000000000000000) : Claims (plus t p d) stRLLLR :=
  ⟨⟨⟨⟨⟨(Q7RupNew.strip_sound (carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 9, 65, 73] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (incC true 16 32 8 (by decide +kernel)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 21 [22, 5, 85] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (missingC h 4 (by decide)) (by decide +kernel)) bad)⟩,(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 85] (by decide)) (by decide +kernel)) bad)⟩⟩,⟨⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (bothC h 13 (by decide)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (monoC true 25 9 (by decide)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 51, 3] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (monoC true 7 4 (by decide)) bad)⟩,(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 85, 77] (by decide)) (by decide +kernel)) bad)⟩⟩⟩,⟨⟨⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (incC true 21 42 7 (by decide +kernel)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (incC true 1 2 2 (by decide +kernel)) bad)⟩,(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 85 [86, 93, 21] (by decide)) (by decide +kernel)) bad)⟩⟩,⟨⟨⟨(Q7RupNew.strip_sound (carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (bothC h 45 (by decide)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (monoC true 30 10 (by decide)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 41 [43, 57, 105] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (monoC true 12 4 (by decide)) bad)⟩,(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 105 [107, 73, 41] (by decide)) (by decide +kernel)) bad)⟩⟩⟩⟩
private def stRLLRL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 0xb4) (leaf 0x7983941c6063)) (.fork (leaf 0x3c81640aa049) (leaf 0x34dda59))) (.fork (.fork (leaf 0x9402a00700300148098048008) (leaf 0xa404e2266)) (.fork (leaf 0x46222f) (leaf 0x37ae179)))) (.fork (.fork (.fork (leaf 0x29805c026003) (leaf 0x8f811e00f)) (.fork (leaf 0x3881bc0ce02f) (leaf 0x6ce3642315))) (.fork (.fork (leaf 0x26812408a005) (leaf 0x334598d)) (leaf 0x7a82e416a035)))) (.fork (.fork (.fork (.fork (leaf 0xc8044012005) (leaf 0x44c1f1)) (.fork (leaf 0x3b819c0c6047) (leaf 0x6b7b58e305))) (.fork (.fork (leaf 0x3880c4052011) (leaf 0xc801e0070)) (leaf 0x5882a414a089))) (.fork (.fork (.fork (leaf 0x4d816c03e01b) (leaf 0x27b)) (.fork (leaf 0xbc03e010007903a01a00b0038) (leaf 0x372db81))) (.fork (.fork (leaf 0x38814409a011) (leaf 0x684b3f62df)) (leaf 0x68833c192091)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0,20,40,48,25] ⊆ d) (fit : Fit [0,20,40,48,25] [(12,26),(12,37),(12,38),(12,60),(26,31),(31,47)] d)
    (bad : Q7RupNew.Bad (plus t p d) 0x100000001000000000100004000000001000000010000000000000000) : Claims (plus t p d) stRLLRL :=
  ⟨⟨⟨⟨⟨(Q7RupNew.strip_sound (carry (portPin h 25 1 (sub (by decide)) (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (monoC true 15 6 (by decide)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (pc (p:=p) (t:=t) fit [31] [26, 47] (by decide +kernel)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (endC h 59 true (by decide)) bad)⟩⟩⟩,⟨⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 1, 41] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (bothC h 6 (by decide)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (incC true 24 49 8 (by decide +kernel)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (monoC true 6 3 (by decide)) bad)⟩,(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)) bad)⟩⟩⟩,⟨⟨⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (incC true 20 41 7 (by decide +kernel)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 24 [20, 8, 56] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (missingC h 55 (by decide)) (by decide +kernel)) bad)⟩,(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 68] (by decide)) (by decide +kernel)) bad)⟩⟩,⟨⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (monoC true 28 11 (by decide)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (incC true 11 22 4 (by decide +kernel)) bad)⟩,(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel)) bad)⟩⟩⟩⟩
private def stRLLRR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 0xa802400a003) (leaf 0x7883a41ca0a9)) (.fork (leaf 0x7181cc0d6063) (leaf 0x355da99))) (.fork (.fork (leaf 0x5682ac05a02b) (leaf 0xb7015802c)) (leaf 0x440197))) (.fork (.fork (.fork (leaf 0x4600b00380100064028008) (leaf 0x960152029)) (.fork (leaf 0x3c81d40aa035) (leaf 0x6d9b69e31b))) (.fork (.fork (leaf 0x3c81a40b2049) (leaf 0x33c99cf)) (leaf 0x4581c1)))) (.fork (.fork (.fork (.fork (leaf 0x17804401e007) (leaf 0x4581f9)) (.fork (leaf 0x3c81c40d2029) (leaf 0x6c2b5e630b))) (.fork (.fork (leaf 0x5b81dc06e027) (leaf 0x657b28e2c1)) (leaf 0x7582ac11602b))) (.fork (.fork (.fork (leaf 0x1a80a404a005) (leaf 0x2a1)) (.fork (leaf 0xbf03f810007f03d01d80dc05e) (leaf 0x1bd9))) (.fork (.fork (leaf 0x79834c0e6053) (leaf 0x69034522e7)) (leaf 0x7c83641aa0c9)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0,20,40,48,25] ⊆ d) (fit : Fit [0,20,40,48,25] [(12,26),(12,37),(12,38),(12,60),(26,31),(31,47)] d)
    (bad : Q7RupNew.Bad (plus t p d) 0x100000001000000000100004000000001000000010000000000000000) : Claims (plus t p d) stRLLRR :=
  ⟨⟨⟨⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (monoC true 18 5 (by decide)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (missingC h 21 (by decide)) (by decide +kernel)) bad)⟩,(Q7RupNew.strip_sound (carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide)) (by decide +kernel)) bad)⟩⟩,⟨⟨⟨(Q7RupNew.strip_sound (carry (low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (bothC h 19 (by decide)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (incC true 26 52 9 (by decide +kernel)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (monoC true 9 3 (by decide)) bad)⟩,(Q7RupNew.strip_sound (carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)) bad)⟩⟩⟩,⟨⟨⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (incC true 22 44 7 (by decide +kernel)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 27 [19, 59, 91] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (incC true 3 7 2 (by decide +kernel)) bad)⟩,(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 85 [69, 117, 21] (by decide)) (by decide +kernel)) bad)⟩⟩,⟨⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 26, 2] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59, 55, 47, 127] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (limitC h true) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 57, 105, 121] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (incC true 13 26 5 (by decide +kernel)) bad)⟩,(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel)) bad)⟩⟩⟩⟩
private def stRLRLL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x4541e1)) (.fork (leaf 0x3b815c0a6017) (leaf 0x696b4862eb))) (.fork (.fork (leaf 0x9402a00d003801800a4048008) (leaf 0x2b1)) (.fork (leaf 0x452227) (leaf 0x37ae155)))) (.fork (.fork (.fork (leaf 0x418111) (leaf 0x8e0112009)) (.fork (leaf 0x3881b409a02d) (leaf 0x3669b1f))) (.fork (.fork (leaf 0x1e80d405a01d) (leaf 0x66332ea2c9)) (leaf 0x6c01e00b105702b0120030)))) (.fork (.fork (.fork (.fork (leaf 0x248044012007) (leaf 0x75838c1960ab)) (.fork (leaf 0x34819c0c6027) (leaf 0x35b5ac5))) (.fork (.fork (leaf 0x3880c405e011) (leaf 0x310)) (leaf 0x44019f))) (.fork (.fork (.fork (leaf 0x4d807c03a01b) (leaf 0x275)) (.fork (leaf 0x3c81dc0d2059) (leaf 0x3725b7d))) (.fork (.fork (leaf 0x38814409e049) (leaf 0x68033d22dd)) (leaf 0x4601cb)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0,20,40,48,25] ⊆ d) (fit : Fit [0,20,40,48,25] [(12,26),(12,37),(12,38),(12,60),(26,31),(31,47)] d)
    (bad : Q7RupNew.Bad (plus t p d) 0x100000001000000000100004000000001000000010000000000000000) : Claims (plus t p d) stRLRLL :=
  ⟨⟨⟨⟨⟨(Q7RupNew.strip_sound (carry (portPin h 40 1 (sub (by decide)) (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 43 [41, 59, 11] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (incC true 14 28 7 (by decide +kernel)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (endC h 41 true (by decide)) bad)⟩⟩⟩,⟨⟨⟨(Q7RupNew.strip_sound (carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (bothC h 3 (by decide)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (monoC true 24 6 (by decide)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (incC true 5 11 3 (by decide +kernel)) bad)⟩,(Q7RupNew.strip_sound (carry (low h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96, 72, 120, 24] (by decide)) (by decide +kernel)) bad)⟩⟩⟩,⟨⟨⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 101, 85] (by decide)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (monoC true 20 5 (by decide)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 8, 56] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (missingC h 47 (by decide)) (by decide +kernel)) bad)⟩,(Q7RupNew.strip_sound (carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 1 (by decide)) (by decide +kernel)) bad)⟩⟩,⟨⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 52, 44] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (monoC true 28 9 (by decide)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (incC true 10 21 6 (by decide +kernel)) bad)⟩,(Q7RupNew.strip_sound (carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)) (by decide +kernel)) bad)⟩⟩⟩⟩
private def stRLRLR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x42220f) (leaf 0x7c83a41ce0a9)) (.fork (leaf 0x7181ac0ca063) (leaf 0x3539a87))) (.fork (.fork (leaf 0x5581ac05e02b) (leaf 0xb3013801c)) (leaf 0x43c18d))) (.fork (.fork (.fork (leaf 0x2b80dc032017) (leaf 0x940142021)) (.fork (leaf 0x3d81cc0c6053) (leaf 0x6d5367a317))) (.fork (.fork (leaf 0xa403200d00580248118088008) (leaf 0x673b36e2d3)) (leaf 0x4581bf)))) (.fork (.fork (.fork (.fork (leaf 0x26804401a005) (leaf 0xfc04001f20f607a0360170078)) (.fork (leaf 0x3c81a40ca049) (leaf 0x6be35c2307))) (.fork (.fork (leaf 0x3b80dc066027) (leaf 0x65232622bb)) (leaf 0x5782ac11602b))) (.fork (.fork (.fork (leaf 0x10807c032011) (leaf 0x299)) (.fork (leaf 0xbe03f010007d03d01d00d805c) (leaf 0x37adbc1))) (.fork (.fork (leaf 0xa901c80b405602a014c084012) (leaf 0x3479a27)) (leaf 0xe903c81b40d606a034c184092)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0,20,40,48,25] ⊆ d) (fit : Fit [0,20,40,48,25] [(12,26),(12,37),(12,38),(12,60),(26,31),(31,47)] d)
    (bad : Q7RupNew.Bad (plus t p d) 0x100000001000000000100004000000001000000010000000000000000) : Claims (plus t p d) stRLRLR :=
  ⟨⟨⟨⟨⟨(Q7RupNew.strip_sound (carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (monoC true 17 7 (by decide)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 21 [23, 53, 85] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (missingC h 13 (by decide)) (by decide +kernel)) bad)⟩,(Q7RupNew.strip_sound (carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide)) (by decide +kernel)) bad)⟩⟩,⟨⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (bothC h 15 (by decide)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (incC true 25 50 11 (by decide +kernel)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (incC true 8 16 3 (by decide +kernel)) bad)⟩,(Q7RupNew.strip_sound (carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 4 (by decide)) (by decide +kernel)) bad)⟩⟩⟩,⟨⟨⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 38] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (incC true 21 42 9 (by decide +kernel)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 59] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (incC true 2 4 2 (by decide +kernel)) bad)⟩,(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 85 [87, 69, 21] (by decide)) (by decide +kernel)) bad)⟩⟩,⟨⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (low h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58, 54, 46, 126] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (monoC true 31 10 (by decide)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 45, 33, 57, 9] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (monoC true 13 3 (by decide)) bad)⟩,(Q7RupNew.strip_sound (carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 109, 97, 121, 73] (by decide)) (by decide +kernel)) bad)⟩⟩⟩⟩
private def stRLRRL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x41802c00e003) (leaf 0xf103c81d40e6072038c1840a2)) (.fork (leaf 0x2e816c0a601b) (leaf 0x6a0b4d62f3))) (.fork (.fork (leaf 0x41c129) (leaf 0x22c00c004)) (leaf 0x3100a80480224108008))) (.fork (.fork (.fork (leaf 0x2a80d4032015) (leaf 0x91812e017)) (.fork (leaf 0x3881bc0da051) (leaf 0x3699b37))) (.fork (.fork (leaf 0x32813408a005) (leaf 0x669b31e2cd)) (leaf 0x7c82e416e0b5)))) (.fork (.fork (.fork (.fork (leaf 0x248064012005) (leaf 0x7d83cc1c60d3)) (.fork (leaf 0x3881a40ce049) (leaf 0x35e1adb))) (.fork (.fork (leaf 0x5a80f406a025) (leaf 0xcb81fc07e)) (leaf 0x4441a9))) (.fork (.fork (.fork (leaf 0x1e808403a01b) (leaf 0xa001a2051)) (.fork (leaf 0xbc03e010007903b01d00d0038) (leaf 0x6eab726329))) (.fork (.fork (leaf 0x69816c0aa053) (leaf 0x685b3fe2df)) (leaf 0x7983541a6053)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0,20,40,48,25] ⊆ d) (fit : Fit [0,20,40,48,25] [(12,26),(12,37),(12,38),(12,60),(26,31),(31,47)] d)
    (bad : Q7RupNew.Bad (plus t p d) 0x100000001000000000100004000000001000000010000000000000000) : Claims (plus t p d) stRLRRL :=
  ⟨⟨⟨⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 41, 13] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (incC true 16 32 5 (by decide +kernel)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel)) bad)⟩,(Q7RupNew.strip_sound (carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)) (by decide +kernel)) bad)⟩⟩,⟨⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (bothC h 10 (by decide)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 40] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (monoC true 25 7 (by decide)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (incC true 6 13 5 (by decide +kernel)) bad)⟩,(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)) bad)⟩⟩⟩,⟨⟨⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (monoC true 21 5 (by decide)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 18, 90] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (missingC h 62 (by decide)) (by decide +kernel)) bad)⟩,(Q7RupNew.strip_sound (carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel)) bad)⟩⟩,⟨⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 30] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (bothC h 39 (by decide)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (incC true 29 59 10 (by decide +kernel)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 105] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (incC true 11 22 6 (by decide +kernel)) bad)⟩,(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 105 [106, 121, 41] (by decide)) (by decide +kernel)) bad)⟩⟩⟩⟩
private def stRLRRR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x82021008802400a0030010005) (leaf 0x7c83c41d20c9)) (.fork (leaf 0x404163) (leaf 0x3569a9f))) (.fork (.fork (leaf 0x1e80b405600d) (leaf 0x2f0)) (leaf 0x6d827413601b))) (.fork (.fork (.fork (leaf 0x4600b002000c8058028008) (leaf 0x99816e037)) (.fork (leaf 0x3f81e40ee067) (leaf 0x6dab6a631b))) (.fork (.fork (leaf 0x40414b) (leaf 0x67a33a22d9)) (leaf 0x4601c5)))) (.fork (.fork (.fork (.fork (leaf 0x28813c02200f) (leaf 0x4581fb)) (.fork (leaf 0x3681ac0c602b) (leaf 0x6c3b5ee30b))) (.fork (.fork (leaf 0x3c80e406e035) (leaf 0x32e995f)) (leaf 0x43c1ad))) (.fork (.fork (.fork (leaf 0x1780a404e007) (leaf 0x2a9)) (.fork (leaf 0x6081840a20490228108083) (leaf 0x37ae11d))) (.fork (.fork (leaf 0x2c81540a6045) (leaf 0x691345a2e7)) (leaf 0x6e836c1a609b)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0,20,40,48,25] ⊆ d) (fit : Fit [0,20,40,48,25] [(12,26),(12,37),(12,38),(12,60),(26,31),(31,47)] d)
    (bad : Q7RupNew.Bad (plus t p d) 0x100000001000000000100004000000001000000010000000000000000) : Claims (plus t p d) stRLRRR :=
  ⟨⟨⟨⟨⟨(Q7RupNew.strip_sound (carry (low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (monoC true 18 8 (by decide)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 6] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (missingC h 31 (by decide)) (by decide +kernel)) bad)⟩,(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)) bad)⟩⟩,⟨⟨⟨(Q7RupNew.strip_sound (carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (bothC h 26 (by decide)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (incC true 26 52 11 (by decide +kernel)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (incC true 9 19 5 (by decide +kernel)) bad)⟩,(Q7RupNew.strip_sound (carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel)) bad)⟩⟩⟩,⟨⟨⟨⟨(Q7RupNew.strip_sound (carry (cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 21] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (incC true 22 44 9 (by decide +kernel)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (monoC true 4 2 (by decide)) bad)⟩,(Q7RupNew.strip_sound (carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel)) bad)⟩⟩,⟨⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (endC h 13 true (by decide)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (incC true 13 26 7 (by decide +kernel)) bad)⟩,(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 105, 77] (by decide)) (by decide +kernel)) bad)⟩⟩⟩⟩
private def stRRLLL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 0xaa) (leaf 0x4381e1)) (.fork (leaf 0x2c815c0a6017) (leaf 0x69634822eb))) (.fork (.fork (leaf 0x428127) (leaf 0x2af)) (.fork (leaf 0x44a223) (leaf 0x37ae14d)))) (.fork (.fork (.fork (leaf 0x408111) (leaf 0x7f83bc1be0bf)) (.fork (leaf 0x3881b40ca02d) (leaf 0x3649b0f))) (.fork (.fork (leaf 0x1d80cc05601b) (leaf 0x3315975)) (leaf 0x7882c415a091)))) (.fork (.fork (.fork (.fork (leaf 0xc8044012007) (leaf 0x7783ac1c60ab)) (.fork (leaf 0x3b81a40ce063) (leaf 0x6b235622ff))) (.fork (.fork (leaf 0x1880bc052011) (leaf 0xc181ac056)) (leaf 0x45019b))) (.fork (.fork (.fork (leaf 0x424119) (leaf 0x271)) (.fork (leaf 0x430177) (leaf 0x3701b6b))) (.fork (.fork (leaf 0x40414f) (leaf 0x67fb3ce2dd)) (leaf 0xe503a81b40ce065830811404a)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0,20,40,48,25] ⊆ d) (fit : Fit [0,20,40,48,25] [(12,26),(12,37),(12,38),(12,60),(26,31),(31,47)] d)
    (bad : Q7RupNew.Bad (plus t p d) 0x100000001000000000100004000000001000000010000000000000000) : Claims (plus t p d) stRRLLL :=
  ⟨⟨⟨⟨⟨(Q7RupNew.strip_sound (carry (portPin h 20 1 (sub (by decide)) (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 11] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (incC true 14 28 6 (by decide +kernel)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (pc (p:=p) (t:=t) fit [62] [] (by decide +kernel)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (endC h 37 true (by decide)) bad)⟩⟩⟩,⟨⟨⟨(Q7RupNew.strip_sound (carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 127 [119, 111, 95] (by decide)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (monoC true 23 9 (by decide)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 29 [25, 21, 13] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (monoC true 5 2 (by decide)) bad)⟩,(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)) bad)⟩⟩⟩,⟨⟨⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 85] (by decide)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (incC true 19 38 7 (by decide +kernel)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 20, 8] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (missingC h 42 (by decide)) (by decide +kernel)) bad)⟩,(Q7RupNew.strip_sound (carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel)) bad)⟩⟩,⟨⟨⟨(Q7RupNew.strip_sound (carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (dblC h 31 1 (by decide)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 0 5 (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (monoC true 27 11 (by decide)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (incC true 10 21 5 (by decide +kernel)) bad)⟩,(Q7RupNew.strip_sound (carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)) bad)⟩⟩⟩⟩
private def stRRLLR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x412207) (leaf 0x7883a41ce0a9)) (.fork (leaf 0x418161) (leaf 0x3535a85))) (.fork (.fork (leaf 0x5580ec05e02b) (leaf 0xb08124012)) (leaf 0x6582ac116083))) (.fork (.fork (.fork (leaf 0x1b806402e007) (leaf 0x93813e01f)) (.fork (leaf 0x3a81cc0c6053) (leaf 0x36a5b3d))) (.fork (.fork (leaf 0xa403200d00580280124088008) (leaf 0x33799a7)) (leaf 0x7e82f416a09d)))) (.fork (.fork (.fork (.fork (leaf 0xe804401a005) (leaf 0xfc04001f20f40740360170078)) (.fork (leaf 0x3881a40ca049) (leaf 0x6bdb5be307))) (.fork (.fork (leaf 0x7a82d40ea035) (leaf 0x328c2bb)) (leaf 0x7582b415602b))) (.fork (.fork (.fork (leaf 0x10807c03600f) (leaf 0x291)) (.fork (leaf 0xbe03f010007d03a01b00b803c) (leaf 0x3785bad))) (.fork (.fork (leaf 0x6981cc0b6053) (leaf 0x3459a17)) (leaf 0x6d834c126053)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0,20,40,48,25] ⊆ d) (fit : Fit [0,20,40,48,25] [(12,26),(12,37),(12,38),(12,60),(26,31),(31,47)] d)
    (bad : Q7RupNew.Bad (plus t p d) 0x100000001000000000100004000000001000000010000000000000000) : Claims (plus t p d) stRRLLR :=
  ⟨⟨⟨⟨⟨(Q7RupNew.strip_sound (carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (monoC true 17 6 (by decide)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 21 [23, 29, 85] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (missingC h 8 (by decide)) (by decide +kernel)) bad)⟩,(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 85, 101] (by decide)) (by decide +kernel)) bad)⟩⟩,⟨⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (bothC h 14 (by decide)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 41] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (monoC true 25 10 (by decide)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (monoC true 7 5 (by decide)) bad)⟩,(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 78, 126] (by decide)) (by decide +kernel)) bad)⟩⟩⟩,⟨⟨⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 14] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (incC true 21 42 8 (by decide +kernel)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (incC true 2 4 1 (by decide +kernel)) bad)⟩,(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 85 [86, 117, 21] (by decide)) (by decide +kernel)) bad)⟩⟩,⟨⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (dblC h 47 0 (by decide)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (monoC true 30 11 (by decide)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 41 [45, 57, 105] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (monoC true 12 6 (by decide)) bad)⟩,(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 105 [109, 73, 41] (by decide)) (by decide +kernel)) bad)⟩⟩⟩⟩
private def stRRLRL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x41802c00a003) (leaf 0x79839c1c6063)) (.fork (leaf 0x3c81640aa019) (leaf 0x34e1a5b))) (.fork (.fork (leaf 0x410129) (leaf 0x3081440920450210084022009002800c004)) (.fork (leaf 0x3100c80540224108008) (leaf 0x37ae17f)))) (.fork (.fork (.fork (leaf 0x1a8074032015) (leaf 0x900122011)) (.fork (leaf 0x3881bc09e02f) (leaf 0x6ceb646315))) (.fork (.fork (leaf 0x2a812408a005) (leaf 0x334998f)) (leaf 0x45c1b7)))) (.fork (.fork (.fork (.fork (leaf 0x248044012005) (leaf 0x7a83cc1c60d3)) (.fork (leaf 0x33818c08e027) (leaf 0x6b83592305))) (.fork (.fork (leaf 0x5a80e406a025) (leaf 0xca01f0078)) (leaf 0xd403a01700b00548298148028))) (.fork (.fork (.fork (leaf 0x40411b) (leaf 0x4fe04e)) (.fork (leaf 0xbc03e00f207603a01a00b0038) (leaf 0x3751b93))) (.fork (.fork (leaf 0x418151) (leaf 0x68533fa2df)) (leaf 0x6b83541a6053)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0,20,40,48,25] ⊆ d) (fit : Fit [0,20,40,48,25] [(12,26),(12,37),(12,38),(12,60),(26,31),(31,47)] d)
    (bad : Q7RupNew.Bad (plus t p d) 0x100000001000000000100004000000001000000010000000000000000) : Claims (plus t p d) stRRLRL :=
  ⟨⟨⟨⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (monoC true 15 7 (by decide)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (endC h 62 true (by decide)) bad)⟩⟩⟩,⟨⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (bothC h 7 (by decide)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (incC true 24 49 9 (by decide +kernel)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (monoC true 6 4 (by decide)) bad)⟩,(Q7RupNew.strip_sound (carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel)) bad)⟩⟩⟩,⟨⟨⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 105] (by decide)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (incC true 20 41 8 (by decide +kernel)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (missingC h 59 (by decide)) (by decide +kernel)) bad)⟩,(Q7RupNew.strip_sound (carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel)) bad)⟩⟩,⟨⟨⟨(Q7RupNew.strip_sound (carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (dblC h 38 0 (by decide)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (monoC true 29 9 (by decide)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 2 (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (incC true 11 22 5 (by decide +kernel)) bad)⟩,(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 41] (by decide)) (by decide +kernel)) bad)⟩⟩⟩⟩
private def stRRLRR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x22802400a003) (leaf 0x7c83a41ca0a9)) (.fork (leaf 0x72838c0ca063) (leaf 0x3565a9d))) (.fork (.fork (leaf 0x7582ac0d602b) (leaf 0xb9816c036)) (leaf 0x4f827413601b))) (.fork (.fork (.fork (leaf 0x4600b003800c8058028008) (leaf 0x980162031)) (.fork (leaf 0x3e81d40aa035) (leaf 0x6da36a231b))) (.fork (.fork (leaf 0x424149) (leaf 0x679b39e2d9)) (leaf 0x71834c186083)))) (.fork (.fork (.fork (.fork (leaf 0x27807c02200f) (leaf 0x7f83f41f607b)) (.fork (leaf 0x3c81a4092029) (leaf 0x6c335ea30b))) (.fork (.fork (leaf 0x1c80dc06a029) (leaf 0x65832922c1)) (leaf 0x4481ab))) (.fork (.fork (.fork (leaf 0x3280d404a005) (leaf 0x2a7)) (.fork (leaf 0x4081f40f2071) (leaf 0x37ae111))) (.fork (.fork (leaf 0x430153) (leaf 0x690b4562e7)) (leaf 0x3b00f806c8358190058)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0,20,40,48,25] ⊆ d) (fit : Fit [0,20,40,48,25] [(12,26),(12,37),(12,38),(12,60),(26,31),(31,47)] d)
    (bad : Q7RupNew.Bad (plus t p d) 0x100000001000000000100004000000001000000010000000000000000) : Claims (plus t p d) stRRLRR :=
  ⟨⟨⟨⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (monoC true 18 7 (by decide)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 53, 85, 117] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (missingC h 26 (by decide)) (by decide +kernel)) bad)⟩,(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel)) bad)⟩⟩,⟨⟨⟨(Q7RupNew.strip_sound (carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (bothC h 23 (by decide)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (incC true 26 52 10 (by decide +kernel)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (incC true 9 19 4 (by decide +kernel)) bad)⟩,(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel)) bad)⟩⟩⟩,⟨⟨⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (incC true 22 44 8 (by decide +kernel)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (incC true 3 7 3 (by decide +kernel)) bad)⟩,(Q7RupNew.strip_sound (carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide)) (by decide +kernel)) bad)⟩⟩,⟨⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 18 [26, 2, 50] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (endC h 7 true (by decide)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (incC true 13 26 6 (by decide +kernel)) bad)⟩,(Q7RupNew.strip_sound (carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100, 124, 76, 44] (by decide)) (by decide +kernel)) bad)⟩⟩⟩⟩
private def stRRRLL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x7383941c6063)) (.fork (leaf 0x2c815c092019) (leaf 0x34d9a57))) (.fork (.fork (leaf 0x9402a00d00380148098048008) (leaf 0x2aa13f09f04cc24b)) (.fork (leaf 0x45a22b) (leaf 0x37ae165)))) (.fork (.fork (.fork (leaf 0x424111) (leaf 0x8f011a00d)) (.fork (leaf 0x3f81c40de067) (leaf 0x6cdb63e315))) (.fork (.fork (leaf 0x428141) (leaf 0x663b2ee2c9)) (leaf 0x4381b1)))) (.fork (.fork (.fork (.fork (leaf 0x248064012007) (leaf 0xf804001e20ee07603a01a0070)) (.fork (leaf 0x37819c0c6047) (leaf 0x6b7358a305))) (.fork (.fork (leaf 0x3880c405a029) (leaf 0xc581cc066)) (leaf 0x7282d41520a5))) (.fork (.fork (.fork (leaf 0x4d816c03a01b) (leaf 0x279)) (.fork (leaf 0x4081e40d2059) (leaf 0x3729b7f))) (.fork (.fork (leaf 0x38814409a049) (leaf 0x34219fb)) (leaf 0xe603b01b80cd065031011804c)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0,20,40,48,25] ⊆ d) (fit : Fit [0,20,40,48,25] [(12,26),(12,37),(12,38),(12,60),(26,31),(31,47)] d)
    (bad : Q7RupNew.Bad (plus t p d) 0x100000001000000000100004000000001000000010000000000000000) : Claims (plus t p d) stRRRLL :=
  ⟨⟨⟨⟨⟨(Q7RupNew.strip_sound (carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (monoC true 15 5 (by decide)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (pc (p:=p) (t:=t) fit [12] [26, 37, 38, 60] (by decide +kernel)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (endC h 49 true (by decide)) bad)⟩⟩⟩,⟨⟨⟨(Q7RupNew.strip_sound (carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (bothC h 5 (by decide)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (incC true 24 49 7 (by decide +kernel)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (incC true 5 11 4 (by decide +kernel)) bad)⟩,(Q7RupNew.strip_sound (carry (bitC h (total t) (fun {_ _} b => beforeF b) 23 1 0 (by decide)) (by decide +kernel)) bad)⟩⟩⟩,⟨⟨⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (incC true 20 41 6 (by decide +kernel)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (missingC h 50 (by decide)) (by decide +kernel)) bad)⟩,(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 90, 114] (by decide)) (by decide +kernel)) bad)⟩⟩,⟨⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 60 [64, 52, 44] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (monoC true 28 10 (by decide)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (monoC true 11 3 (by decide)) bad)⟩,(Q7RupNew.strip_sound (carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)) bad)⟩⟩⟩⟩
private def stRRRLR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x432217) (leaf 0x7c83c41d20e5)) (.fork (leaf 0x7181ac0ce063) (leaf 0x353da89))) (.fork (.fork (leaf 0x5581ac07602b) (leaf 0xb48144022)) (leaf 0x438191))) (.fork (.fork (.fork (leaf 0x2c8084032009) (leaf 0x95814e027)) (.fork (leaf 0x3e81e40ea035) (leaf 0x6d9369a31b))) (.fork (.fork (leaf 0xa403200b00500248118088008) (leaf 0x674b3762d3)) (leaf 0x4401c1)))) (.fork (.fork (.fork (.fork (leaf 0x2680b401a005) (leaf 0x4381f9)) (.fork (leaf 0x348194092029) (leaf 0x6c235e230b))) (.fork (.fork (leaf 0x3b80dc04e017) (leaf 0x32b9947)) (leaf 0x5d82ac11602b))) (.fork (.fork (.fork (leaf 0x3180ac046003) (leaf 0x29d)) (.fork (leaf 0xbf03f810007f03d01b80bc03e) (leaf 0x37b1bc3))) (.fork (.fork (leaf 0x6b834c0ae053) (leaf 0x68fb44e2e7)) (leaf 0x6c83541a60c5)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0,20,40,48,25] ⊆ d) (fit : Fit [0,20,40,48,25] [(12,26),(12,37),(12,38),(12,60),(26,31),(31,47)] d)
    (bad : Q7RupNew.Bad (plus t p d) 0x100000001000000000100004000000001000000010000000000000000) : Claims (plus t p d) stRRRLR :=
  ⟨⟨⟨⟨⟨(Q7RupNew.strip_sound (carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (monoC true 17 8 (by decide)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 21 [29, 53, 85] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (missingC h 16 (by decide)) (by decide +kernel)) bad)⟩,(Q7RupNew.strip_sound (carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel)) bad)⟩⟩,⟨⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 44] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (bothC h 18 (by decide)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (incC true 26 52 8 (by decide +kernel)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (incC true 8 16 5 (by decide +kernel)) bad)⟩,(Q7RupNew.strip_sound (carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel)) bad)⟩⟩⟩,⟨⟨⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (incC true 22 44 6 (by decide +kernel)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 27 [19, 11, 59] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (monoC true 3 1 (by decide)) bad)⟩,(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 85 [93, 69, 21] (by decide)) (by decide +kernel)) bad)⟩⟩,⟨⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (pc (p:=p) (t:=t) fit [53] [] (by decide +kernel)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55, 47, 31, 127] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (monoC true 31 11 (by decide)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 43, 105, 107] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (incC true 13 26 4 (by decide +kernel)) bad)⟩,(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98] (by decide)) (by decide +kernel)) bad)⟩⟩⟩⟩
private def stRRRRL : Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x41804c016003) (leaf 0x4601e3)) (.fork (leaf 0x2d814c09601b) (leaf 0x6a134da2f3))) (.fork (.fork (leaf 0x5580bc05a02b) (leaf 0xad0108004)) (leaf 0x688324122089))) (.fork (.fork (.fork (leaf 0x2a80d402a005) (leaf 0x49601a)) (.fork (leaf 0xb803c010007103601a00a0030) (leaf 0x369db39))) (.fork (.fork (leaf 0x33815c092047) (leaf 0x33719a3)) (leaf 0x5e82ec15609b)))) (.fork (.fork (.fork (.fork (leaf 0x148064022009) (leaf 0x7c83d41ca0b5)) (.fork (leaf 0x3c81a40ce049) (leaf 0x6bcb5b6307))) (.fork (.fork (leaf 0x5a80d404a015) (leaf 0x326191b)) (leaf 0x45c1a9))) (.fork (.fork (.fork (leaf 0x2e807403600d) (leaf 0xa201b2059)) (.fork (leaf 0x420179) (leaf 0x6eb372a329))) (.fork (.fork (leaf 0x6981540a6013) (leaf 0x68634022df)) (leaf 0x6d835c1a6053)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0,20,40,48,25] ⊆ d) (fit : Fit [0,20,40,48,25] [(12,26),(12,37),(12,38),(12,60),(26,31),(31,47)] d)
    (bad : Q7RupNew.Bad (plus t p d) 0x100000001000000000100004000000001000000010000000000000000) : Claims (plus t p d) stRRRRL :=
  ⟨⟨⟨⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 37, 13] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (incC true 16 32 6 (by decide +kernel)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 85] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (missingC h 1 (by decide)) (by decide +kernel)) bad)⟩,(Q7RupNew.strip_sound (carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel)) bad)⟩⟩,⟨⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (dblC h 12 0 (by decide)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (monoC true 25 8 (by decide)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (monoC true 7 3 (by decide)) bad)⟩,(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 93 [94, 85, 77] (by decide)) (by decide +kernel)) bad)⟩⟩⟩,⟨⟨⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (incC true 21 42 6 (by decide +kernel)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (monoC true 1 1 (by decide)) bad)⟩,(Q7RupNew.strip_sound (carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)) bad)⟩⟩,⟨⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 6, 46] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (bothC h 43 (by decide)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (incC true 29 59 11 (by decide +kernel)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 41 [42, 9, 105] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (incC true 11 22 7 (by decide +kernel)) bad)⟩,(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 41] (by decide)) (by decide +kernel)) bad)⟩⟩⟩⟩
private def stRRRRR : Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x40c105) (leaf 0x7c83a41920a9)) (.fork (leaf 0x414163) (leaf 0x3589aaf))) (.fork (.fork (leaf 0x1880bc056027) (leaf 0xbe0190048)) (leaf 0x6d827c13601b))) (.fork (.fork (.fork (leaf 0x408119) (leaf 0x4ce0b6)) (.fork (leaf 0x3c81dc0ce037) (leaf 0x36f9b67))) (.fork (.fork (leaf 0x36814409a00d) (leaf 0x33f59e5)) (leaf 0x7483641a20c9)))) (.fork (.fork (.fork (.fork (leaf 0x8802400a00300100044018008) (leaf 0xfe04001fa0fa07a03b017807c)) (.fork (leaf 0x3d81ac0c602b) (leaf 0x3641b0b))) (.fork (.fork (leaf 0x3c80e406a029) (leaf 0x32ed961)) (leaf 0x7882c415e0a9))) (.fork (.fork (.fork (leaf 0x3380a404e007) (leaf 0x5560fa)) (.fork (leaf 0x43a21b) (leaf 0x37ae135))) (.fork (.fork (leaf 0xaa03500e805c02c0154088014) (leaf 0x695347a2eb)) (leaf 0x7d836c1a609b)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0,20,40,48,25] ⊆ d) (fit : Fit [0,20,40,48,25] [(12,26),(12,37),(12,38),(12,60),(26,31),(31,47)] d)
    (bad : Q7RupNew.Bad (plus t p d) 0x100000001000000000100004000000001000000010000000000000000) : Claims (plus t p d) stRRRRR :=
  ⟨⟨⟨⟨⟨(Q7RupNew.strip_sound (carry (bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (monoC true 19 5 (by decide)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (missingC h 35 (by decide)) (by decide +kernel)) bad)⟩,(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel)) bad)⟩⟩,⟨⟨⟨(Q7RupNew.strip_sound (carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (dblC h 26 1 (by decide)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (monoC true 27 9 (by decide)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 6] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (monoC true 10 3 (by decide)) bad)⟩,(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 100 [104, 108, 116] (by decide)) (by decide +kernel)) bad)⟩⟩⟩,⟨⟨⟨⟨(Q7RupNew.strip_sound (carry (low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (low h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122, 118, 94, 62] (by decide)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (monoC true 23 7 (by decide)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (monoC true 4 3 (by decide)) bad)⟩,(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 84, 120] (by decide)) (by decide +kernel)) bad)⟩⟩,⟨⟨⟨(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 3, 51] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (carry (dblC h 60 1 (by decide)) (by decide +kernel)) bad)⟩,⟨(Q7RupNew.strip_sound (carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (endC h 25 true (by decide)) bad)⟩⟩,⟨⟨(Q7RupNew.strip_sound (carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)) bad),(Q7RupNew.strip_sound (incC true 14 28 4 (by decide +kernel)) bad)⟩,(Q7RupNew.strip_sound (carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)) bad)⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p)
    (sub : [0,20,40,48,25] ⊆ d) (fit : Fit [0,20,40,48,25] [(12,26),(12,37),(12,38),(12,60),(26,31),(31,47)] d)
    (bad : Q7RupNew.Bad (plus t p d) 0x100000001000000000100004000000001000000010000000000000000) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h ori sub fit bad),(bLLLLR h ori sub fit bad)⟩,⟨(bLLLRL h ori sub fit bad),(bLLLRR h ori sub fit bad)⟩⟩,⟨⟨(bLLRLL h ori sub fit bad),(bLLRLR h ori sub fit bad)⟩,⟨(bLLRRL h ori sub fit bad),(bLLRRR h ori sub fit bad)⟩⟩⟩,⟨⟨⟨(bLRLLL h ori sub fit bad),(bLRLLR h ori sub fit bad)⟩,⟨(bLRLRL h ori sub fit bad),(bLRLRR h ori sub fit bad)⟩⟩,⟨⟨(bLRRLL h ori sub fit bad),(bLRRLR h ori sub fit bad)⟩,⟨(bLRRRL h ori sub fit bad),(bLRRRR h ori sub fit bad)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h ori sub fit bad),(bRLLLR h ori sub fit bad)⟩,⟨(bRLLRL h ori sub fit bad),(bRLLRR h ori sub fit bad)⟩⟩,⟨⟨(bRLRLL h ori sub fit bad),(bRLRLR h ori sub fit bad)⟩,⟨(bRLRRL h ori sub fit bad),(bRLRRR h ori sub fit bad)⟩⟩⟩,⟨⟨⟨(bRRLLL h ori sub fit bad),(bRRLLR h ori sub fit bad)⟩,⟨(bRRLRL h ori sub fit bad),(bRRLRR h ori sub fit bad)⟩⟩,⟨⟨(bRRRLL h ori sub fit bad),(bRRRLR h ori sub fit bad)⟩,⟨(bRRRRL h ori sub fit bad),(bRRRRR h ori sub fit bad)⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
private def program1 : List Q7RupNew.Step := [
⟨10,0xe005,3,0x280008000⟩,
⟨11,0x16005,3,0x2c0008000⟩,
⟨12,0x26005,3,0x300008000⟩,
⟨13,0x16007,3,0x340008000⟩,
⟨14,0x26007,3,0x380008000⟩,
⟨15,0x2600b,3,0x3c0008000⟩,
⟨16,0x11600b,3,0x400008000⟩,
⟨17,0x126013,3,0x440008000⟩,
⟨24,0x34012005,2,0xc0000⟩,
⟨25,0x54012005,2,0xc8000⟩,
⟨26,0x94012005,2,0xd0000⟩,
⟨27,0x114012005,2,0xd8000⟩,
⟨28,0x5401a005,2,0xe0000⟩,
⟨33,0x5c012007,2,0x108000⟩,
⟨34,0x9c02e007,2,0x110000⟩,
⟨48,0x1e00b,3,0xc00010000⟩,
⟨49,0x3600b,3,0xc40010000⟩,
⟨50,0x9600b,3,0xc80010000⟩,
⟨72,0x2a013,3,0x1200020000⟩,
⟨73,0x2e013,3,0x1240020000⟩,
⟨74,0x36013,3,0x1280020000⟩,
⟨75,0x74032015,2,0x258008⟩,
⟨76,0x6402a005,2,0x260008⟩,
⟨77,0x154032015,2,0x268008⟩,
⟨78,0x7402a005,2,0x270008⟩,
⟨79,0x15402a005,2,0x278008⟩,
⟨119,0x23,4,0xee00180010000⟩,
⟨120,0xb4052025,2,0x3c0008⟩,
⟨121,0xa404a005,2,0x3c8008⟩,
⟨122,0x194052025,2,0x3d0008⟩,
⟨123,0x19404a005,2,0x3d8008⟩,
⟨128,0x49814c06601b00b804e006,2,0x400077⟩,
⟨143,0x5e02d,3,0x23c0018002⟩,
⟨144,0x7602d,3,0x2400018002⟩,
⟨145,0x5a00b,3,0x2440018002⟩,
⟨146,0xd602d,3,0x2480018002⟩,
⟨147,0x7602f,3,0x24c0018002⟩,
⟨148,0x5e00b,3,0x2500018002⟩,
⟨149,0xd602f,3,0x2540018002⟩,
⟨150,0x7600b,3,0x2580018002⟩,
⟨151,0xd603b,3,0x25c0018002⟩,
⟨152,0xd600b,3,0x2600018002⟩,
⟨153,0x15a02d,3,0x2640018002⟩,
⟨154,0x17603b,3,0x2680018002⟩,
⟨155,0x1d606b,3,0x26c0018002⟩,
⟨156,0xf406202d,2,0x4e0002⟩,
⟨157,0xf405a00d,2,0x4e8002⟩,
⟨158,0x1b407a02d,2,0x4f0002⟩,
⟨159,0xc405e027,2,0x4f8002⟩,
⟨160,0xfc05e027,2,0x500002⟩,
⟨161,0xbc04e00f,2,0x508002⟩,
⟨162,0x1bc05e027,2,0x510002⟩,
⟨170,0x7a039,3,0x2a80048008⟩,
⟨171,0x72025,3,0x2ac0048008⟩,
⟨172,0xea039,3,0x2b00048008⟩,
⟨173,0x7a025,3,0x2b40048008⟩,
⟨174,0xea03d,3,0x2b80048008⟩,
⟨175,0x4a015,3,0x2bc0048008⟩,
⟨176,0xea025,3,0x2c00048008⟩,
⟨177,0x4d00e803c01c00c8048014,2,0x588008⟩,
⟨178,0x172039,3,0x2c80048008⟩,
⟨179,0x1ea075,3,0x2cc0048008⟩,
⟨187,0xe406e029,2,0x5d8008⟩,
⟨188,0xe406e019,2,0x5e0008⟩,
⟨189,0x1e4072037,2,0x5e8008⟩,
⟨190,0xe4052019,2,0x5f0008⟩,
⟨191,0x1e4072029,2,0x5f8008⟩,
⟨192,0x1e4072019,2,0x600008⟩,
⟨193,0xf407601b,2,0x608002⟩,
⟨194,0xfc07601b,2,0x610002⟩,
⟨195,0xec06601b,2,0x618002⟩,
⟨196,0x1ec07601b,2,0x620002⟩,
⟨197,0xf405a01d,2,0x628008⟩,
⟨198,0x1f407a01d,2,0x630008⟩,
⟨200,0x43,4,0x19000180020000⟩,
⟨220,0x52819406a02d013009600a,2,0x6e00c8⟩,
⟨236,0xae055,3,0x3b00028004⟩,
⟨237,0xb6055,3,0x3b40028004⟩,
⟨238,0xe6055,3,0x3b80028004⟩,
⟨239,0xaa013,3,0x3bc0028004⟩,
⟨240,0xb6057,3,0x3c00028004⟩,
⟨241,0xe6057,3,0x3c40028004⟩,
⟨242,0xae013,3,0x3c80028004⟩,
⟨243,0xe605b,3,0x3cc0028004⟩,
⟨244,0xb6013,3,0x3d00028004⟩,
⟨245,0x2a407202d01580a8012,3,0x3d400200c8⟩,
⟨246,0x1aa055,3,0x3d80028004⟩,
⟨247,0x1ae057,3,0x3dc0028004⟩,
⟨248,0x1b605b,3,0x3e00028004⟩,
⟨249,0x1e6073,3,0x3e40028004⟩,
⟨252,0x1740b2055,2,0x7e0004⟩,
⟨253,0x1640aa045,2,0x7e8004⟩,
⟨254,0x1d40b2055,2,0x7f0004⟩,
⟨256,0x17c0b2057,2,0x800004⟩,
⟨257,0x1640ae047,2,0x808004⟩,
⟨258,0x1dc0b2057,2,0x810004⟩,
⟨259,0x1640ae017,2,0x818004⟩,
⟨260,0x1dc0ae047,2,0x820004⟩,
⟨261,0x1dc0ae017,2,0x828004⟩,
⟨269,0x1740b601b,2,0x868004⟩,
⟨270,0x17c0b601b,2,0x870004⟩,
⟨271,0x16c09601b,2,0x878004⟩,
⟨272,0x1ec0b601b,2,0x880004⟩,
⟨276,0xce065,3,0x4500038006⟩,
⟨277,0xd6065,3,0x4540038006⟩,
⟨278,0xe6065,3,0x4580038006⟩,
⟨279,0xd6067,3,0x45c0038006⟩,
⟨280,0xe6067,3,0x4600038006⟩,
⟨281,0xe606b,3,0x4640038006⟩,
⟨282,0x16203901a80cc064,4,0x23400180640077⟩,
⟨283,0x1ca065,3,0x46c0038006⟩,
⟨284,0x1ce067,3,0x4700038006⟩,
⟨289,0x1a40ca045,2,0x908006⟩,
⟨291,0x1dc0d2067,2,0x918006⟩,
⟨292,0x1a40ce047,2,0x920006⟩,
⟨293,0x1a40ce027,2,0x928006⟩,
⟨294,0x1dc0de067,2,0x930006⟩,
⟨295,0x1bc0ce047,2,0x938006⟩,
⟨296,0x1bc0ce027,2,0x940006⟩,
⟨297,0x1dc0ce047,2,0x948006⟩,
⟨298,0x1dc0ce027,2,0x950006⟩,
⟨299,0x19c08e027,2,0x958006⟩,
⟨317,0xda06b,3,0x4f40030002⟩,
⟨318,0xde06b,3,0x4f80030002⟩,
⟨319,0xf606b,3,0x4fc0030002⟩,
⟨320,0xd604b,3,0x5000030002⟩,
⟨339,0xea073,3,0x54c0030004⟩,
⟨340,0xee073,3,0x5500030004⟩,
⟨341,0xf6073,3,0x5540030004⟩,
⟨342,0xe6033,3,0x5580030004⟩,
⟨343,0x1f40f2075,2,0xab8008⟩,
⟨344,0x1e40ea065,2,0xac0008⟩,
⟨345,0x1e40ea055,2,0xac8008⟩,
⟨346,0x1f40ea065,2,0xad0008⟩,
⟨347,0x1f40ea055,2,0xad8008⟩,
⟨348,0x1d40ca055,2,0xae0008⟩,
⟨0,0x12608b,3,0x5f00008000⟩,
⟨380,0x3040c20510248114084,2,0xbe8001⟩,
⟨381,0x11a08b,3,0x6440018001⟩,
⟨401,0x13608b,3,0x6480018001⟩,
⟨402,0x19608b,3,0x64c0018001⟩,
⟨403,0x136093,3,0x6600028001⟩,
⟨408,0xa3,4,0x34c001c0018001⟩,
⟨422,0x3941520a5,2,0xd38009⟩,
⟨423,0x15e0ad,3,0x6c00018002⟩,
⟨432,0x1760ad,3,0x6c40018002⟩,
⟨433,0x15a08b,3,0x6c80018002⟩,
⟨434,0x1d60ad,3,0x6cc0018002⟩,
⟨435,0x1760af,3,0x6d00018002⟩,
⟨436,0x15e08b,3,0x6d40018002⟩,
⟨437,0x1d60af,3,0x6d80018002⟩,
⟨438,0x17608b,3,0x6dc0018002⟩,
⟨439,0x1d60bb,3,0x6e00018002⟩,
⟨2,0x1d608b,3,0x6e40018002⟩,
⟨440,0x3540ea05d02b815808a,3,0x6e80018198⟩,
⟨8,0x1ea0b9,3,0x7240048008⟩,
⟨441,0x2e416e0a9,2,0xe60009⟩,
⟨442,0x3e41720b7,2,0xe68009⟩,
⟨457,0x3e41720a9,2,0xe70009⟩,
⟨460,0x2f417609b,2,0xe78003⟩,
⟨461,0x2fc17609b,2,0xe80003⟩,
⟨462,0x2ec16609b,2,0xe88003⟩,
⟨463,0x3ec17609b,2,0xe90003⟩,
⟨464,0x3f417a09d,2,0xe98009⟩,
⟨1,0xc3,4,0x3b6001c0028001⟩,
⟨465,0x7101c80d40640314108044,2,0xee0001⟩,
⟨466,0x7281d40da067032c11404a,2,0xf18001⟩,
⟨467,0x1ae0d5,3,0x7ac0028004⟩,
⟨475,0x1b60d5,3,0x7b00028004⟩,
⟨476,0x1e60d5,3,0x7b40028004⟩,
⟨483,0x1aa093,3,0x7b80028004⟩,
⟨491,0x1b60d7,3,0x7bc0028004⟩,
⟨492,0x1e60d7,3,0x7c00028004⟩,
⟨493,0x1ae093,3,0x7c40028004⟩,
⟨494,0x1e60db,3,0x7c80028004⟩,
⟨495,0x1b6093,3,0x7cc0028004⟩,
⟨4,0x1e6093,3,0x7d00028004⟩,
⟨496,0x3a40f206d03581a8092,3,0x7d40028001⟩,
⟨497,0x3641aa0c5,2,0xfb8005⟩,
⟨498,0x3741b609b,2,0xfe8005⟩,
⟨499,0x37c1b609b,2,0xff0005⟩,
⟨500,0x3ec1b609b,2,0xff8005⟩,
⟨501,0x1ce0e5,3,0x81c0038006⟩,
⟨503,0x1d60e5,3,0x8200038006⟩,
⟨509,0x1e60e5,3,0x8240038006⟩,
⟨510,0x1d60e7,3,0x8280038006⟩,
⟨511,0x1e60e7,3,0x82c0038006⟩,
⟨6,0x1e60eb,3,0x8300038006⟩,
⟨519,0x1e207903a81cc0e4,4,0x41a001c0008198⟩,
⟨520,0x3b41d20e5,2,0x1080007⟩,
⟨521,0x1da0eb,3,0x8880038003⟩,
⟨522,0x1de0eb,3,0x88c0038003⟩,
⟨523,0x1f60eb,3,0x8900038003⟩,
⟨3,0x1d60cb,3,0x8940038003⟩,
⟨524,0x1ea0f3,3,0x8ac0038005⟩,
⟨525,0x1ee0f3,3,0x8b00038005⟩,
⟨528,0x1f60f3,3,0x8b40038005⟩,
⟨5,0x1e60b3,3,0x8b80038005⟩,
⟨7,0x3e41ea0e5,2,0x1178009⟩,
⟨546,0x3e41ea0d5,2,0x1180009⟩,
⟨9,0x3f41ea0d5,2,0x1188009⟩,
⟨547,0x248114084009002800c004,5,0x28b000206600640077⟩,
⟨548,0x568004,2,0x147828c⟩,
⟨119,0x2d2,3,0xa5c0cc0077⟩,
⟨200,0x2f2,3,0xa7800080c8⟩,
⟨549,0x339d9b7,2,0x16a8077⟩,
⟨555,0x33a19b9,2,0x16b0077⟩,
⟨556,0x33a59bb,2,0x16b8077⟩,
⟨119,0x33a99bd,2,0x16c0077⟩,
⟨557,0x3505a6b,2,0x18680c8⟩,
⟨558,0x3509a6d,2,0x18780c8⟩,
⟨559,0x350da6f,2,0x18800c8⟩,
⟨200,0x3511a71,2,0x18880c8⟩,
⟨560,0x1bc3,2,0x1bb8379⟩,
⟨561,0x1bad,2,0x1b98230⟩,
⟨651,0x1b97,2,0x1b70231⟩,
⟨655,0x1b81,2,0x1b4828b⟩,
⟨663,0x1b6b,2,0x1b1828f⟩,
⟨670,0x1b55,2,0x1ae0297⟩,
⟨29,0x41008802400a0030010005,2,0xe828c⟩,
⟨1,0x60812408a,4,0x2f800040cc028c⟩,
⟨380,0x18806402a0112008,2,0xc5828c⟩,
⟨395,0x1880640240112008,2,0xc6028c⟩,
⟨396,0x1880540240112008,2,0xc6828c⟩,
⟨397,0x63019809c048023411400c,2,0xca028c⟩,
⟨404,0x3880e406a032018a044,2,0xe8828c⟩,
⟨408,0x112009,2,0x1228246⟩,
⟨465,0x11a00d,2,0x1238248⟩,
⟨581,0x11e00f,2,0x124824a⟩,
⟨582,0x122011,2,0x125824c⟩,
⟨583,0x12e017,2,0x126824e⟩,
⟨584,0x13a01d,2,0x1288252⟩,
⟨585,0x13e01f,2,0x1298254⟩,
⟨586,0x142021,2,0x12a8256⟩,
⟨587,0x14e027,2,0x12b8258⟩,
⟨588,0x152029,2,0x12c825a⟩,
⟨589,0x162031,2,0x12d825c⟩,
⟨590,0x17e03f,2,0x1300261⟩,
⟨593,0x18a045,2,0x1320265⟩,
⟨594,0x192049,2,0x1330267⟩,
⟨595,0x19604b,2,0x1340269⟩,
⟨596,0x1a2051,2,0x136826e⟩,
⟨597,0x1b2059,2,0x1378270⟩,
⟨598,0x1ba05d,2,0x1388272⟩,
⟨599,0x1d2069,2,0x13a0275⟩,
⟨600,0x1da06d,2,0x13b0277⟩,
⟨601,0x1e2071,2,0x13c0279⟩,
⟨602,0x1ee077,2,0x13d027b⟩,
⟨603,0x1f2079,2,0x13e027d⟩,
⟨604,0x1fa07d,2,0x1400281⟩,
⟨608,0x1fe07f,2,0x1410283⟩,
⟨609,0x202081,2,0x1420285⟩,
⟨547,0x12408a009002800c004,2,0x111828c⟩,
⟨612,0x367a317,2,0x1aa829e⟩,
⟨613,0x36a631b,2,0x1ae8297⟩,
⟨614,0x36d2321,2,0x1b2028f⟩,
⟨615,0x36fe323,2,0x1b5028b⟩,
⟨561,0x372a329,2,0x1b78231⟩,
⟨560,0x375632d,2,0x1ba0230⟩,
⟨616,0x378232f,2,0x1bc0379⟩,
⟨617,0x65d328e2c3,2,0x15b82be⟩,
⟨549,0x339d9a1,2,0x1670225⟩,
⟨119,0x33d59bd,2,0x3b82de⟩,
⟨621,0x68633d62dd,2,0x17702e6⟩,
⟨622,0x344d9fb,2,0x17382f0⟩,
⟨623,0x3489a19,2,0x17a02fc⟩,
⟨624,0x695344e2eb,2,0x17a82ff⟩,
⟨557,0x3505a55,2,0x183022d⟩,
⟨200,0x353da71,2,0x640317⟩,
⟨548,0x3234004,2,0x11202ae⟩,
⟨616,0x6f041fc07e,2,0x13402ad⟩,
⟨625,0xdeb6efc1fc07e,2,0x1568376⟩,
⟨626,0x3260004,2,0x11202af⟩,
⟨548,0x64c856e004,2,0x11202b1⟩,
⟨628,0x652056e004,2,0x15a0224⟩,
⟨548,0xca50aec56e004,2,0x11202b6⟩,
⟨629,0xcb00aec56e004,2,0x15d0224⟩,
⟨548,0x19621608aec56e004,2,0x15e0224⟩,
⟨548,0x19781608aec56e004,2,0x1608224⟩,
⟨630,0x3341975,2,0x16182c8⟩,
⟨631,0x668b2ea2cd,2,0x16182ca⟩,
⟨549,0x339d975,2,0x13b0225⟩,
⟨630,0x66e32ea2cf,2,0x13b02d0⟩,
⟨632,0x33d59a7,2,0x3b82d3⟩,
⟨119,0x67ab34a2cf,2,0x3b82d4⟩,
⟨556,0x33d19bb,2,0x11602dc⟩,
⟨633,0x33f59cf,2,0x16c82df⟩,
⟨634,0x67f339e2dd,2,0x16c82e1⟩,
⟨622,0x344d9cf,2,0x13c826e⟩,
⟨633,0x684b39e2df,2,0x13c82e9⟩,
⟨635,0x34519fd,2,0x17882e8⟩,
⟨633,0x68a339e2df,2,0x1788279⟩,
⟨636,0x34559ff,2,0x17902ea⟩,
⟨637,0x68ab3fa2df,2,0x17902eb⟩,
⟨640,0x3459a01,2,0x17982ec⟩,
⟨641,0x68b33fe2df,2,0x17982ed⟩,
⟨642,0x69134022df,2,0x13782ef⟩,
⟨621,0x69133d62dd,2,0x137826d⟩,
⟨623,0x68fb39e2e7,2,0x13702f7⟩,
⟨622,0x695339e2eb,2,0x1370270⟩,
⟨624,0x34e1a45,2,0x1858304⟩,
⟨643,0x69c34862eb,2,0x1858305⟩,
⟨644,0x3539a6f,2,0x1178315⟩,
⟨559,0x6a7b4de2f9,2,0x1178318⟩,
⟨645,0x355da83,2,0x1890319⟩,
⟨200,0x3569a71,2,0x18e80c8⟩,
⟨559,0x6ad34de2f9,2,0x18e822f⟩,
⟨651,0x3589a83,2,0x142831f⟩,
⟨645,0x6b1b5062ff,2,0x1428321⟩,
⟨652,0x35b5a83,2,0x1458325⟩,
⟨651,0x6b73506305,2,0x1458327⟩,
⟨655,0x35e1a83,2,0x146032d⟩,
⟨652,0x6bcb506307,2,0x146032f⟩,
⟨663,0x6be3596305,2,0x19a032c⟩,
⟨655,0x6c2350630b,2,0x1478337⟩,
⟨670,0x6d3363e317,2,0x1a2834e⟩,
⟨625,0xdeb6ea41fc07e,2,0x1b80271⟩,
⟨685,0x66332ea018,2,0x14a02c5⟩,
⟨660,0x663b2ee018,2,0x14a02c7⟩,
⟨686,0xcd2663413801c,2,0x14a82cc⟩,
⟨687,0xcd3663c13801c,2,0x14a82cd⟩,
⟨631,0xcd165d413801c,2,0x14a8277⟩,
⟨661,0xcdd668c13c01e,2,0x14b02d2⟩,
⟨630,0xcdc65d413c01e,2,0x14b0276⟩,
⟨119,0xcf5669413c01e,2,0x14b0077⟩,
⟨662,0x34d9a55,2,0x14e8308⟩,
⟨689,0x34dda57,2,0x14e830a⟩,
⟨669,0x34e1a59,2,0x14e830c⟩,
⟨692,0xd4d6a0c190048,2,0x14f8314⟩,
⟨694,0xd4e6a14190048,2,0x14f8316⟩,
⟨559,0xd5a69bc190048,2,0x14f822f⟩,
⟨671,0xd596a6c19804c,2,0x150031c⟩,
⟨672,0xd5a6a7419804c,2,0x150031e⟩,
⟨695,0xd646ac419c04e,2,0x1508323⟩,
⟨645,0xd636a0c19c04e,2,0x1508285⟩,
⟨561,0x6e541f0078,2,0x11882ab⟩]
set_option maxRecDepth 65536 in
private def s1_4 : ReplayFast.Store4 := (Q7RupNew.run 5 s0_4 program1).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
private theorem ok1 : (Q7RupNew.run 5 s0_4 program1).1 = true := by rfl
private def program2 : List Q7RupNew.Step := [
⟨673,0xdd56e4c1f0078,2,0x155836d⟩,
⟨560,0x6eac1f807c,2,0x11802ac⟩,
⟨683,0xde06ea41f807c,2,0x1560372⟩,
⟨632,0xcf5663c13801c,2,0x13c02af⟩,
⟨684,0x69c345a2e7,2,0x13802fd⟩,
⟨642,0x69c34022df,2,0x1380282⟩,
⟨621,0x69c33d62dd,2,0x138026d⟩,
⟨200,0x3595a71,2,0x19200c8⟩,
⟨559,0xd6569bc190048,2,0x192022f⟩,
⟨624,0xd656a7419804c,2,0x19202a0⟩,
⟨672,0x328c2b7,2,0x15802b2⟩,
⟨687,0x65205762b7,2,0x15802b5⟩,
⟨688,0x328c004,2,0x13902b2⟩,
⟨626,0x6520576004,2,0x13902b5⟩,
⟨690,0x32e9949,2,0x15c02bd⟩,
⟨693,0x65db2922c3,2,0x15c02c0⟩,
⟨696,0xcbb651c5862c1,2,0x15c82c0⟩,
⟨697,0x65db2922c1,2,0x15f82bb⟩,
⟨698,0xcbc65245862c1,2,0x15d82c2⟩,
⟨629,0xcbb0aec56e004,2,0x15f8275⟩,
⟨699,0x3345977,2,0x16202c9⟩,
⟨700,0xcd265dc13801c,2,0x16202ae⟩,
⟨701,0x668b2ea018,2,0x16482ad⟩,
⟨685,0x19a4cba8270038018,2,0x15682ae⟩,
⟨686,0x3349979,2,0x16302cb⟩,
⟨702,0xcf565e413801c,2,0x1630278⟩,
⟨703,0x66932ee018,2,0x1658294⟩,
⟨632,0x19eacbb8270038018,2,0x14a0278⟩,
⟨660,0x33a19a3,2,0x167822b⟩,
⟨555,0xce865d413c01e,2,0x1158276⟩,
⟨630,0x33f99d1,2,0x16d02e0⟩,
⟨704,0x67fb3a22dd,2,0x16d02e3⟩,
⟨705,0x67f339e2d9,2,0x17002db⟩,
⟨706,0xcff673c5ba2d9,2,0x16d82e3⟩,
⟨707,0x33fd9bb,2,0x11602e2⟩,
⟨556,0x68033762dd,2,0x11602e5⟩,
⟨708,0x67fb3a22d9,2,0x17102dd⟩,
⟨709,0xd0067445ba2d9,2,0x16e82e5⟩,
⟨710,0x347d9fd,2,0x13d82f6⟩,
⟨635,0x69033fa2e7,2,0x13d82f9⟩,
⟨711,0x68fb39e2df,2,0x17b0279⟩,
⟨633,0xd20673c5ce2df,2,0x13c82f9⟩,
⟨712,0x34819ff,2,0x13e02f8⟩,
⟨636,0x690b3fe2e7,2,0x13e02fb⟩,
⟨713,0x69033fa2df,2,0x17c027d⟩,
⟨637,0xd2167f45ce2df,2,0x13e82fb⟩,
⟨640,0x3485a01,2,0x14002fa⟩,
⟨714,0x690b3fe2df,2,0x17d0281⟩,
⟨641,0xd3867fc5ce2df,2,0x14082ac⟩,
⟨684,0x3505a3f,2,0x17f022d⟩,
⟨557,0x6a0b39e2eb,2,0x116826e⟩,
⟨622,0x69b339e2eb,2,0x1370296⟩,
⟨662,0x34d9a41,2,0x1800307⟩,
⟨715,0x34dda41,2,0x18002b1⟩,
⟨716,0x69b347e2eb,2,0x1838301⟩,
⟨689,0x69bb47e2eb,2,0x18082b1⟩,
⟨717,0x34dda43,2,0x1810309⟩,
⟨718,0x34e1a43,2,0x181029d⟩,
⟨719,0x69bb4822eb,2,0x1848303⟩,
⟨669,0x69c34822eb,2,0x181829d⟩,
⟨720,0x3535a6f,2,0x1870313⟩,
⟨722,0x3535a6d,2,0x1170313⟩,
⟨558,0xd4e69b4190048,2,0x11702b6⟩,
⟨694,0x358da9b,2,0x18d0320⟩,
⟨695,0xd646a6c19c04e,2,0x18d02b7⟩,
⟨723,0x3591a9d,2,0x18d8322⟩,
⟨671,0xd646a6c19804c,2,0x191029f⟩,
⟨724,0x35e5ac7,2,0x193032e⟩,
⟨725,0x6bd358e307,2,0x1930331⟩,
⟨726,0x6bcb506305,2,0x197028b⟩,
⟨651,0xd7a6a0c60e305,2,0x1458331⟩,
⟨727,0x35e9ac9,2,0x1940330⟩,
⟨728,0x6bdb592307,2,0x1940333⟩,
⟨729,0x6bd358e305,2,0x1980329⟩,
⟨730,0xd7b6b1c60e305,2,0x1948333⟩,
⟨731,0x35edacb,2,0x1950332⟩,
⟨732,0x6be3596307,2,0x1950335⟩,
⟨733,0x6bdb592305,2,0x199032b⟩,
⟨734,0xd7c6b2460e305,2,0x1958335⟩,
⟨735,0x363daf3,2,0x19b033e⟩,
⟨736,0x6c835e6311,2,0x19b0340⟩,
⟨737,0x6c7b50630b,2,0x19f028f⟩,
⟨655,0xd906a0c62230b,2,0x1478340⟩,
⟨738,0x3641af5,2,0x19c033f⟩,
⟨739,0x6c8b5ea311,2,0x19c0342⟩,
⟨741,0x6c835e630b,2,0x19f8339⟩,
⟨742,0xd916bcc62230b,2,0x19c8342⟩,
⟨743,0x3645af7,2,0x19d0341⟩,
⟨744,0x6c935ee311,2,0x19d0344⟩,
⟨745,0x6c8b5ea30b,2,0x1a0833b⟩,
⟨746,0xd926bd462230b,2,0x19d8344⟩,
⟨747,0x3649af9,2,0x19e0343⟩,
⟨748,0x6c935ee30b,2,0x1a1833d⟩,
⟨749,0x3699b21,2,0x1a3034d⟩,
⟨750,0x6d3b642317,2,0x1a30350⟩,
⟨751,0x6d3363e315,2,0x1a68347⟩,
⟨752,0x369db23,2,0x1a4034f⟩,
⟨753,0x6d43646317,2,0x1a40352⟩,
⟨754,0x6d3b642315,2,0x1a78349⟩,
⟨755,0xda86c8462e315,2,0x1a48352⟩,
⟨756,0x36a1b25,2,0x1a50351⟩,
⟨757,0x6d4b64a317,2,0x1a50354⟩,
⟨758,0x6d43646315,2,0x1a8834b⟩,
⟨759,0xda96c8c62e315,2,0x1a58354⟩,
⟨760,0x36f5b4f,2,0x1ab035e⟩,
⟨761,0x6df369e321,2,0x1ab0360⟩,
⟨762,0x6deb69a31b,2,0x1af0357⟩,
⟨763,0xdbe6d3464231b,2,0x1ab8360⟩,
⟨764,0x36f9b51,2,0x1ac035f⟩,
⟨765,0x6dfb6a2321,2,0x1ac0362⟩,
⟨766,0x6df369e31b,2,0x1af8359⟩,
⟨767,0xdbf6d3c64231b,2,0x1ac8362⟩,
⟨768,0x36fdb53,2,0x1ad0361⟩,
⟨769,0x36a6321,2,0x1ad0266⟩,
⟨770,0x6dfb6a231b,2,0x1b0835b⟩,
⟨614,0x6d4464231b,2,0x133035b⟩,
⟨771,0x3751b7d,2,0x1b2836b⟩,
⟨772,0xdd56df41f0078,2,0x1b282a1⟩,
⟨773,0x6ea36f6323,2,0x1b58366⟩,
⟨673,0x1baadbd8c8c1f0078,2,0x1b302a1⟩,
⟨774,0x3755b7f,2,0x1b3836c⟩,
⟨775,0x6dfc1f0078,2,0x1b38231⟩,
⟨776,0x6eab6fa323,2,0x1b60368⟩,
⟨561,0xdbe8c8c1f0078,2,0x1b40231⟩,
⟨777,0x37adbab,2,0x1b88375⟩,
⟨616,0x6eac1fc07e,2,0x1b88268⟩,
⟨683,0xdeb6ea41f807c,2,0x1ba82ab⟩,
⟨382,0x86812408a,2,0xbf0001⟩,
⟨384,0x87812408a,2,0xc00001⟩,
⟨386,0x88812408a,2,0xc10001⟩,
⟨388,0x89812408a,2,0xc20001⟩,
⟨390,0x8a812408a,2,0xc30001⟩,
⟨1,0x8b812408a,2,0xc40001⟩,
⟨392,0x4480ea05d02b815808a,2,0xdd81b8⟩,
⟨440,0x10f03b01780b0056829011802c,2,0xde81bc⟩,
⟨443,0x4600f206d03581a8092,2,0xfb01f0⟩,
⟨444,0x22207903a81cc0e4,2,0x1070207⟩,
⟨445,0x23007903a81cc0e4,2,0x1078207⟩,
⟨496,0xcbb6524120010,2,0x14902b9⟩,
⟨502,0x1976ca38b0c120010,2,0x14902b8⟩,
⟨519,0x1978ca48b0c120010,2,0x14902ba⟩,
⟨526,0x32f02bb15b8240020004,2,0x1490224⟩,
⟨527,0xcfe673c15802c,2,0x14c827a⟩,
⟨548,0xd3867ac15802c,2,0x14c826d⟩,
⟨621,0xcff674415802c,2,0x14c82c0⟩,
⟨556,0xd0066ec15802c,2,0x14c822c⟩,
⟨634,0x19fece78b6415802c,2,0x14c82c2⟩,
⟨658,0x1a00ce88b6415802c,2,0x14c82c5⟩,
⟨30,0x81008802400a0030010005,2,0xf001d⟩,
⟨31,0x81808802400a0030010005,2,0xf801d⟩,
⟨32,0x82808802400a0030010005,2,0x10001d⟩,
⟨29,0x6f5c08802400a0030010005,2,0x1bd001d⟩,
⟨180,0x8180e803c01c00c8048014,2,0x5a00b1⟩,
⟨177,0x6f5c0e803c01c00c8048014,2,0x1bf80b1⟩,
⟨250,0x40407202d01580a8012,2,0x7d00f5⟩,
⟨245,0x43007202d01580a8012,2,0x7d80f5⟩,
⟨251,0xdeb83500e805c02c0154088014,2,0x1c280ff⟩,
⟨255,0x20203901a80cc064,2,0x8e811a⟩,
⟨285,0x20603901a80cc064,2,0x8f011a⟩,
⟨286,0x20a03901a80cc064,2,0x8f811a⟩,
⟨282,0x20e03901a80cc064,2,0x90011a⟩,
⟨287,0xdeb83900e806c0340194088024,2,0x1c38122⟩,
⟨288,0xd38680415c02e,2,0x14d0282⟩,
⟨290,0xd1f673c15c02e,2,0x14d02c7⟩,
⟨642,0xd2067f415c02e,2,0x14d02c9⟩,
⟨665,0xd2167fc15c02e,2,0x14d02ca⟩,
⟨633,0x1a40ce78b9c15c02e,2,0x14d0279⟩,
⟨637,0x1a42cfe8b9c15c02e,2,0x14d027d⟩,
⟨641,0x1a70cff8b9c15c02e,2,0x14d0281⟩,
⟨666,0xd9e6c941c8064,2,0x153034c⟩,
⟨696,0xda66c7c1c8064,2,0x15302ef⟩,
⟨697,0xda76c841c8064,2,0x15302f2⟩,
⟨698,0xda86c8c1c8064,2,0x15302f6⟩,
⟨704,0x1b50d908c5c1c8064,2,0x15302f3⟩,
⟨678,0x1b52d918c5c1c8064,2,0x15302f7⟩,
⟨643,0x6b2b4862eb,2,0x640283⟩,
⟨706,0x3595a43,2,0x6402ce⟩,
⟨548,0xd6567ac15802c,2,0x640224⟩,
⟨288,0xd65680415c02e,2,0x640120⟩,
⟨669,0x6b2b4822eb,2,0x64029d⟩,
⟨200,0x1acacff8b9c15c02e,2,0x640281⟩,
⟨641,0x328c006,2,0x1500290⟩,
⟨628,0x652000c004,2,0x1480274⟩,
⟨672,0x6520576006,2,0x14802af⟩,
⟨629,0xcbb0aec00c004,2,0x1480275⟩,
⟨526,0x32f02bb048004000c004,2,0x148020e⟩,
⟨656,0x651811400a,2,0x1598291⟩,
⟨626,0xca40228014004,2,0x1488272⟩,
⟨672,0xca40228014006,2,0x14882a0⟩,
⟨629,0x1976045002800c004,2,0x1488275⟩,
⟨526,0x65e012008a008002800c004,2,0x148820e⟩,
⟨657,0xcfe673c150028,2,0x14c02c1⟩,
⟨687,0xcff6744150028,2,0x14c02c4⟩,
⟨634,0x33fd9cf05602a0058028,2,0x14c027a⟩,
⟨658,0x34019d105602a0058028,2,0x14c0292⟩,
⟨663,0xd7c6b2c1a8054,2,0x1510297⟩,
⟨664,0xd796a0c1a8054,2,0x15102d6⟩,
⟨691,0xd7a6b1c1a8054,2,0x15102d9⟩,
⟨705,0xd7b6b241a8054,2,0x15102dd⟩,
⟨651,0x1af4d418c1c1a8054,2,0x151028b⟩,
⟨708,0x1af6d638c1c1a8054,2,0x15102da⟩,
⟨674,0x1af8d648c1c1a8054,2,0x15102de⟩,
⟨652,0xd796a0c1ac056,2,0x151828c⟩,
⟨709,0xd7a6b1c1ac056,2,0x15182d5⟩,
⟨711,0xd7b6b241ac056,2,0x15182d8⟩,
⟨713,0xd7c6b2c1ac056,2,0x15182dc⟩,
⟨651,0x35e9a8306b03500ac054,2,0x151828b⟩,
⟨708,0x35edac706b03500ac054,2,0x15182c4⟩,
⟨674,0x35f1ac906b03500ac054,2,0x15182a2⟩,
⟨612,0x6cf41cc066,2,0x13202a7⟩,
⟨670,0xda66c7c1cc066,2,0x153829e⟩,
⟨675,0xda76c841cc066,2,0x15382ee⟩,
⟨714,0xda86c8c1cc066,2,0x15382f1⟩,
⟨718,0xda96c941cc066,2,0x15382f5⟩,
⟨704,0x36a1b2107303900cc064,2,0x15382c0⟩,
⟨678,0x36a5b2307303900cc064,2,0x15382a6⟩,
⟨618,0x2aa13f099849604c,2,0x1350287⟩,
⟨627,0x4e2266,2,0x1398289⟩,
⟨638,0x27e133092c0f404c,2,0x13f026a⟩,
⟨618,0x27e133092c1f404c,2,0x13f826a⟩,
⟨353,0x5d80fc07703901980ac036,2,0x12d0161⟩,
⟨639,0x6cf4634073,5,0x1fe0550099008c8118⟩,
⟨639,0x6cf464431a,7,0x45c1540264000c07fc155027f⟩,
⟨647,0x19d0cba892c17605b,5,0x22b033c01a4128024f⟩,
⟨646,0x4e024a,2,0x1440286⟩,
⟨647,0xdebeeaf6ffac8d4de9b464031007502ec0d605b,24,0x4c60a18143826904da0a4014c81b6036606c01c5038b0124025404c029301e80010155011904ce0b3414202d3⟩,
⟨648,0xce865d449605b,8,0x33608ac13b806900ce09401278294⟩,
⟨649,0xd20673c11606b,6,0x141020f036806c40490095⟩,
⟨679,0x19a2cba8460070037010007c022005,5,0x5100bc00a402602bd⟩,
⟨725,0x1bd7dd5edff591a9bd36e7432ea32018803a80d605b,22,0x131028605100ad415d8294052603d000202aa0232099c1480289044a0b3c14e0287012e0a101698098⟩,
⟨726,0x69033a206b,7,0x69c141026d04ec024804a82c8⟩,
⟨641,0x328c00a,4,0x502002814802b0⟩,
⟨649,0xd37673c11606b,5,0x2cf05380a240db0097⟩,
⟨647,0x6f5f757b7fd646a6f48232018803a80d605b,7,0xa7014382cf052c025c14202d3⟩,
⟨656,0xd20673c17606b,6,0x141020f036606c00490095⟩,
⟨728,0x68fb39e06b,6,0xd3820f02440b180490095⟩,
⟨725,0x37afbabdbfeb2064031017583a80d605b,18,0x16a82d205ac0b30167828405a60b6011282690502026014980f400080aa808c8267⟩,
⟨647,0xdebeeaf6ffb24d7b8c801d406b,27,0xb48143829605200a7016a822504d20a4c15100f401e003b415202e805d8025c0ee01ec03dc0010155011904ce0bac1408098⟩,
⟨725,0x1af6d6383581a805b,3,0xb1007800ed⟩,
⟨729,0x19a2cba892c17601f,5,0x27703380194128024f⟩,
⟨730,0x92c17609f,3,0x678128024f⟩,
⟨5,0x37afbabdbfec932ea32007502ec0d6054,47,0xa800050272056a0aec14a026d04fa0a64166828405260ba816980f205660b04162037c0716025404b8004041a08400028281013006cc0db020f0360024815202d5056c0b4814b0290044a0a1c0f601dc03dc0aa808c8267⟩,
⟨732,0xdebeeaf6ffac8cba8c8062027107502ec0d6055,23,0xa800050272036c026015a82bb052809b414c82cd05080b4c04a81b30360024814980ef00080aa808c8267⟩,
⟨5,0x1bd7dd5edff64997519003a817606b,34,0x11582da05b20a1816e029404da0a64166828405d40b4c16282c701d8001415202d5056c0b4814b0290044a024804a81dc03d807b8155011904ce0a1c0d801b3⟩,
⟨5,0xdebeeaf6ffb2419003a817606b,13,0xc052609c813482b2000a06d800202aa0232099c1408098⟩,
⟨617,0x65d328e092,6,0x13a000e00180a4c13482b2⟩,
⟨732,0x1af6d6383581a8013,3,0xb1007900ef⟩,
⟨733,0x34dd9cf1758b0c0d6004,8,0x5760ad414a027205ac0a241678098⟩,
⟨734,0xd7b6b241ac0d4,3,0x3b016382c1⟩,
⟨750,0x37af9a2cba81540700240100044018005,7,0x3f400e805900520af41be004f⟩,
⟨751,0x34819cf05400b8058028,5,0x282034e0a4413d02c8⟩,
⟨115,0x8c00e003e01b00c805001e008,3,0x1780398074⟩]
set_option maxRecDepth 65536 in
private def s2_4 : ReplayFast.Store4 := (Q7RupNew.run 5 s1_4 program2).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
private theorem ok2 : (Q7RupNew.run 5 s1_4 program2).1 = true := by rfl
private def program3 : List Q7RupNew.Step := [
⟨5,0x1bd7dd5edff6a60ea,50,0x15002b505760a5000502d605ba0a24167828405a60b7814982dc05480b5415b02d205980b601128269053800141438281053407f400201ee03d80770155013f027c04f408c81150130025c04a809205500df41c0838a060209fc1328267⟩,
⟨116,0xce8092c03c01c,10,0xcd827704560a5013482810062093c0c98250⟩,
⟨317,0x69033a20eb,7,0x23c141026d04ec06c80da82c8⟩,
⟨639,0xd36673c1d602d,7,0xb3014e01220120023c0da81b7⟩,
⟨639,0x69b339e0eb,11,0xa7004982cc05040b18107827f052c06c80da81b7⟩,
⟨647,0x67404960db,12,0xca09dc115829404d20a040188193033a067c1278250⟩,
⟨726,0x6bdb592073,5,0x1d3058e0b0407700f1⟩,
⟨726,0x6c93592073,10,0x15101eb03b60a9017602d601dc03c407982eb⟩,
⟨13,0x6520114004,3,0x3413a0272⟩,
⟨626,0x69bb3a20eb,11,0xa64136809301200a70167813d036406d40db82cd⟩,
⟨732,0x6d4b64a073,6,0xfa82ce05340d4c08b0118⟩,
⟨733,0x1a40ce782b815803b,4,0x504083c0498090⟩,
⟨672,0x329008a,4,0x540002c005000d⟩,
⟨753,0x69033a203b,7,0x69c141026d0126024013b02c8⟩,
⟨754,0x34d99d1,12,0x11e0a0813681b303600a7017882c805980a581630276⟩,
⟨755,0xd3766ec17402c,10,0x49829c05320b3c0d382c804580b0c14002cd⟩,
⟨33,0x4600b00380100064028007,3,0x8402e0059⟩,
⟨92,0x69bb3760ba,6,0x48029c05e60b3c16402c3⟩,
⟨92,0x34dd9bb,9,0x8f053208b00d981b000b80b0c14002cd⟩,
⟨755,0x1a42ce882ec05c02c,4,0x53209b40d981b0⟩,
⟨757,0xd3667f41740ae,6,0x14e009305980a081630296⟩,
⟨758,0xd41673c1740ac,6,0x48020f05380b1811682ac⟩,
⟨759,0x6dfb64a0e5,8,0x550045c18102ce05e807d40fb8300⟩,
⟨778,0xd916b1c126056,8,0x5d20a9016282d503c607b40f782e7⟩,
⟨779,0x6df364606a,9,0x11405940ae80ff01f705500bf817802fc⟩,
⟨780,0x6dfb64a064,4,0x5ee0a681a98300⟩,
⟨337,0x5c00e206e03601a00a0030,2,0xa88259⟩,
⟨646,0x4e024a,1,0x286⟩,
⟨611,0x24a,2,0x1318286⟩,
⟨627,0x4cc24a,2,0x1398286⟩,
⟨610,0x24a,2,0x1310286⟩,
⟨641,0x1946,3,0x2c14082b0⟩,
⟨646,0xdd56c8c0d4067,11,0xc0815402ba000c07f415503080616045008c0306⟩,
⟨688,0x6a0b39e02d,6,0xd9812205ec0ab00478099⟩,
⟨758,0xd7a092c1b6054,6,0x16902b605e40acc14381db⟩,
⟨617,0x32e8092,2,0x1348281⟩,
⟨502,0xcbb0b0c120010,2,0xfb0281⟩,
⟨641,0x6eaf64a067,11,0xd4c002829a000c07f415502670618045008c0309⟩,
⟨186,0x99c0ee017,3,0x2e812f825e⟩,
⟨781,0x1ba8dbdec84636067,8,0x3fa0ae415502fe060a0c0c08a0118⟩,
⟨781,0x1ba8dbdec840d4067,6,0x302a805540c341828118⟩,
⟨782,0x6b2b4020eb,7,0xa70049828302400a000da81b7⟩,
⟨690,0x32e808a,3,0xa8013482b2⟩,
⟨670,0xda66c7c0cc064,3,0x7d415c029e⟩,
⟨696,0x6c8358e0d7,8,0x1da0a9015982e505c4074c0f582d4⟩,
⟨375,0x5f810007f03d01b80bc03e,2,0xbb8260⟩,
⟨783,0x69bb3fe0ad,8,0x538024c167829905900b340d381b0⟩,
⟨784,0x6df36460e4,4,0x22a0c2c15d02fc⟩,
⟨778,0x6c8b58e093,10,0x17482b3054803b016a830a05ce078c0f681ef⟩,
⟨557,0x35040ad,10,0x49829c024408b415601a70360089415901b1⟩,
⟨785,0x5e010007903a01a00ae038,4,0x20405a40b6825b⟩,
⟨684,0x6a0b39e0ac,4,0x41e0b1815802ac⟩,
⟨688,0x36f9b23,6,0x165011703ea0c2c18802fc⟩,
⟨779,0x6c8358e057,8,0x3b60a9015982e505c403b007802d4⟩,
⟨784,0x1ba8d9083980e406b,10,0x18282aa05f007f415182c005f80c0c08a8117⟩,
⟨784,0xdd46c840e406b,8,0x60a0be015502b903fe07d41880115⟩,
⟨786,0xdd46c841ce072,8,0x60a0be815502a803fe07f818802ed⟩,
⟨787,0xdbd6c841cc06a,8,0x57207dc08a02a805460be817c02ed⟩,
⟨781,0x6ea3642072,11,0xaa017f000605460aa8186830506260c481880303⟩,
⟨557,0x35059cf,2,0x156022d⟩,
⟨684,0x4a00700300148098032005,4,0x11200b003c824c⟩,
⟨496,0x19760480228024010,4,0x5400a4c0f801f6⟩,
⟨617,0x1974,3,0x1590269⟩,
⟨549,0x19ce,2,0x1128269⟩,
⟨557,0x1a82,2,0x1168225⟩,
⟨690,0x6ea358e057,3,0xc3418580f1⟩,
⟨784,0x34d808b,12,0x244023c166020f05380b7417a81b6036806c414b0225⟩,
⟨786,0x69b017406b,5,0x2cc05380b6004b8225⟩,
⟨656,0x34d806b,4,0x6240a4014b0225⟩,
⟨757,0x69b33fa0ad,3,0xbd40d801a7⟩,
⟨757,0x69b0150028,13,0x1b305380a08048008f04f40bd416602c605220b2014b0225⟩,
⟨648,0x674049605b,2,0x1440269⟩,
⟨729,0xcd1092c17601f,2,0x16c8269⟩,
⟨737,0x363c30b,2,0x170822d⟩,
⟨655,0x6c8062230b,2,0x147822d⟩,
⟨527,0x67f015802c,2,0x1078225⟩,
⟨290,0x68f815c02e,2,0x910225⟩,
⟨633,0xd200b9c15c02e,2,0x13c8225⟩,
⟨649,0x69b811606b,2,0x1448225⟩,
⟨631,0x668813801c,2,0x13b8269⟩,
⟨685,0xcd20270038018,2,0x1568269⟩,
⟨555,0x674013c01e,2,0x1158269⟩,
⟨728,0x347c06b,2,0x16c0225⟩,
⟨639,0x34d80eb,2,0x13f8225⟩,
⟨751,0x1a4005400b8058028,2,0x1778225⟩,
⟨634,0x19fe05602a0058028,2,0x13d0225⟩,
⟨692,0x6a68190048,2,0x15a022d⟩,
⟨750,0x1bd7cd101540700240100044018005,2,0x1770269⟩,
⟨701,0x3344018,2,0x15e8269⟩,
⟨664,0x6bc81a8054,2,0x14c022d⟩,
⟨652,0x6bc81ac056,2,0x146022d⟩,
⟨651,0x1af406b03500ac054,2,0x145822d⟩,
⟨622,0x34d82eb,2,0x1370225⟩,
⟨623,0x347c2e7,2,0x1378225⟩,
⟨657,0x67f0150028,2,0x1488225⟩,
⟨557,0x6b1819c04e,2,0x142822d⟩,
⟨617,0xcd10460070037010007c022005,2,0x1538269⟩,
⟨549,0xd2002b815803b,2,0x16e8225⟩,
⟨645,0xbc03e010007903a019c0b0038,3,0x48c0b4816c⟩,
⟨679,0xd900c441b40d4,5,0xed05300a90170028f⟩,
⟨101,0x92c03e01d,3,0x194128024f⟩,
⟨733,0x6c781b40d4,5,0xed05480a6017082df⟩,
⟨786,0x34d8092,11,0x9d4007800e00180a4c15a82a005760a501790310⟩,
⟨733,0x6c781b4056,4,0x3a60a3016e82df⟩,
⟨788,0xd36008403c019,10,0x14e026e00cc0b6803a022b05e4093c1280263⟩,
⟨788,0x69b0042019,10,0x14e026e00d00b6418a029405e4093c1280263⟩,
⟨789,0x674049603b,5,0x7400cc01a01278250⟩,
⟨729,0x67404960bb,4,0x4560b6416d0294⟩,
⟨8,0x7e02000f907b03a01b0078,3,0x2011b0234⟩,
⟨564,0x6bc80ac054,3,0x74c14c028c⟩,
⟨566,0xd900c441b4056,4,0x3a60a3015382e0⟩,
⟨679,0x92c00c004,7,0x88c0c9804a00620940127828d⟩,
⟨696,0x6c8358e056,3,0xb1415c02e2⟩,
⟨790,0xd7b6b240ac054,3,0x74c16082c7⟩,
⟨791,0xd20674405c02c,5,0x1a704da0a081640276⟩,
⟨792,0x1a6ece880e805c02c,5,0x29c05e60b3c1668317⟩,
⟨793,0x34dd94904900e805800b,7,0xaec14a02b506300a4c04a000f⟩,
⟨793,0xd37652412400b,3,0xc6404b0091⟩,
⟨794,0x3645ac706a01680ac054,6,0x15201eb05d20b1015982e7⟩,
⟨794,0x1b22d6381680ac054,6,0x17482a4058a076c0e9831a⟩,
⟨795,0x1a6c05700e805c02c,7,0x6c014e020f05980a080910296⟩,
⟨795,0xd3600e805c02c,7,0xb30163029c041e06cc0d3831b⟩,
⟨796,0xda76c841cc0e4,3,0x45015182b9⟩,
⟨797,0x6c8c1f00f207303900f0066,7,0xaa808b0231054c0ac01800307⟩,
⟨798,0x35e4073,3,0x8d007880ee⟩,
⟨799,0xdeb83900e8071034019409a005,4,0x23e0508066807b⟩,
⟨800,0xd7b6b24614056,5,0x2a403d603b41638316⟩,
⟨801,0x6bd01e605b,5,0x28b01e003b40ee01ec⟩,
⟨802,0x35e40f3,5,0xec05180a600ee01ec⟩,
⟨803,0xd1f02c4152091,6,0x47820f024407040df02c6⟩,
⟨800,0x6bdb59230a,6,0xed82a4058203c00760320⟩,
⟨804,0xd7a6b1c0ac054,3,0x74c15982c5⟩,
⟨805,0x347c0eb,6,0x47820f02440b180d901b5⟩,
⟨806,0x35e4093,5,0xec05180a600f181ed⟩,
⟨807,0xd916bd758e0f3,7,0xa9016a82e905ce07700f601ee⟩,
⟨808,0x337409b00f0070036018,5,0x19b052a0ab415e82d1⟩,
⟨809,0x6c935920f3,10,0x15100f001da0a9017602de03b807b00f702eb⟩,
⟨810,0xcff092c17602c,3,0x9b416c81b0⟩,
⟨811,0xd7a6b1c1ac0d4,3,0x3b015982c5⟩,
⟨812,0x6c97646067,3,0xa181408117⟩,
⟨813,0xd92ec8c1e60ea,9,0x2a8022a099414d02ce04c80cb00fe81ff⟩,
⟨753,0x69bb3a20ba,6,0x14e02f105620b2c1630276⟩,
⟨814,0x1baad918c6c1cc06a,4,0x5940c081430306⟩,
⟨815,0xda86c8c1cc0e4,3,0x45015d02ca⟩,
⟨816,0xd916b1c0e605a,3,0xc6807880ee⟩,
⟨812,0x6c976460eb,11,0xaa808b026705340c0013202ce065807dc0ff0006⟩,
⟨817,0x1baad918c6c1c806a,9,0x11605740aa80ff830206100cb818302b0⟩,
⟨818,0x6d4b592073,2,0x16b02dc⟩]
set_option maxRecDepth 65536 in
private def s3_4 : ReplayFast.Store4 := (Q7RupNew.run 5 s2_4 program3).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
private theorem ok3 : (Q7RupNew.run 5 s2_4 program3).1 = true := by rfl
private def program4 : List Q7RupNew.Step := [
⟨819,0x1b25d918c6c1d4072,5,0x26705540c0819682f4⟩,
⟨819,0xd92ec8c0e406a,3,0xaa0199832c⟩,
⟨820,0x6c93596057,8,0x548076c176029705b603b007802eb⟩,
⟨821,0x337597704d807803801b,5,0x19b052a0af015d82d1⟩,
⟨800,0x3645ac9,4,0x6400ba417382d7⟩,
⟨759,0xdbf6c97646072,6,0x8a833305340bdc1a98300⟩,
⟨663,0x6be359605b,5,0x1d305920a5c07680f0⟩,
⟨819,0xd2166ec05c02c,5,0x1a7053208b01618280⟩,
⟨822,0x6eab592072,7,0xca415502f706100c181580320⟩,
⟨823,0x34859d105400b8058028,5,0x1a705320a481578280⟩,
⟨759,0x6c97646072,5,0x26705540bdc196832c⟩,
⟨813,0x34dd9d105d02b0150028,8,0x1200a4814e0280059e0b3416402af⟩,
⟨824,0x6b241f0078,9,0x2aa065208c417b82b006640c801800307⟩,
⟨825,0x116013,3,0xa34007000c⟩,
⟨629,0x32ec013,5,0x27506720030007800e⟩,
⟨826,0x3644013,10,0x18d00f401de03c815b02d205e40a5015d8275⟩,
⟨0,0x58408b,3,0xa4c19c8000⟩,
⟨814,0xdd56c8c63606a,3,0x7d4198832e⟩,
⟨817,0x6eab58e0e603981a80c805a,8,0x55007dc19702a6066004601800306⟩,
⟨737,0x363c0da,4,0x1e00a9016e82e1⟩,
⟨825,0x69bb3a206b,4,0x63002540490097⟩,
⟨827,0x6d4b6460e607201c40d2049,3,0xa980968133⟩,
⟨828,0x668823005801c0080010005,3,0x16402602bd⟩,
⟨364,0x5e010007903b01d00b0038,2,0xb6025b⟩,
⟨814,0x6eab58e073,8,0x55007f81970331066003cc08b0119⟩,
⟨817,0x1babd91eb240e6064,6,0x2832c06180cc816b0309⟩,
⟨713,0x6c9359605a,7,0xa900f582ec05920cd016d82eb⟩,
⟨818,0xda86c8c0cc064,3,0x7d415d02ca⟩,
⟨820,0x1af4d6383e41b20c9,3,0xcac0fc01f9⟩,
⟨215,0xa403200ce0580280124088008,3,0x49006b80d3⟩,
⟨0,0xcbb0240024010,3,0xfb01f0⟩,
⟨292,0x6b2b3d603b,6,0xd381200448024004982e4⟩,
⟨496,0x3649acb,3,0xb2414b82eb⟩,
⟨502,0xd926b24126054,9,0x2a401e00bb015102c103da07bc0f182eb⟩,
⟨663,0x1b24d6481680ac054,7,0xa880f581db05480bb018b02eb⟩,
⟨713,0x68f805c02c,4,0x34e083c09102c6⟩,
⟨817,0x6b2758e073,4,0x6620cb808b0320⟩,
⟨829,0x668823005801c0080028008,2,0x2c82bd⟩,
⟨830,0xdd56b1c126072,5,0x30805600aa81850004⟩,
⟨690,0x6ea358e072,3,0xae018682b2⟩,
⟨696,0x3641ac7,2,0x15c030b⟩,
⟨779,0xd376744150028,9,0x299011e06cc149032d061e0abc14002cd⟩,
⟨566,0x6c80622056,4,0x3d60a3011b02e0⟩,
⟨566,0x3640311,8,0x3b60a6015200ec01e008d814782e0⟩,
⟨655,0xd1f00c4052011,3,0xb2405180a6⟩,
⟨652,0x363c056,4,0x3d60a3016e82df⟩,
⟨94,0x46007002000c8058028008,1,0x5e⟩,
⟨733,0x33740db04d807803801b,4,0x52a09dc0cf819d⟩,
⟨736,0xcdd65dc49603b,5,0x33500d001981278250⟩,
⟨783,0x12584600b0038010007c032008,5,0x2a70098014002c805a⟩,
⟨813,0x197608802400a00300100048018008,2,0x1f8000⟩,
⟨174,0x5f01f808003e81e80d805c,3,0x2b80ba0175⟩,
⟨372,0x6b2b37606b,10,0x1160120036006cc14e02830666025c0490095⟩,
⟨362,0x5e01f008003c81d80d0058,3,0x2b00b7016a⟩,
⟨366,0x6b2b3a206b,8,0x5380a741798317012e024804a82c2⟩,
⟨373,0x1a42ce883ac05c02c,4,0x53209b40da81b2⟩,
⟨755,0x69bb3a202c,5,0x32a05900bc41658262⟩,
⟨791,0xda76c840cc064,3,0x7d415182b9⟩,
⟨831,0x35959d105400e8058028,8,0x53a0a7016401b0055e0a4814002c2⟩,
⟨317,0xd6567441d603a,4,0x53a0a7009e81b7⟩,
⟨185,0x99c0ee027,3,0x2e412f825e⟩,
⟨832,0x12580a4032009,3,0xa9c013002c⟩,
⟨291,0x4a00ee06701c00a4048008,4,0x10e04a8091824c⟩,
⟨298,0x69bb3a202e,5,0x1b305040bc413b02cb⟩,
⟨753,0x6bd358e0f3,3,0xcac0f601dc⟩,
⟨807,0x6c8b58e0f3,2,0x19382f1⟩,
⟨833,0xdd56c8c0e4066,13,0x2a8022a0c0815302ca03fe07f400302aa06100ac01800306⟩,
⟨524,0x3f010007c83cc1b00b8,4,0x46a0834106025b⟩,
⟨525,0x4a00ce0300148064010005,6,0x928085055801e412600be⟩,
⟨565,0x3649ac902d0164092019,3,0xa5c083810a⟩,
⟨834,0x6c97593ac7,3,0xbdc1988320⟩,
⟨628,0x652000c004,1,0x274⟩,
⟨404,0x1c407203501900c5,2,0x1288194⟩,
⟨362,0x2f008003c81d80d0058,2,0x12d816a⟩,
⟨547,0x12408a009002800c004,1,0x223⟩,
⟨174,0x2f808003e81e80d805c,2,0x12e00ae⟩,
⟨8,0x3f010007c83d81d00d8,2,0x12d8008⟩,
⟨353,0x2ec07e03b81980ac036,2,0xaa0161⟩,
⟨220,0x2940ca02d013009600a,2,0xa000dc⟩,
⟨380,0xc40320150089,2,0xcc017c⟩,
⟨466,0x3940da067032c11404a,2,0x181d2⟩,
⟨395,0xc40320120089,2,0xcc018b⟩,
⟨396,0xc402a0120089,2,0xcc018c⟩,
⟨381,0x3180cc04e024011a00c,2,0xbe818d⟩,
⟨128,0x24c06601b00b804e006,2,0x1258080⟩,
⟨363,0x5e00f207603a01a00b0038,2,0x12d816b⟩,
⟨376,0x5f810007f03d01d80dc03e,2,0x1300178⟩,
⟨374,0x5f80fe07a03b01b80bc03e,2,0x1300176⟩,
⟨133,0x4a00d003801800a4048008,2,0x1260085⟩,
⟨136,0x4a00d003801800a404c024,2,0x1260088⟩,
⟨134,0x4a00d003801800a404c008,2,0x1260086⟩,
⟨137,0x4a00700300148098048008,2,0x1260089⟩,
⟨397,0x3600f005882b8158090,2,0x12681c5⟩,
⟨66,0x4400600200088038018008,2,0x1230042⟩,
⟨63,0x4400a00300100044018008,2,0x123003f⟩,
⟨453,0x3600b105702b0150090,2,0x12681c6⟩,
⟨365,0x5e010007903b01d00d0038,2,0x12d816d⟩,
⟨377,0x5f810007f03d01d80dc05e,2,0x1300179⟩,
⟨65,0x4400a0030010004401c00c,2,0x1230041⟩,
⟨64,0x4400a0030010004401c008,2,0x1230040⟩,
⟨336,0x5c010007103701a00a0030,2,0x12c8150⟩,
⟨335,0x5c010007103601a00a0030,2,0x12c814f⟩,
⟨454,0x65e012008a008002800c004,1,0x20e⟩,
⟨526,0x7c02000f107703a01a00b0,2,0x12c8226⟩,
⟨251,0x6f5c0e805c02c0154088014,2,0x7b00fb⟩,
⟨371,0x5f010007d03a01b00b803c,2,0x12e0173⟩,
⟨112,0x4700b803c010007402800c,2,0x1240070⟩,
⟨468,0x6f81fc0bf05d02d815c09e,2,0x12701d4⟩,
⟨427,0x6a01d00b805802a414c0a4,2,0x12601ab⟩,
⟨216,0x5200d0058028012408c044,2,0x12900d8⟩,
⟨214,0x5200d00500248118088008,2,0x12900d6⟩,
⟨212,0x5200d0058028012408c008,2,0x12900d4⟩,
⟨91,0x4600b003800c8058028008,1,0x5b⟩,
⟨93,0x4600b002000c8058028008,1,0x5d⟩,
⟨90,0x4600b0038010006402c008,1,0x5a⟩,
⟨89,0x4600b00380100064028008,1,0x59⟩,
⟨213,0x5200d00580248118088008,2,0x12900d5⟩,
⟨135,0x4a00d00380148098048008,2,0x1260087⟩,
⟨211,0x5200d00580280124088008,2,0x12900d3⟩,
⟨550,0x7e02000f907a03a01b00b8,2,0x12d8233⟩,
⟨563,0x7f02000fd07d03d01b80bc,2,0x12e023e⟩,
⟨574,0x7f02000fd07d03d01d80bc,2,0x12e023f⟩,
⟨287,0x6f5c0e806c0340194088024,2,0x8d811f⟩,
⟨440,0x8781d80bc05802b414808c,2,0x4c81b8⟩,
⟨544,0x7a01f00e907303901900a8,2,0x12b8220⟩,
⟨551,0x7c02000f107703b01d00d0,2,0x12c8227⟩,
⟨572,0x7e81fc0fc07d83c81b40ba,2,0x105823c⟩,
⟨48,0x43811c04e017007801e006,2,0x18003c⟩,
⟨60,0x5e010007903a01a00b0038,2,0x12d8169⟩,
⟨361,0x1d807c03641a80c8,2,0x12a81fa⟩,
⟨506,0x1d807c03641ac0c8,2,0x12a81fb⟩,
⟨507,0xcbb6524124012,2,0x14982b5⟩,
⟨519,0x32f19490490240024010,2,0x1498207⟩,
⟨566,0x1b20,2,0x11b02a5⟩,
⟨575,0x3645af5,2,0x15282e3⟩,
⟨590,0x3649af7,2,0x15282e8⟩,
⟨593,0x6c935ea30b,2,0x15282ea⟩,
⟨608,0x6c8b5e630b,2,0x15282e6⟩,
⟨659,0xd37690417403a,2,0x14e02cf⟩,
⟨677,0xd3668fc17403a,2,0x14e02cc⟩,
⟨643,0xd65690c17403a,2,0x14e0283⟩,
⟨622,0x69b017403a,2,0x14e026e⟩,
⟨689,0xd3768fc17403a,2,0x14e02b1⟩,
⟨668,0xd65690417403a,2,0x14e029d⟩,
⟨669,0x6d4c1e0070,2,0x18082a9⟩,
⟨693,0xdbf6d441e0070,2,0x15482fd⟩,
⟨614,0xda88c6c1e0070,2,0x1548266⟩,
⟨716,0xdbe6d3c1e0070,2,0x15482f9⟩,
⟨719,0x1b7eda78c6c1e0070,2,0x15482ff⟩,
⟨681,0x1b7cda68c6c1e0070,2,0x15482fb⟩,
⟨623,0x68f816c036,2,0x137829b⟩,
⟨636,0xd2167fc16c036,2,0x14d827c⟩,
⟨635,0xd2067f416c036,2,0x14d827b⟩,
⟨633,0x1a4005b02b806c02e,2,0x14d8279⟩,
⟨637,0x34859fd05b02b806c02e,2,0x14d827d⟩,
⟨200,0x35959ff05b02b806c02e,2,0x14d80c8⟩,
⟨667,0xd926bdc1b405a,2,0x15202ec⟩,
⟨739,0xd916bd41b405a,2,0x15202e9⟩,
⟨741,0xd906bcc1b405a,2,0x15202e5⟩,
⟨593,0xd926bd41b405a,2,0x1520251⟩,
⟨608,0xd916bcc1b405a,2,0x1520260⟩,
⟨615,0x6dfc1e4072,2,0x13382aa⟩,
⟨676,0xdd56df41e4072,2,0x1550308⟩,
⟨742,0xdd46dec1e4072,2,0x1550305⟩,
⟨561,0x1b7d07c03c80f0072,2,0x1550231⟩,
⟨673,0x3755b7b07c03c80f0072,2,0x15502a1⟩,
⟨613,0x6d4c1d406a,2,0x13282a8⟩,
⟨682,0xdbf6d441d406a,2,0x1540302⟩,
⟨744,0xdbe6d3c1d406a,2,0x15402fe⟩,
⟨745,0xdbd6d341d406a,2,0x15402fa⟩,
⟨614,0x1b5107803a80e006a,2,0x1540266⟩,
⟨719,0x36fdb4f07803a80e006a,2,0x15402cf⟩,
⟨680,0x36f9b4d07803a80e006a,2,0x15402a9⟩,
⟨129,0x40a127,2,0x90081⟩,
⟨227,0x40a14f,2,0x900e3⟩,
⟨107,0x40a11b,2,0x9006b⟩,
⟨221,0x40a14b,2,0x900dd⟩,
⟨255,0x20503901a80cc064,2,0x900ff⟩,
⟨18,0x40a07202d01580a8012,2,0x900fa⟩,
⟨113,0x41211d,2,0x98071⟩,
⟨226,0x41214d,2,0x980e2⟩,
⟨250,0x20903901a80cc064,2,0x9811d⟩,
⟨31,0x82408802400a0030010005,2,0x9801f⟩,
⟨19,0x8240e803c01c00c8048014,2,0x980b4⟩,
⟨99,0x42a119,2,0xb0063⟩,
⟨180,0x42a149,2,0xb00db⟩,
⟨22,0x42a111,2,0xb0047⟩,
⟨71,0x44218d,2,0xc08195⟩,
⟨219,0x88412408a,2,0xc08180⟩,
⟨285,0x8841d80bc05802b414808c,2,0xc081b8⟩,
⟨97,0x41a119,2,0xa0061⟩,
⟨140,0x41a129,2,0xa008c⟩,
⟨286,0x20d03901a80cc064,2,0xa011e⟩,
⟨20,0x83408802400a0030010005,2,0xa0020⟩,
⟨32,0x43a19b,2,0xbf81a1⟩,
⟨382,0x87412408a,2,0xbf817e⟩,
⟨338,0x422171,2,0xa8152⟩,
⟨218,0x422149,2,0xa80da⟩,
⟨141,0x422129,2,0xa808d⟩,
⟨70,0x422111,2,0xa8046⟩,
⟨21,0x21103901a80cc064,2,0xa811a⟩,
⟨132,0x432127,2,0xb8084⟩,
⟨23,0x432119,2,0xb8064⟩,
⟨100,0x44a1a9,2,0xc181ad⟩,
⟨282,0x44a1c9,2,0xc181e2⟩,
⟨383,0x44a1e9,2,0xc18221⟩,
⟨384,0x89412408a,2,0xc18182⟩,
⟨385,0x22507903a81cc0e4,2,0xc181bc⟩,
⟨386,0x4521f1,2,0xc28229⟩,
⟨387,0x8a412408a,2,0xc28184⟩,
⟨388,0x4621b7,2,0xc481cb⟩,
⟨389,0x46219b,2,0xc481a4⟩,
⟨405,0x4621a9,2,0xc481af⟩,
⟨417,0x4621b1,2,0xc481c8⟩,
⟨420,0x4621c1,2,0xc481da⟩,
⟨1,0x8c412408a,2,0xc48001⟩,
⟨393,0x45a1e1,2,0xc38205⟩,
⟨390,0x8b412408a,2,0xc38186⟩,
⟨381,0x18c066027012008d,2,0xe8817d⟩,
⟨391,0x6eab646067,2,0x8b8286⟩,
⟨0,0x65d8120010,2,0x13a8000⟩,
⟨429,0x6c8b58e073,2,0x798330⟩,
⟨431,0x6eab646072,2,0xc38341⟩,
⟨440,0x65db292092,2,0x13a81fb⟩,
⟨5,0xdebeeaf6a60ea,2,0x1800005⟩,
⟨444,0x8a009002800c004,2,0x1470223⟩,
⟨50,0x14a065016809804b,2,0x1900dc⟩,
⟨220,0x1ca06d033819604a,2,0xc901d2⟩,
⟨402,0x32f0090008002800c004,2,0x14681c6⟩,
⟨454,0x3f40fe07e03ec1b40ba,2,0x108023c⟩,
⟨48,0x21c04e017007801e006,2,0x1228030⟩,
⟨456,0x2500300148098032005,2,0x5f02ac⟩,
⟨459,0x25006701800a4032005,2,0x16020d⟩,
⟨466,0x6f5c0e8071034019409a005,2,0x8d831f⟩,
⟨474,0x5e010007903a019c0b0038,2,0x12d8285⟩,
⟨115,0x8c00e003e01b00c805001e008,1,0x73⟩,
⟨482,0xcbb04401200500180080018008,2,0x13a832d⟩,
⟨507,0x3755a6f,6,0x1988336056c0b4c1680284⟩,
⟨517,0x6c8b2ec0eb,7,0xc2815b01b805a40a8013f8002⟩,
⟨525,0x6deb64206a,4,0x3fc0ba418982ed⟩,
⟨36,0x12580a4022009,3,0xa9c012002a⟩,
⟨528,0x1baad9083e00f0067,10,0x15c82e803fa00181508304023004501068117⟩,
⟨545,0x4a00700300148098022005,3,0x2240150079⟩,
⟨547,0x6deb642066,4,0x22a0c5c10682f8⟩,
⟨553,0xdbe6c841e6066,8,0x5d0045415182c003fe07f400302fc⟩,
⟨547,0x1baad9083e00f0066,12,0x4fe0b4817402b6062e0cb808c8116054208a41118304⟩,
⟨553,0xdbf6b1c1e6067,7,0xae8155032703fa001808a0117⟩,
⟨572,0x1b7cd9083c00e0067,7,0xae40fb82cc0550045008b82ed⟩,
⟨581,0x6c841f00f007501e00e0067,10,0xfe82b904620aa0176811802280b3c1838117⟩,
⟨645,0x1b7ed9183c00e0067,7,0xae80fb82b5059e045008b82f0⟩,
⟨127,0x12584a00d006701c00c0052008,5,0x2a700f201fc0428086⟩,
⟨646,0x19d107c01e00cc064,17,0x23105d006b4193831706640aa8139030706720a10169833805700ad816902f2⟩,
⟨654,0x1b2107c03c01d407803901c00d4066,7,0x7fc1518231059e0aa018382ed⟩,
⟨681,0x36fdb2307803a80e0066,5,0x115059e0cc817802b5⟩,
⟨502,0x6c93592093,7,0xa6c07682de03ec07b40f781e3⟩]
set_option maxRecDepth 65536 in
private def s4_4 : ReplayFast.Store4 := (Q7RupNew.run 5 s3_4 program4).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
private theorem ok4 : (Q7RupNew.run 5 s3_4 program4).1 = true := by rfl
private def program5 : List Q7RupNew.Step := [
⟨684,0xd6383c01d407903501a40cc029,10,0x13381ad064e0cc81678266062e04e409b02b8⟩,
⟨698,0xda86b1c1e60e4,3,0xcbc19381ff⟩,
⟨745,0x25007903280c0052008,4,0x10a04d803d00bf⟩,
⟨681,0x1b7ed9183c00e0066,4,0x59407f815a82a9⟩,
⟨693,0xd6566ec1d602c,3,0x8b018701b2⟩,
⟨746,0x43a09b,3,0x5f80c98191⟩,
⟨714,0x36fdb2307503981c8066,5,0x2aa022a0a9818002ca⟩,
⟨732,0x6c976460ea,4,0x4ca0b7008c82f7⟩,
⟨632,0x67ab2ee09b00f0070036018,4,0x33601dc13c02bf⟩,
⟨698,0x6df73a20f807501e00d4066,10,0x11882ba023604581550286060e0ad816902f2⟩,
⟨748,0x6bdb59205b,3,0xc5807800ed⟩,
⟨727,0x3649ac9,7,0xb780f581db04a20bb016b824e⟩,
⟨748,0x6bd358e073,3,0xc9007880ee⟩,
⟨759,0x1af4d6381e40b2019,3,0xc90084010b⟩,
⟨753,0x6c9358e0f3,7,0xb5412882f103d807b80ee024e⟩,
⟨758,0xd916b1c496054,6,0x78026006480bd816a023f⟩,
⟨758,0x6c8b58e24b,8,0x3d6098019580ed01ec0bd811f82d4⟩,
⟨761,0x1af4d6385e0100079034019c070019,6,0x192015e02b205a80ed02f7⟩,
⟨748,0x6c9358e073,9,0x2c403d6076c12882ec01e603c4077024e⟩,
⟨762,0x36460f007501c80e006a,7,0xcbc0ff81fd04ce099816782f0⟩,
⟨758,0x1ac712583e01d4078,6,0x11882ec05e20b7015802f6⟩,
⟨581,0xd9083e01e00ea03c01c80e006a,2,0x1470245⟩,
⟨654,0x1b50d9183e00f0072,5,0x32f03fe07f411882b0⟩,
⟨763,0x1a6f,6,0x16b8342056c0b4c1680284⟩,
⟨765,0xd20674415c0ac,5,0x8f04da0a081640276⟩,
⟨766,0xdd56c8c1d406a,6,0x8b0332055406bc0c38306⟩,
⟨766,0x6eab6460ea,3,0x46417f01af⟩,
⟨290,0x68f815c0ac,4,0x244023c10782c6⟩,
⟨767,0x6d4b6460e607201e40d2029,3,0xa980980136⟩,
⟨751,0x34dc0a801d00b8058028,7,0x9e814c81b003660a4c17782cd⟩,
⟨769,0x6bd358e0db,3,0xcac0f581db⟩,
⟨769,0x3645ac7,7,0xc9007800ed04c00c0416a023f⟩,
⟨770,0x36440f3,5,0x26006420c880f7023f⟩,
⟨772,0x3644093,9,0x28b01e003b4130023f03c607bc0f68326⟩,
⟨773,0x1e60ea,7,0xad817882d205b80c481810004⟩,
⟨776,0x69b812406b,6,0x15d81b805280a8019c8289⟩,
⟨772,0x1b22,5,0x2d206240ad81820301⟩,
⟨778,0xd37674411603a,5,0x2fd052606c40db01b4⟩,
⟨466,0x37ae079038819409a005,3,0x7480990158⟩,
⟨483,0x1b2404981680ac054,5,0x28b04a207b40f781e3⟩,
⟨493,0xd21674411603b,6,0x1368299036206d00480093⟩,
⟨483,0x3648073,8,0x5a40c4815b01e305d803cc07880ee⟩,
⟨124,0x4a006e03001780a4032005,2,0x3e01c8⟩,
⟨495,0xdbf6c8c1e0070,2,0x1548285⟩,
⟨645,0x34800f105882a0122028,7,0x23c141027a0380070c1640291⟩,
⟨651,0xd7a036c0ac054,3,0xa2c0f581db⟩,
⟨681,0x1b24d6381680ac054,6,0x16201eb03b60944192024e⟩,
⟨18,0x8140f207202d0164032012,3,0x48084010b⟩,
⟨549,0xd3602c4122028,10,0x15282d9044a098c0df01c106460a5817902f5⟩,
⟨662,0x3649ac703c81680b2019,3,0xaa40858108⟩,
⟨787,0x1b50d9183c41d20c9,3,0xcbc1090218⟩,
⟨751,0x1a6e05401ac074028,3,0xbbc04a8092⟩,
⟨790,0xcdd092c1b6018,9,0x65052a0ab415e82d1033e0674128024f⟩,
⟨725,0x1b22d6383681ac0d4,4,0x5c60b5419582e7⟩,
⟨298,0x34dd9d1,3,0x23c09502f3⟩,
⟨572,0xdbe6c841e0070,8,0x55007f808a82a3062e08f016602ed⟩,
⟨528,0xdd56c841f0078,2,0x1118210⟩,
⟨547,0x6d3b6420f3,3,0xc700ff81fd⟩,
⟨184,0x99c04e017,3,0x2e012f825e⟩,
⟨163,0x34dd9d101d00c4052011,3,0xc6005180a6⟩,
⟨166,0x6b2b40202d,6,0xd9828302400a00048008f⟩,
⟨288,0x66ec1d602d,14,0x1418299036e06d416181f006840ad816802d305080170048008f⟩,
⟨411,0x92c13e09d,3,0x66c128024f⟩,
⟨675,0x92c17609d,3,0x670128024f⟩,
⟨749,0x337602d,15,0xa640d982c205380b2016181f006840ad816802d305080170048008f⟩,
⟨361,0xec03e01b20c8,3,0x74c0b481fa⟩,
⟨220,0x1cc0e503b01b80da066831011804c,5,0xdc03c8094c0f301e7⟩,
⟨166,0x6b2b3d60ac,3,0x29811202e4⟩,
⟨467,0xcd2027002a005,3,0xab4026004e⟩,
⟨484,0xcdd092c176018,7,0x19414a82ad057a0b6815182d1⟩,
⟨486,0x3640073,7,0xa2c17282e201dc03c4079831e⟩,
⟨487,0x6b2758e0f802d01640a8019,4,0x2100ce014b8342⟩,
⟨506,0x36460f807501e00e406a,3,0xaa81470307⟩,
⟨548,0x6eab58e093,2,0x197033e⟩,
⟨651,0x69bb47e0ba,4,0x62a0ac40950262⟩,
⟨689,0xd3783ac0cc064,13,0x2a603fc07dc190030004ce0ca41a1033105a60a1015b02d0⟩,
⟨633,0x1a4005b02b8158036,4,0x11e083c13c827b⟩,
⟨714,0x1b7ed9183a81cc0e4,4,0x22e0aa8165032f⟩,
⟨755,0x1acace882a0058028,4,0x66e024c161033f⟩,
⟨798,0x1b7ed3781a80cc064,6,0x15502b106640c801698284⟩,
⟨782,0x19d107582a0058028,11,0xa4818701b203e00d08169828406160ad816902f2⟩,
⟨799,0x4cc24b07d01c40a2011,4,0x4d609a807300e9⟩,
⟨556,0x68033760ac,2,0x11602ed⟩,
⟨730,0xcdd65dc4960bb,7,0x19415e029505a20aec15182da⟩,
⟨803,0x3649ac903c81680b2049,3,0xa5c0830109⟩,
⟨27,0x5200d0058028012408c005,3,0x6c06a00d8⟩,
⟨216,0x6b2b3760ac,3,0xa0011602c2⟩,
⟨556,0x2f007903b01a00aa019,4,0x2d603000858159⟩,
⟨645,0x1a4007882c4122028,2,0xe20285⟩,
⟨429,0x364a0eb,14,0x167028106000a9013381ad05f80cb017a01fe000c0ad8169027f⟩,
⟨641,0x6d4b6460ea03901a80cc064,6,0x15301ff03fa099c1550332⟩,
⟨65,0x4400a0030010004401c005,3,0x600208040⟩,
⟨732,0x364bb23,2,0x16e032c⟩,
⟨751,0xd3702a00d6028,2,0x1778097⟩,
⟨804,0x69b81740ae05602a005c028,7,0x24013d029305320a081668291⟩,
⟨634,0x34dc0ba05702b0150028,6,0x164027a0526023c0498324⟩,
⟨804,0x36fdb2307c83a81d20a9,3,0xb2810d8215⟩,
⟨806,0xd9183c81d40e905481e00e406a,3,0xc900fd0267⟩,
⟨529,0x36fdb2307c83c41d40e9,3,0xb281088217⟩,
⟨535,0x369db210a401a00b00570280124010005,5,0x317019e033006a00d3⟩,
⟨811,0x4600b004901c006402c005,3,0x16c016804c⟩,
⟨806,0xd9183e41e40ea074839015206a,7,0xa9808c0116064c085412d8265⟩,
⟨806,0x6c8c1f20f207503a415206a,2,0x193021b⟩,
⟨812,0x36a5b2307903a81cc0e4,5,0x2a60230045813382ca⟩,
⟨613,0x36460ea03c81d40d4066,4,0x50205600a98265⟩,
⟨813,0x69bb3a200b,4,0x63002500488096⟩,
⟨787,0xd9183c81d40e906481c80e006a,4,0x6260aa817d0267⟩,
⟨148,0x1a6ecfe82e815c00b,4,0x5040a4c04a0096⟩,
⟨150,0x34dd9fd05d02d815c036,5,0x93052609f413d82cd⟩,
⟨150,0x34dc0ba05b02b8158036,5,0x90041e0a4c04b0279⟩,
⟨633,0x5e00f207603401940b0038,2,0xac016b⟩,
⟨145,0x1a6e05d02b815800b,3,0x83c04a0091⟩,
⟨148,0x6d4b6460e607201e40e2069,3,0xa98099012c⟩,
⟨210,0x5200d00580278124088008,3,0x34806980d5⟩,
⟨245,0x4640e406a03401680b00500248048010005,10,0x6780f5002a032c06600d30036005c06d0062⟩,
⟨635,0x13f09981f404c,2,0x1350273⟩,
⟨815,0x2320eb06401a00b4058,20,0x54006e015d829404e407ec112000205f80a90003022e05a60cd819702b605a40c241be027f⟩,
⟨23,0x2320eb06401a00b4058,37,0x32f002e037402f80e200c00368031009b012206dc0da81b204ea0c7015c01f703fc0a90003000d03700aec14a027203f60890001022e05a60cd819702b605a40c241be027f⟩,
⟨23,0x11907583200d0058,33,0x262051003e000b822e05a600340d7833603700cb811202bb056c0a50169009104e409fc00101b7036a06c804d805f01b40118031011300c207ec184837c⟩,
⟨145,0x69bb3a208b,3,0x7b418502cd⟩,
⟨221,0x69bb47e24b,3,0xb64145812a⟩,
⟨182,0x99c0ee03f,3,0x2d812f825e⟩,
⟨493,0x34859d105702b0150028,5,0x299011e0abc1490280⟩,
⟨548,0x1a6ece882e815c0ac,7,0xa64136809301200a4c16682fd⟩,
⟨288,0x6b2b3760eb,2,0x9002b5⟩,
⟨493,0x35959d107582a0074028,5,0x28303da06dc0da81b2⟩,
⟨658,0x1a6e07582e8150028,3,0x9e80da81b2⟩,
⟨693,0xdbf6c8c1e60ea,3,0xb280ff81fd⟩,
⟨714,0xda96c8c1e606b,5,0x2a6022e04540fe81ff⟩,
⟨674,0x1b24d6483681ac0d4,6,0x15100f001da0a6c16f02eb⟩,
⟨734,0xd6565dc4960bb,3,0x36016d01b0⟩,
⟨679,0x1258124052009,3,0xa9c0170028⟩,
⟨195,0x6f5c0e803b01c0090036014,3,0x2c406180c1⟩,
⟨747,0x19d01258084032011,3,0x1d003b0075⟩,
⟨456,0xcd204a012003801800a404c005,4,0xafc11081c8⟩,
⟨174,0x37560fc04001e80d805c,4,0x15c0e281180309⟩,
⟨496,0x1acb,4,0x5b80b9c0f802db⟩,
⟨551,0x3e010007883ac1d00d0,3,0x89c1050209⟩,
⟨651,0x1a6e05d02a0072019,4,0x58c0a4414580be⟩,
⟨177,0x37ae07301e00e0048014,3,0x2c40ab0153⟩,
⟨342,0x3755b7b07c03c80fa075,3,0xa840ab8153⟩,
⟨731,0x369c073,4,0x62e079808c0116⟩,
⟨654,0xda86c8c1f0078,4,0x664046008b028e⟩,
⟨648,0x69b01720a9,18,0x1370193050e0b64144031504a00c5013182bd03720724059027f04ea0aec14a02f2⟩,
⟨624,0x6a7419804c,2,0x13801f0⟩,
⟨559,0x69bc190048,2,0x11781f0⟩,
⟨706,0x1a43,2,0x16101f0⟩,
⟨366,0x33a206b,2,0xb701f0⟩,
⟨317,0x67441d603a,2,0x9e81f0⟩,
⟨643,0x690c17403a,2,0x14181f0⟩,
⟨668,0x690417403a,2,0x14e01f0⟩,
⟨743,0xce882a0058028,2,0x17981f0⟩,
⟨200,0x19ff05b02b806c02e,2,0x6401f0⟩,
⟨292,0x33d603b,2,0x9201f0⟩,
⟨372,0x337606b,2,0xba01f0⟩,
⟨288,0x33760eb,2,0x9001f0⟩,
⟨166,0x33d60ac,2,0x5301f0⟩,
⟨216,0x33760ac,2,0x6c01f0⟩]
set_option maxRecDepth 65536 in
private def s5_4 : ReplayFast.Store4 := (Q7RupNew.run 5 s4_4 program5).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
private theorem ok5 : (Q7RupNew.run 5 s4_4 program5).1 = true := by rfl
private def program6 : List Q7RupNew.Step := [
⟨493,0x19d107582a0074028,2,0xf681f0⟩,
⟨496,0x65dc4960bb,2,0x16f01f0⟩,
⟨734,0x36400f3,5,0x32105ca0b880f70322⟩,
⟨738,0xcd1046006e02000f8064022005,2,0x5e0269⟩,
⟨755,0x1b5007981c40d2029,6,0x1600134025c07f40ff82de⟩,
⟨778,0x1a6c03880e8062029,3,0xc6c05380a4⟩,
⟨801,0x347c03b,3,0xb240480093⟩,
⟨652,0x1b1e,6,0x14c00ec05180b7c0ed82e1⟩,
⟨166,0x19eb,6,0x14181240360029814002e4⟩,
⟨292,0xd3668f84620e806482c0152092,3,0xc480ca8288⟩,
⟨640,0x1baadbd83e00f0072,3,0xb781508210⟩,
⟨547,0x369c0f3,2,0x11182de⟩,
⟨673,0x92c1b60bb,3,0x680128024f⟩,
⟨613,0x36a5b2303c81d40d4066,5,0x2a603fc07dc1328158⟩,
⟨47,0x8800c005202000c804401c00c,2,0x178042⟩,
⟨654,0x1b2307c03a80f006a,3,0xaa81470307⟩,
⟨735,0x34d811002800e806002000f8044010005,5,0x31b006800e801f8041⟩,
⟨7,0x7e02000f907403941b00b8,2,0x1130007⟩,
⟨737,0x7e02000f907283601700a9,2,0x3821b⟩,
⟨654,0x1b2307c03c81d4078,4,0x2320a3811882b0⟩,
⟨740,0x2f008003c81cc0b0038,3,0x5b00aa0153⟩,
⟨786,0x6eac1f808003c81d80d0038,5,0x16d02ae0e241180309⟩,
⟨702,0x65e413801c,2,0x15f00a6⟩,
⟨119,0x669413c01e,2,0x3b80a6⟩,
⟨652,0x6d300cc064,2,0x14f028c⟩,
⟨166,0x32ee09b00f0070036018,2,0x13c00a6⟩,
⟨632,0x1b2307c03c81c8078,6,0x18e811803fc08c414702b0⟩,
⟨5,0x36a60ea,4,0xa0c241830300⟩,
⟨612,0x367a066,4,0x4c807f80028353⟩,
⟨612,0x1b3d,7,0x99c1800006000a0d4c08c0264⟩,
⟨670,0x35920f3,3,0xca416e0320⟩,
⟨795,0x34de073,5,0x331056c0b401698284⟩,
⟨797,0x36ffa6f,5,0x26706360a781698284⟩,
⟨512,0xfe04001fa0fa07a035417809d,2,0x1198200⟩,
⟨563,0x668823005701c0080010005,5,0x10300bc0cf002602bd⟩,
⟨802,0xdd56df758e0f2,2,0x152032e⟩,
⟨762,0x1b2307803a80e006a,5,0x3320230045817d0266⟩,
⟨809,0x1b4ed9081e40d2049,3,0xc5c09a812f⟩,
⟨815,0x34800ae05601c4062011,4,0x41e0a0805400a5⟩,
⟨114,0x12584600b003800f8064028008,4,0xe4016c187824f⟩,
⟨632,0xd9183e01e4078,3,0x7dc13c028e⟩,
⟨654,0x36460f907903a81d20a9,4,0x4ce04641920326⟩,
⟨391,0x3755b23,9,0x2a6022c07f80fb8300030e06bc17f0306⟩,
⟨431,0xda96c8f5e9ac7073039010007903881a80b0019,8,0x4ca0be401e009401800e241848187⟩,
⟨634,0x1a6e05d02a0116028,3,0x9e80d881b4⟩,
⟨634,0xd3702a0116028,2,0x13d01b6⟩,
⟨658,0xd3703ac150028,2,0x14901b7⟩,
⟨761,0x668823005801c00a4040005,3,0xb019e02bd⟩,
⟨766,0xa401940b005002480a4010005,3,0x34c0660137⟩,
⟨783,0x1b22d7a6b1c0b2019,1,0x301⟩,
⟨804,0x674049611802c00e0022005,5,0x33c00520bac15e8294⟩,
⟨806,0x1b23d6482000f206803381680b0038,9,0x29702bc05640b5003c05b80e241848187⟩,
⟨364,0x1b52d9182000f207603881a80b0038,7,0x994096016c02d40e241848187⟩,
⟨740,0x1b2307502000f207103501980b0038,9,0x13200780a04132800505c80e241848187⟩,
⟨816,0x1b2307502000f207203501980b0029,9,0x13600780a0413283890612061c00280bf⟩,
⟨612,0x6c941c8064,2,0x14d0264⟩,
⟨506,0xd9187e02000f30750360170078,5,0x1fa04180b2807c8005⟩,
⟨666,0xd9183e01d4078,3,0xad41838278⟩,
⟨693,0x1b4ed9081e40e2069,3,0xc5c099012c⟩,
⟨807,0x1baad916b1c1e0070,4,0x4780c8819382b8⟩,
⟨817,0xda803cc0cc064,4,0x5800b780ff81fd⟩,
⟨822,0x9401e40ce03801b80a4048008,3,0x21c03f0130⟩,
⟨762,0xd9183c01d4070,6,0x13382ca023207bc17d0005⟩,
⟨581,0x6c841f00f007501e00e006a,4,0x59e0b6c1838245⟩,
⟨823,0x6eab6fa0f207803a80e006a,4,0x5b60b3c1520306⟩,
⟨80,0x23008a02c00e004001f00c8048014008,5,0x1bc00a0013002d0059⟩,
⟨824,0x11402900c8048014009,3,0x6f0013002c⟩,
⟨535,0x6d3b645ac70a401a00b40580280124010005,5,0xcb0634034c10b82b8⟩,
⟨830,0x19ba04d80ec036018,3,0xca00330068⟩,
⟨632,0x6c8c1f0078,3,0x1813c029a⟩,
⟨666,0x1b23d3683a819007903501a40cc029,8,0x5a60b581170281027604d816e0005⟩,
⟨831,0x19d107c01a4092029,4,0x50c04dc098813b⟩,
⟨444,0x9002800c004,2,0x14681bc⟩,
⟨50,0xa5016809804b,2,0x1298032⟩,
⟨595,0xf3,2,0x30305⟩,
⟨221,0x34dda3f,2,0x13100dd⟩,
⟨496,0x32ee0bb,2,0x13101f0⟩,
⟨653,0xd3781a80cc064,2,0x18e831e⟩,
⟨773,0xdd56b1c1e0070,2,0xc38327⟩,
⟨798,0x1b2307903a81cc0e4,2,0x2832c⟩,
⟨641,0x36460ea03901a80cc064,2,0x28281⟩,
⟨737,0x3f010007c83941b00a9,2,0xe482e1⟩,
⟨807,0x1b22d6383681b20c9,1,0x301⟩,
⟨215,0x5200ce0580280124088008,2,0x12900d7⟩,
⟨684,0x6b1c1e00ea03c81a80d2029,2,0x9802ac⟩,
⟨662,0x3649ac703c81680b2019,1,0x296⟩,
⟨738,0x668823003700f8064022005,2,0x3a82e2⟩,
⟨9,0x7f02000fd07d035417809d,2,0x48200⟩,
⟨512,0x5200ca0580280124052005,2,0x1702fe⟩,
⟨506,0x6c8c3f01000798360170078,2,0x301fa⟩,
⟨766,0x4a00f206701b80a4048008,2,0x5e8336⟩,
⟨806,0xd6482000f206803381680b0038,2,0x1900326⟩,
⟨666,0xd91e9b41d40c803c81a80d2029,2,0x98029a⟩,
⟨245,0x23207203501a00b40580280124010005,2,0x600f5⟩,
⟨535,0x369dac70a401a00b40580280124010005,2,0x1780217⟩,
⟨431,0x6d4b647af4d6383981c808003c81c40d4019,2,0x17b81af⟩,
⟨9,0x3f810007e83e81aa09d,2,0xe80009⟩,
⟨61,0x44009e0300100044018008,3,0xf401f8042⟩,
⟨130,0x334407203501980c8030013808003e0190088030010005,10,0x1d008000840b88041004300be03e807f800a⟩,
⟨30,0x334412803901a80cc030014809004001f00c8044018005,17,0x3a01000108171004400c0020400f801e024202081108085001400a802600be⟩,
⟨31,0x69b347e24b,4,0x54a0b6418a82f2⟩,
⟨68,0x4a00ce03801800a4048008,3,0x4940428089⟩,
⟨130,0x6eab6fbb21d3603c81cc0e4,8,0x580046008b02aa05480c1813f8290⟩,
⟨137,0x1330928102079,1,0x262⟩,
⟨250,0x1a6f03501600a004901c00a4010005,11,0x4ac043801b02620a34100007906fc0e0818481fb⟩,
⟨293,0x1a6f03881a80d2029,3,0xa340970134⟩,
⟨299,0x5f010007d03881940b803c,3,0x5cc0ad0141⟩,
⟨371,0x1978ca48248120010,5,0x192001e00380060207⟩,
⟨402,0x33760ba,7,0x24c199829c05da0b0816402c3⟩,
⟨512,0x37500f3,3,0xc3407c82de⟩,
⟨519,0x364a067,6,0x13381fd04c80c3008a0118⟩,
⟨24,0x33a024b08c016007000d,15,0x1d0036007206780af400c001c001a06e015d829403260644128024f⟩,
⟨28,0x3755ac9,2,0xc38320⟩,
⟨116,0xdd5024800c004,6,0x18c827403780ce80c381fb⟩,
⟨545,0x36a79d1,4,0x4e40c740028300⟩,
⟨628,0x69b812400b,7,0x6e000682bb05280cb4008000b⟩,
⟨707,0x3592073,3,0xb5816e0320⟩,
⟨216,0x19bb,3,0x6c006c0192⟩,
⟨402,0x674049605b,8,0x33609dc115806700d2093c1280294⟩,
⟨12,0x13,17,0x26205b80aec03a024f067409d4024800f001c004407780f201e80120006004a⟩,
⟨14,0xce883ac150028,3,0x2400f6830e⟩,
⟨15,0x2480a4014009,4,0x37800a0017000c⟩,
⟨17,0x4600b00380100064010005,2,0x260059⟩,
⟨40,0xd9183c01d6070,9,0x2a602300458133829d03de07dc0ff0006⟩,
⟨46,0x28413e09d,2,0x131819b⟩,
⟨72,0x92c0b601d,3,0x19c128024f⟩,
⟨73,0x4600ae0380100064028008,3,0x40c02c805e⟩,
⟨74,0xcdd092c0b6018,5,0x32800d201201278250⟩,
⟨116,0xcdd65dc4960db,9,0x6505780a540ce819f049e094016882bb⟩,
⟨33,0x230058012808003200a,7,0x680de0059004202bc055800c⟩,
⟨171,0x116021,6,0x131825003220ad81690310⟩,
⟨239,0xb802000e2068032814009a030,2,0xa1014f⟩,
⟨242,0xd916b1c1e60d4,3,0xb540f601ee⟩,
⟨244,0x148064014009,4,0x3780098016000c⟩,
⟨177,0x358e07301e00e0048014,3,0xc24058832e⟩,
⟨493,0x248064014009,4,0x37800b4013800c⟩,
⟨495,0x6c8b58e0f3,2,0x7901dc⟩,
⟨193,0x7a03b,3,0x93c13100c1⟩,
⟨242,0x358e0f307501a80cc064,4,0x50203c807c81dc⟩,
⟨215,0xd3781c40d40580280124088008,7,0xa3409980d701a60e0818481fb⟩,
⟨249,0x6c8b58e073,4,0x63403cc07880ee⟩,
⟨629,0x36fdb2307201a80cc064,5,0x1fe05540a981990300⟩,
⟨669,0x32ee0eb,6,0x9e829405c00aec0900262⟩,
⟨415,0x92c1b609f,3,0x67c128024f⟩,
⟨726,0x1b24d6483681b20c9,1,0x2d7⟩,
⟨86,0x668823005801c007c028008,4,0xac016c19e82bd⟩,
⟨732,0xce804641d60d9014808403e019,12,0x602098815c02b605a409fc12a818705a60070184837c⟩,
⟨734,0x1b5007581e40d2029,9,0x2c0026004d80fb81fe05700ad8169027f⟩,
⟨749,0x19a208c83ac1b40d904e81e40b403a014809003200a,10,0x6e832504a0098814981b703f60c241be000c⟩,
⟨780,0x11907583200b0029,15,0x3fc09b8131045c005c04d805f065c0ad8169027f05a60070184837c⟩,
⟨575,0x19d008c83e41d60d904f00a4032005,33,0x23f03f007e419a000a00f2013019c0002001602f802f808d00c4044c030818705cc0cb8184837c041a0ae015b02d204fe026c00302dc04560c3012a800c⟩,
⟨19,0x33a0119075836413a07903300a4032005,44,0x5da03040c902870026022405a80b9007809e40ac008001fe026c005025505280130030008100be05c0031832e013e021c04282de05f80c88184837c000c0ad8169027f00f2023403100be06700008005800c⟩,
⟨19,0x67401d60d904f0274052005,49,0x32700d00aac0c9028704a0093c0ab808902d605a812f012305fc004c16f0210047e0c3017e02e606440cb80c38170011a0c24031806206f8015805f033800980af411582940004001810682b8056c0b4813f809b0016095403c800c⟩,
⟨129,0x33a21c008003ac1780b005000e806c02e,6,0x9e8283036a06dc13b0262⟩,
⟨129,0xce883ac1600a004e81e40ec06802c00e006c02e,24,0x58409b40ba809001020690121023e03a008c00ab80b304c205ac0b501b2036a08241058389061207ec1390262⟩]
set_option maxRecDepth 65536 in
private def s6_4 : ReplayFast.Store4 := (Q7RupNew.run 5 s5_4 program6).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
private theorem ok6 : (Q7RupNew.run 5 s5_4 program6).1 = true := by rfl
private def program7 : List Q7RupNew.Step := [
⟨137,0xce883ac1b40d9058028013a08103c00d805c02c,19,0xb081368175036406d40030209041607ec18d81f6035a0ac013c032005a60a101390261⟩,
⟨137,0x67441d60da06c828013a08103c00e006c03101700a4010005,12,0x27a029c048008904c20954126827806400b4c1420272⟩,
⟨179,0x33a20f9075828013a05801d00e006c03101700a4010005,8,0x27a0a0c0db832005a60a10139024d⟩,
⟨126,0xce883ac1b20a004e81a00ce0380148078010005,36,0x58405e013681750188030804800b3011209e004082dd04a0093c13101b2036a0480124025506400b4c142038b013e0934042812300fc04a0043807906fc0c240fd8272⟩,
⟨126,0xce883ac1b209d034019c0700290108078032005,29,0x7e024600180900248064007d81698284035a0e2412500b800b601301be0255010e093404283380004002c03c837e061207ec139000c⟩,
⟨129,0x1a6f133092c1f20eb06d03640d006501c00a4010005,5,0x2fb035a09541698284⟩,
⟨86,0x19d1cd103ac1b209d03400e0052005,47,0x2100b1808002c202dc0828162007809e4132827801020b74128024f04c40a3403f009f01700214043805600b60ce002602f9057a026c001012004900028005825500f2088419002d305080df01bf0389061207ec139000c⟩,
⟨126,0x12584600b003800f8064010005,2,0x39004c⟩,
⟨129,0xeb06c827813a06803300e0052005,32,0x27a0a0c14d819d00d001a4128024f04c406c80db800205a2002803c8221064007d81698284035a0df81c4830903f60a5402b0120051a026c1390013⟩,
⟨129,0xeb06c827813a06803300e0052005,19,0x204146809b036e002c12a807906400b4c142037e07040c240fd8272052a01580098120⟩,
⟨132,0x92c1b609d,3,0x674128024f⟩,
⟨135,0x3649ac907c83681b20c9,3,0xa880fc01f9⟩,
⟨137,0xeb06c827813a07403400e0052005,24,0x27a01a0034808404a0093c131009b041606b4005825506400b4c142037e061207ec139029500ac004c0900081⟩,
⟨159,0x34de24b07c83ac1b40d903380e0052005,12,0x5f6021c04d820b035a002c12a82d305080df818481fb⟩,
⟨179,0xd3787c03d00f8075832010206802c00e0052005,22,0x140227029c095004280fa001e0880117809b03ee07f8005824c00f20c80169828406fc0c240fd8261⟩,
⟨9,0xce8892c1d60d904e81d40d006701c00a403e005,36,0x5ac02cc0c1017f0482090000482c1046009840ac8157064c09e004f829b00d001a40420250049e0824105020b035a0b44090025500f20c80169828406fc0c240fd8272⟩,
⟨9,0x75836413c09d03400e0052005,23,0x988004808901020a5402b01b70412082809001ad04aa01e419002d305080df01bf0381061207ec1390013⟩,
⟨86,0x34859d107581c4062029,3,0x5d405380a4⟩,
⟨9,0x3ac1b209e04e81a0052005,31,0xa80025008404a0093c0dc029504f0097813102bf057a02fc05d80be0164002404d81b70004082c168812004aa0c800fb02d3050809c800981ad⟩,
⟨129,0x1a6f03501a4092029,3,0xa3409b8131⟩,
⟨9,0x1d60d904f0274052005,28,0x5f6021c117808104f000a017f812504ae00241c3038106f80c8018482d303f60a1013902210026026c0db81f703fc04800d68255⟩,
⟨19,0x8c02280b00380148080032005,4,0x220ce0005800c⟩,
⟨9,0xeb06c8274052005,9,0x262005c066c0048079013606b40058255⟩,
⟨129,0x1a6f03c81a80d2049,3,0xa3409a812f⟩,
⟨135,0x353811907583200e2058,16,0x58004cc0968017045c07dc0ff02b805f80c88184837c000c0ad8169027f⟩,
⟨46,0xeb06c827c13a005,8,0x4c400b80cd809b000c002812a8009⟩,
⟨137,0x33a011804f024006e005,6,0x2e2057a0aec1158294⟩,
⟨159,0x1e20eb05482780b0005,20,0x1ba09c80c382d705f60c040d901b5036e0008104820a064a06b415b02d204fe064c1280263⟩,
⟨179,0x33a20eb,5,0x1750126024009e82c2⟩,
⟨159,0x1e20eb06c82a413a005,8,0x13e02101318325035a002c12a802e⟩,
⟨159,0x1e20eb06c82a413a005,12,0x13e06c80da81b7000406b415b02d204fe092012a802e⟩,
⟨181,0x4cc24b07d01c40a2049,4,0x4d609a807280e7⟩,
⟨183,0x1b5007581c40d2049,9,0x2c0026604b40fb81fe05700ad8169027f⟩,
⟨28,0x11907803ac1b40d9,12,0x10e0b4c19383050038061c184837c056c0b4813f8255⟩,
⟨135,0xeb06c82a413a005,13,0x2fb050802cc06e801c0108098c04f8325035a002c12a802e⟩,
⟨135,0x75836413a005,12,0x5f607ec11582940524003804381ad00160954004802e⟩,
⟨159,0x1a42ce883ac16c036,7,0x9b4047827c04fa06c80da8276⟩,
⟨9,0x75836413a005,8,0x10e00b80048002041606b40058255⟩,
⟨9,0x75836413a005,9,0x904aa026c0010006035a0ad8169027f⟩,
⟨46,0x2800c004,2,0xde000c⟩,
⟨18,0x40a07903901680b2019,2,0x9000c⟩,
⟨12,0x118045016007002000f8064014008,2,0x28000c⟩,
⟨80,0x32ec0c90490228112010,3,0xa8000001b8⟩,
⟨135,0x329000b,3,0x34008000b⟩,
⟨184,0x1b5007581e40d2049,9,0x2c0026a04bc0fb81fe05700ad8169027f⟩,
⟨48,0x22010e01800b804001e0088030010006,3,0xc001e8042⟩,
⟨61,0xd370240062029,6,0x2bb051e0a5006e812a⟩,
⟨66,0xd1f01c4062029,3,0xb2405200a7⟩,
⟨185,0x34d80ba,4,0x64209b800f8262⟩,
⟨187,0xce8092c03c01c,4,0x33609dc1158294⟩,
⟨193,0x1ac907501a80cc064,3,0xa041618320⟩,
⟨194,0x19ba12582ec03c01c,6,0x14a8277033c0a8c1278250⟩,
⟨196,0x4cc24b03d01c40a2011,4,0x4fc09ac07480e6⟩,
⟨230,0x9401a00700300148090022005,2,0x42802a⟩,
⟨20,0x41a07203501a40cc02400a0030010005,3,0x48408f0014⟩,
⟨233,0x36a5a6d07983200e2069,9,0x22e05a60cec0f7829e03fe07f415b02d2⟩,
⟨100,0x22507903a81d00e605c02c01520a6,4,0x34c06ac0c08064⟩,
⟨250,0x1b4ed9081c40d2049,3,0xc5c099812d⟩,
⟨153,0xd3700f405a01e,21,0x12a04e40bc80dc00bb066a02400478099049e06440c9825004c402a8056809d013c0270062805c⟩,
⟨40,0x6c8c1e0070,2,0x1402fa⟩,
⟨156,0x1a6ecbb892c15c0ac,5,0x22405280b6815d805c⟩,
⟨157,0xd3603c416203a,5,0x26e05b2007c1790262⟩,
⟨115,0x8c0440070030014807c03601900a0044018008,3,0xbc0398075⟩,
⟨20,0x8340e406a01c00c005202400a0044018005,5,0x1401cc0110046002a⟩,
⟨68,0x1b7dd6383e01e4078,3,0x3e413c0231⟩,
⟨140,0xd3703ac16c036,4,0x12c06dc0da81b2⟩,
⟨4,0x93,4,0x4c409400020193⟩,
⟨19,0x4601140580148080032005,2,0x5f0013⟩,
⟨147,0xce883ac16c036,9,0xc804da024c0480283013e06c80da81b7⟩,
⟨150,0x674049603b,5,0xbb00cc01a01278250⟩,
⟨59,0xce809984960fa008803c01a005,6,0x1d826b017609a80198035⟩,
⟨122,0x1a6f12584a00d406801c00c0052008,4,0x51a01e803f8085⟩,
⟨158,0xcdd65dc49605b,5,0x33500d201201278250⟩,
⟨59,0x67404cc24b08803e81200500180080010005,6,0x1d804003c4000015d8294⟩,
⟨122,0xd37892c2500790350124060029,4,0xf40a9c05f8081⟩,
⟨159,0x4a00f206801800a4022005,3,0x39803c80bf⟩,
⟨170,0x36a5b23d6482000f206a03401680b0038,6,0x132832600780e241848187⟩,
⟨197,0x23007903681ac0d4,2,0xdd8004⟩,
⟨200,0x32ed949,2,0xdc0004⟩,
⟨230,0x45a08a,2,0xc30004⟩,
⟨286,0x43a08a,2,0xbf0004⟩,
⟨219,0x44208a,2,0x6d8004⟩,
⟨293,0x45208a,2,0xc18004⟩,
⟨296,0x44a08a,2,0xc00004⟩,
⟨1,0x46208a,2,0x8004⟩,
⟨317,0xcbc6524120010,2,0xb98004⟩,
⟨334,0x34dc06b,2,0x1840004⟩,
⟨292,0x69b347c23107403241600a9,2,0x920004⟩,
⟨353,0x34dc00b,2,0x13a0004⟩,
⟨4,0x19760648228112010,2,0x280004⟩,
⟨80,0x364a0e6,4,0x59c00140d68207⟩,
⟨355,0x364a064,3,0x9900fa8050⟩,
⟨80,0x36ffb25,5,0x267022c058c0ff8050⟩,
⟨80,0x1b25,6,0x15502f4035a014008a8163⟩,
⟨278,0x34d8004,6,0x680c805760a501790310⟩,
⟨355,0x1a6c,6,0x15000c805760a501790310⟩,
⟨371,0x34859d107581c4062011,3,0x5d405280a8⟩]
set_option maxRecDepth 65536 in
private def s7_4 : ReplayFast.Store4 := (Q7RupNew.run 5 s6_4 program7).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
private theorem ok7 : (Q7RupNew.run 5 s6_4 program7).1 = true := by rfl
private def program8 : List Q7RupNew.Step := [
⟨373,0x1a4007581c4062029,6,0x141020f0148029c0d901b5⟩,
⟨376,0x69bc0d405a024811c08a005,8,0x19e0a5c14680cb01980b4c1420050⟩,
⟨382,0xd3783ac10007903881680b0038,10,0x4a00aa06400c00169831d0508026c0fb81fe⟩,
⟨383,0x19ba1258278138018,5,0x65052a0ab415e82d1⟩,
⟨382,0xd3783e01d608003881680b0019,6,0xbf00c004f00c801698284⟩,
⟨384,0xcdd092c1b603b,5,0x2dd00d001981278250⟩,
⟨385,0x34de0eb03881680b00500248064014005,16,0x2f0035c00d81ed0676026c0fb81fe06000c7419002d305080e0818481fb⟩,
⟨386,0x1ac709483680b40380100064028008,8,0x61e0b8c02c818700c60c24047037e⟩,
⟨387,0x1b5007581e40e2069,9,0x2c0026404b00fb81fe05700ad8169027f⟩,
⟨183,0x1f00eb06401e00e2069,11,0x8b805b82d305f80c800220278000c0ad8169027f⟩,
⟨183,0xf807583200e2069,14,0x133827505860c80169822e026404e009600b7013607dc003027f⟩,
⟨390,0xd6481680ac054,2,0x14b8050⟩,
⟨403,0x1af7,2,0x1270050⟩,
⟨413,0x6bd41b405a,2,0x1288050⟩,
⟨427,0x6bdc1b405a,2,0x14d8050⟩,
⟨429,0x1ac902d0164092019,2,0x11a8050⟩,
⟨440,0x1ac9,2,0x16b8050⟩,
⟨443,0x358e0f3,2,0x1788050⟩,
⟨444,0x358e073,2,0x1760050⟩,
⟨464,0x1ac703c81680b2019,2,0x14b0050⟩,
⟨501,0xd6381680ac054,2,0x1548050⟩,
⟨483,0x73,2,0xf18050⟩,
⟨502,0xd6483681ac0d4,2,0x1510050⟩,
⟨80,0x1ac903c81680b2049,2,0x1918050⟩,
⟨519,0xd3769044960eb,4,0x12c0a4c13901b7⟩,
⟨143,0x6744150028,9,0x1b305320a70047809005840b9c16402af⟩,
⟨144,0x34de0ea03881a80d2049,7,0xa04099812d06360c801698284⟩,
⟨164,0x34dd9d103880e8062029,3,0xc6005380a4⟩,
⟨165,0x34dd9d103880e8062011,3,0xc6005400a5⟩,
⟨167,0x1a6c05401c4074031,2,0x17a830a⟩,
⟨168,0x69b8150028,6,0x15d80c805280a80185827a⟩,
⟨167,0x1a6c12582a00e2031,3,0x25805382f2⟩,
⟨506,0x6b1c3f01000798360170078,2,0xfd01ef⟩,
⟨54,0x69bb2ee11004d814006002d010006c022008,9,0x38005c0cd401a0036007e010002e0161⟩,
⟨56,0x33a20f803881a40cc029,3,0xa1809a0139⟩,
⟨56,0x19d107c01c40d2029,2,0x1c012e⟩,
⟨544,0xd9083e01d407203881a80d2029,9,0x23105e60ba01550317060e04b809a0139⟩,
⟨551,0x6c8c1d407203881a80d2029,3,0xa040970134⟩,
⟨66,0xd3701c4062029,2,0x6e8042⟩,
⟨565,0x1a6e05401c4074031,4,0x58c03741488042⟩,
⟨66,0xd3702a00e2031,5,0x96046a0c2c1318042⟩,
⟨565,0x369c0eb,7,0xc700fb82b8056c0b4813f81fe⟩,
⟨574,0x36a6072,4,0x4ce0c000030005⟩,
⟨575,0x1b53,6,0xde02b605a409fc002823e⟩,
⟨576,0x36a39bb,5,0x2aa063a01700900174⟩,
⟨577,0x6c8c1d407203881a80d2049,3,0xa04099812d⟩,
⟨233,0x69b41f00ea03881a80d2049,10,0x174004401d203e809c000504a40ae015b02d2⟩,
⟨301,0x6b1c1f00ea03881a80d2049,10,0x17400fa00880ae019882aa060e04e00968133⟩,
⟨307,0x1a6ed2002c4152091,5,0x12201ba07040df024c⟩,
⟨578,0x69bb3a224b04801c40b6031,7,0x294000006a013c01701278250⟩,
⟨590,0x34dd9d105d02c4152091,3,0x8900e081be⟩,
⟨593,0x6d3b64206b,3,0xc5c08b8115⟩,
⟨612,0x34d99d012584401200500180080010005,8,0x17600cc16f81e2012c000015d8294⟩,
⟨628,0x369db22d6385e010007903401680b0038,8,0x2bc0c5c18d015802b200f00b502b8⟩,
⟨633,0x6eab58e0f807501c40d4069,7,0xba015a8210064407bc15c0187⟩,
⟨532,0x4600f907903a81d20c9,3,0x6f410d0214⟩,
⟨302,0x1b4ed9081c40d2029,3,0xc5c09a012e⟩,
⟨308,0x1baada783a8190048,10,0x174032203de0a4015b022e05680b4c1900187⟩,
⟨538,0x6eab6fbac7,3,0xc880f78187⟩,
⟨130,0x3755b7dd3603c81cc0e4,3,0x7981520082⟩,
⟨37,0x248044014009,3,0xb80158025⟩,
⟨43,0x1a6ece8e5dc22009b02800e806002000f806c022008,4,0x63000e801b0040⟩,
⟨43,0xd3767472ee11004d8140074030010006c022008,11,0xb80198039066a0c600158036007e010002e0161⟩,
⟨43,0x69bb3a397712584400a003a0180080022008,3,0xac128024f⟩,
⟨54,0x4fc26612583fc1fa04c,3,0x8ec135027e⟩,
⟨57,0x67444960db05882a4074010,8,0x5fa06f80e0829c00000a8403a00d8⟩,
⟨64,0x1a3e08802a00a00300170080022005,6,0x1f802a00680a4416482c6⟩,
⟨58,0x1a3ece8092c2200a802800c0040011,15,0xcc01f80bb004800e81488040058c010400680c805760a500c88250⟩,
⟨63,0x1b2107c03c81d407203881a80d2049,4,0x5d008c407d0138⟩,
⟨64,0x1a6c05d02c4074028,1,0xb9⟩,
⟨65,0x1ac703c81680b2049,3,0x7d40830109⟩,
⟨250,0xda96c8f4800eb03881bc0da04f,10,0x107814305040a980a58148036406d40fb81fe⟩,
⟨262,0xdd583f0100071034014009a030,5,0x14f02880e201180309⟩,
⟨80,0x1ac907c01680b2049,3,0x9e00280320⟩,
⟨265,0x36a5ac707c03cc0e2069,5,0x278012807bc0ff81fd⟩,
⟨324,0x6d481e606b,5,0x1ef05940ad81690290⟩,
⟨137,0xda7e9b81d40ba04f024006e005,11,0x86818482b606f80ba0169008905b002e409500dd⟩,
⟨331,0x3645a6e07583200d0005,9,0xdd045c0b48139032504fe098c1698320⟩,
⟨274,0x26612585f80fe07302600f805e01f,7,0x5d80a6011204d609f80aa8154⟩,
⟨324,0x1e606b,3,0x5100028006⟩,
⟨332,0x36f80f3,4,0x5d000180a20223⟩,
⟨23,0x3755b22d37092c1f00eb06402c40b0028,26,0xa580170170030017e02800644001817c0235057a0a50139000d019002700d901b5000403e415b02d2045c0b4c190027f⟩,
⟨23,0x3645a6e12583e01d60c8058816005001d,21,0xdd06f80dec1848017045c0b4c190020b04fe0c9412682bd052809c800680c8013806c80da8002⟩,
⟨23,0xd37092c1f00eb06c83201620a9,26,0x99828500000c901c0837c01800c2413c0187002e09dc004800d057a032014a0207013809c80d901b50004093412a824c⟩,
⟨184,0x4940eb06c83541620a9,18,0x1310255047e0df01c48309030e0c0415b02d204fe003406402bb052809c817d8002⟩,
⟨184,0xeb06c83541620a9,34,0x6e81f5032402e0104820a00060c94126825501ec076c0f8823f05a606e01bd837c06fa0c240c38301056c0b4813f82770012003406402bb00040a5013902fb⟩,
⟨24,0x1b52d91e7404960eb02c00c0052014,21,0x121054c0074042801803960d0005f02bd03ee07f81be037e0612061c03c800d01900aec14a0002⟩,
⟨289,0x4960eb06c8354060029,26,0xc019204aa076c11f8267037800181bf0309030e0c0415b02d204fe013813b800900f2003406402bb052809c817d8002⟩,
⟨184,0x7583641aa0b1,24,0x4c4048414900b8001a032015d829406120b4c1390267030e06e017d81bc0602000800302b605a409fc1268255⟩,
⟨289,0x24a07583641620a8,6,0x131000205a204801268255⟩,
⟨331,0x33a224b0758364150030,15,0xbec0fd8284001c0890110809b036406d40db800602400ad8169027f⟩,
⟨374,0x1a6f07583641620a8,20,0x5f607ec14202550170093c0d58192050e013813b8009001a032015d8294029604841268002⟩,
⟨24,0x36479d012583ac0b003801800a403a019,19,0x2c411f006d0030004c15b02d204fe093c0270079001a032015d829400040df01848187⟩,
⟨109,0xd91892c1d60d905401e4060029,20,0x57a006005f82550062093c143819204ee002403c800d01900aec14a014b00040df81848187⟩,
⟨24,0xd91892c1d60d906a02a0060029,21,0x18017c0af4022006d0560001815b02d204fe0954143819204ee002400680c80576000814a014b⟩,
⟨24,0x7583641620a8,27,0xc04190001800f20a480bb004e04ee002400680c8057606481438294029600c412781210136000815b02d204fe093412a80b8⟩,
⟨109,0xd3767404960eb06d0364162079,23,0x3741848187064e005c1038325056c0b4813f824d04aa093000c025b057a09dc004800d01900aec0010294⟩,
⟨109,0xd7b67404960eb06d0364162079,18,0x17d81fb050801b413b81d30012003406402bd05760a5000102d10240095405c024f⟩]
set_option maxRecDepth 65536 in
private def s8_4 : ReplayFast.Store4 := (Q7RupNew.run 5 s7_4 program8).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
private theorem ok8 : (Q7RupNew.run 5 s7_4 program8).1 = true := by rfl
private def program9 : List Q7RupNew.Step := [
⟨109,0x92c1d60da06c82c40f205a,19,0xbec0fd8284044801b404d81b2036a06dc00102090414082c168812004aa02e000c01ab⟩,
⟨109,0x1d60da06c82c40f205a,6,0x131006d04b6000812a8018⟩,
⟨289,0x24a07583681b20b1,7,0x9880d901b5036e000812a8018⟩,
⟨331,0xd3783681b2078,2,0x17d8284⟩,
⟨23,0x1f00eb06d0364162078,9,0x327002e09e015b02d204fe0060090814b⟩,
⟨374,0x36440f907583681b20d4,4,0x6020ad8169027f⟩,
⟨23,0xeb06d0364162078,29,0xdd0612061c0bb00170456019413b8009001a0af40640294040e0270139014b036406d4001020904160c9412682550170093000c0121⟩,
⟨23,0x7583681b20b1,23,0xbec0fd828401800320112004a013c0648076806d002e048404d81b2036a06dc00102d1024009541260018⟩,
⟨109,0x337424b08c036c0b003800c8050022005,7,0xb7403b007e00b200a41278250⟩,
⟨57,0x34de24b0758364162079,27,0xe40e2000000da074c00680c001900c58042018000e80a1c00102d10240095400c00f8002e096c19002d305080df018481fb⟩,
⟨57,0x1a6f0758364162079,5,0x2620072095400c025b⟩,
⟨57,0x758364162079,12,0x4c40af415d8287052809c801c809b0004095400c0017⟩,
⟨109,0x12503ac1b20b1,16,0x4c4026c0d901b5036e00080fb81fe055c0b44090024d04aa006007c0017⟩,
⟨23,0x3ac1b20b1,21,0x2fb03f60a10064022400620c580cf808400e80a1c127806d0072005c0d901b5036e00080900255⟩,
⟨23,0x3ac1b20b1,8,0x2e006012a8002056c0b4813f824d⟩,
⟨24,0x359224a07582040f0071,3,0x98c12f8273⟩,
⟨57,0x6f5c0fa0710340194088024,3,0x47c0a0815a⟩,
⟨109,0x3751ac7,4,0x1f20ac01590303⟩,
⟨184,0x26711804001e20eb05882a4140090,15,0x374139018705f60c040010006064a0ad8169027f002e098c0d6025f⟩,
⟨184,0x13384001e20eb05882a4140090,11,0x40c280b800040ad8169027f04c606b012f025f⟩,
⟨289,0x75824006e020,31,0x1c005680fc05dc00cc0c300bb04660cf4134804c01780df41be0029001a0af418482d3000003200c9029403f60a1014e80b301ba00081928263⟩,
⟨184,0x99c2000f107582c4152090,18,0x90824a0170097c12f01b2036a06dc00100060412082c1688120049a005c13181ac⟩,
⟨289,0x69bc2000f107582c4152090,14,0x17d81fb050806c80da81b70004082c15b02d204fe098c0d600b8⟩,
⟨184,0x2000f107582c4152090,18,0x6e8272024202e00d601b2036a00081058325057001b415b02d204fe093400b8263⟩,
⟨184,0x10007582c4152090,11,0x4780e3818d017006c80da800204160c941268263⟩,
⟨289,0x8083ac162090,14,0x17d81fb05080a7405980dd0004082c19282b605a409fc1268263⟩,
⟨184,0x7582c4152090,9,0x121017006c80da81b705a204801268263⟩,
⟨184,0x3ac162090,13,0x11e0342071c0e280b8036406d40db800204160c941268263⟩,
⟨289,0x1a6f07581c40b40500248064014005,4,0x30206b41698284⟩,
⟨346,0x3593ac707c01680b2019,4,0x3ce042c13c0320⟩,
⟨374,0x4001d60b1,9,0x2a001900a74001032005a60a1006e8325⟩,
⟨384,0xf003ac1920b1,5,0x2a001900a7400100b8⟩,
⟨282,0xeb0668324162071,10,0x15000c8053a000805c01a1040c04681020180⟩,
⟨384,0x3c41d60b1,22,0x17d8192047c0c6c14e009604c606dc19002d305080374192804c057a0a50059800d01900a740010176⟩,
⟨382,0x69bc1f00eb04001c40b4019,7,0x5f80ad02b605a409fc1698284⟩,
⟨374,0x3ac16204d,20,0x5f60034064029d000405f8014018006400b4c142026102ec0af414a01920166098c06e8325⟩,
⟨289,0x3ac162058,35,0xbec0fd833b03ee07f811f031b03da02f012f00b502420034064029d00040648018824f045e0468138017604c600a00c0032005a60a1006e832504160af414a00b3⟩,
⟨282,0x1d60b1,18,0xd68121045e046813801760050060019002bd05a6064814a0284016603741928263⟩,
⟨23,0x1d60b1,17,0x11a048c02e0131809b036406d40db800203ee07f8105000305a204801268017⟩,
⟨184,0x19d107803ac0f2069,12,0x12800a019002d30508089011081b2036a06dc0fb81fe⟩,
⟨282,0x1a6f07803ac0f2069,9,0x9400500c8011f02d306360a100fb81fe⟩,
⟨59,0xce8099849611007d02400e20300100044010005,2,0x18f803b⟩,
⟨289,0xcdd6524120021,12,0x336098815e029500ec01d415f82bb027a032015702d1⟩,
⟨374,0x6740120021,6,0x175826200000af415d8294⟩,
⟨384,0x9401a00700300148064014005,3,0x21403c80f4⟩,
⟨321,0x37560fc04001c40ca05b,9,0xae021a0440127826207140c240a08230⟩,
⟨23,0x1d60b1,13,0x17049a026c0d901b5036e07dc003020b02400ad8169027f⟩,
⟨385,0xce8092c2800f807582000e2019,4,0x1ba05f80c90325⟩,
⟨385,0xdeb892c1d608003e81e40e2019,10,0x598224030206c80da81b704b6093c1c0838a⟩,
⟨397,0x65dc4960f807582000e2019,6,0xbf009c013c06c80da8120⟩,
⟨294,0xdebeeac4cc0eb04001f40f2071034019c06c019,12,0x30209a0093015d02da0768060025b04e6055c1c40389⟩,
⟨262,0x6eac4cc17007e03ac100071034019c0a0030,6,0x135827b029004180a8020b⟩,
⟨328,0xce802a40e2018,2,0x15e8294⟩,
⟨349,0x1bd7d91e5d84cc0eb04802000fa07903881a00ce018,20,0x540003400000c8036e00081058120049e094013982670230001812e015707100e241c50187⟩,
⟨349,0xdebec8c4cc0eb04802000fa07903881a00ce036,22,0x15f82bb02ba06c80da81b7000407dc0ff0006055c0b44090001704b2096c128027304b80e200930187⟩,
⟨385,0x33a397713303e01d60b704881c4062018,7,0xbec11201b7036406d4139820b⟩,
⟨417,0x37afb23ce889981d60a904001f40f2071034019c06c031,9,0x2a001900604049815d024c061c12d8002⟩,
⟨25,0x1bd7d91e7444cc0eb04001f40f2071034019c06c031,25,0x190186048c141816d00ac02fc03c800e034200340640181012606dc001025b049e09cc0ab837e071204980c3815d⟩,
⟨86,0x34dc24b07582a00e2031,3,0x5d41490207⟩,
⟨25,0xdebec8c4cc0eb04001f40f2071034019c06c031,12,0x57a0aec14a0019036406d40010273024c061c123015d⟩,
⟨195,0x33a026607582440fa079038814406c018,20,0x57a0aec04b0192050e0a500d901b5036e00080fb81fe000c005c12c825b04a802d4139820b⟩,
⟨25,0x6f5f64626607582000fa07903881a00ce036,28,0x5f60a100498224018602d412a0106003209180ae8126030e06c80da81b7000407dc0ff020b05a2048000b825904b609cc12e0388⟩,
⟨25,0x37ae26607582000fa07903881a00ce036,14,0x180832000320e241c401b2036a001810582b605a409fc00b8273⟩]
set_option maxRecDepth 65536 in
private def s9_4 : ReplayFast.Store4 := (Q7RupNew.run 5 s8_4 program9).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
private theorem ok9 : (Q7RupNew.run 5 s8_4 program9).1 = true := by rfl
private def program10 : List Q7RupNew.Step := [
⟨25,0x26607582000fa07903881a00ce036,25,0x2050190064814382fc06400230103809c04e40c880c381fb061200640d901b50004001810582b605a409fc12d8273⟩,
⟨195,0x33a0266075822410007903881a00ce036,5,0x2a001900aec14a0002⟩,
⟨159,0x4a00f207103400a4022005,2,0x54809f⟩,
⟨169,0x34df9d013303ac10007903881a00ce036,6,0x15000c805760a5000100c3⟩,
⟨262,0xce809981d60b7048822010007c03c81c40d0067,5,0x2a001900aec14a0002⟩,
⟨18,0x33a026612583e812007903901c4060005,14,0x192006100240114021803b005203000bb02bd0324000015d8294⟩,
⟨18,0x19d013303ac10007903881a00ce036,19,0x481978000020c023010380a90186003406402bb052806c80da8002041609cc08c0019⟩,
⟨18,0x13303ac10007903881a00ce036,19,0xbec0fd8284012608900090019036406d40db80020412082c15702d10240005c12d8273⟩,
⟨18,0x9981d608003c81c40d0067,39,0xa8002081d0033a0e241c40381070003200c902870528095418482d3013809c80b6018703700bec180815f017a0974009023e0230026c0d901b50004001810582b605a409fc00b8273⟩,
⟨25,0x4cc0eb04001e40e2068,34,0x15e81d2035e00340ce838801900648143829406120b4c103809c04e40a98132818703700bec180823f013606c80da800203ee07f810582b605a409fc1398012⟩,
⟨59,0xd3783e01d609b04001c407601b,4,0x2fc0cf80350120⟩,
⟨67,0x32ee24b07c03ac100071,4,0x57e06341688120⟩,
⟨18,0x4cc0eb04001e40e2068,11,0x640090250049e09cc0d901b5036e0008090025b⟩,
⟨25,0xd37092c1d608003c81c40d0011,5,0x2a00190010c12d8002⟩,
⟨140,0x69bf3a024b07c03ac100071,4,0x2fc0af40c90294⟩,
⟨169,0x12583ac10007903881a00b4011,5,0x2a00190010c12d8002⟩,
⟨14,0x12583f41d608003c81c40d0011,28,0x5f605cc141803b036e06e4007008c013e0df818481fb0032097c009004800d209401278029009402a4090000d0190010c12d8002⟩,
⟨14,0x92c1d608003c81c40d0011,12,0x51a057c0a08312001c02a40fd8019013602f412f0012⟩,
⟨25,0x69bc1f80eb04001e40e2068,23,0x2b4095803901f803f40c30141056200f00af816002ae0e281c4831204600c2416981fb050802f412f0012⟩,
⟨25,0x92c1f80eb04001e40e2068,28,0x5400000064009603240a1c14a009c04e400640d901b5000407dc0ff0006057001b415b02d204fe005c12f80bd04bc0048128000e⟩,
⟨57,0x67404960eb04001e40e2068,26,0x150000d0000032015d8192050e0a5004d81b7000407dc0ff020904160ad8169027f002e097c05e825e002409400070019⟩,
⟨59,0x19ba125827813805b,6,0x14a827700d201201278250⟩,
⟨14,0x4960eb04001e40e2068,17,0x2fb0508089001c8019001c06c80da81b700040b44090025b04be02f412f0012⟩,
⟨14,0xeb04001e40e2068,13,0x262001c02f412f825e002406c80da81b705a2048000b825b⟩,
⟨18,0x7581e40e2069,8,0x1280c0411f81f703fc0ad8169027f⟩,
⟨14,0x7582000f2071,26,0x9038106120c8815d82fc05240a5005b8183027004e408d00b804ae003812d81b2036a001819282b605a409fc00b8259⟩,
⟨18,0x6dfb6a5b23d2009984960eb04001c4092030,22,0x1410149041e09d40a280ef04f609ac07d0150029e02d404d81b2036a082c1c40309030e0cec0fb81fe⟩,
⟨18,0x4cc24b07582000e2030,39,0x374117001204160c9400b8031049e08fc13c000e04ce06f0003020705a606e01bd837e07020c240c38301056c0b4813f82bd05280674143819204e40034064009c05f606c80da8002⟩,
⟨18,0x26612583ac100071,34,0x6e800000ac0cbc009000d033a0af40640192050e0a50169809c040e09c813c01b805f60c0411f81b2036a00080fb81fe04160c9415b02d204fe0038018824f⟩,
⟨25,0x19d012583ac100071,21,0x2a0001a032015d8192050e0a5000101f703fc0c9415b02d204fe005c007024f04bc0a2812f8012⟩,
⟨18,0x12583ac100071,13,0x2fb0508089000c825f0024094012781b2036a06dc090000e⟩,
⟨14,0x3ac100071,9,0x2620024003804d81b2036a06dc0010259⟩,
⟨18,0x33a397607c83ac1b2071,3,0xa800640002⟩,
⟨25,0x65d84960f907583640e2049,20,0x1ba08ac00e014b00ca0a1c192825904b6095413b8009001a00080f682bd0528004804380c8⟩,
⟨25,0x32ec0f907583640e2049,7,0x98800c8259001c032014a0012⟩,
⟨9,0x32ec24a07c83ac1b2071,16,0x4c40ad8169027f001c096c12a804e04ee002400680c800040af414a0012⟩,
⟨9,0x197607c83ac1b2071,13,0x22e06680b4c0ce81b803240a1c004801900240ad8169027f⟩,
⟨9,0x7c83ac1b2071,15,0x6003a02d302960a101120294057600240d901b5036e0480007025b⟩,
⟨9,0x12503e41d6071,11,0x988001006d056c0b4813f801704c2003812d8009⟩,
⟨18,0x19d0cbb03e41d6071,3,0xa800640002⟩,
⟨24,0x197607c83ac1b6071,6,0x17d8224002406dc0d901b5⟩,
⟨25,0x197607c83ac142071,7,0xbec1120012036e06c80da8018⟩,
⟨28,0x197607c83ac16e071,8,0x5f6089000901b7036406d400c0019⟩,
⟨24,0x197607c83ac170071,12,0x5f60b4c1420224002406dc0d901b50030006412f801c⟩,
⟨18,0xcbb03e41d6071,29,0xb3039202c800c009300380df8190030905a607ec14202240442004800680c8013606c80da81b7000407dc0ff0120001c093c1280009⟩,
⟨9,0x3e41d6071,14,0x17d81fb0528027015d8012001206c80da80020240005c130800e⟩,
⟨18,0xdd5e5dc1d6071,15,0xa7415f809c05c001d015d81b2036a06dc168812004c200380048262⟩,
⟨18,0x6eac1d6071,16,0x54000340640012061200080030325056c0b4813f801704c200380048262⟩,
⟨18,0x1d6071,24,0x1ba081c04e027205000cb80c381fb0024094013101b2036a0c9417c023500da0ad8169027f002e09840070009⟩,
⟨18,0x1d6071,13,0x1203640008105020b05700ad8169027f002e09840070009⟩,
⟨9,0x1d6071,12,0x240024130800e000408241058325056c0b4813f8017⟩,
⟨14,0x3ac1700a0,7,0xa8006402bb052809c817d8002⟩,
⟨18,0x4940b9,1,0x263⟩]
set_option maxRecDepth 65536 in
private def s10_4 : ReplayFast.Store4 := (Q7RupNew.run 5 s9_4 program10).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
private theorem ok10 : (Q7RupNew.run 5 s9_4 program10).1 = true := by rfl
private def program11 : List Q7RupNew.Step := [
⟨14,0x1d60a0,30,0x6e8192049e0048059000e013606c80da81b703ee07f8192823f02c20df01bf0309030e0c0415b02d204fe003406402bb052809c817d8002⟩,
⟨18,0x1d60b6,9,0x2a001900aec14a027205f60008125000e⟩,
⟨3,0xeb,35,0x374131004c057a0048125000e001a032015d837c05280c24169827202c200a00c382b003700bec18081b2000407dc00302090416000c19282b605a409fc00b8009⟩,
⟨3,0x1e20eb,1,0x3⟩,
⟨6,0x1d60c9,10,0x10282bb052809c814202d3064000a00018009⟩,
⟨2,0xeb,24,0x1ba098c15e822e000c003406402bb052809c8142037c05a60c2419003050050000c00482b605a40c9413f8002⟩,
⟨3,0x1b53,2,0x28002⟩,
⟨5,0x34dd9d107c02a00d2049,2,0x185833f⟩,
⟨6,0x34dd9d107882e81620a9,3,0x8900df81c2⟩,
⟨9,0xd1f03c4162091,3,0x4880e181c0⟩,
⟨14,0xd6383cc0cc064,3,0x3c80a20002⟩,
⟨18,0xc8044014009,3,0xb80118029⟩,
⟨23,0x337424b05d8084032011,3,0x30803b0075⟩,
⟨24,0x23007c83c81d20a9,4,0x37a086c10a8002⟩,
⟨25,0x69b01b00ba,3,0x58c1790002⟩,
⟨28,0x6c8c25007203881a80700300148064014005,3,0x89c0c00002⟩,
⟨35,0x358fa6e03500e006002e01680a404001e00a0044010005,9,0x30007c011400a00b10132002803c8034⟩,
⟨30,0x34dc128048019806e029,34,0x16d8089003c09240118034059201f016c0176007a02f807a0031049e000015b02d204dc0c8406e82d900f2013000680c8057606441280262057a0a500950002⟩,
⟨22,0x358fa6ed1f019806c03001700a404e02000c8044018005,15,0x1cc00b00630106008c04002c905b002f807a0031049e0988005004c⟩,
⟨20,0x1ac7d3768f80cc03601800a404e02000c8044018005,12,0x65c0050184804506f600bc050801605b002f803c804c⟩,
⟨22,0xd63e7402220b703701a80d206601f00e806c02c0148080038011,16,0x5400ae003680790098003406402bb0322094015e829404ae02ec1310002⟩,
⟨35,0x1b7dd6383e00f0072,3,0x7bc1188278⟩,
⟨47,0x33a020d05b82b80e406e03501a40cc03e01d00d80580290138080038011,17,0x2a000f2013000680c80576064412802bd0496095c05d819b04ee0a501310002⟩,
⟨47,0x19d009402dc15a09004601e00e406e035014409803e01d00d806002c014809c03800e,40,0x5400028026020d05700ad8169026e05b2092c12b825e0176066c13b80e401d600c806f002f034e072c04280be00f20034064019104a003d0018824f057a000015d829402ec06481310002⟩,
⟨21,0xce804a016e0ad04802300e406e035014409803e01d00d806002c014809c03800e,29,0x32405ee0188171801505020ba40178287032402f807a0031049e000015b02d204dc0b640e5800d01900aec0c8825004c40af414a0002⟩,
⟨20,0xd3704a0150090,67,0x6f0089032407160df0014026c04d60c2414f80c404fc0cb807c82c302aa005412a003a002c028405100a00592083c05d8277006a00d001981d1002809bc12f0257003c072c04281c805a2017016c0176007a02f807a0031049e0af400002b605a409b819082d900f2003406402bb052804a80c8825004c40a4416300dd⟩,
⟨20,0x69b8150090,38,0xc1008e011602281bf0014009801e403682b8001a0ad800000c805a403d005f003d057a0aec137029105b20648143817605280c8416302d802540374018824f032209401310002⟩,
⟨21,0x4a00d00300148064014005,2,0x5f0180⟩,
⟨22,0x364612803901c40d40300148064014005,2,0x5f001c⟩,
⟨28,0x1a6f06401e40d4069,2,0x1178081⟩,
⟨30,0x19d107801e40d2049,19,0xb3c194826701f20ae019882b604cc0b4819c82f2026a04bc14202d3064000a009c0002⟩,
⟨47,0x1af6d6383cc0ac054,3,0xb100f601dc⟩,
⟨48,0x369fac707903c00e006a,5,0x26701f20b3c0140002⟩,
⟨50,0x3645ac702e81640ac01b,3,0xc6808680fc⟩,
⟨52,0x22405d02b815808a,2,0xc40002⟩,
⟨57,0x11803c81cc0e4,2,0xde8002⟩,
⟨58,0x6dfb6a206a,2,0x1550002⟩,
⟨61,0x6df369e06a,2,0x1740002⟩,
⟨62,0x1b7cda683c00e006a,2,0x1540002⟩,
⟨67,0x1b7eda783c00e006a,2,0x1678002⟩,
⟨69,0xd63892c1f0078,2,0x17b0002⟩,
⟨86,0x36420f807801e00e006a,2,0x1228002⟩,
⟨115,0x36fb9d107c01e00d4066,2,0x15d0002⟩,
⟨118,0x358e0f003c81a80d2029,2,0x1560002⟩,
⟨124,0x1b2307c83c81d20a9,2,0x1470002⟩,
⟨128,0x1b7ed9183e41e20e9,2,0x1088002⟩,
⟨129,0xd9183c81cc0e4,2,0x18f0002⟩,
⟨131,0x1b2303901a80cc064,2,0x1408002⟩,
⟨137,0x6c8c1e40e906481c80e006a,2,0x1898002⟩,
⟨140,0xd9182000f207603881a80b0038,2,0xb60003⟩,
⟨147,0xd9182000f207203501980b0029,2,0x1980002⟩,
⟨148,0xd9182000f207103501980b0038,2,0x1720002⟩,
⟨153,0x3755b7d07903c00e006a,2,0x19b8002⟩,
⟨155,0x6c8f4da0c803c81a80d2029,2,0x14d0002⟩,
⟨159,0x1ac707981a80cc064,2,0x790002⟩,
⟨100,0x11283c81d00e605c02c01520a6,2,0x320002⟩,
⟨160,0x1b23d6482000f206a03401680b0038,2,0x550003⟩,
⟨161,0xd6481a80cc064,2,0x608002⟩,
⟨162,0x6c841f007203881a80d2029,2,0x1100002⟩,
⟨144,0x1a6f03881a80d2049,2,0x480002⟩,
⟨3,0x1ac707c03cc0e2069,2,0x848003⟩,
⟨169,0x3755ac707c01c40d4069,2,0x13c8002⟩,
⟨170,0x364607203881a80d2049,2,0x1208002⟩,
⟨173,0x358e0f803881a80d2049,2,0x968002⟩,
⟨177,0x34da0f803881a80d2049,2,0x748002⟩,
⟨63,0xd9083e01e407203881a80d2049,2,0x1f8002⟩,
⟨178,0x23007c83c81d20c9,2,0x10a0002⟩,
⟨2,0xdd56d3c190048,2,0x9a0002⟩,
⟨179,0x369c06b,5,0x25105700ad81690290⟩,
⟨183,0x36fe06b,3,0x99c0a20119⟩,
⟨184,0x347c08b,3,0x4880d881b4⟩,
⟨184,0x1a3e,7,0xa8005c00c805760a5013b02c6⟩,
⟨193,0x3751b4f,6,0x1e829005a40ad80368303⟩,
⟨193,0x3751b7b,4,0x5cc080016d80c1⟩,
⟨193,0x3751b21,6,0x106829005a40ad803680c1⟩,
⟨195,0xd1f03c41620a9,3,0x4880df81c2⟩,
⟨195,0xd3703c41620a9,2,0x6e80c3⟩,
⟨3,0xd7b6b1c1e608003c81c40b0038,14,0x17815902bc00f004a008c028807bc001825b07120c2410d014c⟩,
⟨3,0x6bdb58e0f307802000f2019,7,0xbc0858108000600a00f780c0⟩,
⟨47,0x6c834d8011,5,0x16305280bc80058116⟩,
⟨140,0x3755b2107903c00e006a,2,0x4c823c⟩,
⟨115,0x1b7dce883e00f006a,7,0x8a40398044060e0ad816902f2⟩,
⟨148,0xd7a6b1c1ac0d4,3,0x3b016282b3⟩,
⟨55,0x14c06601c40b8050026811005a005,3,0x38001b8145⟩,
⟨153,0xdbe6c841cc0e4,6,0x1600117022a00f418e02fc⟩,
⟨222,0x1b2311804001f20f207403681b00a9,9,0xc5046408880408008044c0b8411d01c9⟩,
⟨23,0x19ba12582ec120021,4,0x2e00000f202da⟩,
⟨224,0x34de14803501a00b40580280124010005,3,0x5e000d80d3⟩,
⟨228,0x69b81d00bb05802a4110021,7,0xa80064009c036009880d981b6⟩,
⟨205,0xdeb81d00e20680328134048005,3,0x47c0a100cd⟩,
⟨233,0x7041e40c905c02c015208a,2,0x8f01d6⟩,
⟨235,0x1b2307903c41d20a9,3,0x2041098219⟩,
⟨162,0x6b1c1f00f003901a80d2029,4,0xac01d805102b8⟩,
⟨239,0x1a6e05d02b815806b,6,0x141020f052602540490097⟩,
⟨242,0x3750011,5,0x2f01820b4815b006d⟩,
⟨109,0x3750090,8,0xaec14a02f205a40ad803680f2⟩,
⟨130,0x3755b2107903a4152078,8,0x5a40ad804103220132086c10a8210⟩,
⟨155,0x69bb3a20f806402a00d4069,8,0x4f0026c19002d3045c0014179030b⟩,
⟨14,0x1a6d07983200f2069,8,0x1c04d4097822e05a60a7815b02d2⟩,
⟨242,0x66e84960db,5,0x2a00190064403a0250⟩,
⟨17,0x8c01600ae0380100064014008,4,0xa800b802d0011⟩,
⟨84,0xcd1046012005701c0080014005,5,0x12000008cc15e82bb⟩,
⟨90,0x5e00fa07903881a00ae038,3,0xc440ab817b⟩,
⟨250,0x69b84960a904801c4062018,9,0x14a0afc19f0148049e0940168805c⟩,
⟨252,0x1ac912583600e2057,12,0x370099c161829e06f80e181848187064003c00c88250⟩,
⟨253,0xd64892c0e2057,7,0x6e01618309030e0c8012a80fc⟩,
⟨262,0x4600b0057014808003200a,3,0x4405f00f4⟩,
⟨252,0xd64892c0e2057,14,0x7e825501f8099c161829e06f80c240c3832001e00940018824f⟩,
⟨73,0x4600ae029010006402800a,3,0x12407a00be⟩,
⟨253,0xd64e9bc496057,11,0x6e014f00f00062093c0c88250005003f01900284⟩,
⟨52,0xcdd092c15c0ac,7,0xb680640034054004a00c88250⟩,
⟨253,0xd64e9bc496057,8,0x1fa03c007b819104a000a007e0320⟩,
⟨155,0x34dd9d107c0320150069,2,0x4d8339⟩,
⟨265,0xd64892c2020f806d02a00b0057,14,0xdc026107120c240c380f0005003f007e823105600c8014f02c3⟩,
⟨274,0x8c016007002900c8058014005,3,0x16c02600f4⟩,
⟨280,0x1ac912583e01b40b005402440b0057,1,0x1b8⟩,
⟨282,0x1ac903c81a80d2029,3,0x2840980136⟩]
set_option maxRecDepth 65536 in
private def s11_4 : ReplayFast.Store4 := (Q7RupNew.run 5 s10_4 program11).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
private theorem ok11 : (Q7RupNew.run 5 s10_4 program11).1 = true := by rfl
private def program12 : List Q7RupNew.Step := [
⟨280,0xd64892c1f00da05802a00b0057,30,0x5082e900fe028c14a002405c00aec08d00bf027a0320054014e054004601bf0309030e064412802ae05a2017007e823105600c8014f02c3⟩,
⟨288,0x1ac912584001b40b105402440f2057,25,0xdd032c07000e1800904ce0b0c14f037e07120c240c380f00062093c0c88250005003f0190005c01fa07d807b824d⟩,
⟨36,0x6b244960f806d02a00b0057,28,0x1420ba403f8024017e046809e80a8029c0a80090024d023004241bf0309030e064412802ae05a2017007e823105600c8014f02c3⟩,
⟨36,0x359224b07c02a00b0057,13,0xf2050e00901bf0309030e017007e823105600c8014f02c3⟩,
⟨127,0xd64e7404960f806d02440b0057,14,0x15000c805760b6414a019104a003ac14f01c4005003f01900024⟩,
⟨127,0x6b244960f806d02440b0057,13,0x1b800fe07100c88250005003f011882b006400a781618024⟩,
⟨265,0x359224b07c03680b0057,33,0xdd04ce0e041c48309030e08c415802c301d60a7805c022805d404f415702d100fe0b8000302da00b80a5015d80c805400644128002801f80c8001200fd⟩,
⟨127,0x359224b07c03680b0057,22,0x84800605280b6815d80c803440a80094007f0322094001400fc00b803f411882b006400a781618024⟩,
⟨36,0x1ac912583e00b0057,24,0x1e407c80f981f4050e0a8403f80eb004808c4158026705860a781be0309030e03c0128002801f80c8002e00fd⟩,
⟨127,0xd64892c0b0057,15,0x6e01be0309030e094002e00fd0100009013382c3053c00a007e0320⟩,
⟨36,0xd64892c0b0057,12,0xfe0200012026705860a7807b8250005003f019000fd⟩,
⟨127,0xd64892c1f0057,19,0x6e0118829e05860ac01c08309030e03c007b824f04a000a007e032000b803f412a8024⟩,
⟨235,0x35939d012582c0150057,27,0xa8011100c803ec0aec143809605b20a501bd8309030e03dc0c8825001fa0954012025b010001fc13382c3053c00a007e0320⟩,
⟨235,0x1ac912582c0150057,27,0x4a819c80eb06f60df8184818701ee0940018824f00b803f412a81020200040c012025b010001fc13382c3053c00a007e0320⟩,
⟨265,0x1ac9ce8092c150057,32,0x540088806401f605760a1c16c829406f60df01be8309030e03dc0c8825001fa095408001030048096c040007f04ce0b0c14f002801f80c8012680eb⟩,
⟨280,0x34dd9d107882e8162091,3,0x8900e001c3⟩,
⟨235,0xd64892c150057,25,0x12a0672042412680eb06f60df8184818701ee0940018824f00b803f412a8024010001fc13382c3053c00a007e0320⟩,
⟨265,0x1ac9ce8092c160057,26,0x15000c805760a1c14a037c0612061c07b8031049e064412800fd04aa0090040026705860a7801400fc06400724075807f⟩,
⟨265,0xd64892c160057,19,0x6e001d0339021203dc128005c01fa0954012008000fe099c161829e005003f019000eb⟩,
⟨127,0x6b24496057,25,0xc3049a04240e480eb0100096c03f826705860a781be0309030e03dc1278250005003f0190005c01fa09540818024⟩,
⟨128,0x1a6e12582b815806b,6,0x14c832a01de025404902cd⟩,
⟨36,0x6b24496057,10,0x3f8255004803f401400fc06400a7816180f7⟩,
⟨47,0x3640011,4,0x5e0b4815b02b8⟩,
⟨81,0x23003700f8064022005,6,0x2f005100ea00a402600bc⟩,
⟨117,0x6688230090045015c070020,5,0x54001a021c06402bb⟩,
⟨36,0x3592057,6,0x131826700480a7819000f1⟩,
⟨127,0xd3702a00e2031,11,0x29014a02e005760320150019104a00988054005c⟩,
⟨135,0x1bd704001e40d005802b80a4032005,10,0x82816a02240e241be016105080b4c01200be⟩,
⟨164,0x6b1c1f008003501a00b005701800a4032005,17,0x3d04e8084010d018702de0c24046837e002a02f8078016105080b4c01202b8⟩,
⟨235,0x1a6ece887002000b7058028013603a,3,0x3741630276⟩,
⟨239,0x34dc018,8,0x54002440640294057e0af4168805c⟩,
⟨252,0x1b7cd9083c41d20a9,3,0x2641098219⟩,
⟨253,0x1a6ece887003500e805d02a4140088,1,0x12a⟩,
⟨259,0x19d007c03a01b20c905401e40d4057,19,0xdf018480110156061c07a02a0060802a006000c8057a0aec14a016105080b4c0120255⟩,
⟨261,0x364607903901a80d2029,3,0x20c09b0130⟩,
⟨147,0x6c8c10007903501600ae029,8,0x2bc05a804983890612061c08280f1⟩,
⟨265,0x69bb3a397708c0160032008,5,0x12a04c601700b08091⟩,
⟨259,0x7c03a01b20c905401e40d4057,33,0x1090494076009080c8020c03d009402a001de0984049810507120e001be0309030e0c0415b00bf05a40c2c04882f2020603c402e016105080b4c0120255⟩,
⟨259,0x3e01d00d906482a00d4057,12,0x608084013c010301e203dc0b0828405a6009012a8236⟩,
⟨282,0xce803e01b20c905401e40d4057,19,0xdf000883090156061c07a02a0060802a006000c8057a0aec14a016105080b4c0120255⟩,
⟨137,0x3e01b20c905401e40d4057,32,0x1ba09881bf017a04c20c240448093030e06ec18082b6017e0b48163030b05e409d808d00f101e003b0168805c05080b4c012025504ae07800ef8103⟩,
⟨137,0x1f00d906482a00d4057,11,0xc1010802780112077c0f001de04ae040c12a8236⟩,
⟨147,0x67401f00d905401e40d4057,19,0xdf000883090156061c07a02a0060802a006000c8057a0aec14a016105080b4c0120255⟩,
⟨145,0x1f00d905401e40d4057,20,0x208b8169009b06160244179009301e201700b0828405a6009012a8185034807f00b48089⟩,
⟨137,0xf806c82a00d4057,14,0x182021004f002440fe0169011203c40b0828405a6009012a8236⟩,
⟨137,0x7c0364150057,11,0x53819c82ef05200b60044816105080b4c0120255⟩,
⟨145,0x364607903901c40d4069,3,0x20c099012c⟩,
⟨147,0x3641920a903c81a80ae019,25,0xdd04c603c0076005c02c20a10169802404aa02e006002b605a4058c01d026704a603c41be038007120c240c38304⟩,
⟨147,0x1f00d906481e40d4057,15,0x24c02e016104aa022412980c001de0a10169802406f80c240c38304⟩,
⟨17,0xf806c81e40d4057,20,0x156004400081ed03f808b80b4809306f80c24060018701de0c100b1816105080b4c0120255⟩]
set_option maxRecDepth 65536 in
private def s12_4 : ReplayFast.Store4 := (Q7RupNew.run 5 s11_4 program12).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
private theorem ok12 : (Q7RupNew.run 5 s11_4 program12).1 = true := by rfl
private def program13 : List Q7RupNew.Step := [
⟨17,0x3640f2057,12,0x29c0ce41448290002202240b0828405a6009012a825b⟩,
⟨147,0x34dd9d005882a0050010,4,0x1ba0b181488262⟩,
⟨153,0x1b7cd9083c41d20c9,3,0x2641090218⟩,
⟨191,0x6c83240f2057,1,0x11⟩,
⟨259,0x6eac4fc26612581f80f804c,3,0xd81340230⟩,
⟨282,0x1b4ed9081e40d2049,3,0xc5c09a812f⟩,
⟨288,0x6eac1e00d905401e40d4057,6,0x5c00dd05080b4c0120255⟩,
⟨48,0xd6383c81e007903901a80d2049,5,0x30023400fc12d82b8⟩,
⟨63,0xd3683c019007903901a80d2049,4,0x60003815b02d2⟩,
⟨54,0x9984960ff07e81c40a2049,4,0x4d600d807280e7⟩,
⟨85,0x8c01600ae04901c00dc032005,2,0x1958055⟩,
⟨54,0x6f5b58e26612583c010207c03c81c80a2049,7,0x9c401b017a05560c141590309⟩,
⟨260,0x81429007903b81a80d005802b8124010005,6,0x6600ff01aa057808200f1⟩,
⟨290,0xd905801e40d4057,1,0x11⟩,
⟨63,0xd36e7f01900b103c81a80d2057,9,0xc3052200fc09d80f1050808b81698024⟩,
⟨54,0x6b1c4cc0d905401e40d406802b8124032005,33,0x217006c00f402d016f01680868182808d011c0df809000a4010a01e40048291002803c4078025504b60988126812201800b1806e81ed02c20a101698024⟩,
⟨54,0x67404cc0d903c81a80ae019,39,0xc14075030901ea0df003a800002ec04cc0618036007e07b415b022e05a40b1805c80dd01e203c00b08255017e04880600293012c0b6414202d30048003406402bb052806441280262⟩,
⟨54,0x67404cc0d903c81a80ae019,19,0xd800680c805760a5007880f002c20a10169802404aa096c05f819104a0098809100c0⟩,
⟨54,0x4cc0d903c81a80ae019,15,0x4a8179003601e203c002e016105080b4c0120255017e098809100c0⟩,
⟨63,0x6402c40f206a02c015c06e019,12,0x1700b1809502cb01ba03c4078016105080b4c01200c0⟩,
⟨54,0xd903c81a80ae019,15,0xfc12f0036018003c4078005c02c20a10169802404aa02fc1310122⟩,
⟨54,0x6c81e40d4057,14,0x7782bf057a00d8126812204c40b4402e028405a6009012a80bf⟩,
⟨54,0x3640f2057,12,0x29c0ce41480095012400d805f82cd05080b4c0120255⟩,
⟨63,0x1ac712583e01b2057,2,0x228036⟩,
⟨85,0x4600b005702480dc032005,2,0x2a80bc⟩,
⟨31,0x6d3b58fa6c125836815007102b8080032005,17,0x85030404b803c80f4017c0a4405380f002c20a10169802405700130163001f⟩,
⟨67,0x1baad9083c00e006a,4,0x446010c0460306⟩,
⟨90,0x1a6c12584a01500710248064014005,4,0x2a04e817a80a7⟩,
⟨27,0x1b2303501a00b00570280124010005,9,0x830198033c069801b01e20e081848187⟩,
⟨117,0xdd503a4152078,4,0x60402080c38236⟩,
⟨35,0x358e0f807801e00e4070,3,0x8f001182b8⟩,
⟨140,0x99849607f03e81c40a2049,6,0x13f017104d602d407380e5⟩,
⟨27,0xd9181c40d405802b8124022005,9,0x1b01d400940b0828405a6009005500f1⟩,
⟨164,0x34dc24b07882c40d6028,4,0x10007080df82ef⟩,
⟨167,0xd3703c4162028,4,0x5220b1806180dd⟩,
⟨170,0x364607903901a80d2049,3,0x20c09a812f⟩,
⟨167,0x1a6e12583c4162028,2,0x5380c3⟩,
⟨39,0xd37092c2300f10588160092004,14,0x84829405b40aec064002701cc03bc006802e00b805840c88250⟩,
⟨181,0x1b23ce8892c1e20d905882400ae049,10,0x95005c004e0df0184818704aa0a101698024⟩,
⟨181,0xd91e7444960f106c82c40ae049,15,0x4a80e200b5067209340788161004e0df0184818704aa0a101698024⟩,
⟨128,0x6c8c4960f106c82c40ae049,27,0x2000e181c0010605d809b81cb020c005405382bd052802d4013837e06f80c240c3824d01e2058414202d3004806441280255⟩,
⟨39,0xce8892c1e20d9058815c092004,27,0x4a808c004606120b68031037c019003c8013800d049a03c007b805c05080b4c012019104a0095401b008005a80ad816902f2⟩,
⟨181,0xce8892c1e20d905882400ae049,10,0x95024d01e201700b0833905080b4c0120027⟩,
⟨39,0x67444960f106c82c40ae049,16,0x25404600e200b5004e0ad8169033905e403dc02e028405a6009012a8036⟩,
⟨181,0x6eab645ac706d03641ac078,1,0x301⟩,
⟨128,0x92c1e20d905882400ae049,24,0x28029c04e80c302ec093407b816105080b4c0120255006c020004b0287057a003406402bb0528009c0c88250⟩,
⟨39,0x4960f106c82c40ae049,25,0xdd05160a140e181c000120710040000d01900a4c15e82bb05b2025814a0027049a03c414202d3004806441280255⟩,
⟨6,0x67444960f106c82c40ae004,22,0x950334000c00fc16d00c801e403bc00680f000b80a100c88250006c08b801382d300480ad816902f2⟩,
⟨128,0x6c8b58e24b06d0364192057,5,0x334007e0b8c0780036⟩,
⟨6,0x67444960f106c82c4120057,11,0x4a802e0284045c009c1698024056c0b481790006⟩,
⟨6,0x33a224b0788364162057,13,0x12a0230071000302b6045c0b48179005c05080b4c0120027⟩,
⟨157,0x4960f106c82c4120057,20,0x28029c04e80c302ec093407b828405a600900c88250006c009c04b028705b20af414a0006⟩,
⟨6,0x24b0788364162057,22,0x6e82850012071004e800d01900a4c15e82bb05b20a1c04b0294000c009c14202d3004806441280255⟩,
⟨9,0x33a224b06c82c4120057,13,0x12a00b8058412a800606720a10169802405700ad816902f2⟩,
⟨39,0x674449611806c82c40ae004,17,0x12a049c0b6806400ef001a017014202d3004806441280255056c0b481790009⟩,
⟨157,0xdebe7444960da06c82c40ae018,18,0x95024e03c8093402e000606720a101698024056c0b48179000906fc0e04013837c⟩,
⟨191,0xdd5ec8f3a224b06d0364162057,29,0x12a049c0c2c00b02780050093407880f000b8058412a8036000c0ce414202d300480ad816902f2048c00241bf004c013a009c1be0309⟩,
⟨39,0x6eaf3a224b06d0364162057,30,0x180825e00aa07b411702d5010002fc04e802707040df81be0309049a03c007b816104a0095401b000606720a101698024056c0b481790009⟩,
⟨39,0x33a224b06d0364162057,20,0x16a08681828187004e03c407800f702c2095401b000606720a10169802405700ad816902f2⟩,
⟨9,0x19d11258364162057,16,0x1e4009c00482b605a40ce4179024d01e201700b0828405a6009012a8006⟩,
⟨39,0x358f9a208803c01b40d904e01e00ae05102480c0022005,3,0xc0401400ea⟩,
⟨39,0x6f5f58e24b06c82c4120057,41,0x19d066800a001f8080045c009c0f10033049002ec029004000ba04181be037b049a03c00b0828405a6009012a8036000c025814382d9009805d80148000001a032015d819104a00af414a0009⟩,
⟨63,0x6b1c4960d905882400ae049,13,0xb5050e061c01b00f7060a0c24013800600000aec14a0009⟩,
⟨2,0x358e24b06c82c4120057,29,0x24c003e0100001022e007e020018281870612009c12680f705a6009001b0006012c0a1c16c82bd001a032015d8294032209400bb0009⟩,
⟨31,0x69b334411805d02c412008a02c015c074020,7,0x100083016105080b4c01202bd⟩]
set_option maxRecDepth 65536 in
private def s13_4 : ReplayFast.Store4 := (Q7RupNew.run 5 s12_4 program13).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
private theorem ok13 : (Q7RupNew.run 5 s12_4 program13).1 = true := by rfl
private def program14 : List Q7RupNew.Step := [
⟨2,0x24b06c82c4120057,39,0xa6013001f9056803a813200430420061c023030900c40df000f829005a40ad80010029005e00000bb024d01e003b012a8036000c025814382d9057a003406402bb052800240c88250⟩,
⟨31,0x6f5f58e24b06c82c40ae049,30,0x1808028027400540498133049a058412a8036000c0a1c15e829305b2025814202d30048003406402bb052800240c88250048c00081be037e⟩,
⟨39,0x6f5f58e24b06c82c40e0057,20,0x602020001402d30048095401b0006050e0af400680c805760a50004819104a000081be001f⟩,
⟨63,0x6b1f4da0f906d03640ae048,6,0xce8334045c03c01698024⟩,
⟨22,0x1b23d6384a01b40d905882440f007102b8120032005,11,0x581128290007e09e012680f102c20a101698024⟩,
⟨22,0x37afac71258364162057,20,0x6020c9c00b0027003e0df81698024006c001814382bd001a032015d8294001206441280002⟩,
⟨22,0x1ac71258364162057,15,0x2d418281870612005807b82d30048095401b0006050e0b640048002⟩,
⟨2,0x1258364162057,31,0x2e405f00f40498089414802d2056c0058001000d01900af415d82d9050e025814a0009000c00d812a824d01e203dc0b0828405a600900c88250⟩,
⟨6,0x1ac711804001b40d806b0350170078,3,0x7e8062823a⟩,
⟨9,0x1b2307903a41920a9,3,0x20410b021c⟩,
⟨22,0x19d112582c4120057,18,0x95024d01ee058415702d100b8093c0c8825006720a10169802405700ad816902f2⟩,
⟨22,0x19d112582c4120057,10,0xb005c02c20a10169802404a00ad816902f2⟩,
⟨31,0x19d112582c40e2057,22,0x95028b049c0b6806400ef0540093402e01610322094019c828405a6009015c02b605a40bc800b0259⟩,
⟨31,0x19d112582c40e2057,17,0x1f049a03c407b805c03220940001033905080b4c01202b605a40bc81230016⟩,
⟨39,0xce8892c162057,18,0x95024e02300b6806400ef0540017014202d30048064412802b605a40bc800b001f⟩,
⟨2,0xce8892c162057,16,0x4e007c1230016056c0b48179024d01e203dc02e028405a600901280002⟩,
⟨22,0x34dda40ce802c4122028,3,0x24c0998246⟩,
⟨31,0x12583c0162057,10,0x150004c057a003406402bb052800080c88250⟩,
⟨39,0x12582c40ae029,11,0xa8002602bd001a032015d829400040644128001f⟩,
⟨2,0x92c162057,23,0x29c14280a4004e096400f82bd049a03c40b0829305b2025814202d30048003406402bb052800080c88250⟩,
⟨31,0x364607203501a4092029,3,0x20c09b8131⟩,
⟨39,0x36f9b4ed9083c00d2029,2,0x97023c⟩,
⟨54,0x36f80f003501a4092029,5,0x28c007c04dc098813a⟩,
⟨62,0x12582c40ae029,1,0x2⟩,
⟨63,0x1b2307801e40d2029,2,0x140139⟩,
⟨64,0x11804001f20da06c03581a80b8,3,0x830062823a⟩,
⟨2,0x92c162057,11,0x801f024d049e064412800f101ee0a101698024⟩,
⟨62,0x4600ae0290100064014005,2,0x24804c⟩,
⟨67,0xcdd65dc49603b,5,0x33500d001981278250⟩,
⟨73,0x369db2110285e029007903a01a80b005702480e0010005,3,0x4100b5811a⟩,
⟨82,0xcdd092c176018,5,0x17f033806781278250⟩,
⟨73,0x3755ba9d9084a41f80f807901a80b005702480e0010005,14,0x24815602de02d0155808d011c02281bf020d007a0a900788210⟩,
⟨85,0x69bb3a212805401a0092018,1,0xef⟩,
⟨93,0x3e01e00c805401a40ae048,9,0xa2056c0bd414802b4045c03c41698024⟩,
⟨35,0xd6383e01e40f003901a80d2049,3,0x8c01800ad⟩,
⟨48,0x7c03c81e00a803901a80d2049,7,0x8c409d803605ea0b4815b0023⟩,
⟨48,0xdbe03e01e40f006402a00d2057,10,0x9d02cc05de02cc018005d01e20a101698024⟩,
⟨54,0x11804001f20f407903601920b8,3,0x898059023a⟩,
⟨93,0xdd5e74449610006a82a00ae048,12,0x2540c2c179025000b80a1016980240004076c0ee0309⟩,
⟨93,0x6eac49610006a82a00ae048,22,0x150000d01900af415d82d9012c0a5002e8031049e064412800f101ee0b4c012000203b60df01bf0309⟩,
⟨102,0xdd5892c2020d506482a0120057,4,0x280a101698024⟩,
⟨62,0x6eac4960d505402400ae048,16,0x57a00f80bb029405ea0458179022e00cc00c412782d300480df0184805d⟩,
⟨102,0x6eaf3a224b06a82a00ae048,17,0x12a06160bc8127819104a00b4402e028405a6009000101db03b80174123003e⟩,
⟨4,0x33a024b07403601aa0d006482c0140091,8,0x5400320002019104a0091815d8294⟩,
⟨62,0x375624b06a82a00ae048,21,0x2a0001a032015e82bb05280198123003e04c201740c8825001e00a1016980240004076c1c30309⟩,
⟨93,0xdd5892c2000f906a82a00ae029,25,0xb8058c0b6016c80960528005006e812a001e00c4127828405a60090001026703b803c41be037e07040c2401f0222⟩,
⟨27,0xd9183c00d405802b8124022005,2,0xd8028⟩,
⟨93,0x6eac49610007c8354150057,17,0xa806160174018824f0322094014202d3004800080ed81dc06f80e08184803e⟩,
⟨20,0x1bab12584001aa0a8048015c052019,22,0xa019104a0017014202d3004800080ed837e0712094802e80be04940418083803e06f80c24018824f⟩,
⟨20,0xdd5892c2000d5054015c052019,29,0xb8058c0b6018a00dd0254005008300be020e03dc14202d30048000813381dc01e20df01bf038906120948044805d001e00f8018824f⟩,
⟨20,0x6eac49610006a82a00ae029,23,0x3bc19f02bd0028003c1280031049e017014202d3004800080ed826703b803c41bf038207120c2401f005d⟩,
⟨20,0x375624b0800354150057,19,0x2a0185801401120174018824f03220940078828405a6009000101dc06f80e08184803e⟩,
⟨93,0xdd5e7444960f906a82a00ae029,16,0x2540bc80c8825000b80a10169802406f80c241308014001e00f8018824f⟩,
⟨93,0x6eac4960f906a82a00ae029,31,0xa8000680be020e032015e82bb05b2025814a005d0322094014202d3004800080ed826703b803c41be037e07160c241308014001e00f8018824f⟩,
⟨5,0x6eaf3a224b06a82a00ae029,17,0x12a000a0ce41790031049e0644128005c05080b4c012037c061200f800a005d⟩,
⟨5,0x375624b06a82a00ae029,24,0x540003408300be020e032015e82bb05b2025814a000500ba003c018824f032209400ee037c061200f81308014⟩,
⟨5,0x1bab1258354150057,16,0x1500c2c0028261002800f8018824f01e20a10169802403b80df01c30309⟩,
⟨5,0x1bab1258354150057,17,0x507120e041be837c061200c4127819104a003c014202d3004800080ed81dc⟩,
⟨15,0x24b07c835415005702400a4032005,21,0x19007a0b640fc829005e40ad016902b6060208d8018824f0004061c152000501e2077012d8222⟩]
set_option maxRecDepth 65536 in
private def s14_4 : ReplayFast.Store4 := (Q7RupNew.run 5 s13_4 program14).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
private theorem ok14 : (Q7RupNew.run 5 s13_4 program14).1 = true := by rfl
private def program15 : List Q7RupNew.Step := [
⟨15,0x24b07c835415005702400a4032005,11,0x3c018824f0322094000102a4000a03c40ee0079⟩,
⟨20,0x24b08003e41aa0a802b80a4032005,17,0x304060208d800101db030e0a9000280f103b801e405f00f40062093c083800f⟩,
⟨20,0x24b08003e41aa0a802b80a4032005,16,0x28094007880f001d800080ed8079017c03d0018824f0098096c083800f⟩,
⟨62,0x6ea849610107c83c815005702480a4032005,17,0x26e007a0b6404b029005e40b4815b00c1060208d80c382a401e202f812d8107⟩,
⟨15,0x12583e41aa0a802b80a4032005,13,0x3e0028041c00780f101e007700028079017c03d0018824f⟩,
⟨20,0x24b080035415005702400a4032005,13,0x304060208d8018824f0004061c152000501e20770044800f⟩,
⟨20,0x24b080035415005702400a4032005,4,0x280008044800f⟩,
⟨62,0x24b08003c01aa0a802b80a4032005,33,0x26e00920238045803d05b2025802d029005e40b4815b023c01820c0411b018700f202f807a0031049e013004481070060094800a000f0548001407881dc⟩,
⟨48,0x24b08003c01aa0a802b80a4032005,19,0xf801802a401e207701718187000a03c00ed80be01e800c4127804c001e09480838014⟩,
⟨62,0x12584001aa0a802b80a4032005,22,0x1820301046c094007800f70004076c0c382a4000a03c40ee0079017c03d0018824f001e041c00a0030⟩,
⟨20,0x12584001aa0a802b80a4032005,20,0x7c0964018010704a4005012800f101e003dc00101db000a01e405f00f40062093c026000f⟩,
⟨48,0x125835415005702400a4032005,26,0x13702d9012c0a5017902b405a40ad810800c1060208d80010267030e0a9000280f103b802f807a0031049e02240078014⟩,
⟨48,0x125835415005702400a4032005,15,0xc0018824f01e000080ed82a4000a03c40ee00be0112003c1308014⟩,
⟨62,0x92c1aa0a802b80a4032005,32,0x4dc083401e82d9012c0a40179008705a404ec15b021001820c0411b0267030e0a9000280f103b801e405f00f40062093c026000f04c200500838030⟩,
⟨15,0x92c1aa0a802b80a4032005,19,0xf808382520060098400a000f009803d005f0031049e03c0152000501e207700050079⟩,
⟨15,0x4960d5054015c052005,21,0x12a06720bc814a033e057a003c03c82500062093c078005c05080b4c01201870548001407881dc⟩,
⟨13,0x24b06a82a00ae029,27,0xc10077814e017000340170116001e00c4127819104a00ab8168805c05080b4c0120002054803c40ee02e3030e001407801db⟩,
⟨13,0x24b06a82a00ae029,14,0x68031049e0644128028405a600900ed81870548001407881dc⟩,
⟨5,0x1258354150057,16,0x1500c2c00682e30548061c002824f01e203c014202d3004800080ed81dc⟩,
⟨13,0x6bd04960f9078035412005902b8084032005,26,0x9502f2002e015c09081760494093c0c8825001ee017014202d3004800080ed81dc009808880e4800504aa04000810107⟩,
⟨15,0x6c8c23010007c83d01e40da05802a411405902b8080032014,10,0x81950308037803e02d30048072412a8107⟩,
⟨15,0x24b08c04001f20f4079036815205902b8080032014,18,0x15282d9012c049001b021f05e40ad016902b60602003c0c882500004072412a8107⟩,
⟨20,0x6c8f3a224b08c03e41e00d506482a412005902b8080032005,30,0x95033905e409d8127825000b80a1016980240004099c07881c904aa0400080810204c2003c111004c03b601f00ee002807080e2c1848187⟩,
⟨20,0xd91892c2300f9078035419209002c815c032005,32,0x540016005e00000190015015d8294002800c4127819104a00a10169802400040954007800d033a03c0111004c03b601f000281dc00500dec1848187⟩,
⟨20,0x6c8c49611807c83c01aa09002c815c032005,27,0x9b802a02bb05b2025814a02f2045c00501bd83090050061c018824f05a60090083800f001a06740780222009800140ee01db⟩,
⟨13,0x49611807c83c01aa09002c815c032005,20,0x6080c0400a000f001a00c4127819104a000080ee019d01e0076c02602220392001412a8107⟩,
⟨20,0xd9184001f20f407903681b00ba05802a4114088,7,0x40ca823801bc08980e4807c⟩,
⟨23,0x1babd64674438010107c83a01b00c905802a412208a03b01c40bc021,11,0x4a817901c907160c2412500e405080b4c0c50261⟩,
⟨4,0x1b2312583e41b00d506482440ec07102f015c08c021,33,0x2a004d803200f481ea04a80aec0020294002e098400a00e40494093c14202d30048076c111007c07080e2c1848187031403a40ee019104a007240010005⟩,
⟨4,0xd91892c2300f9078035419209102c815c032014,31,0x2e016c809601ba04a8130800f00080644128028405a6009000101db049808880e4825502000404081010700f800140ee002807080e2c1848187⟩,
⟨4,0x6c8c49611807c83c01aa09102c815c032014,28,0x2c60a4017902b4045c00101c58309005001f00c3819104a003dc16980240004076c13381dc01e208880e4800504aa04000810107⟩,
⟨4,0x24b08c03e41e00d502c815c032005,15,0xc101808004001a041c12a819104a000080ed81dc009808880e48005⟩,
⟨13,0x10007c83d01e40d806482c015208a,5,0x1032a00d80e4821f⟩,
⟨13,0x6c8849611807c83c01aa0c9048015c032005,14,0x182030103b60724002021f001a07e4111000503b800080c88250⟩,
⟨13,0x49611807c83c01aa0c9048015c032005,22,0x5c017605280374095037b061200a00c3800d043e07e4018824f05080b4c012000203b600140260004⟩,
⟨15,0x364424b08c03e41e00d5048015c032005,11,0xc101808031049e00080ee0005046c0130002000d⟩,
⟨13,0x24b08c03e41e00d5048015c032005,17,0x1b045c000013702bb05b00b6404b029401ba04a8007800d05080b4c0120004⟩,
⟨15,0x364424b08c03e41aa0a9048815c032005,6,0x182030104a000080ee01c9⟩,
⟨4,0x12584601f20f006a815c032005,29,0xb805b00b6404b00dd02540e08184802800f8061c007800d000800c4127819104a003c414202d3004800080ed81dc001401300e48005⟩,
⟨13,0xd91092c2300f906a815c032005,15,0xc101808031049e0644128000203b607700260222039208780020005⟩,
⟨15,0x12584601f20d5048015c032005,28,0x1700b600bb02d9012c0a5006e812a0062093c0c8825005080b4c012000204ce0770078804c0444072410f0004000a0c240c3800d⟩]
set_option maxRecDepth 65536 in
private def s15_4 : ReplayFast.Store4 := (Q7RupNew.run 5 s14_4 program15).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
private theorem ok15 : (Q7RupNew.run 5 s14_4 program15).1 = true := by rfl
private def program16 : List Q7RupNew.Step := [
⟨4,0x92c2300f906a815c032005,26,0x5c02d9012c0374095000f07040c240c3800d043c00100e482220062093c0c8825005080b4c012000203b60770002804c⟩,
⟨4,0x49611806a815c032005,20,0x1700b6404b00dd02540010018824f0322094014202d3004800080ee0005033a03c00ed804c⟩,
⟨4,0x49611806a815c032005,1,0x4⟩,
⟨4,0x24b08c03540ae005,18,0x7782bd000806740c8825001e00b4402e028405a6009000101db04ce07700788005⟩,
⟨4,0x24b08c03540ae005,15,0x10127825001e00b4402e028405a6009000101db04ce07700788005⟩,
⟨13,0x19d112583e41e00e806a82400ae005,20,0x6020ad8169033905e4093c0c8825005a2017014202d3004800080ee0005030e0c241be0004⟩,
⟨13,0x12583e41e00e806a82400ae005,39,0xa8000000c8057a0aec0bb0294001a01b4018824f03220940078828405a6009000101dc01c6017c03880e200c00548023006202260184171818706120df000200f003b608880e48005⟩,
⟨15,0x92c1f20f007403540ae005,22,0x1820301046c00c4127819104a003c4078000203b8017c03180da00c4061c184837c00080724002800d⟩,
⟨13,0x92c1f20f007403540ae005,18,0x78246001a00c4127819104a000080ed800a05480c241be000401e207700e48005⟩,
⟨13,0x4960f907803540ae005,15,0x1d410d821f0104003412d8031049e0014152030906f8001007881dc⟩,
⟨10,0x33a224b07803540ae005,30,0x18082b8056c00f4169033905e4093c12800f005a2017014202d300480008002800a02e0018c0898061030e0a90184837c000803c40ee000d⟩,
⟨10,0x24b07803540ae005,32,0x540032015e82bb05b2025814a000a001a00c4127819104a003c000101db000a0180035805f01b401880b8006302260184152030906f8001007881dc⟩,
⟨13,0x24b07c83540ae005,22,0x18200c101f808d815200f103b800281480288000a0b6415e829405e40b4815b0301030e0c241be0004⟩,
⟨10,0x12583540ae005,22,0xc80c002100044108000d057a0b6414a02f205a40ad80608301046c05c0031818706120df0002000a⟩,
⟨13,0x36460f803901c40d4069,2,0x488278⟩,
⟨15,0xcdd092c076018,3,0xcf8128024f⟩,
⟨17,0x6f5c0d0030014808003200a,11,0x17801100af005c0218042801506fc0df007a00be⟩,
⟨5,0x6c8b5e9ac712582a00b4054,3,0xacc002831a⟩,
⟨20,0x19a404800a4012005,4,0xafc015002c⟩,
⟨23,0xa401a00aa050024811003200a,3,0x34c08501ed⟩,
⟨25,0x37ae05d02c011003a01b00c8050010005,6,0xe802100de01b8018837c⟩,
⟨7,0x11804001f20f207403601ae0b8,5,0x390464001c004023a⟩,
⟨8,0x6b240b4054,2,0xc30024⟩,
⟨27,0x69b41f00c803c81680b2019,6,0x11702d30218056815b02d2⟩,
⟨33,0x1ac703c81680b2019,3,0x7d4084010b⟩,
⟨34,0x34dc06b,18,0x6e811905b0026008b813e027e05000a202f801660ad81690290049e06441280262⟩,
⟨42,0x33a006b,18,0x15000f6058e03200c301ab0576064814382d905280644128026200480b4c1420022⟩,
⟨25,0x6f5c0aa04900e806c032005,12,0xd8007402c80b0015803ec00c810a005a032c1be004d⟩,
⟨34,0x6b,25,0x16e00540e201848332030e0c80169828400440644128024f04c4025c0490095022a045c05b82d102e80ad81690290⟩,
⟨42,0x6f5c0e805c02c0154092005,3,0x3ec065804f⟩,
⟨44,0x6f5c0f205c02c0154092005,2,0x150159⟩,
⟨10,0x6c8b5e9ac712581680a8005,3,0x28159831a⟩,
⟨44,0x6f5f5920f802e0168092005,5,0x2c04f001400040320⟩,
⟨45,0x3593ac70bc03e01000790340168070019,4,0x7805640ad0008⟩,
⟨48,0x35e9ac712584601ac005,3,0x101628094⟩,
⟨34,0x6b,7,0x880598144052002540490097⟩,
⟨54,0x34d8019,11,0x2e40c9009605b20c50131800b022c0aec14a02f2⟩,
⟨57,0xd916b1f4dc24b08c03580b4018,2,0x77805c⟩,
⟨13,0xd6483e01e0069,5,0xd00500b0c1900022⟩,
⟨26,0x69b825006801c00c0052026,6,0x7780f4003402180440161⟩,
⟨36,0x6bdb5920d6,2,0x1202c7⟩,
⟨62,0x1ac703c81680b2049,1,0x41⟩,
⟨65,0x34dc24b04801c40b6031,2,0xc90242⟩,
⟨21,0x25006801800a4032005,2,0x58015⟩,
⟨27,0x34da0c803c81680b2019,2,0x12d801b⟩,
⟨70,0x6f5c0e8071034019409a005,2,0x3d80cd⟩,
⟨73,0x4600b002900c8058014005,2,0x5f0112⟩,
⟨7,0x8c02000f907403601ae0b8,2,0xf60007⟩,
⟨84,0x34dc0a904801c4062018,2,0x13100fa⟩,
⟨45,0x1ac9d6385e01000790340168070019,2,0x12d802d⟩,
⟨87,0x69bb3a21c00d406681d00da06482e8152091,1,0x12a⟩,
⟨88,0xcd26524120010,2,0x157013d⟩,
⟨90,0x194904e0240038010,2,0x15f013d⟩,
⟨73,0x230058014806402c005,2,0x58049⟩,
⟨45,0xd64eb1c2f008003c81a00b4019,2,0x60002d⟩,
⟨93,0x16208b,9,0x26304a0064410682b8056c0b480b18022⟩,
⟨58,0x36fdb51,2,0x1d0022⟩,
⟨61,0x36f9b4f,2,0x1e8022⟩,
⟨94,0x10281c80cc064,2,0x7f8022⟩,
⟨86,0x1b2107c03c00f0070,2,0x2b0022⟩,
⟨96,0x1ac707801e40d2029,2,0x3b0022⟩,
⟨97,0xd9181c80cc064,2,0x418022⟩,
⟨98,0x69bc0cc064,2,0x1468022⟩,
⟨102,0x69bc0e20580280124088008,2,0x6b8022⟩,
⟨104,0xd6383cc0cc064,2,0x4f8022⟩,
⟨107,0x69bc49612803c8124060029,2,0x3d0022⟩,
⟨108,0xd91eb2410007903401680b0038,2,0x500022⟩,
⟨109,0x6b240cc064,2,0x508022⟩,
⟨110,0xd3781c40d2049,2,0x480022⟩,
⟨111,0x1baad6383e00e2069,2,0x548022⟩,
⟨113,0x1a6d07c01c40d2049,2,0x588022⟩,
⟨28,0xd3783200f2069,2,0xe0022⟩,
⟨115,0xdbee7441f0078,2,0x398022⟩,
⟨117,0x358e0f807801c80d2029,2,0x510022⟩,
⟨118,0x1a6f0a401a00b40580280124010005,2,0x700022⟩,
⟨122,0x1b2303c81c80e2069,2,0x488022⟩,
⟨128,0x1b2303c81c80d2029,2,0x828022⟩,
⟨129,0x1b2303c81c80d2049,2,0x550022⟩,
⟨31,0x1b2303901a4092029,2,0xf8022⟩,
⟨34,0x6b1c1f00f207801c80d2049,2,0x118022⟩,
⟨35,0x20503c81c80d2049,3,0x17809a812f⟩,
⟨94,0x1baad6383e01e0069,2,0x378305⟩,
⟨78,0xdeb819409202400e8044010005,4,0x3a0330019804e⟩,
⟨16,0x8b,6,0x131025000ba02ac0080191⟩,
⟨90,0x329224b04f0270120010,4,0xee019402c005a⟩,
⟨93,0x2f007903981a00b0038,3,0x5ac0aa0153⟩,
⟨63,0x6c8c1e007901800a4032005,5,0x3f002a0df81848187⟩,
⟨22,0x1a6ece802c4122028,5,0x29305b2025800b0262⟩,
⟨98,0xd3783e00c80550248110070008,17,0x12902d603541c4838202b20c240408278030e014019002d300c40a1007700ed⟩,
⟨101,0x6bdf3a024b,3,0x6ac0c90287⟩,
⟨102,0xd3781c40b00550280124010007,12,0xda034406500d400cc0e08184818706400b4c142006e⟩,
⟨102,0x69bc0e205a028012403200a,13,0x2e00cc01d808501ed00dc0e081848187064000201698284⟩,
⟨109,0x6d3b645ac70a401a00b40580280124014008,10,0x65031a062e0340068802e042e035006982b8⟩,
⟨110,0x3645ac703c81680b2019,3,0xc680858108⟩,
⟨70,0x6f5c0e2068032815409a005,2,0x23015c⟩,
⟨5,0x6c8b58e24b06d02a00b4054,2,0x282e3⟩,
⟨47,0x3640090,8,0x5280bc815d82d200000ad801782b8⟩,
⟨111,0x99c2fc08003f81e80dc05e,3,0x2d80bc8177⟩,
⟨6,0x6b1c2000f907403681b00b8,9,0x60444001c113025b000208dc08f0010⟩,
⟨7,0x69bc19007903601940aa024,10,0x8f80ca003808bc0ae0309030e0c801698284⟩,
⟨119,0x19ba12583c41620a9,3,0xd00e101bf⟩,
⟨113,0x34da0f807801e00d2049,5,0x5600e20ae015b02d2⟩,
⟨35,0x1a6d08c83200f2069,11,0x8b8169802306400cb80c3830900be0df015b02d2⟩,
⟨95,0xd3765dc4960bb,3,0x2700d801b3⟩,
⟨129,0x1fa07f03f01f609b,3,0x7180fa01cf⟩,
⟨130,0x33760f9,2,0x17d805c⟩,
⟨24,0x46010007c83a41b00a9,6,0x2001ec03dc077000c01c9⟩,
⟨64,0x358e24b06d01680a8005,8,0x1ee00c00fa819d06f80c240c38301⟩,
⟨131,0x364607203401540a004900c8028010007,9,0x6101a2032806a001707040c240c3810a⟩,
⟨43,0x69bb3a397712584400e205001d0080032011,5,0xa500560048018824f⟩,
⟨64,0x6b1f37597712583680b004901c0064010005,11,0xcd400c807e00800df018481870602093c128009e⟩,
⟨134,0x1948,2,0x1500010⟩,
⟨135,0x22d,2,0x730010⟩,
⟨136,0x21d,2,0x8f0010⟩,
⟨137,0x221,2,0x6d8010⟩,
⟨138,0x229,2,0x928010⟩,
⟨139,0x225,2,0x940010⟩,
⟨1,0x231,2,0x8010⟩,
⟨12,0x8c016007002000f8064014008,2,0x60010⟩,
⟨16,0x2300580148080032005,2,0x98010⟩,
⟨19,0xd6483e41b40d9,1,0x1b8⟩,
⟨68,0x1b7dd916b1c1f0078,2,0x2201ef⟩,
⟨37,0x369db22d6385200e206802d0160092011,7,0x1b401280ea02c20a101698320⟩,
⟨30,0x19d107c03c00d2049,3,0x1c400f02f2⟩,
⟨109,0x4600ec07203701b40d4066832011804c,5,0xdc032807a00f281dd⟩,
⟨113,0x19d107883a4192078,7,0x1cc04c821d05700ad816902f2⟩,
⟨56,0x33a20f807801e00d2029,6,0x2b003805700ad816902f2⟩,
⟨115,0x3645ac707c03c00d2029,2,0x3a80f9⟩]
set_option maxRecDepth 65536 in
private def s16_4 : ReplayFast.Store4 := (Q7RupNew.run 5 s15_4 program16).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
private theorem ok16 : (Q7RupNew.run 5 s15_4 program16).1 = true := by rfl
private def program17 : List Q7RupNew.Step := [
⟨56,0x19d107c03c00d2029,5,0x6000700ad816902f2⟩,
⟨96,0x19d106402a00f2069,3,0x7004d825b⟩,
⟨7,0xd37892c1900790340168032005,35,0x40c06f8172003a09ac003807b01a4018805d0162019608b003b002d0058002012d82b605a00e081c4804c03da002c19580c0021808bc1be0309030e0c801698284⟩,
⟨44,0x364608003c81a00b0037,10,0x30815802be00f00b5005d017a0e241848187⟩,
⟨13,0x34db9d107c03c0190069,4,0x45c0b4c00f000d⟩,
⟨30,0xd6382000f207203401680b0038,11,0x57803081f502b0056401e016a07120c240c38301⟩,
⟨53,0xa603300b804d0250124022005,4,0x1c200d407400c9⟩,
⟨29,0x6f5c0aa0490120030010005,3,0x74065804f⟩,
⟨60,0x359397712581e40b2049,8,0x14c01a402400500218096c1278250⟩,
⟨72,0x34dc0c803c81a00b0049,10,0x9502940576017c168804300b803200430262⟩,
⟨72,0x1a6e06401e40d0058,13,0x1b8053c0c80169822e0090058c168809e00b803200430262⟩,
⟨62,0xd3703200f2068,13,0x1b805a608b801f0048013c01700640086056c0b480b18262⟩,
⟨72,0x1a6f07882c40f2049,16,0x11e01ac03b824d05280aec064008604c40df8184818706400b4c14200d8⟩,
⟨7,0xf106401e40d0058,71,0x6e0101024804a809a0029824704940a5419a808302c4096802d805904c201c8017002402b203d8116004d005a07b400380c0053806ac00402bf008603c804f02d1009007c006c01ca045409100438201040602200d28089056c0b480b1827605280aec064008604a000c41278262063608bc14f037c07120c240c3832005a60a1001f0259⟩,
⟨36,0x6b240fe07903401680b0038,9,0x16202d601b01c48309030e0c800ac8008⟩,
⟨7,0xf106401e40d0058,12,0xe09641278262045e0df8184818706400b4c142003e⟩,
⟨36,0xd37e6e849607903881a00b0049,32,0x20602e8135805b02f6009007380e50458013401681ed0180019800402bf013c0b440640086056c0b480b18031049e0df01c48309030e0c801698284⟩,
⟨45,0x2000c805801e40d0058,24,0x1b0009012d808b019002180ec8087034602281280031049e098811783860612061c014000706400b4c142003e⟩,
⟨44,0x10106401e40d0058,23,0x360012025e02d400b013080c8010c00c41278262045e0e081c303890612061c014000706400b4c142003e⟩,
⟨7,0x6401e40d0058,21,0xd8049a0090016802c0050001c064008604a000c41278262045e0df8184818706400b4c142003e⟩,
⟨7,0x3200f2068,10,0x1e000705a608bc142003e04c4096c0640086⟩,
⟨36,0x6401e40b0049,28,0x21207b4077821a007a046804581ae03b2021c15c02b605a4095c030000d05280aec064008604b6008c0b1816105a2017000e0007⟩,
⟨8,0x12583200f2058,25,0x12a009a002004f007700be095c030000d05280aec064008604b60038011805c05a608b80120163018003bc00e0007⟩,
⟨8,0x3200f2058,27,0x98c00400ef030e0c80169822e004800040d7008704ae0180006829405760320043025b001c008c0b1816105a2017000e0007⟩,
⟨14,0x92c190079,13,0xef00360278064008600b80070169822e01b200200038163⟩,
⟨7,0x190079,19,0x98c00702d3045c036400402d100b80034030001c04ae001c14a02bb0190058c043025b⟩,
⟨8,0xd6381e40d2029,3,0x2000de0301⟩,
⟨13,0x34dd9d107982a00f2069,7,0x1a015b013602600b4818582f2⟩,
⟨14,0xd6383c00f2069,4,0xf400a00de0301⟩,
⟨27,0x1b22d37092c150079,10,0x13002d4056c0b480b180f2013c0320043005c⟩,
⟨5,0x1b22d37092c150079,29,0x1b009a0564002806e01f207bc12d800705a2000407900c001e803bc0b080a8013c010c02e02940576032004300c105700ad81690163⟩,
⟨26,0x6c8f4dc0f005401e40d003a,21,0x31800fa01e0017001a010a00fc03f8028018003d0077816101500a5015d80c8010c0df81848187⟩,
⟨17,0xdebe9bb29209003400e8052019,10,0x51801100b004840b082d100b80a5015d80c8⟩,
⟨17,0x1a6e12582a00f2068,18,0x9501180022006807a00ef02c202a002f804300b80a5015d80c8010c0c240c38005⟩,
⟨8,0xd37092c150079,23,0x2000382b605a4058c0d5809e01e4017012b803804b6003414a02bb0190021807701550100004400280a8⟩,
⟨5,0xd37092c150079,15,0x201be0309030e001407a00c0019002a0077808600b805841278250⟩,
⟨8,0xd3702c4152091,3,0x4a800b024c⟩,
⟨13,0x34dc24b05882400f2068,24,0x25401dc126825b049e0014060005f013c010c15b02d202c60a5015d80c80242004802c008605a201700778161⟩,
⟨17,0x3645a6e12582400f2068,24,0x608096c00380050180017c04f004305280aec06400c105700ad816901630242004802c008605a201700778161⟩,
⟨12,0x1a6ecbb892c23005801c0080032008,8,0x960cd402c800c00b805841278250⟩,
⟨13,0x1a6e12582400f2068,30,0x10800c07020df018481870022003400900580242001c0b082d1049e00141150087018003bc04f004300b80ad8169016305280aec0640086⟩,
⟨9,0xd37092c0f2068,32,0xae061c004801e0042078c1820253000e093c07901ae03b2021c0d1808a018003bc04f004300b80ad81690163049c003414a02bb00be03200430005⟩,
⟨9,0xd37092c0f2068,28,0x1209380c5000d04ec0a4c14a0043013c017c15d81a3032e08a80d700c801de03c805c008b011402200438086000e01701278005⟩,
⟨9,0xd37092c0f2068,5,0x902c20b4402e0005⟩,
⟨13,0x1a6e12582000f2018,8,0x1de0af402e024f04a0001412b8009⟩,
⟨17,0x69b84960f004001e4040011,37,0x2100dc05980b2800c00240584128024c000a0300006808b01e4076404381a30114017c04f004300b80a5015d80c8010c0dec1be038107160c2402f025b00120ad81690163⟩]
set_option maxRecDepth 65536 in
private def s17_4 : ReplayFast.Store4 := (Q7RupNew.run 5 s16_4 program17).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
private theorem ok17 : (Q7RupNew.run 5 s16_4 program17).1 = true := by rfl
private def program18 : List Q7RupNew.Step := [
⟨3,0x34dc24b07802000f2020,40,0xae09380c500580022001c0b082d1049e09400028257018000040d701d9010e068c045005f05280aec00181ab013c032004300f200b800341be038107120c2402f025b00120ad81690163⟩,
⟨3,0x1a6e12583c0100079,20,0x1c04840018009001a021c04580b801e401700d1808a00be0ad8169016305280aec0640086⟩,
⟨14,0x34dc24b04001e4040011,24,0x254031c031800c0042001c00282570012030004f004300b80ad8169016305280aec0640086000600480068161⟩,
⟨14,0x34dc24b04001e4040011,26,0x7001202c20940060000d011602e007901d9010e068c045009e00860ad8169016305280aec064008600ee000c002805c⟩,
⟨3,0x1a6e12582000f2020,28,0xae062802c000e000e0b4412802570012030000680f2035c076404381970110068c045005f05280aec064008600ee000c002805c⟩,
⟨3,0xd37092c100079,20,0xae0484001829400be0aec0d181d9035c0320079008a010e0218006800700b8001412b8009⟩,
⟨13,0x1a6ece8092c0f2020,15,0x21806402bd05760a1c16c81920528001c002825704c2059c0018009⟩,
⟨14,0x1a6ece8892c162079,1,0x12a⟩,
⟨13,0xd37092c0f2020,11,0x4a8006816105a20170002826102d0059c0018009⟩,
⟨13,0xd37092c0f2020,15,0x3412d8252000e0584168805c000a095c0b4016702c804f00018009⟩,
⟨13,0xd37092c0f2020,13,0xd04b6001c168805c04a0001412b826102d0059c0018009⟩,
⟨14,0x1a6e12582c4120079,4,0x1c05d802e000d⟩,
⟨8,0xd37092c162079,5,0x8001c0170002800d⟩,
⟨14,0x1a6e12584001d00c905802a4120021,3,0x218090805c⟩,
⟨3,0x69b8496079,22,0x14a00fd00be0aec0ec81ae019003bc043808603140038004024a001a0984001825700120014003805c⟩,
⟨3,0x34dc079,5,0x2620006017012d8007⟩,
⟨5,0x3482018,5,0x29c001e014813100d8⟩,
⟨8,0x79,7,0xbec0038320053c0b4c1420003⟩,
⟨9,0x34d81a807402e8152091,2,0xb1824c⟩,
⟨3,0x79,3,0x200018007⟩,
⟨7,0x1a6c,4,0x57a0a5001b02f2⟩,
⟨8,0x34dc12805401a0092018,3,0xa5015e8055⟩,
⟨13,0xdbe6c842500f001800a4032005,3,0x54013803d⟩,
⟨14,0x6b1c4960f8,2,0x228003⟩,
⟨15,0x6eab6420f8,2,0x1080003⟩,
⟨17,0xd9083e01e0070,2,0x2b0003⟩,
⟨22,0xce883e00cc064,2,0x1430003⟩,
⟨26,0x36460f8,2,0x13c0003⟩,
⟨27,0x69bc1b40d9,2,0xa58003⟩,
⟨28,0xdbeec8b58e0f8,2,0x220003⟩,
⟨3,0xce883c41d20c9,2,0x388003⟩,
⟨30,0x1a6ece882a0074031,1,0x12a⟩,
⟨33,0x92c17609f,3,0x678128024f⟩,
⟨11,0x34dd9a40540240012005,8,0x24000015e82bb05280c2c00a000b⟩,
⟨18,0x24a,1,0x262⟩,
⟨20,0x1a,2,0x1278012⟩,
⟨35,0x9a,2,0x1280012⟩,
⟨36,0xb,2,0x188014⟩,
⟨39,0x6c8758e0f807903c00e40580280124088008,5,0x38201a60c24011000f⟩,
⟨39,0x3643ac707c03c81e00580280124088008,3,0x3e4013801a⟩,
⟨6,0x6b1f37410007c83a01b00b8,3,0x180790012⟩,
⟨40,0x6b241b6020,10,0xdc032003b603e00f58084033e004800a0024⟩,
⟨40,0x1b6020,17,0xf200e80b4402e028405a600a0042019f03e80ad816902f2050e00480120023⟩,
⟨44,0x34dc0db,13,0xf200b802100d002b605a40bc8143824a0050008c0090014⟩,
⟨40,0xdb,16,0x5f60a10016024a0050076c0f581ee0108067c0d001f203e6008c0090014⟩,
⟨40,0xdb,5,0x2803e807b80090023⟩,
⟨44,0x7e03e012008003f81c40b6051,20,0x29a02b803780c4000004340870110013c0e2c184800f005e017014202d3064000680090014⟩,
⟨45,0xd37099c176090,21,0x340076017c02e009a036606c00e600210338073c15b02d205e40b6412f025f0050008c0090014⟩,
⟨49,0xcdd099c176090,11,0xd00d981b0053c006819002d3050800b40140012⟩,
⟨45,0x99c176090,25,0x82006206e800d0187053c0c801698284005a097c12f009a039807340e701cf056c0b4817902d9004800a00090023⟩,
⟨49,0xd9183e4176090,20,0x104090002e005a00680004043009a036606c0010819c056c0b4817902d90050004800a0023⟩,
⟨49,0x3e4176090,22,0x95005f00b80a1016981ef064000c401781b3036000840ce02b605a40bc816c80280024009000a0023⟩,
⟨33,0x176090,26,0x95005f00b80a101bd82d306120c80007801a006200bc0d981b0004206700e782b605a40bc816c802d002400900118014⟩,
⟨33,0x176090,9,0x21056c0b4817902d9036006cc0140012⟩,
⟨11,0x1a6ecd202a0120009,6,0x1300ef015000b80058024⟩,
⟨4,0x1b22d6384600ae005,7,0xacc171800401d803c00140012⟩,
⟨38,0xd916b1c1f20d9,2,0x1808028⟩,
⟨45,0x3647a6c07c81c80e2005,6,0x382f206fc0c240c38024⟩,
⟨47,0x34dc12808c02a00e206802c0124032005,7,0x3741630291061600540210012⟩,
⟨8,0x1a6e09404601500710340160092005,2,0x178008⟩,
⟨47,0x358e0f906c83240b4005,9,0x30033a07e01be0309030e00980090028⟩,
⟨48,0x6c8c1f20d90540240030008,10,0x77805c00360b4c009837e0612061c0140012⟩,
⟨48,0x6c8c1f20d90540240030008,6,0x18037e0612061c0140012⟩,
⟨49,0x36460f906c8240112018,15,0x3bc0e4803003300b4402e001b05a6004c1bd8309030e00840140012⟩,
⟨52,0x36460f906c82a4120018,17,0xef05a2017000d82d300260dec1be03810612061c0108031049807240090028⟩,
⟨49,0x36460f906c82a4120018,10,0x1a01c904980dec1848187006200a00090024⟩,
⟨11,0x1b2307c8364120018,9,0xb006000c4168805c00360b4c0098028⟩,
⟨48,0x1b23d4d03e41b20a8,9,0x7022c0bc8169037e0612061c0140012⟩,
⟨48,0x1b2307c8364150018,12,0x1de0ad8018005c00360b4c009837e0612061c0140012⟩,
⟨49,0x1b23d6383e41b2018,15,0x3bc029005c00360b4c009837c0612061c005824c039200c00090028⟩,
⟨11,0xd9183e41b2018,18,0xb1811605e40b4815b0031049800c0123000b04aa0e041c10309030e00480140023⟩,
⟨11,0xd9183e41b2018,3,0x2c00d8028⟩,
⟨11,0x3e41b2018,10,0x15e819205280bc816902b6004c002c0090028⟩,
⟨38,0x6c881f20d9,10,0x1b011605e40b4815b002604aa002c0140012⟩,
⟨48,0x6c8f4d80f902c00a4032005,20,0x2c60bc81bf024c009801e403f00be01e80928008024700920df01848187005000500090024⟩,
⟨47,0x1ac707c8364192005,9,0x2c401e003b40c9802f03f007e40090028⟩,
⟨8,0x7c8364052005,37,0x86002a002001d00c8003e099c02001bc0376017000d837e0704093007a00be009801e4125001006f80c240c3822e005e0ad816902d3002600c0013000b04aa00a00120012⟩,
⟨8,0x1af607c8364052005,4,0x1000a00090024⟩]
set_option maxRecDepth 65536 in
private def s18_4 : ReplayFast.Store4 := (Q7RupNew.run 5 s17_4 program18).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
private theorem ok18 : (Q7RupNew.run 5 s17_4 program18).1 = true := by rfl
private def program19 : List Q7RupNew.Step := [
⟨8,0x7c8364052005,23,0x4a80d58065001008b801782b605a400c012a801b05a6004c005837e0612061c013024c0028008c0140012⟩,
⟨8,0x3e41b2029,35,0x424090824a0528003004f004300be0aec15b023d01900b48000808b010e021808b0008017c03d012a805c00360b4c009800b06f80c240c38026002400a00118024⟩,
⟨12,0x3e41b2004,18,0x6e82b605a402a005c011604aa006c169801300160df01848187004c00200090028⟩,
⟨16,0x1a9cd370460190058,2,0x6e80b8⟩,
⟨21,0x1f20d9,24,0x2007b4117002f056c0b48003825500b8006c169801306f80c240c3802600100130006000b002400a00118024⟩,
⟨8,0x1f20d9,16,0x2a0030004038b06f80c240c3802600160b4c0098255003600480120028⟩,
⟨11,0x364030005,17,0x301045c0c9c169832000340df8184800f05700ad81690007001000a00118012⟩,
⟨12,0x364152005,21,0x1006f80c2400782b8064e0ad8169000705a60c8000d000800360954026000b0050008c0090024⟩,
⟨16,0x67441b2005,22,0x95001b06fc0c2400782b803da08b819382b605a40b4c190001a0010001c005800c002800480140024⟩,
⟨7,0x1b2005,31,0x2ec00c807e00140b8c145819205b2004000601ed00160df0184822e001e0c9c15c02b605a4001c12a801b05a60c8000d0008002400500140024⟩,
⟨7,0xd9,18,0x1820088010e02180170116000e0b4c190001a00100b4402e001b04aa00480120028⟩,
⟨8,0x1a6e07c02a4032004,22,0x7001a000e00b805c019701100ae015b02d2022c0a5015d805f05a2027802e00c8010c00a00090024⟩,
⟨8,0xd3702a4032004,17,0xdd03920020003802e000202e015b02d2022c0a5015d80c8010c00480140024⟩,
⟨8,0x2a4032004,20,0x5f60c741420008000e00040e50239035c0754043827605280aec0640086004600480140014⟩,
⟨10,0xd91eb24152018,11,0x6e006400860472021c00d00070024008c00a0028⟩,
⟨11,0xd918404152004,14,0x6e801a000e02e0021805c05080b4c0050008019002180090023⟩,
⟨6,0x6c8c152004,15,0x60003000b00b80a10169800a039200680038001056c0b4808b0008⟩,
⟨6,0x152004,23,0xc1019000060010001c00080b8045408f404381a301140ae015b02d2022c0a5015d80c8010c008c0090028⟩,
⟨8,0x69b8030004,27,0x3bc02f805c000e00b805c01970334078404401990112068c04502b8056c0b4808b0294057603200430006004600900140012⟩,
⟨8,0x30004,23,0xbec18d82840010001c11c80870320066804401a301140ad8169011605280aec0640086000c00480140023⟩,
⟨10,0x34de004,12,0x5f60c6c14200070472021c14a02bb019002180030028⟩,
⟨11,0x62004,29,0x1e049a001c04581d9010e0ae015b02d2022c0a5015d805f05a2010c04f005c0190021807a00be015000280030008004600a00090024⟩,
⟨12,0x1f0004,32,0x1c0068003802e017007280d400870406022015c02b605a4045814a02bb0086027802e00c8010c03d005f00a800140018004000b004600480140024⟩,
⟨16,0x4,23,0x374003802e000202e015b02d2022c0a5015d80c8010c03d005f00a800140018004000b001800a00090024⟩,
⟨6,0x4,13,0x100018002c05f00f4015000280040006056c0b4808b0024⟩,
⟨8,0x6d3b58e0f80780320150069,9,0x22e05ea008803982db04460b4c19002f0⟩,
⟨8,0xd6386a01f00f006402e8122069,12,0x45c0024004002204ae0b4c19000f903de00f400e001a⟩,
⟨9,0x19bb,6,0x19002d300340a10041005c⟩,
⟨10,0xb603b,3,0x1a80118014⟩,
⟨11,0xbe05b,2,0x870014⟩,
⟨12,0xba05b,2,0x868014⟩,
⟨16,0xb601f,3,0x1a400a0023⟩,
⟨19,0xb601d,3,0x19c0118014⟩,
⟨21,0xb604b,2,0x878014⟩,
⟨24,0xf605b,2,0x880014⟩,
⟨27,0x33a00bb,2,0x16c8012⟩,
⟨30,0x6c8b5ea05a,2,0x1718028⟩,
⟨31,0x6c835e605a,2,0x1728028⟩,
⟨34,0xcdd65dc03c01c,3,0xcd40118014⟩,
⟨14,0x358e0f8,2,0x70012⟩,
⟨38,0xd916b1c1ac0d4,2,0x16a8028⟩,
⟨46,0x26607d01c40a2011,2,0x18f8012⟩,
⟨47,0x4600b003800f8064028008,2,0x390012⟩,
⟨48,0x66e8076018,3,0xcf80118014⟩,
⟨49,0x66e80b6018,2,0x250012⟩,
⟨52,0x33a005b,2,0xc90012⟩,
⟨54,0xa4032009,2,0x7a0024⟩,
⟨56,0x124032009,2,0xf68024⟩,
⟨59,0xcdd02ec03c01c,2,0x610012⟩,
⟨60,0x66eb2ee05b,2,0x4f0012⟩,
⟨62,0x1a6e04801c40b6031,2,0x208012⟩,
⟨50,0x1b22d6381740b2056,2,0x190014⟩,
⟨63,0xd37674438010005b82c014003a,2,0x758023⟩,
⟨64,0x4cc07f03e81c40a2049,2,0x460012⟩,
⟨2,0x162057,2,0x10012⟩,
⟨23,0x5200d00550280124088019,2,0xb8024⟩,
⟨20,0x37ae0550248074032005,2,0xc8014⟩,
⟨25,0x66eb2ee03b,2,0x218012⟩,
⟨36,0x6c8b58fa6e08c03580b4018,2,0x1c8012⟩,
⟨35,0xfd03f81f80fb,2,0x408023⟩,
⟨57,0x69bb2ee0bb,2,0x2f8012⟩,
⟨43,0x34dd9d1cbb84400e205001d0080032011,2,0x158012⟩,
⟨18,0x35ef9d0,2,0x328012⟩,
⟨40,0x23007603901b80d4066832011804c,2,0x368028⟩,
⟨31,0x3641af3,6,0xf803405e40b4815b02b8⟩,
⟨58,0xd3782a40e2019,17,0x1b8000c001c1c2038203920c2403e001a030e0a78190003a05a60c7418d8284⟩,
⟨11,0x19c0a9038816c092019,26,0x4302d2058c007c14980c805e409d811a003b007800d000c001501e003b40098010001603cc005005c0074001c0030038⟩,
⟨24,0x15207102d0140092019,8,0x1ba0b4805c016304b200e80038006⟩,
⟨11,0x19c0a90388140092019,3,0x60003000b⟩,
⟨11,0xce05481c4092019,11,0xb416901bc0602003815b822d01ca002c0dc0006⟩,
⟨24,0x8e01f40aa02000e8050022005,4,0xe004440630033⟩,
⟨31,0x1b21d6383e00e20550248064022005,8,0x196009c08500ea04b200a40f7801a⟩,
⟨18,0x19d0,6,0x4300c80576004800d8294⟩,
⟨27,0x19fc,2,0x13b0012⟩,
⟨39,0x1a6c,2,0x1790012⟩,
⟨41,0x1a3e,2,0x163001b⟩,
⟨45,0x1a9a,2,0x1690027⟩,
⟨51,0x1ac6,2,0x15b002d⟩,
⟨52,0x1b20,2,0x15c0033⟩,
⟨53,0xd64053019805c0250124022005,3,0xd414f802d⟩,
⟨56,0x34dc17007c02000fe0710340140074030,8,0x2860c6000b014a028e05400a78012⟩,
⟨13,0xdbe69b82500f005401c4032005,5,0xd00fe0c2c01a0012⟩,
⟨58,0x1a6e11204001520a0,2,0x950012⟩,
⟨59,0xd6482a0110019,6,0xdc02c3053c0c800048012⟩,
⟨65,0x7882a0110019,6,0x95028405a600ec0198012⟩,
⟨54,0x7c82a0110019,13,0x12a006c02f8185828405a600ec020802d004e00d00198012⟩,
⟨54,0x2a0110019,6,0x700360082004801a0033⟩,
⟨59,0x7c03c0150088,10,0x7001a05a2002401b0012005a009c0198034⟩,
⟨59,0x3c0150088,10,0x9501bb06020bec003803b001200d80090033⟩,
⟨65,0x150088,16,0x57e00f00cb80c80114022004302d1001200d801d802d006600480138034⟩]
set_option maxRecDepth 65536 in
private def s19_4 : ReplayFast.Store4 := (Q7RupNew.run 5 s18_4 program19).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
private theorem ok19 : (Q7RupNew.run 5 s18_4 program19).1 = true := by rfl
private def program20 : List Q7RupNew.Step := [
⟨54,0x150088,3,0x10401d8036⟩,
⟨59,0x3e41e2088,8,0x5f60a1006e821e001200d800d8029⟩,
⟨65,0x69b81f2088,10,0x9502d1001200d801d80c8010c00d00198012⟩,
⟨59,0x1f2088,9,0x2fb05080104064008605a2002401b003b⟩,
⟨59,0x1f2088,3,0xec0090033⟩,
⟨9,0x88,9,0xe003400ec01b02d1001200480198034⟩,
⟨54,0x9,2,0xcc0009⟩,
⟨7,0xd9,1,0x7⟩,
⟨6,0x4,1,0x6⟩,
⟨59,0x6402c4150018,7,0x4a80dd800e05f600240090033⟩,
⟨27,0x6402c4052018,6,0x1d824d0498001c00d8036⟩,
⟨2,0xd6402c4052018,16,0x254017014202d3000401e400d824c000e002401b002d000c004801a0033⟩,
⟨2,0x2c4052018,12,0x3700b0c1900002003609301268006001200cc0038029⟩,
⟨27,0x324050018,8,0x190021815f82d1011e03600048012⟩,
⟨27,0x324162018,3,0x6c0010009⟩,
⟨27,0x324162018,1,0x1b⟩,
⟨2,0x2c4150018,5,0x8f0616000800d8012⟩,
⟨2,0x162018,23,0xbec18e831b050800c001882d1000a037406c01a90354063800102bd003609340038036000c00240090029⟩,
⟨5,0xb1,7,0xbec14200dd049a00080090029⟩,
⟨2,0xb1,6,0x28002004e00240198029⟩,
⟨5,0x6c8c1f2091,8,0x25406ec0dc02fb0004001c0090033⟩,
⟨5,0x6c8c1f2091,6,0x28246002400a40048002⟩,
⟨5,0x1f2091,5,0x301064000140198012⟩,
⟨5,0xf9,11,0x4a80dd81b806020bec01080050004001c0090033⟩,
⟨26,0x1b23,2,0xd0005⟩,
⟨14,0x0,3,0x380198005⟩,
⟨27,0x1b7d,4,0x3800cc00d0005⟩,
⟨15,0x1baa,3,0x3c01a0005⟩,
⟨28,0x1ac9,2,0x190001a⟩,
⟨59,0xf3,3,0x7bc019801a⟩,
⟨61,0x1b4f,2,0x1e801b⟩,
⟨65,0x1bd6,2,0x184800f⟩,
⟨66,0x1a9d,2,0x169801c⟩,
⟨67,0x111,2,0x1bd8041⟩,
⟨68,0x119,2,0x1be0041⟩,
⟨69,0x11d,2,0x1be8041⟩,
⟨72,0x129,2,0x1bf0041⟩,
⟨73,0x149,2,0x1c10041⟩,
⟨74,0x14d,2,0x1c18041⟩,
⟨75,0x171,2,0x1c40041⟩,
⟨77,0x1a6f,2,0x1420042⟩,
⟨79,0x19bb,2,0x2e004d⟩,
⟨80,0x0,3,0x4a8009004d⟩,
⟨82,0x19a5,2,0x168804f⟩,
⟨4,0x57,5,0x4006600680220006⟩,
⟨83,0x67f815802c,2,0x1368012⟩,
⟨85,0x35e80d6,3,0xb140020033⟩,
⟨86,0x1c8064,3,0xae401e8034⟩,
⟨87,0x270038018,2,0x1568052⟩,
⟨89,0x2020ff,1,0x50⟩,
⟨90,0x1fa0bd,1,0x50⟩,
⟨91,0x2020fd,1,0xe⟩,
⟨92,0x3f41ba09d,1,0xe⟩,
⟨93,0x19804c,3,0xa7c016801c⟩,
⟨94,0x1f807c,2,0x118000f⟩,
⟨76,0x32015,2,0x260006⟩,
⟨95,0x10007103701a00a0030,2,0xa8004b⟩,
⟨15,0x1fc07e,2,0x134000f⟩,
⟨96,0x1720a9,1,0x50⟩,
⟨97,0x3e010007883b81d00d0,2,0x1070002⟩,
⟨98,0x324152091,2,0xc50009⟩,
⟨39,0x190048,3,0x8b80138042⟩,
⟨66,0x1e008003781a00a0,2,0x70007⟩,
⟨99,0x1e006f03701a00a0,2,0x70007⟩,
⟨101,0x78033410006783341740a0,2,0x70007⟩,
⟨102,0x37419a09d,1,0xe⟩,
⟨103,0x68028012408c044,3,0x3580248036⟩,
⟨104,0x1e008003781b80a0,2,0x70007⟩,
⟨105,0xe806c0340194088024,2,0x8f8041⟩,
⟨106,0x37c1ae0cf,1,0xe⟩,
⟨107,0xca025,2,0x3d8006⟩,
⟨108,0x2020f1,1,0xe⟩,
⟨109,0x2020a1,1,0x50⟩,
⟨110,0x32ee018,2,0x15f8052⟩,
⟨111,0x19c04e,3,0xadc00e002d⟩,
⟨112,0x6201900a8,2,0xbe0009⟩,
⟨113,0x620190090,2,0xc58009⟩,
⟨114,0x620150090,2,0xc60009⟩,
⟨9,0x344192091,2,0xc78009⟩,
⟨115,0x154092045,2,0x658006⟩,
⟨116,0xe206e03601a00a0030,2,0xa8804b⟩,
⟨117,0x690417403a,2,0x149804d⟩,
⟨118,0x4420ec05e02b414808c,2,0x8e8002⟩,
⟨30,0x35ea05a,2,0xf001a⟩,
⟨34,0x65dc03c01c,2,0x11004f⟩,
⟨17,0x1e0070,3,0x440028034⟩,
⟨22,0xcc064,3,0x580090005⟩,
⟨119,0x284038010,1,0xe⟩,
⟨38,0x1ac0d4,3,0x98019801a⟩,
⟨47,0x5801c007c032014,3,0xbc01b0044⟩,
⟨48,0x76018,2,0x18004f⟩,
⟨49,0xb6018,2,0x18804f⟩,
⟨59,0x44a0e807302e01520a6,3,0x19001d8002⟩,
⟨60,0x32ee05b,2,0x1e004f⟩,
⟨62,0x4801c40b6031,2,0x1f004d⟩,
⟨4,0xba059,4,0x640010019801a⟩,
⟨50,0xe003f41520a0,1,0xe⟩,
⟨100,0x6524120021,2,0x90804f⟩,
⟨120,0x32ee0a1,1,0x50⟩,
⟨55,0x3300e205c028013408802d,3,0xdc0250006⟩,
⟨84,0xa904801c4062018,2,0x2a004d⟩,
⟨63,0x1c008002dc14003a,4,0x7e01340090002⟩,
⟨121,0x18,2,0x77804d⟩,
⟨81,0x1b807c032011,3,0x1440220006⟩,
⟨23,0xd00550280124088019,2,0xb8049⟩,
⟨42,0x7402e01600aa049,3,0xa80208006⟩,
⟨20,0x2a812403a019,3,0x500208006⟩,
⟨25,0x32ee03b,2,0xc804f⟩,
⟨82,0x6524120010,2,0x2c0052⟩,
⟨88,0x46010006a034014009f,1,0xe⟩,
⟨36,0x3580b4018,5,0x2400880068019804d⟩,
⟨68,0x14205b,1,0xe⟩,
⟨70,0x7103401940aa04d,3,0x1180030041⟩,
⟨78,0x65024809003a011,4,0x9c010401b0006⟩,
⟨57,0x32ee0bb,2,0x1c804d⟩,
⟨43,0x65dc0e205001d0080032011,4,0x5600480268043⟩,
⟨3,0x3c41d20c9,2,0x18012⟩,
⟨18,0x38010005c028003c01c,3,0x1400090002⟩,
⟨26,0xe206802d0160092011,5,0x25009200f4019801a⟩,
⟨29,0x2a812404800c,4,0x3a001801b0041⟩,
⟨37,0x1c008002e0140018,2,0x28004d⟩,
⟨41,0x2240e006681e20a9,3,0x380010029⟩,
⟨65,0xf807002000f1074034015e0a0,2,0x280002⟩,
⟨7,0x788378140091,2,0x280007⟩,
⟨45,0x6881a00b0049,7,0x3801e802d006c007001a0006⟩,
⟨8,0x3500f006402e8122069,3,0x200028033⟩,
⟨54,0xcbb02400a2049,2,0x28001b⟩,
⟨44,0x3f012008003f81c40b6051,2,0x160005⟩,
⟨61,0x400152091,2,0x28004f⟩,
⟨67,0x784120051,1,0xe⟩,
⟨73,0xb4054,1,0xe⟩,
⟨79,0x142018,1,0x50⟩,
⟨122,0x7883a01920be,1,0x50⟩,
⟨123,0x15207102d0140092019,2,0x280033⟩,
⟨11,0xce05481c4092019,1,0xb⟩,
⟨124,0x2a4120070,1,0x50⟩,
⟨24,0xfa0550100074028011,3,0x600030045⟩,
⟨31,0x7102a8124032011,5,0x1f000c00d00028033⟩,
⟨2,0x1c40d2049,2,0x70002⟩,
⟨14,0xcc02e0128092011,4,0x6a0018025001c⟩,
⟨28,0x10103881a00a0030,1,0x50⟩,
⟨5,0x2000fe0710340140074030,4,0x70012c0268005⟩,
⟨6,0x7802a00e2019,5,0xd0090013400d8006⟩,
⟨13,0x11204001520a0,2,0x1d004d⟩,
⟨8,0xc8,36,0x4bc02f0020000f005e01780088059002e00880040032005200f40850073002801c40380027011606b80ec8087032002200d1808a009801e401c8078009200f00640086⟩,
⟨24,0xa9,28,0xa20978011002e003000ac011805e00b20190029003200f80034031008b03b208f4043804c00f2006403c0049007803200430008⟩,
⟨6,0xf0,4,0xc004403c8018⟩,
⟨1,0x0,30,0xea024300b000fc0308007008201e8001806c000c00240390018001003d80248078003200f001c8190045407640ea80c8000202200438086⟩,
⟨3,0xa7,1,0x1⟩,
⟨6,0xa8,1,0x1⟩,
⟨7,0xb9,2,0x300006⟩,
⟨8,0xc9,2,0x8006⟩,
⟨1,0x91,2,0x8006⟩,
⟨9,0x70,3,0x1f00008006⟩,
⟨17,0x48,2,0x138008⟩,
⟨24,0xbb,2,0x108001⟩,
⟨2,0x69,3,0x80088009⟩,
⟨3,0xce018,55,0x1d8029817d006e017002d005d00d00178032806a028c08200d3006f00e8017c01d8056019c049c08e011400480b2003a803000ce01cc024800400340000018800d0040075802381d703120764012801c006c01b802a004f0002002400c00060004000c0038011⟩,
⟨3,0x18,35,0xa003301d104b0015c02e801d00d20138023006b0236005800181a4004a03f800e001a00e603d801b0000009201500370031009e002000880020012001c0008006⟩,
⟨4,0xce,5,0xb001200440030003⟩,
⟨8,0x200055,18,0x21006a008601dc0168026002e01cc00f8014021403d80020001002200080018009⟩,
⟨0,0x100,21,0x650312008000701d903ac0000009003c008800540098010001801240040018000800440008007⟩,
⟨7,0x81,2,0x1308000⟩,
⟨8,0xfd,2,0x2d8000⟩,
⟨11,0xff,2,0x2c8000⟩,
⟨0,0xa1,2,0x368000⟩,
⟨12,0x7c,2,0x2f0008⟩,
⟨11,0x7e,2,0x7800b⟩,
⟨2,0x5b,10,0x2802c007c00280038009001600080040001⟩,
⟨5,0x54,2,0x248002⟩,
⟨7,0x1af5,2,0xf0002⟩,
⟨2,0x50,6,0x3d8003002200240030002⟩,
⟨3,0x59,4,0x21400440018005⟩,
⟨6,0x75,3,0x56c0060005⟩,
⟨7,0xd6,2,0x2a8007⟩,
⟨8,0xd1,2,0x12a0002⟩,
⟨1,0x1e1,3,0x10c0008002⟩,
⟨2,0x5c,5,0x2a0022000c0028006⟩,
⟨3,0xdf,3,0x1a80020007⟩,
⟨2,0xdd,2,0x12b0002⟩,
⟨0,0x0,6,0x318008000000040010003⟩]
set_option maxRecDepth 65536 in
private def s20_4 : ReplayFast.Store4 := (Q7RupNew.run 5 s19_4 program20).2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
private theorem ok20 : (Q7RupNew.run 5 s19_4 program20).1 = true := by rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem last (f : Nat → Bool) (h : Claims f s0) : Replay.Sat f 0 := by
  have g0 := ReplayFast.good4_fromStore2 (Replay.init h)
  have g1 := Q7RupNew.run_good 5 s0_4 g0 program1 ok1
  have g2 := Q7RupNew.run_good 5 s1_4 g1 program2 ok2
  have g3 := Q7RupNew.run_good 5 s2_4 g2 program3 ok3
  have g4 := Q7RupNew.run_good 5 s3_4 g3 program4 ok4
  have g5 := Q7RupNew.run_good 5 s4_4 g4 program5 ok5
  have g6 := Q7RupNew.run_good 5 s5_4 g5 program6 ok6
  have g7 := Q7RupNew.run_good 5 s6_4 g6 program7 ok7
  have g8 := Q7RupNew.run_good 5 s7_4 g7 program8 ok8
  have g9 := Q7RupNew.run_good 5 s8_4 g8 program9 ok9
  have g10 := Q7RupNew.run_good 5 s9_4 g9 program10 ok10
  have g11 := Q7RupNew.run_good 5 s10_4 g10 program11 ok11
  have g12 := Q7RupNew.run_good 5 s11_4 g11 program12 ok12
  have g13 := Q7RupNew.run_good 5 s12_4 g12 program13 ok13
  have g14 := Q7RupNew.run_good 5 s13_4 g13 program14 ok14
  have g15 := Q7RupNew.run_good 5 s14_4 g14 program15 ok15
  have g16 := Q7RupNew.run_good 5 s15_4 g15 program16 ok16
  have g17 := Q7RupNew.run_good 5 s16_4 g16 program17 ok17
  have g18 := Q7RupNew.run_good 5 s17_4 g17 program18 ok18
  have g19 := Q7RupNew.run_good 5 s18_4 g18 program19 ok19
  have g20 := Q7RupNew.run_good 5 s19_4 g19 program20 ok20
  have fin : ReplayFast.get4 s20_4 0 = 0 := by rfl
  have done := g20 0
  rw [fin] at done
  exact done
end Q7.VReach.U20a25RupPilot
open CertV Q7.Orbit001247 Q7.VReach
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro d mem z inj adj ends l holes seen dbl _s _n orient j0 j1 j2 j3 j4 j5
  have incl : [0,20,40,48,25] ⊆ d := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hp : Physical d l z :=
    ⟨⟨inj,adj⟩,⟨holes,seen,dbl⟩,ends,fun x hx => (dbl x).mp
      (incl ((show CertV.ports ⊆ [0,20,40,48,25] by decide) hx))⟩
  have fit : Fit [0,20,40,48,25] [(12,26),(12,37),(12,38),(12,60),(26,31),(31,47)] d := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨(12,26),by decide,fun _ => Iff.rfl⟩
    · exact ⟨(12,37),by decide,fun _ => Iff.rfl⟩
    · exact ⟨(12,38),by decide,fun _ => Iff.rfl⟩
    · exact ⟨(12,60),by decide,fun _ => Iff.rfl⟩
    · exact ⟨(26,31),by decide,fun _ => Iff.rfl⟩
    · exact ⟨(31,47),by decide,fun _ => Iff.rfl⟩
  have b76 : plus l z d 76 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 76 = true ↔ (∃ i : Fin 52, (z i).2.val=11 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 11 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j0.mp) (eq.mp a))
  have b112 : plus l z d 112 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 112 = true ↔ (∃ i : Fin 52, (z i).2.val=47 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 47 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j1.mp) (eq.mp a))
  have b48 : plus l z d 48 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 48 = true ↔ (∃ i : Fin 52, (z i).2.val=47 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 47 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j2.mp) (eq.mp a))
  have b67 : plus l z d 67 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 67 = true ↔ (∃ i : Fin 52, (z i).2.val=2 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 2 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j3.mp) (eq.mp a))
  have b96 : plus l z d 96 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 96 = true ↔ (∃ i : Fin 52, (z i).2.val=31 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 31 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j4.mp) (eq.mp a))
  have b32 : plus l z d 32 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 32 = true ↔ (∃ i : Fin 52, (z i).2.val=31 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 31 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j5.mp) (eq.mp a))
  have bad0 : Q7RupNew.Bad (plus l z d) 0 := by intro i hi; simp at hi
  have bad1 := Q7RupNew.bad_extend bad0 (k := 153) b76
  have bad2 := Q7RupNew.bad_extend bad1 (k := 225) b112
  have bad3 := Q7RupNew.bad_extend bad2 (k := 97) b48
  have bad4 := Q7RupNew.bad_extend bad3 (k := 135) b67
  have bad5 := Q7RupNew.bad_extend bad4 (k := 193) b96
  have bad6 := Q7RupNew.bad_extend bad5 (k := 65) b32
  have bad : Q7RupNew.Bad (plus l z d) 0x100000001000000000100004000000001000000010000000000000000 := bad6
  have c0 := U20a25RupPilot.link hp orient incl fit bad
  exact Replay.refute (U20a25RupPilot.last (plus l z d) c0)
