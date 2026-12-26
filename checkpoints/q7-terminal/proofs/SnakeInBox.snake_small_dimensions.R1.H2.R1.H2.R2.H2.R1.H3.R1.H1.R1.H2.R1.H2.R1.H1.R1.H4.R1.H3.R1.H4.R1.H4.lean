import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1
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

theorem bLLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 4522433) (leaf 46734412128261))) (.fork (.fork (leaf 4440547) (leaf 4489617)) (.fork (leaf 101716973625397) (leaf 39729766433)))) (.fork (.fork (.fork (leaf 83022725570691) (leaf 121506572230805)) (.fork (leaf 747768376060085868192602603558) (leaf 70926889590849))) (.fork (.fork (leaf 85214231748627) (leaf 128108474212521)) (.fork (leaf 136902151184565) (leaf 44562194537))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (bothC h 15 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (bothC h 51 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 442166977231) (.fork (leaf 56628540203047) (leaf 57842559))) (.fork (.fork (leaf 130303738880045) (leaf 62129454243881)) (.fork (leaf 55597677) (leaf 42548682827)))) (.fork (.fork (.fork (leaf 713101823203087120943374598160) (leaf 130306960629837)) (.fork (leaf 1228109365533442170262822191216) (leaf 470490374939))) (.fork (.fork (leaf 97318524526761) (leaf 107211444477955)) (.fork (leaf 1129071441495734758279360872520) (leaf 16404059292234702979))))) :=
  ⟨⟨⟨(incC true 7 14 5 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel)),(monoC true 28 10 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel))⟩,⟨(monoC true 16 5 (by decide)),(carry (bothC h 36 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(incC true 26 52 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) true) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 139104396091565) (.fork (leaf 86322065858587) (leaf 140200551768223))) (.fork (.fork (leaf 54516201) (leaf 130303738617901)) (.fork (leaf 125908377247941) (leaf 51004375112)))) (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 4473269)) (.fork (leaf 41206341687) (leaf 434381398715))) (.fork (.fork (leaf 105014166282395) (leaf 57236277)) (.fork (leaf 21441080778755) (leaf 1064700371882249584611865772078))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 10 5 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (missingC h 35 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(incC true 2 4 2 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel)),(monoC true 25 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 141304358904001) (.fork (leaf 87421576536091) (leaf 59930162339885))) (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 56318661)) (.fork (leaf 103915996946589) (leaf 689)))) (.fork (.fork (.fork (leaf 113811198713999) (leaf 62127843434513)) (.fork (leaf 124806583574659) (leaf 475457037097))) (.fork (.fork (leaf 4588029) (leaf 54225993848)) (.fork (leaf 135804115935383) (leaf 55794309))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(monoC true 20 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(incC true 29 59 11 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 59 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(monoC true 17 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4407735) (.fork (leaf 43219853397) (leaf 440421933773))) (.fork (.fork (leaf 106113677893777) (leaf 1074605100974805312646807699506)) (.fork (leaf 38118957065) (leaf 99509627953189)))) (.fork (.fork (.fork (leaf 4473219) (leaf 4538825)) (.fork (leaf 46732801187861) (leaf 4399639))) (.fork (.fork (leaf 125909316427875) (leaf 54860307)) (.fork (leaf 95119231787051) (leaf 123709085524113))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(incC true 6 13 3 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(monoC true 12 4 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 137997098901563) (.fork (leaf 1247920940039696207939779362936) (leaf 4440491))) (.fork (.fork (leaf 139105066770555) (leaf 124807926014083)) (.fork (leaf 130307766132963) (leaf 85222285795459)))) (.fork (.fork (.fork (leaf 99516876496949) (leaf 601)) (.fork (leaf 52828443) (leaf 911196409186092210184163819568))) (.fork (.fork (leaf 4489629) (leaf 467537224469)) (.fork (leaf 70926621089857) (leaf 460020114175))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 1 1 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(incC true 24 49 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(incC true 19 38 6 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 673) (.fork (leaf 69823350956079) (leaf 54139323))) (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 44535523155985)) (.fork (leaf 140204444672183) (leaf 89618989211651)))) (.fork (.fork (.fork (leaf 4506029) (leaf 113812943986823)) (.fork (leaf 1005271996146404660473263865878) (leaf 455724622579))) (.fork (.fork (leaf 25840603766799) (leaf 42817151055)) (.fork (leaf 35737953542185) (leaf 123710025097375))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(monoC true 8 4 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 17, 65, 81] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(incC true 16 32 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (bothC h 38 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 53598585) (leaf 1138971334737397541162416439372)) (.fork (leaf 4506097) (leaf 106113677910161))) (.fork (.fork (leaf 470893077275) (leaf 132503030833321)) (.fork (leaf 67626072629275) (leaf 107213323526147)))) (.fork (.fork (.fork (leaf 102815008776219) (leaf 141304358510783)) (.fork (leaf 4563499) (leaf 54696447))) (.fork (.fork (leaf 132505178579145) (leaf 58384681)) (.fork (leaf 72020360486915) (leaf 97318390046765))))) :=
  ⟨⟨⟨⟨(monoC true 5 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(monoC true 11 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(endC h 19 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 17, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4489723) (.fork (leaf 1158785629363652716748094996564) (leaf 51809779796))) (.fork (.fork (leaf 4588005) (leaf 42334217805837)) (.fork (leaf 110511187370119) (leaf 435992208065)))) (.fork (.fork (.fork (leaf 57285435) (leaf 4407727)) (.fork (leaf 141304224686273) (leaf 62125695672337))) (.fork (.fork (leaf 4456857) (leaf 106115691307167)) (.fork (leaf 124801751244899) (leaf 54352341))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (missingC h 41 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(incC true 3 7 3 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 25 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel)),(monoC true 9 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4587983) (.fork (leaf 62127843418129) (leaf 1242968575382764907675556429942))) (.fork (.fork (leaf 100616656707719) (leaf 476933612333)) (.fork (leaf 131404458746027) (leaf 70927023808577)))) (.fork (.fork (.fork (leaf 15976165094388424707) (leaf 128108608430249)) (.fork (leaf 106115288719541) (leaf 43756789853))) (.fork (.fork (leaf 67624059232283) (leaf 94018647187587)) (.fork (leaf 123708011454609) (leaf 4571523))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(incC true 30 61 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 119] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (bothC h 45 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [30, 13, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4440523) (.fork (leaf 140203773452463) (leaf 4538779))) (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 48453926946)) (.fork (leaf 129207851573347) (leaf 990414902064831194602836918288)))) (.fork (.fork (.fork (leaf 137996964618299) (leaf 4424185)) (.fork (leaf 1049843277505555235159850156072) (leaf 4571561))) (.fork (.fork (leaf 139105067229307) (leaf 4571585)) (.fork (leaf 49796268086) (leaf 4506083))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (missingC h 16 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 29, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4538769) (.fork (leaf 55220799) (leaf 134702591025205))) (.fork (.fork (leaf 40132468775) (leaf 138003407790235)) (.fork (leaf 1020129090227928585098253926428) (leaf 57056031)))) (.fork (.fork (.fork (leaf 747749031476021552104815771662) (leaf 70926889525313)) (.fork (leaf 85216110829595) (leaf 136905372803241))) (.fork (.fork (leaf 18143082831881) (leaf 136901614280873)) (.fork (leaf 44964896879) (leaf 56628540137479))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),⟨(monoC true 14 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(monoC true 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [27, 3, 51] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 44535523156041) (.fork (leaf 4440533) (leaf 66527500754985))) (.fork (.fork (leaf 55614063) (leaf 42682916941)) (.fork (leaf 31339772813353) (leaf 53565813)))) (.fork (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 88521357598865)) (.fork (leaf 57465681) (leaf 22541129293831))) (.fork (.fork (leaf 132503030849709) (leaf 67626206978075)) (.fork (leaf 123709622493337) (leaf 107211712913411))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (bothC h 37 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(monoC true 5 2 (by decide))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 703197093815532109814848192524) (.fork (leaf 1129066605497276867736515969096) (leaf 16480603444543774819))) (.fork (.fork (leaf 130307497500845) (leaf 120407060602907)) (.fork (leaf 792339658304644129070137147440) (leaf 732911281978543932467369525284)))) (.fork (.fork (.fork (leaf 123709085573265) (leaf 72022507954179)) (.fork (leaf 130303739125805) (leaf 1252872095844639916863203786938))) (.fork (.fork (leaf 51407077454) (leaf 4473317)) (.fork (leaf 453979579121) (leaf 42334217707533))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel))⟩,⟨(incC true 15 31 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 623) (.fork (leaf 92918464454791) (leaf 53205321))) (.fork (.fork (leaf 105014032031895) (leaf 1064685864255900868649226977326)) (.fork (leaf 141304224751841) (leaf 62125695672361)))) (.fork (.fork (.fork (leaf 16516610251866202171) (leaf 4473321)) (.fork (leaf 1010214688548219814063071363096) (leaf 461496689413))) (.fork (.fork (leaf 106115691372719) (leaf 42686259806)) (.fork (leaf 4489679) (leaf 44535388905489))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(monoC true 3 2 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 29 61 125 (by decide) false) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(incC true 20 41 6 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 100617059377319) (leaf 58203051)) (.fork (leaf 457201197817) (leaf 55528894341157))) (.fork (.fork (leaf 4587981) (leaf 136905641205941)) (.fork (leaf 106113677861009) (leaf 57662313)))) (.fork (.fork (.fork (leaf 575) (leaf 4530727)) (.fork (leaf 140203907735727) (leaf 4440475))) (.fork (.fork (leaf 48051224604) (leaf 127008828317795)) (.fork (leaf 990414902064898750246514917392) (leaf 137997233119323))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(monoC true 30 10 (by decide))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(monoC true 27 10 (by decide))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1247920940039705221736103870584) (.fork (leaf 1049843277800734667185862017064) (leaf 58384725))) (.fork (.fork (leaf 4555179) (leaf 140204578660475)) (.fork (leaf 95115071037453) (leaf 117111747322053)))) (.fork (.fork (.fork (leaf 50601672770) (leaf 99516339658901)) (.fork (leaf 1079557465668652625655670014100) (leaf 4972718))) (.fork (.fork (leaf 139103322218653) (leaf 53008689)) (.fork (leaf 911196409186092210184164016208) (leaf 4571549))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(endC h 41 true (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (dblC h 22 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(monoC true 2 1 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 141304358969569) (.fork (leaf 35737416622125) (leaf 85218258542619))) (.fork (.fork (leaf 15940171481205268579) (leaf 138001260109979)) (.fork (leaf 45636067449) (leaf 443643552467)))) (.fork (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 124805644050563)) (.fork (leaf 58022805) (leaf 4489725))) (.fork (.fork (leaf 53823291506) (leaf 641)) (.fork (leaf 128106594902153) (leaf 123709890896077))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [29, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(incC true 8 16 5 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4588017) (.fork (leaf 88521223381137) (leaf 57613155))) (.fork (.fork (leaf 22541129293829) (leaf 132503030833297)) (.fork (leaf 136904298930329) (leaf 4432411)))) (.fork (.fork (.fork (leaf 4456905) (leaf 120406926319643)) (.fork (leaf 464449839883) (leaf 129207986053219))) (.fork (.fork (leaf 448207512287) (leaf 123709085556881)) (.fork (leaf 137997098901619) (leaf 58384693))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel)),(monoC true 27 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 11 22 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(endC h 25 true (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4588027) (.fork (leaf 52212482138) (leaf 95117218521101))) (.fork (.fork (leaf 631) (leaf 110511187435657)) (.fork (leaf 437334549187) (leaf 121509793800269)))) (.fork (.fork (.fork (leaf 1228113899115946189564484649072) (leaf 4506031)) (.fork (leaf 141303956250817) (leaf 76425118900227))) (.fork (.fork (leaf 138004481728715) (leaf 4538777)) (.fork (leaf 105015642808479) (leaf 124801482776611))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 17, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1188499817268455153417153937504) (.fork (leaf 132505178595533) (leaf 62127843385361))) (.fork (.fork (leaf 100617059360903) (leaf 58399683)) (.fork (leaf 96218744217647) (leaf 140204578824383)))) (.fork (.fork (.fork (leaf 85214097530891) (leaf 70926621089897)) (.fork (leaf 132506789388457) (leaf 136901614297269))) (.fork (.fork (leaf 67623924883483) (leaf 112711552868493)) (.fork (leaf 53959077) (leaf 473577759523))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(monoC true 31 11 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(incC true 28 56 8 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 583) (.fork (leaf 101716972740661) (leaf 83022322917507))) (.fork (.fork (leaf 1223161534422098876556561989742) (leaf 88521223397517)) (.fork (leaf 56908557) (leaf 4424129)))) (.fork (.fork (.fork (leaf 48856629288) (leaf 133605897822307)) (.fork (leaf 55073325) (leaf 4497955))) (.fork (.fork (leaf 4424105) (leaf 58384761)) (.fork (leaf 4555177) (leaf 140204713140347))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(endC h 59 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4555201) (.fork (leaf 4473315) (leaf 4506001))) (.fork (.fork (leaf 101716973494325) (leaf 593)) (.fork (leaf 91818818592899) (leaf 121506572230797)))) (.fork (.fork (.fork (leaf 105015105871919) (leaf 4432411)) (.fork (leaf 747768374289135386171611070478) (leaf 85214231748619))) (.fork (.fork (leaf 136905372803273) (leaf 101716973658265)) (.fork (leaf 665) (leaf 35738356211759))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 141302345244833) (leaf 473846227747)) (.fork (leaf 1059748007188411278803332268172) (leaf 52883652708))) (.fork (.fork (leaf 100615985488007) (leaf 455456154355)) (.fork (leaf 635) (leaf 35737953558581)))) (.fork (.fork (.fork (leaf 437603017411) (leaf 68727329169461)) (.fork (leaf 1228113899115955198964373258352) (leaf 57449295))) (.fork (.fork (leaf 106114751783085) (leaf 80823433846787)) (.fork (leaf 1129071441495703231432567619656) (leaf 16516663028425121947))))) :=
  ⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),(incC true 28 56 10 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (missingC h 49 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel)),(incC true 16 32 5 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 4 8 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(monoC true 26 8 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 125 109 77 (by decide) false) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 132507057627309) (.fork (leaf 86322065793051) (leaf 56531679))) (.fork (.fork (leaf 792339658304644129070137081888) (leaf 54532587)) (.fork (leaf 1044890913106887354177939357734) (leaf 103915460059181)))) (.fork (.fork (.fork (leaf 138004481663099) (leaf 4424165)) (.fork (leaf 55401045) (leaf 4522421))) (.fork (.fork (leaf 615) (leaf 139103053652125)) (.fork (leaf 35736342732817) (leaf 114912724033613))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(monoC true 21 7 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(monoC true 10 6 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 141304358772929) (.fork (leaf 35737416605737) (leaf 102814739554331))) (.fork (.fork (leaf 1010224360840251973481320841240) (leaf 139100905971885)) (.fork (leaf 124801482793059) (leaf 5014110)))) (.fork (.fork (.fork (leaf 96217938911367) (leaf 4407759)) (.fork (leaf 99517413531813) (leaf 58186665))) (.fork (.fork (leaf 141304358985975) (leaf 54494462076)) (.fork (leaf 4407703) (leaf 457066963705))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 29, 77, 93] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(monoC true 30 9 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel)),(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel)),(incC true 17 35 6 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4456887) (.fork (leaf 645) (leaf 53778831))) (.fork (.fork (leaf 29140078370853) (leaf 4506061)) (.fork (leaf 66528440279095) (leaf 138005018599603)))) (.fork (.fork (.fork (leaf 57645927) (leaf 40134925950981)) (.fork (leaf 569) (leaf 4497955))) (.fork (.fork (leaf 4587977) (leaf 132507192058031)) (.fork (leaf 1015176725534081272640691126410) (leaf 464718308107))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(monoC true 6 4 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 27 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel)),(incC true 22 44 8 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 46732801122309) (leaf 54876693)) (.fork (leaf 137997233119347) (leaf 140204578857083))) (.fork (.fork (leaf 124808194449539) (leaf 57731273482279)) (.fork (leaf 134705812644067) (leaf 98416693764227)))) (.fork (.fork (.fork (leaf 55253571) (leaf 134702322458677)) (.fork (leaf 40669405231) (leaf 139103322218701))) (.fork (.fork (leaf 35736342749201) (leaf 911196408632676376074215096368)) (.fork (leaf 4522397) (leaf 57088803))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel)),(monoC true 12 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 14 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 22 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel)),(monoC true 24 8 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 105015105675311) (.fork (leaf 66526426865737) (leaf 16408510665058967587))) (.fork (.fork (leaf 56171187) (leaf 138001394393243)) (.fork (leaf 45501833335) (leaf 87420906365063)))) (.fork (.fork (.fork (leaf 443509318355) (leaf 1143928535060736335292688089166)) (.fork (leaf 58006419) (leaf 4555181))) (.fork (.fork (leaf 4440573) (leaf 4587989)) (.fork (leaf 62129454227497) (leaf 1084509830362490931464203714614))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(monoC true 19 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 58 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 8 16 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 639) (.fork (leaf 140202833862815) (leaf 1138976170883411369896697167948))) (.fork (.fork (leaf 4530727) (leaf 123705863954577)) (.fork (leaf 40134925950983) (leaf 106114751766673)))) (.fork (.fork (.fork (leaf 136904298930377) (leaf 955748349207967563039883952259)) (.fork (leaf 136904835801289) (leaf 16480616639220310139))) (.fork (.fork (leaf 120407194820635) (leaf 46843117578)) (.fork (leaf 4588001) (leaf 448073278175))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel)),(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel)),(incC true 11 22 5 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 114912724066449) (.fork (leaf 4407719) (leaf 58384685))) (.fork (.fork (leaf 72022507970563) (leaf 130304007577645)) (.fork (leaf 4522491) (leaf 131407277777123)))) (.fork (.fork (.fork (leaf 87421443301511) (leaf 110512261111943)) (.fork (leaf 130306960629957) (leaf 141304224555201))) (.fork (.fork (leaf 138004616012003) (leaf 4473241)) (.fork (leaf 140200686117039) (leaf 124802288115811))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)) (by decide +kernel)),(endC h 21 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 1188499817268446144018875940960) (leaf 445254361817)) (.fork (leaf 931005867666333555936184696888) (leaf 4407799))) (.fork (.fork (leaf 58383297) (leaf 105015105904687)) (.fork (leaf 140204578889919) (leaf 85214231765019)))) (.fork (.fork (.fork (leaf 15971660945005240323) (leaf 136905372803301)) (.fork (leaf 55958169) (leaf 101717107974313))) (.fork (.fork (leaf 653) (leaf 67624193450011)) (.fork (leaf 111610833232003) (leaf 53942691))))) :=
  ⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 31 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(monoC true 18 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel)),(monoC true 7 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56628003282983) (.fork (leaf 134705544077493) (leaf 99513654485013))) (.fork (.fork (leaf 4596271) (leaf 4571547)) (.fork (leaf 56892171) (leaf 1109271653573455062324326301760)))) (.fork (.fork (.fork (leaf 129207851311203) (leaf 55056939)) (.fork (leaf 137996964552795) (leaf 4456953))) (.fork (.fork (leaf 1049843277800734667185996464168) (leaf 1054795642494563965795006758954)) (.fork (leaf 841863303177095435342177665044) (leaf 139105067163771))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel)),(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 95115071070253) (.fork (leaf 4596271) (leaf 61029942616163))) (.fork (.fork (leaf 4571537) (leaf 103915996749877)) (.fork (leaf 599) (leaf 123709890928845)))) (.fork (.fork (.fork (leaf 91819355463811) (leaf 911196409186092209084383756336)) (.fork (leaf 4456943) (leaf 85218258313243))) (.fork (.fork (leaf 132506789159081) (leaf 56138415)) (.fork (leaf 136901614280857) (leaf 671))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel)),(monoC true 19 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 473980461859) (.fork (leaf 74225826193411) (leaf 4440493))) (.fork (.fork (leaf 4473301) (leaf 57731273269289)) (.fork (leaf 455590388467) (leaf 1084509830362490931463398277174)))) (.fork (.fork (.fork (leaf 5218380) (leaf 53582199)) (.fork (leaf 4456945) (leaf 106113677910169))) (.fork (.fork (leaf 470758843163) (leaf 40133315338247)) (.fork (leaf 106114751766697) (leaf 67626341195803))))) :=
  ⟨⟨⟨(incC true 28 56 11 (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (dblC h 37 0 (by decide)) (by decide +kernel)),(monoC true 5 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 26 52 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 89620063739907) (.fork (leaf 1129071441495734758279361364040) (leaf 16476099295160590435))) (.fork (.fork (leaf 139104127393965) (leaf 87421577486363)) (.fork (leaf 125909315919971) (leaf 46440415236)))) (.fork (.fork (.fork (leaf 792339655980340863884071403552) (leaf 4522465)) (.fork (leaf 54680061) (leaf 58384669))) (.fork (.fork (leaf 72018749874179) (leaf 97318390243373)) (.fork (leaf 4407803) (leaf 4506085))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel)),(carry (missingC h 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 11 4 (by decide)),(endC h 13 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 55433817) (.fork (leaf 41877512257) (leaf 110510650499207))) (.fork (.fork (leaf 435857973953) (leaf 121510062301261)) (.fork (leaf 122606218076311) (leaf 57269049)))) (.fork (.fork (.fork (leaf 1064700371882249584611865968782) (leaf 141304224751809)) (.fork (leaf 35737416605713) (leaf 16512106102483017787))) (.fork (.fork (leaf 4506089) (leaf 56351433)) (.fork (leaf 106115691372703) (leaf 5218911))))) :=
  ⟨⟨⟨(monoC true 15 6 (by decide)),⟨(carry (bothC h 31 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 3 7 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel)),(monoC true 25 8 (by decide))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 29 61 125 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel)),(monoC true 20 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 113811198828687) (.fork (leaf 54335955) (leaf 4506063))) (.fork (.fork (leaf 96218610196615) (leaf 476799378221)) (.fork (leaf 136904835915977) (leaf 4522391)))) (.fork (.fork (.fork (leaf 43488321625) (leaf 85221614641283)) (.fork (leaf 440690401997) (leaf 827006209390692394298373619726))) (.fork (.fork (leaf 123705863905425) (leaf 472369652513)) (.fork (leaf 38655893521) (leaf 4538755))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel)),⟨(monoC true 9 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bothC h 43 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(incC true 6 13 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel)),(incC true 27 55 10 (by decide +kernel))⟩,⟨(carry (bothC h 7 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 114912858317003) (.fork (leaf 1109271653573446052925511303232) (leaf 48185458718))) (.fork (.fork (leaf 127008828055651) (leaf 990414902064898750246649135120)) (.fork (leaf 137997233119291) (leaf 1247920940039705221737177612408)))) (.fork (.fork (.fork (leaf 4571563) (leaf 742796666782183246296282071052)) (.fork (leaf 125907840344261) (leaf 130307497681093))) (.fork (.fork (leaf 117110136316053) (leaf 467805692693)) (.fork (leaf 8246941245443) (leaf 141304358969537))))) :=
  ⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 98] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 26941189365777) (leaf 62129722466349)) (.fork (leaf 15935667331822084195) (leaf 1208304440598833875863278518376))) (.fork (.fork (leaf 1010224360840251973481186525208) (leaf 138001260044443)) (.fork (leaf 681) (leaf 96217938927759)))) (.fork (.fork (.fork (leaf 124805778268291) (leaf 475322802985)) (.fork (leaf 4522493) (leaf 55777923))) (.fork (.fork (leaf 66524279119913) (leaf 53746059)) (.fork (leaf 138005152948451) (leaf 106113677893785))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 40133315338245) (.fork (leaf 99513654485043) (leaf 136903761928345))) (.fork (.fork (leaf 4440451) (leaf 4473289)) (.fork (leaf 56711925) (leaf 47245819920)))) (.fork (.fork (.fork (leaf 133606032564323) (leaf 132505178579089)) (.fork (leaf 137997098901611) (leaf 58384695))) (.fork (.fork (leaf 1158778375661147563935220793428) (leaf 66528037642343)) (.fork (leaf 128108608643239) (leaf 42414448713))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 22 7 (by decide)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 110512261177481) (.fork (leaf 53401953) (leaf 141303956119745))) (.fork (.fork (leaf 136903762043081) (leaf 80823165411331)) (.fork (leaf 62129856897103) (leaf 138004481728683)))) (.fork (.fork (.fork (leaf 4571545) (leaf 56498907)) (.fork (leaf 140200551833775) (leaf 124802288148579))) (.fork (.fork (leaf 133) (leaf 1188499817268455153417690808416)) (.fork (leaf 931005867666333557036501631032) (leaf 4522487))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel)),⟨(monoC true 4 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 127005875364007) (.fork (leaf 478410187567) (leaf 131403384971311))) (.fork (.fork (leaf 140204578693311) (leaf 85216110813211)) (.fork (leaf 4407751) (leaf 16084264681195659291)))) (.fork (.fork (.fork (leaf 136904835899593) (leaf 55990941)) (.fork (leaf 106115288703145) (leaf 44025258081))) (.fork (.fork (leaf 35738221977645) (leaf 112711552966797)) (.fork (leaf 442032743119) (leaf 56627600613383))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 115] (by decide)) (by decide +kernel)),⟨(incC true 31 62 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 29, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 29 13 77 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel)),(carry (bothC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩,⟨(incC true 7 14 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 3, 51] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4440565) (leaf 57826173)) (.fork (leaf 134702322573365) (leaf 134702322065461))) (.fork (.fork (leaf 91818415939715) (leaf 121506840682651)) (.fork (leaf 4456897) (leaf 1193447346517305449837751713954)))) (.fork (.fork (.fork (leaf 4424081) (leaf 451160662759)) (.fork (leaf 139105066262651) (leaf 4522489))) (.fork (.fork (leaf 4456873) (leaf 70925010083873)) (.fork (leaf 1138976170883411369896294056012) (leaf 470624609051))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 97318524526737) (.fork (leaf 89619526868995) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 62129856700463) (leaf 16512158879041937563)) (.fork (leaf 139104127590573) (leaf 102814874558491)))) (.fork (.fork (.fork (leaf 792339658304644129070137147424) (leaf 4456929)) (.fork (leaf 1044890913106860332580175134758) (leaf 58384657))) (.fork (.fork (leaf 72020360470531) (leaf 4440549)) (.fork (leaf 55417431) (leaf 24740957921293))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 125 109 77 (by decide) true) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4555189) (.fork (leaf 41743278143) (leaf 84122371432583))) (.fork (.fork (leaf 53188935) (leaf 87421577519247)) (.fork (leaf 57252663) (leaf 141304224751857)))) (.fork (.fork (.fork (leaf 26941055115281) (leaf 950815326183454880137596502112)) (.fork (leaf 1010224359954776731096469012504) (leaf 56335047))) (.fork (.fork (leaf 5014111) (leaf 113810124955783)) (.fork (leaf 54319569) (leaf 62127843418185))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel)),⟨(carry (bothC h 30 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 3 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩,⟨(monoC true 25 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 103] (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1242968575345848894931856703606) (.fork (leaf 125906229502117) (leaf 476665144109))) (.fork (.fork (leaf 141304358985967) (leaf 1124119076801887445271303995462)) (.fork (leaf 54628696190) (leaf 132506789404873)))) (.fork (.fork (.fork (leaf 55810695) (leaf 4473271)) (.fork (leaf 440556167885) (leaf 29140078338053))) (.fork (.fork (leaf 4538829) (leaf 139104933028021)) (.fork (leaf 123708011454621) (leaf 472235418401))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 62 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 17 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩,⟨(incC true 6 13 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4440499) (leaf 51132995575837)) (.fork (leaf 38521659407) (leaf 4505987))) (.fork (.fork (leaf 1134023806189564056888371396682) (leaf 140203907735759)) (.fork (leaf 4407707) (leaf 54893079)))) (.fork (.fork (.fork (leaf 132506252353681) (leaf 137997233119339)) (.fork (leaf 58384719) (leaf 4506027))) (.fork (.fork (leaf 140204578791547) (leaf 124808731320451)) (.fork (leaf 65428391780451) (leaf 50467438656))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)) (by decide +kernel))⟩,⟨(endC h 38 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 128108474425541) (.fork (leaf 134702322327605) (leaf 4972590))) (.fork (.fork (leaf 123709890863261) (leaf 911196409186092210184164016176)) (.fork (leaf 4538781) (leaf 467671458581)))) (.fork (.fork (.fork (leaf 131404458745903) (leaf 141304358969585)) (.fork (leaf 26941189365801) (leaf 136905775325399))) (.fork (.fork (leaf 16404006515675783203) (leaf 1208304440340565946931072008296)) (.fork (leaf 460154348287) (leaf 18143082815497))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel)),(carry (dblC h 22 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩,⟨(incC true 19 38 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 138001528610971) (.fork (leaf 679) (leaf 96216999387271))) (.fork (.fork (leaf 54155709) (leaf 1143923699357457876775989264462)) (.fork (leaf 62127843434569) (leaf 136905775440055)))) (.fork (.fork (.fork (leaf 475188568873) (leaf 4571565)) (.fork (leaf 4465183) (leaf 53689057392))) (.fork (.fork (leaf 43433863553039) (leaf 1084492905179650891422031331382)) (.fork (leaf 42951385169) (leaf 66524816023605))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 8 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 29 59 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 39 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4374817) (.fork (leaf 1138976170883411369896697168012) (leaf 4555249))) (.fork (.fork (leaf 123708011454623) (leaf 132504104607917)) (.fork (leaf 123709622395033) (leaf 4407683)))) (.fork (.fork (.fork (leaf 4424137) (leaf 16476112489837125755)) (.fork (leaf 56695539) (leaf 127008962797667))) (.fork (.fork (leaf 54712833) (leaf 132506252353741)) (.fork (leaf 137997233135739) (leaf 58384687))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 5 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) true) (by decide +kernel))⟩,⟨(monoC true 22 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel)),(endC h 22 true (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4555259) (.fork (leaf 100615985504407) (leaf 42280214599))) (.fork (.fork (leaf 92919001391241) (leaf 53385567)) (.fork (leaf 4391297) (leaf 138004750229731)))) (.fork (.fork (.fork (leaf 4522393) (leaf 140200686117023)) (.fork (leaf 124801482776643) (leaf 1188499817268455151218130681952))) (.fork (.fork (leaf 123709085573325) (leaf 4456951)) (.fork (leaf 127004935774343) (leaf 478275953455))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 33, 113] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 140204578824415) (.fork (leaf 70927023743041) (leaf 85214097530899))) (.fork (.fork (leaf 132506789388489) (leaf 55974555)) (.fork (leaf 101717107974297) (leaf 67623924949019)))) (.fork (.fork (.fork (leaf 95118293082253) (leaf 441898509007)) (.fork (leaf 1238016210762704572061983604852) (leaf 39058595863))) (.fork (.fork (leaf 762606125262424593148619816980) (leaf 4506059)) (.fork (leaf 140203773255855) (leaf 1109252612881106658073752371264))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 133605898084451) (.fork (leaf 990405230067978467210733617168) (leaf 451026428647))) (.fork (.fork (leaf 137996964552763) (leaf 4473337)) (.fork (leaf 1049828770395719859609753681960) (leaf 58384753)))) (.fork (.fork (.fork (leaf 4407723) (leaf 841863304062557166928214507588)) (.fork (leaf 139105067032699) (leaf 124807791796355))) (.fork (.fork (leaf 65427989127267) (leaf 4588003)) (.fork (leaf 85222151577731) (leaf 55237185))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 29, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 134702859460661) (.fork (leaf 40266702889) (leaf 109411541508227))) (.fork (.fork (leaf 52642485) (leaf 130306960629963)) (.fork (leaf 911196409186092210183895384112) (leaf 4440477)))) (.fork (.fork (.fork (leaf 57072417) (leaf 131403384938543)) (.fork (leaf 85216110796819) (leaf 136904835670185))) (.fork (.fork (leaf 56154801) (leaf 45099130993)) (.fork (leaf 62127843434573) (leaf 57990033))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel)),⟨(carry (bothC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 0 1 1 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 118] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 24 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 29, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 19 6 (by decide)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4489645) (leaf 1257824460501553204927940493436)) (.fork (leaf 4522453) (leaf 53286355050))) (.fork (.fork (leaf 66524279136309) (leaf 1138976170440675999679115264076)) (.fork (leaf 4489713) (leaf 123705863954585)))) (.fork (.fork (.fork (leaf 97318390276241) (leaf 67626072694811)) (.fork (leaf 119311307448473) (leaf 107212249784323))) (.fork (.fork (leaf 87421577420827) (leaf 127008827564131)) (.fork (leaf 4538849) (leaf 123709085556937))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 72019286745091) (.fork (leaf 4440571) (leaf 114912724066501))) (.fork (.fork (leaf 43435608825863) (leaf 4555237)) (.fork (leaf 454113813233) (leaf 42334217674757)))) (.fork (.fork (.fork (leaf 625) (leaf 767577834835439091427274276902)) (.fork (leaf 92919001325703) (leaf 130306155323469))) (.fork (.fork (leaf 141304224686305) (leaf 62126769446957)) (.fork (leaf 4424089) (leaf 461630923525))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,⟨(incC true 15 31 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 673482905652448238364382052364) (.fork (leaf 140200686117047) (leaf 445120127705))) (.fork (.fork (leaf 1242968575382764907675556167798) (leaf 127005338443943)) (.fork (leaf 58219437) (leaf 136904835915945)))) (.fork (.fork (.fork (leaf 649) (leaf 30239724216359)) (.fork (leaf 139104664461493) (leaf 123708011454617))) (.fork (.fork (leaf 577) (leaf 141303956119769)) (.fork (leaf 4563499) (leaf 4522395))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 91, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56875785) (.fork (leaf 1109271653573455062323789299776) (leaf 46734412161093))) (.fork (.fork (leaf 133606435217507) (leaf 990414902064898750246649167888)) (.fork (leaf 55040553) (leaf 137996964618331)))) (.fork (.fork (.fork (leaf 1049843277800703140339202981928) (leaf 72018481422339)) (.fork (leaf 138005018534011) (leaf 97318389293101))) (.fork (.fork (leaf 134705544192197) (leaf 117110136348821)) (.fork (leaf 4440501) (leaf 121510330736797))))) :=
  ⟨⟨⟨(monoC true 23 6 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 88521357615247) (leaf 1064700371882249584611597336622)) (.fork (leaf 141304358904033) (leaf 62125695688749))) (.fork (.fork (leaf 86322064891931) (leaf 1208304440598833875863278780520)) (.fork (leaf 1010224360840251973481320742936) (leaf 106115557138605)))) (.fork (.fork (.fork (leaf 46173003905) (leaf 113810124972175)) (.fork (leaf 443777786579) (leaf 124806046703747))) (.fork (.fork (leaf 58039191) (leaf 4555261)) (.fork (leaf 119311441272983) (leaf 43433863536647))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bothC h 63 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 29 11 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53762445) (.fork (leaf 4440525) (leaf 138005287166179))) (.fork (.fork (leaf 123705863938201) (leaf 57629541)) (.fork (leaf 99509896421429) (leaf 4465183)))) (.fork (.fork (.fork (leaf 4506057) (leaf 120406926254107)) (.fork (leaf 464584073995) (leaf 47380054034))) (.fork (.fork (leaf 125909316690019) (leaf 132506252353737)) (.fork (leaf 137997098901595) (leaf 4571559))))) :=
  ⟨⟨⟨(monoC true 6 3 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 7 (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 58384705) (.fork (leaf 1158785629363652716749034913876) (leaf 62129454243913))) (.fork (.fork (leaf 135805726941411) (leaf 633)) (.fork (leaf 110512261243017) (leaf 437468783299)))) (.fork (.fork (.fork (leaf 112713163448397) (leaf 66528305913909)) (.fork (leaf 1228113899115955198962762645616) (leaf 141303419248833))) (.fork (.fork (leaf 99517815234611) (leaf 119311441666201)) (.fork (leaf 89619258433539) (leaf 1129071441495734758279226654792))))) :=
  ⟨⟨⟨(endC h 31 true (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 62129856897071) (.fork (leaf 16408563441617887363) (leaf 132507057823917))) (.fork (.fork (leaf 87421711769627) (leaf 56515293)) (.fork (leaf 140200551833759) (leaf 1105924)))) (.fork (.fork (.fork (leaf 1188490447982663666200514658400) (leaf 54499815)) (.fork (leaf 931005867666333557036501762104) (leaf 127005338427527))) (.fork (.fork (leaf 7129) (leaf 85218258296859)) (.fork (leaf 16079760531812474907) (leaf 136904835899561))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 79, 127] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(limitC h true),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 29 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 106115288703129) (leaf 657)) (.fork (leaf 33538661785629) (leaf 53975463))) (.fork (.fork (leaf 4473333) (leaf 473711993635)) (.fork (leaf 103916265447477) (leaf 138003542139035)))) (.fork (.fork (.fork (leaf 109410601984131) (leaf 4489665)) (.fork (leaf 49259331630) (leaf 4407779))) (.fork (.fork (leaf 4456849) (leaf 140204577906811)) (.fork (leaf 841863304062557166928214392852) (leaf 4473257))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 22 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 4522433) (leaf 46734412128261))) (.fork (.fork (leaf 4440547) (leaf 4489617)) (.fork (leaf 101716973625397) (leaf 39729766433)))) (.fork (.fork (.fork (leaf 83022725570691) (leaf 121506572230805)) (.fork (leaf 747768376060085868192602603558) (leaf 70926889590849))) (.fork (.fork (leaf 85214231748627) (leaf 128108474212521)) (.fork (leaf 136902151184565) (leaf 44562194537))))) (.fork (.fork (.fork (leaf 442166977231) (.fork (leaf 56628540203047) (leaf 57842559))) (.fork (.fork (leaf 130303738880045) (leaf 62129454243881)) (.fork (leaf 55597677) (leaf 42548682827)))) (.fork (.fork (.fork (leaf 713101823203087120943374598160) (leaf 130306960629837)) (.fork (leaf 1228109365533442170262822191216) (leaf 470490374939))) (.fork (.fork (leaf 97318524526761) (leaf 107211444477955)) (.fork (leaf 1129071441495734758279360872520) (leaf 16404059292234702979)))))) (.fork (.fork (.fork (.fork (leaf 139104396091565) (.fork (leaf 86322065858587) (leaf 140200551768223))) (.fork (.fork (leaf 54516201) (leaf 130303738617901)) (.fork (leaf 125908377247941) (leaf 51004375112)))) (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (leaf 4473269)) (.fork (leaf 41206341687) (leaf 434381398715))) (.fork (.fork (leaf 105014166282395) (leaf 57236277)) (.fork (leaf 21441080778755) (leaf 1064700371882249584611865772078))))) (.fork (.fork (.fork (leaf 141304358904001) (.fork (leaf 87421576536091) (leaf 59930162339885))) (.fork (.fork (leaf 1010224360840220446634527490072) (leaf 56318661)) (.fork (leaf 103915996946589) (leaf 689)))) (.fork (.fork (.fork (leaf 113811198713999) (leaf 62127843434513)) (.fork (leaf 124806583574659) (leaf 475457037097))) (.fork (.fork (leaf 4588029) (leaf 54225993848)) (.fork (leaf 135804115935383) (leaf 55794309))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407735) (.fork (leaf 43219853397) (leaf 440421933773))) (.fork (.fork (leaf 106113677893777) (leaf 1074605100974805312646807699506)) (.fork (leaf 38118957065) (leaf 99509627953189)))) (.fork (.fork (.fork (leaf 4473219) (leaf 4538825)) (.fork (leaf 46732801187861) (leaf 4399639))) (.fork (.fork (leaf 125909316427875) (leaf 54860307)) (.fork (leaf 95119231787051) (leaf 123709085524113))))) (.fork (.fork (.fork (leaf 137997098901563) (.fork (leaf 1247920940039696207939779362936) (leaf 4440491))) (.fork (.fork (leaf 139105066770555) (leaf 124807926014083)) (.fork (leaf 130307766132963) (leaf 85222285795459)))) (.fork (.fork (.fork (leaf 99516876496949) (leaf 601)) (.fork (leaf 52828443) (leaf 911196409186092210184163819568))) (.fork (.fork (leaf 4489629) (leaf 467537224469)) (.fork (leaf 70926621089857) (leaf 460020114175)))))) (.fork (.fork (.fork (.fork (leaf 673) (.fork (leaf 69823350956079) (leaf 54139323))) (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 44535523155985)) (.fork (leaf 140204444672183) (leaf 89618989211651)))) (.fork (.fork (.fork (leaf 4506029) (leaf 113812943986823)) (.fork (leaf 1005271996146404660473263865878) (leaf 455724622579))) (.fork (.fork (leaf 25840603766799) (leaf 42817151055)) (.fork (leaf 35737953542185) (leaf 123710025097375))))) (.fork (.fork (.fork (.fork (leaf 53598585) (leaf 1138971334737397541162416439372)) (.fork (leaf 4506097) (leaf 106113677910161))) (.fork (.fork (leaf 470893077275) (leaf 132503030833321)) (.fork (leaf 67626072629275) (leaf 107213323526147)))) (.fork (.fork (.fork (leaf 102815008776219) (leaf 141304358510783)) (.fork (leaf 4563499) (leaf 54696447))) (.fork (.fork (leaf 132505178579145) (leaf 58384681)) (.fork (leaf 72020360486915) (leaf 97318390046765)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489723) (.fork (leaf 1158785629363652716748094996564) (leaf 51809779796))) (.fork (.fork (leaf 4588005) (leaf 42334217805837)) (.fork (leaf 110511187370119) (leaf 435992208065)))) (.fork (.fork (.fork (leaf 57285435) (leaf 4407727)) (.fork (leaf 141304224686273) (leaf 62125695672337))) (.fork (.fork (leaf 4456857) (leaf 106115691307167)) (.fork (leaf 124801751244899) (leaf 54352341))))) (.fork (.fork (.fork (leaf 4587983) (.fork (leaf 62127843418129) (leaf 1242968575382764907675556429942))) (.fork (.fork (leaf 100616656707719) (leaf 476933612333)) (.fork (leaf 131404458746027) (leaf 70927023808577)))) (.fork (.fork (.fork (leaf 15976165094388424707) (leaf 128108608430249)) (.fork (leaf 106115288719541) (leaf 43756789853))) (.fork (.fork (leaf 67624059232283) (leaf 94018647187587)) (.fork (leaf 123708011454609) (leaf 4571523)))))) (.fork (.fork (.fork (.fork (leaf 4440523) (.fork (leaf 140203773452463) (leaf 4538779))) (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 48453926946)) (.fork (leaf 129207851573347) (leaf 990414902064831194602836918288)))) (.fork (.fork (.fork (leaf 137996964618299) (leaf 4424185)) (.fork (leaf 1049843277505555235159850156072) (leaf 4571561))) (.fork (.fork (leaf 139105067229307) (leaf 4571585)) (.fork (leaf 49796268086) (leaf 4506083))))) (.fork (.fork (.fork (leaf 4538769) (.fork (leaf 55220799) (leaf 134702591025205))) (.fork (.fork (leaf 40132468775) (leaf 138003407790235)) (.fork (leaf 1020129090227928585098253926428) (leaf 57056031)))) (.fork (.fork (.fork (leaf 747749031476021552104815771662) (leaf 70926889525313)) (.fork (leaf 85216110829595) (leaf 136905372803241))) (.fork (.fork (leaf 18143082831881) (leaf 136901614280873)) (.fork (leaf 44964896879) (leaf 56628540137479))))))) (.fork (.fork (.fork (.fork (.fork (leaf 44535523156041) (.fork (leaf 4440533) (leaf 66527500754985))) (.fork (.fork (leaf 55614063) (leaf 42682916941)) (.fork (leaf 31339772813353) (leaf 53565813)))) (.fork (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 88521357598865)) (.fork (leaf 57465681) (leaf 22541129293831))) (.fork (.fork (leaf 132503030849709) (leaf 67626206978075)) (.fork (leaf 123709622493337) (leaf 107211712913411))))) (.fork (.fork (.fork (leaf 703197093815532109814848192524) (.fork (leaf 1129066605497276867736515969096) (leaf 16480603444543774819))) (.fork (.fork (leaf 130307497500845) (leaf 120407060602907)) (.fork (leaf 792339658304644129070137147440) (leaf 732911281978543932467369525284)))) (.fork (.fork (.fork (leaf 123709085573265) (leaf 72022507954179)) (.fork (leaf 130303739125805) (leaf 1252872095844639916863203786938))) (.fork (.fork (leaf 51407077454) (leaf 4473317)) (.fork (leaf 453979579121) (leaf 42334217707533)))))) (.fork (.fork (.fork (.fork (leaf 623) (.fork (leaf 92918464454791) (leaf 53205321))) (.fork (.fork (leaf 105014032031895) (leaf 1064685864255900868649226977326)) (.fork (leaf 141304224751841) (leaf 62125695672361)))) (.fork (.fork (.fork (leaf 16516610251866202171) (leaf 4473321)) (.fork (leaf 1010214688548219814063071363096) (leaf 461496689413))) (.fork (.fork (leaf 106115691372719) (leaf 42686259806)) (.fork (leaf 4489679) (leaf 44535388905489))))) (.fork (.fork (.fork (.fork (leaf 100617059377319) (leaf 58203051)) (.fork (leaf 457201197817) (leaf 55528894341157))) (.fork (.fork (leaf 4587981) (leaf 136905641205941)) (.fork (leaf 106113677861009) (leaf 57662313)))) (.fork (.fork (.fork (leaf 575) (leaf 4530727)) (.fork (leaf 140203907735727) (leaf 4440475))) (.fork (.fork (leaf 48051224604) (leaf 127008828317795)) (.fork (leaf 990414902064898750246514917392) (leaf 137997233119323))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1247920940039705221736103870584) (.fork (leaf 1049843277800734667185862017064) (leaf 58384725))) (.fork (.fork (leaf 4555179) (leaf 140204578660475)) (.fork (leaf 95115071037453) (leaf 117111747322053)))) (.fork (.fork (.fork (leaf 50601672770) (leaf 99516339658901)) (.fork (leaf 1079557465668652625655670014100) (leaf 4972718))) (.fork (.fork (leaf 139103322218653) (leaf 53008689)) (.fork (leaf 911196409186092210184164016208) (leaf 4571549))))) (.fork (.fork (.fork (leaf 141304358969569) (.fork (leaf 35737416622125) (leaf 85218258542619))) (.fork (.fork (leaf 15940171481205268579) (leaf 138001260109979)) (.fork (leaf 45636067449) (leaf 443643552467)))) (.fork (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 124805644050563)) (.fork (leaf 58022805) (leaf 4489725))) (.fork (.fork (leaf 53823291506) (leaf 641)) (.fork (leaf 128106594902153) (leaf 123709890896077)))))) (.fork (.fork (.fork (.fork (leaf 4588017) (.fork (leaf 88521223381137) (leaf 57613155))) (.fork (.fork (leaf 22541129293829) (leaf 132503030833297)) (.fork (leaf 136904298930329) (leaf 4432411)))) (.fork (.fork (.fork (leaf 4456905) (leaf 120406926319643)) (.fork (leaf 464449839883) (leaf 129207986053219))) (.fork (.fork (leaf 448207512287) (leaf 123709085556881)) (.fork (leaf 137997098901619) (leaf 58384693))))) (.fork (.fork (.fork (leaf 4588027) (.fork (leaf 52212482138) (leaf 95117218521101))) (.fork (.fork (leaf 631) (leaf 110511187435657)) (.fork (leaf 437334549187) (leaf 121509793800269)))) (.fork (.fork (.fork (leaf 1228113899115946189564484649072) (leaf 4506031)) (.fork (leaf 141303956250817) (leaf 76425118900227))) (.fork (.fork (leaf 138004481728715) (leaf 4538777)) (.fork (leaf 105015642808479) (leaf 124801482776611))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417153937504) (.fork (leaf 132505178595533) (leaf 62127843385361))) (.fork (.fork (leaf 100617059360903) (leaf 58399683)) (.fork (leaf 96218744217647) (leaf 140204578824383)))) (.fork (.fork (.fork (leaf 85214097530891) (leaf 70926621089897)) (.fork (leaf 132506789388457) (leaf 136901614297269))) (.fork (.fork (leaf 67623924883483) (leaf 112711552868493)) (.fork (leaf 53959077) (leaf 473577759523))))) (.fork (.fork (.fork (leaf 583) (.fork (leaf 101716972740661) (leaf 83022322917507))) (.fork (.fork (leaf 1223161534422098876556561989742) (leaf 88521223397517)) (.fork (leaf 56908557) (leaf 4424129)))) (.fork (.fork (.fork (leaf 48856629288) (leaf 133605897822307)) (.fork (leaf 55073325) (leaf 4497955))) (.fork (.fork (leaf 4424105) (leaf 58384761)) (.fork (leaf 4555177) (leaf 140204713140347)))))) (.fork (.fork (.fork (.fork (leaf 4555201) (.fork (leaf 4473315) (leaf 4506001))) (.fork (.fork (leaf 101716973494325) (leaf 593)) (.fork (leaf 91818818592899) (leaf 121506572230797)))) (.fork (.fork (.fork (leaf 105015105871919) (leaf 4432411)) (.fork (leaf 747768374289135386171611070478) (leaf 85214231748619))) (.fork (.fork (leaf 136905372803273) (leaf 101716973658265)) (.fork (leaf 665) (leaf 35738356211759))))) (.fork (.fork (.fork (.fork (leaf 141302345244833) (leaf 473846227747)) (.fork (leaf 1059748007188411278803332268172) (leaf 52883652708))) (.fork (.fork (leaf 100615985488007) (leaf 455456154355)) (.fork (leaf 635) (leaf 35737953558581)))) (.fork (.fork (.fork (leaf 437603017411) (leaf 68727329169461)) (.fork (leaf 1228113899115955198964373258352) (leaf 57449295))) (.fork (.fork (leaf 106114751783085) (leaf 80823433846787)) (.fork (leaf 1129071441495703231432567619656) (leaf 16516663028425121947)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132507057627309) (.fork (leaf 86322065793051) (leaf 56531679))) (.fork (.fork (leaf 792339658304644129070137081888) (leaf 54532587)) (.fork (leaf 1044890913106887354177939357734) (leaf 103915460059181)))) (.fork (.fork (.fork (leaf 138004481663099) (leaf 4424165)) (.fork (leaf 55401045) (leaf 4522421))) (.fork (.fork (leaf 615) (leaf 139103053652125)) (.fork (leaf 35736342732817) (leaf 114912724033613))))) (.fork (.fork (.fork (leaf 141304358772929) (.fork (leaf 35737416605737) (leaf 102814739554331))) (.fork (.fork (leaf 1010224360840251973481320841240) (leaf 139100905971885)) (.fork (leaf 124801482793059) (leaf 5014110)))) (.fork (.fork (.fork (leaf 96217938911367) (leaf 4407759)) (.fork (leaf 99517413531813) (leaf 58186665))) (.fork (.fork (leaf 141304358985975) (leaf 54494462076)) (.fork (leaf 4407703) (leaf 457066963705)))))) (.fork (.fork (.fork (.fork (leaf 4456887) (.fork (leaf 645) (leaf 53778831))) (.fork (.fork (leaf 29140078370853) (leaf 4506061)) (.fork (leaf 66528440279095) (leaf 138005018599603)))) (.fork (.fork (.fork (leaf 57645927) (leaf 40134925950981)) (.fork (leaf 569) (leaf 4497955))) (.fork (.fork (leaf 4587977) (leaf 132507192058031)) (.fork (leaf 1015176725534081272640691126410) (leaf 464718308107))))) (.fork (.fork (.fork (.fork (leaf 46732801122309) (leaf 54876693)) (.fork (leaf 137997233119347) (leaf 140204578857083))) (.fork (.fork (leaf 124808194449539) (leaf 57731273482279)) (.fork (leaf 134705812644067) (leaf 98416693764227)))) (.fork (.fork (.fork (leaf 55253571) (leaf 134702322458677)) (.fork (leaf 40669405231) (leaf 139103322218701))) (.fork (.fork (leaf 35736342749201) (leaf 911196408632676376074215096368)) (.fork (leaf 4522397) (leaf 57088803))))))) (.fork (.fork (.fork (.fork (.fork (leaf 105015105675311) (.fork (leaf 66526426865737) (leaf 16408510665058967587))) (.fork (.fork (leaf 56171187) (leaf 138001394393243)) (.fork (leaf 45501833335) (leaf 87420906365063)))) (.fork (.fork (.fork (leaf 443509318355) (leaf 1143928535060736335292688089166)) (.fork (leaf 58006419) (leaf 4555181))) (.fork (.fork (leaf 4440573) (leaf 4587989)) (.fork (leaf 62129454227497) (leaf 1084509830362490931464203714614))))) (.fork (.fork (.fork (leaf 639) (.fork (leaf 140202833862815) (leaf 1138976170883411369896697167948))) (.fork (.fork (leaf 4530727) (leaf 123705863954577)) (.fork (leaf 40134925950983) (leaf 106114751766673)))) (.fork (.fork (.fork (leaf 136904298930377) (leaf 955748349207967563039883952259)) (.fork (leaf 136904835801289) (leaf 16480616639220310139))) (.fork (.fork (leaf 120407194820635) (leaf 46843117578)) (.fork (leaf 4588001) (leaf 448073278175)))))) (.fork (.fork (.fork (.fork (leaf 114912724066449) (.fork (leaf 4407719) (leaf 58384685))) (.fork (.fork (leaf 72022507970563) (leaf 130304007577645)) (.fork (leaf 4522491) (leaf 131407277777123)))) (.fork (.fork (.fork (leaf 87421443301511) (leaf 110512261111943)) (.fork (leaf 130306960629957) (leaf 141304224555201))) (.fork (.fork (leaf 138004616012003) (leaf 4473241)) (.fork (leaf 140200686117039) (leaf 124802288115811))))) (.fork (.fork (.fork (.fork (leaf 1188499817268446144018875940960) (leaf 445254361817)) (.fork (leaf 931005867666333555936184696888) (leaf 4407799))) (.fork (.fork (leaf 58383297) (leaf 105015105904687)) (.fork (leaf 140204578889919) (leaf 85214231765019)))) (.fork (.fork (.fork (leaf 15971660945005240323) (leaf 136905372803301)) (.fork (leaf 55958169) (leaf 101717107974313))) (.fork (.fork (leaf 653) (leaf 67624193450011)) (.fork (leaf 111610833232003) (leaf 53942691)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56628003282983) (.fork (leaf 134705544077493) (leaf 99513654485013))) (.fork (.fork (leaf 4596271) (leaf 4571547)) (.fork (leaf 56892171) (leaf 1109271653573455062324326301760)))) (.fork (.fork (.fork (leaf 129207851311203) (leaf 55056939)) (.fork (leaf 137996964552795) (leaf 4456953))) (.fork (.fork (leaf 1049843277800734667185996464168) (leaf 1054795642494563965795006758954)) (.fork (leaf 841863303177095435342177665044) (leaf 139105067163771))))) (.fork (.fork (.fork (leaf 95115071070253) (.fork (leaf 4596271) (leaf 61029942616163))) (.fork (.fork (leaf 4571537) (leaf 103915996749877)) (.fork (leaf 599) (leaf 123709890928845)))) (.fork (.fork (.fork (leaf 91819355463811) (leaf 911196409186092209084383756336)) (.fork (leaf 4456943) (leaf 85218258313243))) (.fork (.fork (leaf 132506789159081) (leaf 56138415)) (.fork (leaf 136901614280857) (leaf 671)))))) (.fork (.fork (.fork (.fork (leaf 473980461859) (.fork (leaf 74225826193411) (leaf 4440493))) (.fork (.fork (leaf 4473301) (leaf 57731273269289)) (.fork (leaf 455590388467) (leaf 1084509830362490931463398277174)))) (.fork (.fork (.fork (leaf 5218380) (leaf 53582199)) (.fork (leaf 4456945) (leaf 106113677910169))) (.fork (.fork (leaf 470758843163) (leaf 40133315338247)) (.fork (leaf 106114751766697) (leaf 67626341195803))))) (.fork (.fork (.fork (leaf 89620063739907) (.fork (leaf 1129071441495734758279361364040) (leaf 16476099295160590435))) (.fork (.fork (leaf 139104127393965) (leaf 87421577486363)) (.fork (leaf 125909315919971) (leaf 46440415236)))) (.fork (.fork (.fork (leaf 792339655980340863884071403552) (leaf 4522465)) (.fork (leaf 54680061) (leaf 58384669))) (.fork (.fork (leaf 72018749874179) (leaf 97318390243373)) (.fork (leaf 4407803) (leaf 4506085))))))) (.fork (.fork (.fork (.fork (.fork (leaf 55433817) (.fork (leaf 41877512257) (leaf 110510650499207))) (.fork (.fork (leaf 435857973953) (leaf 121510062301261)) (.fork (leaf 122606218076311) (leaf 57269049)))) (.fork (.fork (.fork (leaf 1064700371882249584611865968782) (leaf 141304224751809)) (.fork (leaf 35737416605713) (leaf 16512106102483017787))) (.fork (.fork (leaf 4506089) (leaf 56351433)) (.fork (leaf 106115691372703) (leaf 5218911))))) (.fork (.fork (.fork (leaf 113811198828687) (.fork (leaf 54335955) (leaf 4506063))) (.fork (.fork (leaf 96218610196615) (leaf 476799378221)) (.fork (leaf 136904835915977) (leaf 4522391)))) (.fork (.fork (.fork (leaf 43488321625) (leaf 85221614641283)) (.fork (leaf 440690401997) (leaf 827006209390692394298373619726))) (.fork (.fork (leaf 123705863905425) (leaf 472369652513)) (.fork (leaf 38655893521) (leaf 4538755)))))) (.fork (.fork (.fork (.fork (leaf 114912858317003) (.fork (leaf 1109271653573446052925511303232) (leaf 48185458718))) (.fork (.fork (leaf 127008828055651) (leaf 990414902064898750246649135120)) (.fork (leaf 137997233119291) (leaf 1247920940039705221737177612408)))) (.fork (.fork (.fork (leaf 4571563) (leaf 742796666782183246296282071052)) (.fork (leaf 125907840344261) (leaf 130307497681093))) (.fork (.fork (leaf 117110136316053) (leaf 467805692693)) (.fork (leaf 8246941245443) (leaf 141304358969537))))) (.fork (.fork (.fork (.fork (leaf 26941189365777) (leaf 62129722466349)) (.fork (leaf 15935667331822084195) (leaf 1208304440598833875863278518376))) (.fork (.fork (leaf 1010224360840251973481186525208) (leaf 138001260044443)) (.fork (leaf 681) (leaf 96217938927759)))) (.fork (.fork (.fork (leaf 124805778268291) (leaf 475322802985)) (.fork (leaf 4522493) (leaf 55777923))) (.fork (.fork (leaf 66524279119913) (leaf 53746059)) (.fork (leaf 138005152948451) (leaf 106113677893785)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 40133315338245) (.fork (leaf 99513654485043) (leaf 136903761928345))) (.fork (.fork (leaf 4440451) (leaf 4473289)) (.fork (leaf 56711925) (leaf 47245819920)))) (.fork (.fork (.fork (leaf 133606032564323) (leaf 132505178579089)) (.fork (leaf 137997098901611) (leaf 58384695))) (.fork (.fork (leaf 1158778375661147563935220793428) (leaf 66528037642343)) (.fork (leaf 128108608643239) (leaf 42414448713))))) (.fork (.fork (.fork (leaf 110512261177481) (.fork (leaf 53401953) (leaf 141303956119745))) (.fork (.fork (leaf 136903762043081) (leaf 80823165411331)) (.fork (leaf 62129856897103) (leaf 138004481728683)))) (.fork (.fork (.fork (leaf 4571545) (leaf 56498907)) (.fork (leaf 140200551833775) (leaf 124802288148579))) (.fork (.fork (leaf 133) (leaf 1188499817268455153417690808416)) (.fork (leaf 931005867666333557036501631032) (leaf 4522487)))))) (.fork (.fork (.fork (.fork (leaf 127005875364007) (.fork (leaf 478410187567) (leaf 131403384971311))) (.fork (.fork (leaf 140204578693311) (leaf 85216110813211)) (.fork (leaf 4407751) (leaf 16084264681195659291)))) (.fork (.fork (.fork (leaf 136904835899593) (leaf 55990941)) (.fork (leaf 106115288703145) (leaf 44025258081))) (.fork (.fork (leaf 35738221977645) (leaf 112711552966797)) (.fork (leaf 442032743119) (leaf 56627600613383))))) (.fork (.fork (.fork (.fork (leaf 4440565) (leaf 57826173)) (.fork (leaf 134702322573365) (leaf 134702322065461))) (.fork (.fork (leaf 91818415939715) (leaf 121506840682651)) (.fork (leaf 4456897) (leaf 1193447346517305449837751713954)))) (.fork (.fork (.fork (leaf 4424081) (leaf 451160662759)) (.fork (leaf 139105066262651) (leaf 4522489))) (.fork (.fork (leaf 4456873) (leaf 70925010083873)) (.fork (leaf 1138976170883411369896294056012) (leaf 470624609051))))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318524526737) (.fork (leaf 89619526868995) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 62129856700463) (leaf 16512158879041937563)) (.fork (leaf 139104127590573) (leaf 102814874558491)))) (.fork (.fork (.fork (leaf 792339658304644129070137147424) (leaf 4456929)) (.fork (leaf 1044890913106860332580175134758) (leaf 58384657))) (.fork (.fork (leaf 72020360470531) (leaf 4440549)) (.fork (leaf 55417431) (leaf 24740957921293))))) (.fork (.fork (.fork (leaf 4555189) (.fork (leaf 41743278143) (leaf 84122371432583))) (.fork (.fork (leaf 53188935) (leaf 87421577519247)) (.fork (leaf 57252663) (leaf 141304224751857)))) (.fork (.fork (.fork (leaf 26941055115281) (leaf 950815326183454880137596502112)) (.fork (leaf 1010224359954776731096469012504) (leaf 56335047))) (.fork (.fork (leaf 5014111) (leaf 113810124955783)) (.fork (leaf 54319569) (leaf 62127843418185)))))) (.fork (.fork (.fork (.fork (leaf 1242968575345848894931856703606) (.fork (leaf 125906229502117) (leaf 476665144109))) (.fork (.fork (leaf 141304358985967) (leaf 1124119076801887445271303995462)) (.fork (leaf 54628696190) (leaf 132506789404873)))) (.fork (.fork (.fork (leaf 55810695) (leaf 4473271)) (.fork (leaf 440556167885) (leaf 29140078338053))) (.fork (.fork (leaf 4538829) (leaf 139104933028021)) (.fork (leaf 123708011454621) (leaf 472235418401))))) (.fork (.fork (.fork (.fork (leaf 4440499) (leaf 51132995575837)) (.fork (leaf 38521659407) (leaf 4505987))) (.fork (.fork (leaf 1134023806189564056888371396682) (leaf 140203907735759)) (.fork (leaf 4407707) (leaf 54893079)))) (.fork (.fork (.fork (leaf 132506252353681) (leaf 137997233119339)) (.fork (leaf 58384719) (leaf 4506027))) (.fork (.fork (leaf 140204578791547) (leaf 124808731320451)) (.fork (leaf 65428391780451) (leaf 50467438656))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108474425541) (.fork (leaf 134702322327605) (leaf 4972590))) (.fork (.fork (leaf 123709890863261) (leaf 911196409186092210184164016176)) (.fork (leaf 4538781) (leaf 467671458581)))) (.fork (.fork (.fork (leaf 131404458745903) (leaf 141304358969585)) (.fork (leaf 26941189365801) (leaf 136905775325399))) (.fork (.fork (leaf 16404006515675783203) (leaf 1208304440340565946931072008296)) (.fork (leaf 460154348287) (leaf 18143082815497))))) (.fork (.fork (.fork (leaf 138001528610971) (.fork (leaf 679) (leaf 96216999387271))) (.fork (.fork (leaf 54155709) (leaf 1143923699357457876775989264462)) (.fork (leaf 62127843434569) (leaf 136905775440055)))) (.fork (.fork (.fork (leaf 475188568873) (leaf 4571565)) (.fork (leaf 4465183) (leaf 53689057392))) (.fork (.fork (leaf 43433863553039) (leaf 1084492905179650891422031331382)) (.fork (leaf 42951385169) (leaf 66524816023605)))))) (.fork (.fork (.fork (.fork (leaf 4374817) (.fork (leaf 1138976170883411369896697168012) (leaf 4555249))) (.fork (.fork (leaf 123708011454623) (leaf 132504104607917)) (.fork (leaf 123709622395033) (leaf 4407683)))) (.fork (.fork (.fork (leaf 4424137) (leaf 16476112489837125755)) (.fork (leaf 56695539) (leaf 127008962797667))) (.fork (.fork (leaf 54712833) (leaf 132506252353741)) (.fork (leaf 137997233135739) (leaf 58384687))))) (.fork (.fork (.fork (leaf 4555259) (.fork (leaf 100615985504407) (leaf 42280214599))) (.fork (.fork (leaf 92919001391241) (leaf 53385567)) (.fork (leaf 4391297) (leaf 138004750229731)))) (.fork (.fork (.fork (leaf 4522393) (leaf 140200686117023)) (.fork (leaf 124801482776643) (leaf 1188499817268455151218130681952))) (.fork (.fork (leaf 123709085573325) (leaf 4456951)) (.fork (leaf 127004935774343) (leaf 478275953455))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140204578824415) (.fork (leaf 70927023743041) (leaf 85214097530899))) (.fork (.fork (leaf 132506789388489) (leaf 55974555)) (.fork (leaf 101717107974297) (leaf 67623924949019)))) (.fork (.fork (.fork (leaf 95118293082253) (leaf 441898509007)) (.fork (leaf 1238016210762704572061983604852) (leaf 39058595863))) (.fork (.fork (leaf 762606125262424593148619816980) (leaf 4506059)) (.fork (leaf 140203773255855) (leaf 1109252612881106658073752371264))))) (.fork (.fork (.fork (leaf 133605898084451) (.fork (leaf 990405230067978467210733617168) (leaf 451026428647))) (.fork (.fork (leaf 137996964552763) (leaf 4473337)) (.fork (leaf 1049828770395719859609753681960) (leaf 58384753)))) (.fork (.fork (.fork (leaf 4407723) (leaf 841863304062557166928214507588)) (.fork (leaf 139105067032699) (leaf 124807791796355))) (.fork (.fork (leaf 65427989127267) (leaf 4588003)) (.fork (leaf 85222151577731) (leaf 55237185)))))) (.fork (.fork (.fork (.fork (leaf 134702859460661) (.fork (leaf 40266702889) (leaf 109411541508227))) (.fork (.fork (leaf 52642485) (leaf 130306960629963)) (.fork (leaf 911196409186092210183895384112) (leaf 4440477)))) (.fork (.fork (.fork (leaf 57072417) (leaf 131403384938543)) (.fork (leaf 85216110796819) (leaf 136904835670185))) (.fork (.fork (leaf 56154801) (leaf 45099130993)) (.fork (leaf 62127843434573) (leaf 57990033))))) (.fork (.fork (.fork (.fork (leaf 4489645) (leaf 1257824460501553204927940493436)) (.fork (leaf 4522453) (leaf 53286355050))) (.fork (.fork (leaf 66524279136309) (leaf 1138976170440675999679115264076)) (.fork (leaf 4489713) (leaf 123705863954585)))) (.fork (.fork (.fork (leaf 97318390276241) (leaf 67626072694811)) (.fork (leaf 119311307448473) (leaf 107212249784323))) (.fork (.fork (leaf 87421577420827) (leaf 127008827564131)) (.fork (leaf 4538849) (leaf 123709085556937)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72019286745091) (.fork (leaf 4440571) (leaf 114912724066501))) (.fork (.fork (leaf 43435608825863) (leaf 4555237)) (.fork (leaf 454113813233) (leaf 42334217674757)))) (.fork (.fork (.fork (leaf 625) (leaf 767577834835439091427274276902)) (.fork (leaf 92919001325703) (leaf 130306155323469))) (.fork (.fork (leaf 141304224686305) (leaf 62126769446957)) (.fork (leaf 4424089) (leaf 461630923525))))) (.fork (.fork (.fork (leaf 673482905652448238364382052364) (.fork (leaf 140200686117047) (leaf 445120127705))) (.fork (.fork (leaf 1242968575382764907675556167798) (leaf 127005338443943)) (.fork (leaf 58219437) (leaf 136904835915945)))) (.fork (.fork (.fork (leaf 649) (leaf 30239724216359)) (.fork (leaf 139104664461493) (leaf 123708011454617))) (.fork (.fork (leaf 577) (leaf 141303956119769)) (.fork (leaf 4563499) (leaf 4522395)))))) (.fork (.fork (.fork (.fork (leaf 56875785) (.fork (leaf 1109271653573455062323789299776) (leaf 46734412161093))) (.fork (.fork (leaf 133606435217507) (leaf 990414902064898750246649167888)) (.fork (leaf 55040553) (leaf 137996964618331)))) (.fork (.fork (.fork (leaf 1049843277800703140339202981928) (leaf 72018481422339)) (.fork (leaf 138005018534011) (leaf 97318389293101))) (.fork (.fork (leaf 134705544192197) (leaf 117110136348821)) (.fork (leaf 4440501) (leaf 121510330736797))))) (.fork (.fork (.fork (.fork (leaf 88521357615247) (leaf 1064700371882249584611597336622)) (.fork (leaf 141304358904033) (leaf 62125695688749))) (.fork (.fork (leaf 86322064891931) (leaf 1208304440598833875863278780520)) (.fork (leaf 1010224360840251973481320742936) (leaf 106115557138605)))) (.fork (.fork (.fork (leaf 46173003905) (leaf 113810124972175)) (.fork (leaf 443777786579) (leaf 124806046703747))) (.fork (.fork (leaf 58039191) (leaf 4555261)) (.fork (leaf 119311441272983) (leaf 43433863536647))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53762445) (.fork (leaf 4440525) (leaf 138005287166179))) (.fork (.fork (leaf 123705863938201) (leaf 57629541)) (.fork (leaf 99509896421429) (leaf 4465183)))) (.fork (.fork (.fork (leaf 4506057) (leaf 120406926254107)) (.fork (leaf 464584073995) (leaf 47380054034))) (.fork (.fork (leaf 125909316690019) (leaf 132506252353737)) (.fork (leaf 137997098901595) (leaf 4571559))))) (.fork (.fork (.fork (leaf 58384705) (.fork (leaf 1158785629363652716749034913876) (leaf 62129454243913))) (.fork (.fork (leaf 135805726941411) (leaf 633)) (.fork (leaf 110512261243017) (leaf 437468783299)))) (.fork (.fork (.fork (leaf 112713163448397) (leaf 66528305913909)) (.fork (leaf 1228113899115955198962762645616) (leaf 141303419248833))) (.fork (.fork (leaf 99517815234611) (leaf 119311441666201)) (.fork (leaf 89619258433539) (leaf 1129071441495734758279226654792)))))) (.fork (.fork (.fork (.fork (leaf 62129856897071) (.fork (leaf 16408563441617887363) (leaf 132507057823917))) (.fork (.fork (leaf 87421711769627) (leaf 56515293)) (.fork (leaf 140200551833759) (leaf 1105924)))) (.fork (.fork (.fork (leaf 1188490447982663666200514658400) (leaf 54499815)) (.fork (leaf 931005867666333557036501762104) (leaf 127005338427527))) (.fork (.fork (leaf 7129) (leaf 85218258296859)) (.fork (leaf 16079760531812474907) (leaf 136904835899561))))) (.fork (.fork (.fork (.fork (leaf 106115288703129) (leaf 657)) (.fork (leaf 33538661785629) (leaf 53975463))) (.fork (.fork (leaf 4473333) (leaf 473711993635)) (.fork (leaf 103916265447477) (leaf 138003542139035)))) (.fork (.fork (.fork (leaf 109410601984131) (leaf 4489665)) (.fork (leaf 49259331630) (leaf 4407779))) (.fork (.fork (leaf 4456849) (leaf 140204577906811)) (.fork (leaf 841863304062557166928214392852) (leaf 4473257)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h ori sub fit,bLLLLLR h ori sub fit⟩,⟨bLLLLRL h ori sub fit,bLLLLRR h ori sub fit⟩⟩,⟨⟨bLLLRLL h ori sub fit,bLLLRLR h ori sub fit⟩,⟨bLLLRRL h ori sub fit,bLLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h ori sub fit,bLLRLLR h ori sub fit⟩,⟨bLLRLRL h ori sub fit,bLLRLRR h ori sub fit⟩⟩,⟨⟨bLLRRLL h ori sub fit,bLLRRLR h ori sub fit⟩,⟨bLLRRRL h ori sub fit,bLLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h ori sub fit,bLRLLLR h ori sub fit⟩,⟨bLRLLRL h ori sub fit,bLRLLRR h ori sub fit⟩⟩,⟨⟨bLRLRLL h ori sub fit,bLRLRLR h ori sub fit⟩,⟨bLRLRRL h ori sub fit,bLRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h ori sub fit,bLRRLLR h ori sub fit⟩,⟨bLRRLRL h ori sub fit,bLRRLRR h ori sub fit⟩⟩,⟨⟨bLRRRLL h ori sub fit,bLRRRLR h ori sub fit⟩,⟨bLRRRRL h ori sub fit,bLRRRRR h ori sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h ori sub fit,bRLLLLR h ori sub fit⟩,⟨bRLLLRL h ori sub fit,bRLLLRR h ori sub fit⟩⟩,⟨⟨bRLLRLL h ori sub fit,bRLLRLR h ori sub fit⟩,⟨bRLLRRL h ori sub fit,bRLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h ori sub fit,bRLRLLR h ori sub fit⟩,⟨bRLRLRL h ori sub fit,bRLRLRR h ori sub fit⟩⟩,⟨⟨bRLRRLL h ori sub fit,bRLRRLR h ori sub fit⟩,⟨bRLRRRL h ori sub fit,bRLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h ori sub fit,bRRLLLR h ori sub fit⟩,⟨bRRLLRL h ori sub fit,bRRLLRR h ori sub fit⟩⟩,⟨⟨bRRLRLL h ori sub fit,bRRLRLR h ori sub fit⟩,⟨bRRLRRL h ori sub fit,bRRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h ori sub fit,bRRRLLR h ori sub fit⟩,⟨bRRRLRL h ori sub fit,bRRRLRR h ori sub fit⟩⟩,⟨⟨bRRRRLL h ori sub fit,bRRRRLR h ori sub fit⟩,⟨bRRRRRL h ori sub fit,bRRRRRR h ori sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [185757470720,984185451737702101558333455,61012657446417443157702017767968809,15575365796859947,868114404225655702935146557,65212574134726567180014444449882,127596536662731886687,955101107435453978611813,3961659608259595000986059673703,958347734392426859696232,1611688953327247546187051329411645689663602,14383355602767987,116292382422731106390136,8451416384296620163979120763,2520761214370643857659362973193361171407852240965779,8451416384296690532723298453,126803903128046244000,147384471713,109803245730,3822993396831870252159535780010,36775956651,38386765996,38923702445,40534511790,43219194031,44830003376,45366939825,49125494962,51273240755,51810177204,53420986549,53957922998,54494859447,55568732344,56105668793,57179541690,58253414587,59327287484,60401160381,62548906174,64159715519,64696651968,66307461313,66844397762,68992143555,170744811716,968393193505261845844165,971639856491031745892550,1895449268423,1901354979528,1907260625097,8451390126077147916300030173,127989809984170758367,70363060031578063471875343061225,15624128417435897,1038482444534174224814333,8507328170868614942659023128,567325449876820817689173205617578309,303476245283290184458277194,955101557795416715661643,1761687081293,65232436786385990002377797505362,120541450580,120540664150,122688147800,170726461785,305741993610885359085577106872766697818,150605435227,123761889629,148996395358,145238757729,124298760546,93546141322454630607524528180994954336668687929702,146312434023,86238722273439383881367815941645631050595296612720,147384996209,37322139533397152902651340084777333,11285402223239670384301947193776450393843700090,11285402223239670384301947193794464793963794814,149531693439,955102134256169019085184,265865153430275551564107400766810493313,281811264703101614960239757234191733122,281811021314179117142555161706762604931,129132171653,149533659526,133426352519,37971087502987729356439623719227787,114098213260,118260847290719539598,146526066145070976717720180980714884182208438309270,117432083801528930711,281815159004974887521045105129060307353,4377160366511079666586123564623488717221,121503834853592469927,1067758166901480737437592079546252104007646618968302090546134023116780204488698999014258778313508066230810716574159,71444129934588434864393017301529848693271942415911360580705601724928193396231996288229913767079746371924859809004756505087]
def s1 := Replay.carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 591678852596301580460240919398130335635924498016782926134917908147234101304076136159912170812283565227343961281591844311057399361021631653695111213720634468842872074720019484265309361161190232714317054525313193356826793070530752154223789300826556998626250940815564494135749722011862911868914089774956865605160138047528539911895723582912563409970296190101143520744963665682234576434975527045096917866141101579542580243206877221337350850304270024025508256575943424922060890676986983713654847466594257830354819659720789380989165339280410658725063376501871936346517201216457557242368432560759132125954769891865856883067109829198953833461088764526830215128364313253342394165798251378859671234056043246540056458616432637418058738871756332473413616634184184749363510190095733119161104043124045508817924332103399157383482617757051190367135105048148126287503551258987645626230647751992160534756354022473014104463620523537356716759662970068254945048074540564503109169384943166410456329358585304914684206961886602958251156559045832955950308321405787604038882259343765011686866991449644530466481650432500208333564746429088737453249273124497404505127406726657532586224282176385139083726210609459036215243746652676345890300703680599687878541927222767973330716532387349731409740624069228954777137988572577714493988307705689017428172398870898959889937508255542144262107895564676406102158761467485709742126318984309307838303967824231522596912995393350870976792843274941004033618403468280844749369696704528442712112775809083438913576042446625693064223265061008907058176397642923808635461275744196014205529035348192646370579035297411331040347653947255943086120621361533529274295932687586582393558808648566464726880165320343896944439432500804300401550918965493925828344041289858958780731416984411188642420738068929774801633489188547700806934771507825734581504972896871388681779281503874332120231760233773828908245207501260273850370010059417966873351723581021654024126493982874204278979751749441470681247698406994367319782809560653485469365248980518027782514464013217120620517021691089702352754548601467199720601792156913583457044777403982613185446897746240083005231356143428354732084288303744024831024420886039232624859192702303684077450176606089277893879997111561541804105866718241886683695036219638035924767335918266951440498849945838265430066607139917185597651602557855761751781922177809483561077221067800315511097211597582408440187870375566060566268845003562588905303171215457038645022315031713216379260085948707295596639345484400347068279479775386748417732841174250088302268021813715477992082822960309387403537667191255010078319032245963068057147986754867966102637041029430251540423763721167057515388776502146211540473117390768810329320998836264170464338786373840000079679282579780092793638106501495466867644686487639760712434363411941376726417932442322187928286002514852300825530925364847520911311175754300236222213940590100394113980832923105332324665607307574682180436851361632669944622876858535393305760537303744099811271094727755027921016808577434933650660570398529930033204670375498246520315675994768275184815159003394980828988229804147876713158567052116833589860592465350342)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [48992323212773353315101643973934921862828694766030659319860479313366962969543545643,1344012992422486294958008871585589908982561201649193783,244597424051107799771622916636940866373,65224772192703406889542313153371,546983182623868309923485146471830370,567244319581955947308330195986781052,106551312390378831844272,281815158975264327168581929053797487556,265865153430275555696232120871325012933,148461097926,146850485191,150606222281,17336340923218587946995464734906948987864819886379254256625,1840079803378,959924146214113622600291316,3644632100508856551023087981557,89162127092199144606650601701643293897115918668792,8482855539588811134073934843,15324652449207292,1797660382207]
def s2 := Replay.carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 687230015984995186632194268266269467203836228087645474028330753174946425786388453157752239292957737448827514087252854443522672706020078982047327332365525463433442207952343039504627377266549934419293284007858785181429892526333392824516899715011002330723410833939410157808881926755815083050091917805234864901176175981482016217485272594843666627908008103724898123347704730042917210093344101255931835781851358345414172453846389937242655232442783164445136503786012285976244639984358082930139716710360571302944528285979858652724173186021141990235149646558442501146685197869049362470092141720010747259890941585244088331505585759337436346979957140688456498993836688519577474596621682615713461981699714911292124145364534224589223217132963568042938544038107886312948361172843930410389576101482033610658614782327338487153002946027283504976079067278270235701158964986907887169496126312049947609994508753749169187597159174606881657623489584687847176614810422101819033387778017595090071190231972442581220415005505437395436388358882610003699623986684199926080439839165785825562652108870964139820377114440775598031724920057097378589816679019727357024397515771740136380512688468896301718164371311247219025996436268308970197126813115041635361722510652622995413786293627220055289420324230272787812608608794345662809386062551855624514073009295205504311353199594331228440010436028896594117475269532449758953174656927024213412104608215358495311702698015457878183148175453748816646357980931732503276439935992980206867107369287347759220796457412434910326962120041356201367617047824641888640134657129686831086001317942552342632224052919306163787667826690379079065325601367621865504644674777553278929527597328602885125997902516010230956032159138534150065431345788772950869179716997815179230163857083288048700268296369578106177507255395553497450085010056586225409075079857841033435992395650627939768998812010978122997406189121317866659717998773505869043828722042920576738929073552264228537886071927742428746129450422875576970999837241502152338889439066554054732403988458787423534102902330523668197601581806555795762342411160284571266629472588472653393343585376285300894854450588208554545994420111548302606537567387182097850379908299536777378028364625178467987071245949108408318601185412686129070965055004520405053701533566722969401735009893460699227580411412365447987152456049528190438862643580682671994207361403037890841449368701675860951050149056734618784196693478964853783220632720103872646806345286919179889719137387272015444341267260776201530056971801864502539594619033526635682514408592435311937069874012548750034832832170845508538205468313892145375459703002052757157576723901002439171140223577008457444715954200255367297996089502807469597841348188367588326801822201612949108948078049)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [15320253865825280,145237709828,1798735696903,311057201673539447808240220712296158217,150605698058,148997968907,1846523040783,1834710438928,15223485031093271,14634074856264728,1786386158618,281811021314183953288591506789509633051,337644682622688423273093138116352283677,15421421283808287,148459787299,123125328636371276836,119089606531404502054,126764729727234610215,70581075010332554258768285504563,147386045492,3693336544184603702,148995609655,122688934968,15025548778312762,148458738752,147386438721,122296565148254540867,84776730019711454914702035512877163176652828841028,127161046494980150352,126372767029025150034,305740289611161949215212099532488086612,8451413137669663191098037339,45110495644783211040979675639321692,1041729071504341245629537,126764681347112178790,123918058929422537832,4971874301383395579727426819177,8451413137669733559842215018,150607008875,3367337155829698736964179203180,90989004122520579011160741663113041916900956968045,303082807363423605350829432214898611311,297762730957926503398663511738413782131,20402607220,1870148244597,15122317612913782,271180767299596173564473761249782142074,225985960004830868458990729612585735291,15623750214063229,271179793743935201531046476141237638271,145237972096,35536663516926800410117125085893761,120674974606304744579,38972980470317433800658056554738190186806825390947600557773969,92450015072673064780609194606823472180677043033237,65443336313468968690506807743640,133427139737,14730843690865818,88065510182463744664310256677642258312948668699807,36347989611633514874268630997832865,135576196258,147387618472,36348306535165232635871158169146540,43893531317140859200334999466349743,303082401606292808860307489078749959348,297767761025218769955777777254577214647,281815078043705989663732045959830705337,15623756119839930,121900248380509000891,4179563652427549416711757436092,679528484558416112003433817416777509577858674813736130,4446932103659464068746516370628,82949852973047826185738552011429001487106198213830,76006292801014731719675900597689718104484476097737,329669233399475295934678516137870136525,329669233399454743752807036890757108945,9278111914186368618124499584624895065051239637,46710265046,285804708894783799800961611401312802010,148457952475,297767842154864438117377160818364814591,36347989618887512621907166960293123,24015571421208787734643801228252425,36997412994932236559293698757727519,1798197318944,1785849222433,122296560900822832419,4646336825053666954309271387596708222245,86238410063006605020779118165563396086674875618603,34400759437766595860423767918941485,1845984662831,1038482372476579113145648,196739374185455023465907422772568724785,1845986104626,35340325142442519141772122870164344208483644610198423570934682708116346190,271180767448148981820602349381258843473,117432079554097222994,2852329912262680086762054227283,271180036934751020713509114522490377557,244597423456874819511891398246761239894,188762951406608727174109169737261258071,133425567064,66749914321102995388218034197853,65442727014413161053036656825697,30506011840789485154589468643824996,212692057483966287548131021742082004330,7932994252207748413214791019,3803107770711970567280909096300,3070233959825051595828614075757,90882677954498416578978137637264352760433819955266139040275811667121520,8207659807779973084289296443001086775107261812,91719353473286730510030077270959632188551960040823,8207659807780135383183833690955486638293357947,2504638410930206115896554092240310257161597,4437086614293784211702045218174,4833217762395335503453115127167,65442698000193490301936463877507,51026462678608655095074229082868519519081174370840294572791193,961890536075294134080926,4991683760158820886944415487391,39593571344647878042649500664501666,546977953565142368477203972571108771,550709520772058891399688232292685226,550709520781730297956605265690334644,67205476255560015329380911912378,67641231149388469186145403639228,67859108596302696114527649502653,68294863490131149971292141229503,2521466896015238504459447028699569189239158430864838,2472506591164653256699623586803573708080684690675144,14735224557114827,116553446430274065868,1377623211850386526378156541195948244702675,283144549279841255679351079270186554836,4575714142308998702820921644501,9833197860365142662722582444608522269206364668666198791646,422945095018830341946777253503649656442151324901255080538720540128,2504627775564628150260699779065922270434785,147385456098,120541910499,281811264752620426343080500554430125542,4338039321449963725856814863847,3961699507091521129016755230186,536268841294414286493359823892092397,4393114347883841830673977110603407398386,274454940333379726998607353,266528063735506930964549791254217922042,148459984379,766340221295505320783133940634454195764491916645635583]
def s3 := Replay.carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 13655087524427250194461372191272503793659275763935055985470603994415606633678943451029463669695635262741505504595400738835552145357868141527172495695935764214206898510953486217266718920830633817422878984651339838816348974975060779281247807001027451512093388059345913118685606368948813512735023276514927552520413266212311988963635532861137965457922297607605232787178376555681987055148841257004584918084029969007153787126823865303811000323551250765597870294028402846939598692536888136446351608093491641198220738715253304119718467013674978179069416295168538413827913887322635896700818268350599517034088669925778237828612791327882912033897615832514720830259831251870612765013764316546419503539223324401216415511508186120851257756678607263147226976006684296629222782018333609937042786735590573664039059778855183622196813065826432288202428106993541344485938738018426763188819330576297782643013601760436952260058093370532144492268743231347253223805840869857510089740522822698907973003654459411510432601255147569154942772969121136731171502027382487427222049412442202762287180243940873633510034431571107855180513026307553178031776624548014413342035143099590836850988141316055105314357833440979252327258271669766705585364429992648252270733302629053396150619486087331104162955687518238949301282682428490633438954782270477180948802317375937291982136291614566726607649759823152071758696282592992553912079891487493087886762896660345581724146699898950890809320913446897839899450448443809707837274125266341598474867803024191007748447434578666671675544268387942209674427280399516785251328451670087821427443535377767720680552301427331482947335986968767801175520826624237349338087013610064673339518385637098155272858616042713079171069199428207765994790042718084466910134017328984875672940581542266739863013134499172877665190751025720373060373076521498853785695693862065426897279457965096246811503816099911217124773756702833174257267779962383278618642601569314191105379024661361247190779944309862084665470660805886020923359775713076253901968984633564220555018260311436899502866071622558801794726172387752180809027820293015459671514424862270899757229222471450560835327382179951687094366751058116503914654350615883293635738542040114544848136859616304324920665026218052747184357227543020257584237990929456816774715487857301544297932902690956621163915837521788314724386883052245150278074252007690494644112825173047086344259407515551811783343336921040040939753985097623988572608522719244719394823606615863237308029573167101111634309521960931141618184962486549151001038176790514274140996875667036870222689724061196481721763662025869754934273890209719477157362153289022354324018133506843145655609455319846201124884668451949152163780220578959221596294824320646682120919178394372103579064805396174786401226966891777909770853506963472629779120141666156354768763119231573236440884541758889442691150849948488135007522270510861622990016962989011248259116496116166955485012225904617579117660466171422413542713635632723452031188094524026247872556671424608437979004908537759686439179934955628990374184840740360795233852335396057959126093721200130640857268353893503607844740379123098137535881017682601106929681508434010765621393723275259347479240545251571835952714999523558641535596307866531140443537584007191794610115879462245500920648084465093329348390689433872188920932686882632491627908021989084702715451287262270445777594969856212689967513551835543420319050129854192628267789321821791131954678505832430566173286615935806537373010844877586526)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [123918058931033347587,27098230256904678569491392761140764,1897366488086045331549637654945482211057703455635328479533871327352011637464864286,4912455596463784758257938601503,36348613544293647100473241506715169,303472702211391326654404134,4437010450196026847613479065127,4199311454362698736779508880936,2931588308253025844315112642090,29857420400348812579478538015905323,27585869709377320450984302746441262,37970849813664483375029323816408623,34400759437766595860423767918646832,36348603640773775629367404450027057,36997363477330665144080504037938738,36997413008230420575052420924675635,36347989618887069809970804555552308,24015403004543931401038843736167989,36348613544294975356118540873143863,25962752096817538778953089885312568,36348613544294089912409603643020857,3961659608259324778411347678778,4912437462133768681051288770107,4516285764802221305012859180604,2693854246634682870958395889214,3644650234838908665829292250687,3644650234838872628229737813568,3644650234838908665822849799745,4991683760158784831759117456963,4991683760158820886948710454852,3723878398533908756920509666886,4516285765982939033117445461575,4516285765982939033117443495496,4516266421989107470946063881801,4516285765982939033116906624586,4516285765982812925730270484043,4753999269073784576075503769165,4753999269073820604872522733134,4753999269073820613670763238991,4338039321449963725853593114193,4833217762395335503453114078802,3961620920271913868842934474323,3961659608259595000986596546132,3961659608259595000986596677205,4575694797429831507103957063254,4575714140242945341170752362071,4575714142308998702820923479640,4753999269073820613668615755353,4912455596463820795857493038682,4912455596463820795851050587739,27585315112239720600590357585598044,40242826342706877899512577476957789,11107018054345552226680508951688139331301643872,10527187777519456040206032219439163946605876833,82950254462697279297294167165133973337140950111842,1377612576079061326208733788302789354722915,1377612576079061326208733788304988378175076,17886482683724484462611117558742764188945847909,11285402230550911228101708326028255881430308454,10125714474249002219938788087332641783094023783,8451637450077511537240413803,1762224019053,1774036620910,1810011362927,1810548299376,1834173503089,5486784809631421341623958738546,44785719597174923942692205560665715,44947978874004137306083783570953844,44461379309302662587322272380753525,44785977091124784314196519618745974,45434994447018386152554990564087415,44786076203709068153779755927017080,45435113311025921607346067968169593,44461557650050641426996599906440826,38803181887362579871762539768573828396357243,578212002633638396551788109022762620,146312369789,5397653126802873961831221794431,44217812128272677170821682524657281,44217990394058842542234905365321347,44218069622222537542325996582737541,44218049870799285927118155486926471,44218168734806821381909232891008649,7883151592712914041070687887,145236924048,145237448337,145238496914,43893293574614250444038526504081044,43893650181148394655126076870432406,150606157463,5556109451831402637018309695129,45515886342906384077954306606962331,45516064608692549449367529447626397,144159315614,147387094687,5437267208060006130627993769633,44542568424457712653901311507502757,148459919014,148458935975,148459853480,148460836521,5476881289317138299424765744811,44867027501375695995801217406473901,44867086978116139380684467528079023,45029286778204909359192795416762033,45029465118952888198867122942449332,126332283006326478517,69235813992955435547764557420216,4540659061064159571798372628359754651322,127989809983096886971,118693294010553800380,119053577582696928958,123125280256248846016,302755973179337126349226649139652917343098607299,4569902563749258209527790273958011573957,4569903050527088698053324164230100915911,124710789224084608714,125539552713275217612,127989761602974455501,118296880485785016015,121467801658526996177,119053577583770801875,119089610778836276949,120710959421247788758,536106255205041478798066194369844951,7991968198422224904444122841,120711007801370220252,120674974607915554526,120711007802981029600,8100778310805555430850565859,3049092192575986951805936803254530428999397,2940201835161286643497656928876364601333479,2967424424514961720574726897470906058249962,2989202495997901782236382872346539223783149,3010980567480841843898038847222172389316336,3021869603222311874728866834659988972082931,304413576891686011279253352534727825142,3961699507091521096030601090808,34401264526975211570229864595396346,34401264526975211570229864594413308,281815159004980933183323050757121480446,34401264523347696187571036261455615,34400789154372610601545474997753601,40080557174451183692190109838808835,36348613544294975410179332346222341,36348613544294975356125141701498631,36348613544294975410179333151954697,34238985495089327314007140776122123,34238985495089327422093531833014028,25962128096456232452716146101065486,25962752021863695240988312292726544,25962752021863695186934120842270482,25962752021863695240988311486994196,1611646414137130074417645222943598145804054,36835133924361464179372770690438936,40729594281769217737377141439010585,34401254644007079032566122948040478,4912454387537766925862673225504,271180036934749811787599425701745006371,3005520094411442905564027346306787143685925,2983742022928502843902371371431153978152743,3016409130152912936394855333744603726452521,3005544026357473576047363135114132470994731,3049100169323353699370675084865398802061101,2967408469316297797656129390274429104002866,2967429076082324593615180072895991424292661,362234994638955640049776236956856424248,2967429742644047912125308513112351477241659,2967432401262328468139465179081774431311678,3054520755248058044302753289776961766135617,2989207814126987973786964487987984642774852,3010985219048204716938492022647257755359047,29856826167367814509814035403675468,212681753306747125441132805437084669775,580742664059039583790544109832802394637366923702933332,1312278362847324381236884842479857865365334,1132582020774673485057561870645615002916696,6277775275733387951605949695092331403087179853724161775450,84776730019711454914702050021020106358311085152092,536268841294414287069820576195516257,1050918240641103760443818902854435432830819,269850890078505622205132797574035642212,34400878286055439148925267734697829,613662988083073577086339528817298108046152863773988718,8207632574555172661975951406373918421694551920,8207632574555659469516999989277182159923976050,9833179898875216803956658095132899612981051190829436901240,659893331653958006471979160826178525357322985371863069931754395514,64551319513147405644548123236223,4393631044447306821267556670860109387648,69909253375505328485190044751748,69691375927705657841269740214150,271180036964486970131713954655714940807,29856826158901496777631729706243976,10005346179083137239206825704513470441249777844325100296077,1200322533848503397653905543565075848527577961305216913,568949567110239497726448377653204882,8478009210553279853588748181,961889959614541830657942,8151546701669182551951775643,291121621600943313329662244648699139998,529029348137634969220248439609628575,32453915548341664379848678221158304,29856974733472189069246165476153250,20712726763868653922884931843317531378477072526522554275,7965365632212632336587397031,35977481770104668449321094406041303607515050,281816538684202956434923952141796218796,7965365337064727123680171949,65450343247075544279735188625329,1051739150345100408494003,234058477125487130609486006715518296382206601992379225268437827229903250327032979249359139201980368,763345603682378047666992959920661067915552642237732826,4736713131391332170481079675160967387099,536331471165347983835383558224058333,36711272116292271491197582010808023988148195,174749193822650310097150406308519949727521050185577774815212,673540346350337735358849157329609626895988706301974520,6385780848379591312678190839131889981730490589307449150265471707269697458935807]
def s4 := Replay.carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 470068428459930812700464026152784318246386539202868985005182051586743889295020866536292671225878357673596454359087390938254844878812457929328873194776005008765109582432271583425281692415212260129155389275420537584408988957353548382999996098986726999002941699034884656297297746538982196197087302963608150002032749540097608429075563752116254908428884886356296380937470838107100870807469624177304447002399248331007704865078249286838688311590205523955950381911268011116071820595220594397826087889432829652257193276420862051200744797868905004727113301954057064919214322157728763981416660088680654074137712579255609843806288036933959018710693101071913309553573183643566662298192277997603514599234150541393817582383912987243821026222051438291347007629829191461425532879922710708143975089167665650970631866330207615858156057755321197107200276409565047729879011746709753129867817581289862000990587327033466206471087372667288598574820077094564695908633533728813626924408360098833025161033510316353628770978526593097550854981028994795363350128280519893425494388259294758788042401652234729450765664061875566686481465893047595177365489929536936012028295135323248201360204621870362847521158491975904697805240798026423095210993225629816892225216510210971180699388487012212401327885591081718523483813020196544980864849119428263762772536169679685536835298610634871098662889702561403108980615723121897867885397447254788968251995553226231850544339472891300235840856312483971154375424222619686241447414929016564272860986007218720028815154129052918165598563175009306827647783987024251583758093373516216112774580467699943263698916374036599101152722744121950043638806016599618136111067294035657844314353560484876239322475762862357201457103914541026807786219404936817608464053810520803998074048608489509061161774416487020401317285992876787546627617549868837086026879606776116248165454305368597516965917618324412654536545413584356865216183351524943593108069931213029022697278685688221525863117929389233635267456351340406390509719935639807905131291899371115789146021782933545196693016274221355673577473562960386459790123854374379940506877423278449457097413203329795797728271529360555092645821210974017125589983560845588589693409863726668411947993681224366601449547609608881952563186790418158630454719109416943296130896953998493423405171318052827415648376414056024699122348323984189402186767247317497694437486078584211119409945081852015954975312819697324115084188892920782107785647145968850500813299243208442159814069745238055363819106903146597791027721927309166814661272500109074729347764255267931566616655420209264317742838300695088673247455892125433805723337334504066087035962491570689863357161280668775243887067113988646024531977958516289686051496143127283009615711553563235197785051746832684588210928311008555063420004822369488682926822283630360197014570721891318991154326126762133396043943000598645803079280613273051307724568933629386596124847564840702613689572464958220648498455383039314669607614832986942797973334486079968003978753655090959714364781989835123236912783389422134253221382888782299804733682505388275719341045142206665370506759709655096950559620845222459821234532218324735354893945710102615395167983284305085490078984376144796724489662710029693344532164289587802017789592798943200623571217992992719811349800225514845053313587152534777756880996842210080327512847461040918507322779540168908555134964323027039059055578043969409836346267969919934395786237074967587300840732955759010708130646093343788910491477199842237872590521575954429567541723485452976812209511530389313030931581185506715738682780927504768487549910356176135263665215607222230441858659225893524203631973053416855272244267342532344568435578412899493869630955773426664152)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [572681550304903623136531133438466100,124546711080725879475793233282432762017283108408624666701683811034734469002878496778180971029314567170586417211,35977481769861031799774488034230878253193278,536169201976532284805793743181551682,35988370805846138451123387977271426370607171,1390409297976702800506736180868420960687970111754782620111706182,32535322462355480378041288624576583,1393962083591657975272665940582864705296457,359576782283967649014792691971842218059,165338630277881466075220961577935917975517138287961982474318,212686864563100137711684613937781184591,3644632099475280368362979760208,281815159470450015470008697354968143953,44866611522087620568610942036580435,297767842768886324823196557418796849236,44217574414771062262949809348253782,281815159004983351772886099363722729559,8424816769656296485252339800,8478009210553350222332926043,658560318515705160008296009703722559315198462221195357,1038482426519775445096544,112692685562221422453917425194896618833640752834509375247128677,2528409028792560293320914531654971533582524110444646,21329316766639131689906262615240705794226557769920649323,22068053987224314990913578076608621,37687097604280335809252821072743749788997743,7965372125466544057556506736,529029348126754341461529853692057713,64571188210913269085731784071283,2504638410930255651633488937574980466612343,2464468332159333290649503320223634151472577061689464,2448391814148693358549262787063755038256361803716729,1041729107541934894618747,7965372125466544049503443068,69909257002875335211928843458687,294817087559744044396636871868980779003093817479,65252272841234244872074148288650,29856826167367962137818616701556875,29856974723800044138110248872810638,84777220679661965473161648715970166599701682559121,4453450136612995029384771862193160886422,124710595710038120600,19721992341941900602135886924655322920001434901536675995,6155208559730273670599878962157263625114503860514682443938,159895206116725962660263773377156485939509333429217793251492,4446978044907077190044716046505,84777220636105822507281525392658216848435351492778,11419244798079607619054818774003908577789778092,159895206116725962654803304121236868968874584606832687421618,2529139779437025765581608476008156525506376425904311,50423247835961454672046520282522444528147988826393071040174269,3971599401071679767019979741374,37687097603793557978764295538853477699655871,69909260629505039838295317289154,169727697506921996186424826321142366479578876624273456339139,694494992209204234729691442828870533692464075322267844,36348613544293647100473243922864326,422945094479385914289926385020592531571965298126997157964878551240,721433390388509215389261233564407209426924819348035788,11419293827322253826068358716623076697340909774,1508699382626204477849620033423121819631508835466483919,45435133121689490241075470870223057,561662972802375882612812632251275476,36348613544294089912407404619765973,1679253699093487605404628431961561347854272781555177688,90988602638318302875527309255014369433239395866841,3049098839933009493851878778757960548817114,570911811031784087508575155484432603,10125763474909838835077526813420238141982349533,10750195240802875717239515895265346205591378143,28272586372760334384116970498446681333073912528310264857669046762740750562,4050791291088142380778796620006,646597562550996384460419480325384361627119235218807018,19515472294023466657126766712263132638911231056169507051,19515472294023466657126766702359612324628188856976513261,4736716538915394298952778425544968345838,11419370043260392065241621991400656408892807419,118693197253530556668,2444734753725736317776385993259233131206909,2553625111140436626084665867637398958872830,364890610667323539171432352405479233791,5476859528357219325319462525184,168449482996213881629540866946478288138882713622790,37484418596715551046588198447159559,1327739229169102083866881678490173068079010351797514402573424909,422945094822670901754591996671215227946709361152843232033701468431,19647171129566694323750506208022453390085162422520355090,570911811031785120832488057880516885,297762730898504172587145648315885951254,561662972802375882612812632251275543,88065599412657157875735078328307746864106716633368,169727697506921728577482443953664668050074161128397326096665,3442493784981093229274601488283127633015196422387625870237958694813461985173694167159773470,303082401695420864911396062368702241058,1860289496390554730113728260996540392417728252595395468893468211841858124516530476,15239491554431424349091661914083658894686654309696474109375960234317794807371228354874,10125714474249002219938789415768442064013990203,74910032724984567515422305763830335454836805179708,1860289496390554730113728260996540392417728252595395468893470868353148723786783040,231022222109949349316591849115463703335600697393051132291619431360467578920023102230851621339896143,4922301078745050094308316944720,787113248205703422612724809697018565138030107463348559008436007963933645138,10750195240802875717249189663365845424049068371,50358525193065415469995861126257333510725961414830333837083852330716207450,303082401695424491688854906256226359645,39149085983750584437619988934244067166704329192965283975634786381780002855507078556280984233215500282026075244986208569467897248848275,15964492061548534268122321957211705276170709308632957804257818081415033775209692872670042557263857137588699,50423591120959882562621525487545348925663977171820125572930024,1860289496390554730112120979667293206368944051253139065848069605439073724441663985,4605853704487807219406497256591940883239887482640975034837109641062195186537499283404518584404614501487450622,35868613344951898592124717894839595142584831]
def s5 := Replay.carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 8725363779594633443404443917614479679107464634466301143745582525004365809594441360457799011315963988229043650505943855676520372906699850972993853243183900400790786598692260397112183187846112029948057075255844873582357921064289759906429458203924986161515840848154504006804196370949334754043088108428086223097453963379639004929517355289370429129871127652596378125197362240214944982164566542848816396261705902033287600835308709469646282291440880616863319697355348704208882766177947160590625090996910825428724667724866939507259733610195107407873337787751342255750837676353325899568245054791621551262154344165184005212681005743792761742856266408757744739310309120918837590493594097373448291818985576269924437406188356920536118760581745707266995252986908482574801319586241077243879367058338720727293928728468599097603087263362429294462183598757211122325910782871041970357668881404904632398925971355518753003498020919308261904593693818126284436635782258922639143432032007905788357045619292370683066381765885147471594786447930160489342836237430504985291241604806740326459727900693693773769878709950870911113828668992385435866780228983499925918860003079574182182347731697899501790182025941454206851136837074912605165745450908850318053129408442666334985972949628475888413765957246610089855621844151263725119922919905064690239800972641685384443001002412313984885952624705884846681096380809534363186483150745636952676566268584196743300922879663529536214185308164940724259514357093847985020857368044031395412173246913605617427968435340653924100292611288270365558100448051391495858130553939766079874227475983917559846273677985707966094317447087542329454340079097914053785833566262951077557192547245334232094853879243524398332335306196860284002919916253242425053428313850779524775356483083146000845349432301739991058906139097377917548691006970158749814554878383496840425653475878816864106545077872820444547932665837061743475952981383328795587221202206051888935079297891761203002926709695125319575620089366958688922801724717833107789133222009105920144435956149036037712562901784470679726123238964978118840563176238653429918731415824948195245544977546287090893940466950235379199862815550783506311962520590445707870426585357383354073729689815874931206054120755064219783291189252600171720429349803791028791123811090221445651143512944551192461822225235980257196668921652697805063764607294992329058384025349223211997570479765623658563950392367501446519722578170234743879833908821867868751230881172832904627260074213276761490441140408122487131811185842553218162116197568788162095650352656409146897739226036936538930723669224023393168624992848378685795310002864298475268667658655008697078717415572998888021356746841665223207806945405853906610911292093005943285937951808225852717668300221608665664574374598946099402007133334977551038049956297973222454681188286413580914658922634698071996758322091635940119041849027894905688364587464601351134951132345093758094871367412030865112546787136176763995315637721940399075411218515393614510455337493478791252624985019041466042526894640747171555901041965058555493219337812805954820934841300615172853898703617220472877340670009427326557945204140111340730904774819591563935476074111065960)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [13202656456509307524150084165328309862222895682,8207659807779973084289296443145208560789887805,5546280896577899459006290205507,1022704966155487053970695678149369830132162091959894295841829811023505321655300504726150421317,16514545873411774185674506172191661660102087212395372812933471531738402595267923778376,4736718648513749867438674265843366763338,159895206116725962671152809118626516770337320867034376018766,130766690532576483309733650430366165919020913122640844691519533341032782025607547226238885363489464893583760251,1071240728842870379028937515882091443643146526579937245805895263823015572900216441888091554309389487913784462908313,573443286566003732578840719392033649423239129367440687814699514761727742916408652334390103032787261037472,2221512845718361208706400057644283050335153,70000401192139127329866189254993002245073458346821422866719768591966665294990763651904350873375054784,8377999082745749946117987229064630585885018251773307883622158229093288089463730025553518894619586,4697647403548702565058673232911586708616329364813337025818697263807663177609345682111468478690586201442851810,5497978705063314795286151223386659198946347512813522566130927310965547322834458728666007448026721768394690341144153398261,69829866633055324078574004992583738415985238205557662816251897341547244665677334045789789236608228756817574432644677082111]
def s6 := Replay.carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 407214717835280907785265193836638647469828666323492576479910416016093104006768569519834343562604995069819237904855366271391537423523463462142792523941413346148336661168202105589093638655098188222604034879882537351380389567676435463387211559413806790093105086953049774675278938349883178916250063672322045411184475416124244740415633272395408064763708964798002900678455119111368342172021103901319450948690321826064204844100636475447205246056297498998774660695893947412002609617787118853809438592614351632523606068599761125576276464939312246420915901141718451292564174531106621193400051927320728417321166189725378467527782841057486883540339079642088155357914978869087734561970917939692445399115998717560169800684968916900046740381992547418808483055441734299694816351032039417404814796594586249285491552149707265206116765407156190693949009851524779810105481234064906761705682729217174507655646776876288715110042878168829132601410713337449195956135765500816286364377871657351565828746451047161953581294886786732892947246477481250373642771628093189880337649052110793834078672556749619967008742142360167018296401221013257236234382594600995344633263712908014274705759017372133277608324017621742963599300588565616847795362250751661928171189634421794514328140265544109059514195658726659966690748231003356074634547919267388180876680524127749920996474502689514151667871265548845690802042043477263119591435691940247883724912050715692439386883212118683689828272613411205773098885889920725846335540638809711224564421710829814783948843985060444517856180289665771414233331559400982707670364321051467947293812880652864776822240033142559173468510233195776953081680143356097912652305554616449006292773618092308546342423849879192167173890017207965415092934836985861130798201693355422924037740179716504640732431416355987733136173491765932134151343272107973003931743292159452319764473370550429566191694128462233151268088440786750005412501759079971443800879121622438818330054387242123591471696385074159446728962118142038381033062167311331639156476512717666040026788512991591075356553387898412551995832052538617881244267329777790799892706290288575009670618854224010250687191387838249579859178515493732178995119162541811711056978788557978368866050906727391035546759164906828198651634045027728249813161462495981600245992472439414580377792243743562119561813170619709054696673577633601580851191080376064556807026101233753592512256223398093489061244950664216353640418705413856485989601078830686559681632986425664468148650222941843537963242591750455862695682892883061487547082590024873420739098126972767949963268702702127835917821350750544490781185614715515324982276113852039307146258489316417191166134910980092279436431558650836290796118537262593038358918106933853577726012105078485179270090018086330273629079470458879470535955674318512850333569745183340)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [40242836246231324253244880063863942,2314066324828095947806450144005434138008711,19518457777920649738135168960111922481552071111871667336,164259753417111434304032714658359269595146133143773677460617,36347989610424589072672802137447566,196734100451948944288804873913742072983,1393934830928694497194470562658971675925658,82950254386464058679912686206660729580187644173469,281815159004980933183323050761953778865,24665990914442893041162545829457291687306370226,111085747517962432178375463102555456231118549840726582411828403,124841914813902228267758894399771550048493559548145647271821817093370455516977435318000954,84777220636105822507281525392658216848439914896699,766329989713504773141009290768671743615350527289564480,90988825705659984759843894181751026824850224291138,303082401695424491688854906254880185744,1022704966155487053969480862927865453943235219571236277779013309671936283261446090763838528939,7879799745257247265131699628,36961720602392063685143137915033134223695279,7938769264199122668460285361,7880733741073656192465739186,120309333018770789116161411038318927285,25962445012733952466680137309920695,985574720703768204152118810611526589095352,65442650848543003074790019931580,21104864439533497950341344487429634538082122603684914999904694365788593588418549490988127287675307852255582108274383179494829437331184469172919807]
def s7 := Replay.carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 121905326440473261330657211792262107479598881189534478589824218118672548260973177936695312974573395315600101574417703606023914022477983197355964535837462800890874889079450075998679194461480544014630101890831851126185278045748207596368143277978147694254732775075205742611782161706092063534764667365907182923614720191716326067394178903815227952478606952456124485619352527500902009626871511794861134658080212037684714661590032821006943694017101955000266610106749671700636629406461710430511785395630167652650107397522196771163423421604391678328458103412417386270780322051073085140146348200579924036640940214552500863567284399351227807165769713436705654463212897759787916012260345508364659373296298914357019554298516619227455100692816594818171290627350748102629014342853036316386315135370130536026275707540213649448943941865962691203510526734779880632995902155033741866081253610051888043311867833084017580808488033191279837005210315535680152896499589661357059355683000041649863908404843975985844152253809585769124662620793362563591064637390043513535322921393148173184539196197612418120333029308631718016696867987234491985762304093757341400649877964214403908695710014525620880048919009240675405095111570874836310110284657167698795190906654318903825772827984992467678819172145518276823650363072056502078812006026552429899620629056745375487483906081253612736472909518035843112804581581752056037272687556824535529614804947027336523726113238916255786380976888805523226309995883197183706763140240368041076258030045494615814000053075169403848223105148308542799806326367697466728134159747642355907132612176553635463663158909396691619183430953482596489563362669379058192169613854030824053995557353391766010749153058767687151115401255971666275615168932424721133761013086374255859262008436759114495127559181305509173601687469769082028582409250848103136312667670720634274392771774586444397790226329424441758820760649099797669954856357980094114959795341319314284145999229777932287159090715062502410010750382901753387929721213498421316320351722053470330214121895079144375057455178740701849118411225075804529478461549924665608054904446524018211535746752778858716592725302060466119799490573937723907993109517971034504672412818044136352082270087911000639800366973558311897184129687050294931832544682025268428538694941793438403371740629451495041299160602560340067550492121820987810822026449094492254576940351922406391430665911207154601934033991685502640876202065002885928023933633186118977257782621042027131428350676797203867511482617244212301113176796812531682131624404945993715729841121931249446799846569605611734293840348246321191624070706840666611721282987235641807568863604365089075144977437956985486059412450199526860486309441455919903068940623488986713073997278016334654188037242533009657761212820359256408403123580392054395398649874276897087687763055060595847539466082417006849)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [4753999269073820604871717428750,15102166002812738201954094001976951884673162956244273040608133353760154407100735278053450382697439554543189,580742664059039583790544080117405453037606433867275888,291119349386708020956235820473979608693,291119349327285688964126331932235636343,40242836246230733993472114470329977,362234994718233369408034506071582580364,34400759437766595860423767918616205,34400759437766891080393138379136655,4199311454657918706149969075856,36711272116292271491201861655433124604124817,66777414969633833370749869334164,120638844651531345557,2463368236023018708490403688946360989726508302048921,1393946129691256450800331182100938285227677,40242836246226749388602029670440606,2967429076082324603288062675563905038327457,36711272116779079061264664247449168201883302,302790669853554606822481183554953133378955747000,50423247815013022380780514677164734849451243332434670115462858,409297912520304684359330355014919404213759428472568343022027263245806299273239531200226,3021869602897763608088399082635996689440500,303082807224774321541270775560430264054,4446893415671782936603391172343,32453885830527166342785341260570379,7989550346710931461697806093,547040583443329916317234404111785744,1116259766574156645925448373021977866411798,32454083905769155516292615970758425,1050918240397665323968698072262045245644571,40323728131241499334022461970915185,34400957517845468795921689612590963,6106192650954706691718751085419825911500346727732819894135,68560481435372562509921805770624,536331471165347834514038716812337025,281812644075321763204773898692937883522,64551335232726871148100455604101,673538884714803376460782331496398530783935030002196364,2967430405310508553880243159746167185710992,329668097495413062167505083074109415314,24015403003335005581428613681815444,28200850898289439280528519441292282384125977979376973167058059909756839509303959599969919410071,281815159094112616011870430549858426776,2221485593217756065636497792787388205637529,173087194133193652385555768064888799612925465190351770361757,93179873736288716813431933613935249016924228394920,13364121469896076758275440515008726061928750348742854090666,82218611499865082383973664125713345322472971181998,13560244974684843428190358614485260698858672764759021035453,34400957516636542976307060436869055,32453915510864815857366645963202496,80553924677041616943078183348073366783196692958853518541103043,24309146319506475017446964848461298367667740612,285804384960600707011213509676953444294,7879800040531506121725288391,7879800040531506121725288396,29856974723795912049418941108756430,637617001167834145900159624583708732914246935519174611,5934523215534566897294119036588041157424961330190447910868,136262178536884356192017247419268079573,3169205088866370713557492834262,4736712157835671195200899325692905660375,308732883231391761388053794781971500050522677215,2308629782974451996710815840281284147060704,227087114043296522059937497680371105820960295363877572680913855526055722196965,120309333018770788968587458448642514918,15659812962783526569066483245359080,8073828106687545720126447846500142990609883115,659898153056634926764460675364199457749967191645405302810138288109,40242836246231324739686424162869230,2967430406040942752696154964602677319802863,4481356459508333922265852250656096755696,15659812962783526569062085198847986,80390663881311664796666471794736194827880965709814,10973017555917626559757602897584115280761266168,14686197878267918539238226717286393,36711271452165051429231565509877110608601083,155295923713193862353817182370938761100900737261567]
def s8 := Replay.carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 121507896149592328556759865473685796357519621133041284430251421987236473042855609314560495097088337088784833342559351354908636541893369405299848334559031138505354282078888869809378003741791400662023225051671865031439494723081570478075994056367869292595609679054434433036967097831682618750014464046150268303338867792783906872085072484273172636809992805073232472208185031398631997946023415078933016873342747439447565806282033990894264162864834112958979914900720746695733727746289459049614476345139949453063024381399344168965699011387486478763090116666432530121531030328729948615291682898708736695487101035594391667375863581669137677733695809498257172471920424679890523447821517032338242657829885662496099304380411927247490965046347528350128632952767472371106853618045797090520782796432561363613949548481290393907608675372075610377764701589483949965407669175232216928397327839942709322620468672113207712818009623328029344298728823208976390134635114827916230481767106389090701044079142599332685282377094930336346215027686261848928121902410408450321569641796904851140357076066264860762073002880413550655668368831566089762147369427060023710815993443132800173385665213790779357265148981762922202624453291015598646539522155116583741274747348027233884460245312692757389053318893462528020724854781127917739604320996956428977799928898038189810916527421316246287867204942352087729760020216022652252814444918581725591094392645831531488553824000564732040806325047165575710203613873052269880253382326656797724725530577510212191920686590423244670488973536334768868861846228958998179035621962299501555994773932190230798969987287099718528140262869488385530269415439755668245522315061484960787824560555410620256125993373165051568705829315680601931480868756011231258212534684837756976830828864154930362184582412141087624135645356189986743040643593130556489265618829591546204545558231215467394811246927157432171415184321602238581893735107092922218772773138639388733340541223838125189109812796246011841564326703648497221022628247504421361715622345124678663288297249272179596370122102000518988449962615676479258430187269214545601261522584516172233268544310331990236067540129540817227781249858845085464974532087286537194921026962750333305944028557673248153729637361045629249563620751221191634154149524183361210624017321290604034354872514856619339260085937942695120224494178235953021508488487226459289167523590349381703091389887578840894743165498283724624824848426551940711015511838344603268868381978228636395587200904466153717670170183215581598994851882053248875025071489454651698837514221498043065448119363424178003379504748083915522516658380113887397388105789868077990828189733484493758363919852096850187403180902416795774577156298890955603330138007884248980781832426160182819655900461608888354806774460512452672177837300418769483504659505710443977372086760122491137488316017105435582034506005501872153298773981728048839086003252564930357412943465633282554905430096762532554174448804270716631817430937829179260033598523881837369729832205953319744973596142146966746709530924779060131332930117437348366845633825612654805760634954903100860215705883089)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [11374746785424779349839894521833353009705361412,5387806432348279205700546338821,13364845814587690340936718302864637510997961252926511751179,2967419105087613117273942953059006972076081,4391782523769368449924198087377937342703,9144291104124092714281322361418524771614564643,38944762048520955705405753388933481,3442486681920097568423891533360874314468503171310665669805512815543894935683859568622936515,578198365717096877491844785788264900,4516285765982884989921915052486,1372886670402654075135569589420128216751127908954467671157613003,1318699687751631475329056623858589639296605539799783578544480717,367550121552175152984178522314863157711,673540345681255491700681179137225292121454010868539857,2749643709685561103958167148714574402920914,13364112482025311994312601148992771479673917780395671003611,3499181530870813245629429856830230279956317761819316768920116574355928925811293802134086112,3442867323784026507742343935344050814472251349623502104935952274925195788603800476404785634,400009526879350417063717528308959274570488918794190609543286972116445454650512033030630,398673942015945228327460398248018105322172264092342263622426351084749957954433452188135,425689181298459273219934165389782665117668234197911078839834367407681595670568382865908,4511415558448414600080913947585008476667,36348613619248818948144110744543740,40242836260739172552873922518229501,36348544258338844324355649970381311]
def s9 := Replay.carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 84871435028965801826939952516391485343047319272197578130005813987195665036824946457632009051384815670549338217307883274442079475869666409155326426055342329921412509006269240904309328634475592914019184543653596696782541772209508318831034401299972418261027545179618232628470520317534707908615144150857688890438245034448239894415176460466998817923614978988978563505921566984374998617207272486217563163591740356422774864362910972014755364745155346707987720975630479834771915322672397250777441191154592459923348674581410819894780609525825311277690306089809638854889465701046093479960911616527058215085789540461798082572232172207013881725671011889680988818159657692905985243939066121598779478363288572203183953139637705671141309432058715592202969592437529928187853990048694880067370993921318715930320255533714475362689979738169097551913647025908358326897765633997476523400940643930960575213122556473038578512049616222533416355081253076959163249514793680147436804127684149780727389937515093903048802131508324952309634097956176894072308846866103685769101142281751718008350344044438083570727989296156336022481307658278472095426928929014108792121516057220041991377909665578023699854343837194886322188563486394448834303622208621384991869046889362163943957519174719761873499365597551147035485089639908149990745231252898011357234229933183248929882721806575409101287739087214278669982507242500972897412140271375099702987214877369280418268831964111479061885540139668976183286240203110756830369520293409293383560931709765832836197831140919754294540754835332158755335142905121491196997230399096303806893662428097104943186478335805941506000909427011258506545779639470093096639875305036928342548787898457625826101210293102856933350354970526522973371071466451406963007923167995461808030153553822280538223955199287188286850016263324597818787909414901531660719848069126711834886366400050495075734028014996953969301411575295455178659119625051014620959872008202225873754050184372505498243587669271547831852179758173515007796607970937147102166399019590249726657762793844025761767586761328188932050207567485199436762938297082167404868376160420957269934659490859114178650331824952766045456241328744939325159761417817680046710757044874633245833900711424889929156273431121603372709788153919374158104997795435051147612408649329734450151671231214318911315374079421888591437301197541126341842225403965902144453727619151885418021184532328407948374238739656476058223554392120115212557821168233991226413673172208862190760756465359480814647788992039363763212205275274772000133632119790361606119093217217054888451820130220474232259147016541637215447512355953978030293332255437410850207180632268470674871003912624915297836215995497156888146918974356893084419751004463749540297640379293602446882235417544738070367382888210594912201381767738484863677776974183095788834805533682593060409531773114359781189776480386180197846846888698998678100782907717516791652914557087658428125984636034041)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [3644650234838350151290476470784,34401264523347696187571032771797505,297767842471780715394705291442469249538,766338759793916995195297696270913834044454679795048963,2931567749430542671314674819588,297767842154857184857697456816582468101,40242836246230734317731287641006598,90989004122527888791344183013264885447252287529480,24309140885626566414948164072607541318466511369,36348544258338844324355649970151946,8533844406189608695456702990,575683031808811654931761804323265874105665151420655543922565252068730930670735272671742998283191771570707,28754924684763060378705498197693835904001137906634678248335609492346357439670774606901675139604,162101999695571905979540985554161369693118441970766994055701,10875190042583534033268443644279464816604693879061024864999940661782,7346998534043865152317359754188118043288653482448639403473424428933655,26567148045269181439339790328080068415617894217052843848560468860753879079799258653444989362712,7468318294046043031393361322079706381320020632350071979638390675055129,7347003475580812551060883521339933967812916050719562797284391848616474,7293083582246511271471549491165894706465641761874481652322184628118043,7549203075584442349520886134492581197865194633888617090892668925485596,7387443395581538510752884043970463413823371767353373656006047263990301,7441363288915839790342218074144502675170646056198454800968254484488734,162101999695571638370598603186683671264499062104037865398816,26746407211186616214931413548663384702905065847779756176981563921307032523761338672574174962209,7293078640709563872728025724014078781941379193603558258511217208435234,7441358347378892391598694306992686750646383487927531407157287064805923,7562678107381070270674695874884275088677750637828963983322253310927396,28665295101682926185145578520471356895738403365648137422886066470003960243999415680558256202277,26558999901363843494994716545329722113004691997585649835572053823750255375501190910437010547238,36997413008231601166673136989807276,10275447242922086375747564239129911496667480058822226939104586238898154633334482443769884614787768168027890359,220608433758672649934414805071186977264848892491912912922957798564414481323640476578641956126696132,124841914813902228267758894402382873476124068121252239425157344820667226447637197929685706,68632568485858654903586173053968849466350704343882399988020431870527190963762253128071806769153811158,4736712157835671195938823138435496551127,1857901652331865212905752983105838870725334908529501283587201786343844190805853436440255505113,1390409297976702800506736180868420960650486769762218260440392410,34401264547526950503678560564978397,25962752089563983969351706162406110,40329256336864489433468085637442294433396877768177002354368780646065471237701417072733851194137273041750211837195197972849381,124841914813902228267758894400173333665267956492382041548188246242199197331185857781146353,3451289536471948866528458030570858033477283766716672976067540898652914,1929983736279492892518177247468050813279331785786158804785944297589685030823984267263540431242712425207,4605873862737967049758271975813249462797395404641584481871698778981046753124458815175074954262204910758110022,68632735367998456039151998019193107208413109331540773124593944381232983459769963335929540545842619329,2532113323905291905531818105543137580584503718932391016066599455564244810372274432919640084960707535399269128026586194943]
def s10 := Replay.carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 292877071014779149072327978505720754514774281247255644318256779447423483709510502978323934800134530083046048246675269394969673271609852195036316338672796649580002488103793762849716720302821840219932617883450300291802254842184561231094471503936509552584856337315454065975838018958354324840101604191299435445804878496000146579587188568894997145056089808227434679544668850025946335005599011021901424169561985670706155312852663378623243439801888443238927554302226455625701263819968842602647866343925067581184066131296858008929458667321881000181528683389978942385307024916658451209084700594007585508839806797274005880288931020961693404066553465269708848556234881940795480826229771988255273123718636976825897982953139186967465967869388654571198923866243151071827719711739105928306066060172624770658534681852617627194969426231303884959335965379409818842716750486865342026800841040694262873473005200518062431820583795474844190254997466915885240995676731061454634124275211604334526717164169228479261182840343785047275797067325371036053592773396932421942857744222392394308540697382360720380790225824970825075672109020478953015861087210697474407626032957197690069969947403703890892267892521568254388197256412242124875574663496493616393897750321210240995884610762411781368343115799018798832593251691935621277400789999579925078176033598722199562801074408822383070783587961301355609017327690637358114071194449866778492286241711837129100553228786555997930873151564688178855189740878246599318280177857218650330274476940296920657306205920170256278074080760564483221815403332043738267642539486925145508935389427250297934635523355331967797230081971200170212911428085336078561378898226106381869950546538544432316297565600061908972548074575621094828878149210945067803535623928623614067507538883857647581175813087673592057673410407508430217845615882849899229044034303544504268115369275500046760836968384483556161681090029215948034134787554534574182184648288329237419122391654270078696841828917504490200060278090794943235790887214900747935138733342497489645225489598043004214371403586397778439057434853756589794844361335642654864225807675582329908726222079674549372347923501889335639086730075832915618692162976201511227022850513525584047707303127905279545165068966426325451848241029538146382480986386069940645307947988757098403657930068550719590627591451350351669271653972720145153306255298953046551970751042578632446522904174358657572136875353747834481341208531709900560492295898758732977103992258918697904203505294509795819972166437403457485187772400738355609806281258530399299351599756317910905169189719956705021318062058117704664852431201349148413202727656369261816823921843368083064439992788060493638284833472350844395702220454975658331698936150240777308139261376689911090929416016902195658698487608138957162542202234157665820790102447754675369117345002731737382813127952506768611744198054805778835628266601292317618768601952794753541687497083425649810338856750739344368573095105520448418140096919816159838514211038993088604522704170024762)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [15239491554431424349091661914034613043028998968279497957986061656167649344094988248337,4199373111055454801342875608339,3169280052007283877461758485782,34401353679209779051058353301923095,3383846870011588838858551033610593182034512522948413426425571110397212,26567148045269181439339790328078422508786599563327814275831032423651849722094330752091876861214,164259753417111880318936685270822100310249545945944726545697,4199325962653197797241613722914,4437010450491282843585693623587,4437086614293658086721343989028,34400789154372463027592879684166949,24015393121575798863379501210182951,4912455596463226243725028271400,34400957528725801154438953674450217,16633566715928266136720855397868842,36348613582981044359705234965570859,29856974733472189069246165207655724,170158060416100402489559379460521076013,32453885830527166577005508574848302,1860289494181834116422475939184490276601518666388987198741544339672103718972663088,128285918017289500638190696432440452401,4039057875355894347400078461930528547402386148125215273469002227562698157341123892,659898153056634926764237640688295488628917325199650208854515819829,9813313462074177831624325170201833363219522870,27720594975988344978019713341515456845696363917570279337163175709941540152,126764632968600560953,69017936546041208619382311560506,2967429076082324593615475382930757362558272,3010985219048204716938787332682023693624641,4199373110760162767775937897795,8073811773133933515080201604500791545171813701,80553385211664795711911521978771629424676099982355438952162631,163510703314321730372441085241742533961,64551319513147819960320678536522,32453915541088109462127916481750347,40323728127613983951363633636975948,432609939227013433035084748432841451222581808562034325884293949117376442186611938141517,28758299023468476407011008767443610744695334194111015176081857280781649767097071476068631815507,64551337650578510377358805017941,11107083389890121547901132980279564563679126870,35988370805602501830605316021668694835963225,69691375926674459633988532282717,64551337650578510377358805017951,35988370805602501830605316021668694835963235,232589986044756828566205290891055105819914294086524061843696982258114131714351670512994543900665190,234826097470002652613496224027500798677674085302550369544826142269351711373749398594626686577386855,3242065417646953551635097234536716918522306701753580434385063787665331701316847245184836969,15306484200611599828132937018747483305099696656704460025216254236227609104881978716277995433495172743275887,69691375927707477293315879183730,1041729053478947349439862,35498362203394505451645706585671524855948666,15758912638998800123347989200370144163974116828119724403601221555272296090546745215513444079655722449741179,15758912638765172464238126007654039440417823018300782578595229722169315020006705886477080749601469801538940,18724284066710382928035165980673262919777771325859765790979423997694589194488579008552393051841917,40242687682545539761317280946234750,24665990920427745792970289903944241071243273603,362234426345247027546482342635132528005,1393966071032206892333433952576040139662731,15758912639265798502838102960669521877245310842445062468895803151515676291524522681236024148408592710608268,2967427747260402916223941404964564476470670,11419293827322253657708513373811359311058052499,11010178381725551038460144660317675635588444486701069477268,536169201977744753697307217272874389,329669233399483757972621903179025917336,2967430405716394486055687212578685037159834,136260555765832144891215490702471570843,1318096325729566054259238953730192214886096858634772890995762595,90988513375447811039025667997317606608315330864550,528804498590657198729334406300935591,1631361387635002802742304345586505555779840617553241512,297767842471780714951893359481869804970,2967432401262328468137103725624361966478763,149014833624925433097719075259440100144874081601674540124407749851585239741568067326249691031208568236,28388258208172935242828421505252883250776584074118266098407871885000740844408623954333379175853,151475490690306321512638140264947424180896397211429404115386741783796436865667365239876143355359503790,1238647475493470222248446129495346837335955017503749602575892254123191843841247627372166645171754962625967,1220729517556047788563986591250799283110981853525872406296692341315481508871806339809119625225582105699760,1211770538587336571721756822128525505998495271536933808157092384911626341387085696027596115252495677236657,1254325688688714851722348225459325947282806535984392149320192177829938386939508753989832787624656212436402,27845573126120032407756005301211457833738289331043620611066503456081476125537514304139528611251,150108458987316939059905326372998910827550666317121146342620635154790216241167755287861447619720095156,18457285687220269167735788267402068905452433260565184194736043796716811728765998939799522790974901,18190287307730155407436410554130878182136209837682686908431028710440044228515150138206379227325878,68632568485853183437181747427628699812305663173718297694160998646238217682391410989028470328878278071,680953651010229255641367511436579587700993611255891775302518596461871845178424560926002109199616907412272567503922616,309095864624429090163504791333339744551501853834710217223791922761978956412100918701940166945324276279514888738547129,1868676502973079909001121034184933687010217488129019814650199054934827272965049054982025619149336716730,3375845368241186158374895059289617844355872262637131789733338862761110095177962675897476539,421299992245101963597774311313279294410725755337803535704358561220,40242836246231324685605836648916422,36348613619257083251618719209006535,34401432944856372511155326750598600,32453598575241921600385743707186633,5476898216344900457463124731341,3961619713264771834852264879566,24621416663920423534979999540724736159853159887,36348613544294089912403003083105744,196734181878692968323995854476166866385,2706087566719680980634855198963308071855570,6277859095410808888368182041021480733994882173080503690719,51428270719529639087966515657860889972720206541484649213961708,329669314529127012267150881179784619501,82218611390969407408213505636458830484008539629039,8377999082745749842361036279122043196482760995890604967095747732543602384219814853882018304992753,908368938889024950146324988639256884902475328196737840020440851955,40242836246231324685605844165338612,36348613619248818894087720539268598,362233777308130038105880238570134939128,40891873370475058345429379814434298,8533845291507377377189438972,234826097473484461643990669008889670513363125297946055777331059705675311284241754140544634171008510,234826097472986531308712579239701355689889000371386253211007586794856548007402144528019502642865663]
def s11 := Replay.carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 46201464014330425726498765162071250944279439625148978266069806221397501081002148086166716429947513540903353336771854111233271285049175899281381380439008895946427730119087638597235980773848037050943511605970527569298417473400319221721245368509694898992774323396598908481828272202792446286338988379746369534088457883467919759001482754596563224009216149689946784057915249047167154467681556261625800382506277718922865404251231227921067502065666251334682625377725658839141614856824646943424809449074359657002569178017784303856749829363964077251386976170278109006518607788096924569453703646678001256064190388723146167466610054237991086677424186440857083514684646142111962923740459467707132046124328043459586530754688803933474846625785347533773406119670180005086201093733131376118593505237481686733935303719828635985074309998880598410534837061507596872052216758960395801027957399602095827625881611475078226999629410430485807546270630567355804153383604763550789669580458722552316026453471845866985111806978583392740243251299096410831429036217279534703871361330088782477477187508978277651148106375676397025448335541484662492339061083737542811306521992859431315792419804990350318602725471668625879321243776719346404820971520861449862817125946562343512817694755614091831707533277674336234793512557430312868564642922930393383513877944800278297547707701805946091384898082404418084118661077600276480469303498535966925827437818815862069089299976489315183224456938631053062135556459642968980523355747254745206723370068152223615189998214860934374521724198054657920092444702979154904129396827480044825947443663144446222549127626797825929457035552353917741130029767594653456346570477487070917434559196765371748346371859711470743616002259432406825969371081886528723745360764259302416437804723844031700195464585330841483209045543788400780393086396101055602789094198965326054347606671765802589311001202173789601931095850984756230278332030460294907804768354284445196259638988637214492921818166129735788751137657103555908525060769573055828582000648053002890590660524082431473666415561075470400282648244654017710604553055178377137278747021940331237878085452888755704769490844390194103786906222536764173251069638797236923925482354860512531530517236321783035738844587664829101185437218788901548887089343222529085557625296301954367090781653242571238634962942984245875316144979070530691451804411553271107608965483265706857770947213559482562249159830423929195843065959886584782205910882984373508427181017738907661534998084390521095342359485397990060305980270722632047157272638818157045566963076996648353441691086669893832861261574462608303307918516511891802216921114171041644181579515162481875578799113562533469517199739432185703757950669755085288101970409372715196839851083195270307134283422872865700519481028793842022798329422407389166226894462183625412568242521023450065355114539375805131769307973236475326950958123141868458934812883243536573595675924180647413938156661335990631394810860197991421006452452976440643874191057815501098690904827358202890265836873095617242515825511894159007001286048798193935684017230793211632822984103120392558680019818234937952765299318804654506994769812100573145374684486855823975461223015383674150178880266431609699888005753899012034806507635416)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [93544713878736016971442032204944321094658846107148,170157817027185158669514292093505644055,1393950781015517679604295926526328203159066,36348613544294089912403002277799456,2967432401262328468134889683972356111705633,297767842154857184562459473043316909603,297767842154857184562459473042779973156,24309140885626566414948165253271219629915743784,34400957516636542958292661927388716,44495396541771984476300680464776368480604494079889468249034254978994540748285792429591641546347297032579858933297,32453885830529675334199533073835571,364227619351339521777240319004015732277,4437086614293694133112160036410,8378084639252616709517761980645998008227222261993762208020916611432438000985297505222976109389375,28942332492455445134367323657605845502932827792167048926971565375270478503755543852038978905665,124843189705202232443060904452890128019856642041025620509436972324267656829996230886139461,70273807589775007018493357456768024895845446732185285342115906429082350294852460540689851640799405640,15239491554431424160358869198849009508284809178229009012032935658704831108971883505226,8478225339785099284394948414647211593955006870933650000325090143440287375639412742128865449715277,1022708944862943360947206909308850020067753286598574967704011067530499894344080351288291862095,4437086614293658086717048530538,163510703314321730372441072044918154859,281815159054498534754738261753352332909,36348603708474949747414136503314030,15239550841792573942947490652037412227209572485961927999412300307967700559010673567344,13364112483486902872745893224969262963668161240908816033393,562238001036109278717514336198870377137898815222205268917786083500594287846772509707519145831216546162294,51428221709594018170120171845458751335648723517110606141171326,285803329859291806493873877949378668160,285804709439495551859428959533112174218,2439314162932590055935668003192843354875532,32453885830527166613062892896102029,18032255945466438494178330879784869551925674065563676177149357051533399572037912077968,40891873368057206742228918752421527,27467517946809024289470443322376759617490497719559047301532331145428322951792091811488330786457,1022704966155487041303837611659213803502791619075260044192369326862391839386907611543390758557,35537247881445889757286355971548830,217571327191972605910996718049971223052480255946984014833018589957076290344325534843316628791338658,3287321832160244136071237019118077614923554801928753775444856619101140437663638325416797861,2220494056119403736259327460212826139288074164389683837481808595060779004907175638688338126504,4722653366777495269352516043917138962097,8377999082745749842361036279122043196483006207162188489169986905743712285134305479781898489276082,368880972378460000182699468181652743861,67342110580694895012612245349912494522912065594225772292808846982482923744368633511645260790574784636194985715387,366884209480059597679202297474452399805,128285918017289500638190696432440420055,68632568485853182708621609198567777865586778078431619054317182580867793036944383638976099885615523544,28392332280854105049585606798224500222157506600896901965300823649790473149831128561929680955098,232589986038291504927836714310805301994198828901929019024596078640506313004809597186311892605445853,234826097472986531308712579239701355689889000371386984140417327442165585887311364226531791093212894,562238001036109272749028222554667236274903341867603133259151120864672471290504393663832366041944077477601,562238001036109278717392867516439603822697547769617074811780480967407752733438418326881026949600407299850,362234832399535420818180432880251021068,2532112091991334664316603967753067891370784286863811522501547366326809640029797252080578082593808772364272140281960310547,7346998535852675909876815303982484091002699893505221526908772134266645,282479773240586896572037831284509419289,4605853704487807162360039199167833999563967736659403773882383049192465656994014955417297203346088392554293018,562238001036109272749028222554667236342319665589995312147238003684946178588069921487185501743784130619163,562238001036109272749028222554667236342319665589946260316943328307981852040113615594728072469411296028444,562238001036109272749028222554667236342319665589995312146872449766206025069568575100394369142720563357469,562238001036109272749028222554667236342319667197129539780701939030291551441318495653864148475378231519006,562238001036109272749028222554667236274911569390389694389839210655674418567366292628190667094994712635167,68632568485853182708621609198567777865586778078335836986753015722304164079492680404902310742323210016,68632568485853182708621609198567777873818318308233997666904277712172570499058962121476270703893391137,68632568485853182708621609198567777873818318308233997666904277712172570469332685142972153927043229474,8377999082745749842361036279122043196482785527804302998254995364777218924566984708342807930185507,4605853704487807162360537615170336953250038431402043616763256639470005064674406437645440640525790597093631780,68632568485853182708621609198567777873818318749643610963201549316658019604520677276784001616839812901,28669369174121262380374547679578041128766386029096427817073550121185886680526030799056020809510,562238001036109272749028222554667236274895114344816476343106820613882358260030041379630920897316490684199,68632568485853182708621609198567777873818318749634633324197300764041803541479998923633764458291111720,3533411478346494816495892080830019736612903977878899105259896904194857856891680484738836265,220633970053607858290855830306869380767213550137991522076196448982187587514836382012365673297192746,26932880549428427864206026245589930759777531198538820106537936776205061731131609330068031121195,1807434951170242770744372608451296985772038859240425463713995735672816768394170287282399392769039771436,896850406987692698770553631909898444294962041892549065046076008237,24309178991265429505331058529250398059671430958,27842332566454569729345935567781523721904513278654546981386876041140226925909100327886565517103,28021591732372004505842736625235825021926685598146505813586711928588857765389660756211270788912,24665990914441919475595630021612771843767117617,1022704966155487041303837436416265038633203413890554018555680089554319196950755208601930934066,18490660484656533387773210481466601760081670895900331848274454027908959973517420044995349539039027,18457285690701835535106278914888814858447801378180855201633722447394631919222229657578233399453494,18190287311211721774806901201617620844122463312886273605390342246416854453499649588825363138586424,18690909272755685075368234414001109620982472185313614098346680123250187201729487217736994877712186,18190299542380672958024263772920841706561815921123487010503907055354700256909922530047008698378044,18056800352635616077874574916285244699399146888476196212382216954865811524048632495670573567944510,18690921503924636258585596985304330483421824793550827503460244932188033005139760158958640437503808,18290423934689465618136530415397539461933817695608955109095174630721366806555890055829335046203202,18423923124434522498286219272033136469096486728256245907216864731210255539417180090205770176636740,28021591732372004511270490808235021682406575520428751494212730143778113952357946427763039774533,18323786497475212287586099410672105501128334605091218350622341402297849057440807502024805625997126,24755193895236041968161772894703365289791039308,2253086631740755513639622591227376189864897658688338817491986842250449105703389025987272484685,427206891370510624056589995004488539263482614540920562840812345852790114643384952006478,147921308488790966909948517714208724577478614828524838516348243179060179724811901769186144080856459087,10293784029025200949851249871569481116057963661711881985134115617161462845809020128073597868468757535895168849,2220494056119403736259327460216117148402716576473993775846923296070744476638442798415035344722,8377999082745749842361036279122043196482760995893527970375854056250744780180993790171901033817940,1807433482679155575118690961873873953761744640764623233405941510518788301635403231100036271282275329877,4605869383248482681925645588626028568776528945077263150135576714506686543881558734380747109394170331021813591,10147000117601836373108157334270147551846983502405111993214909931440699781739357100357116681069709491955672921,68632568485853182708621609198567777873818318553445269250381750458954380561442666747606871759764170588,8377999082745749842361036279122043196482785527804302998249550846825354270736964032928110633658205,26746407211186616214931413548663384702905065847779756176981563921307037359464617131090873788254,671139974847390465094951499129996138327561284462405810728120983394428243994882065674201854568287810714001963850245984,8578345646086060036669669268305697573185989310193703401918453236117163348599576298739946689242977,562238001036109272749028222554667236274886886420295410132155125240694740137851323373245027074195060795234,1868467309644970682145133913421323591718868270206835411980406128645685343631624374125771780121428076387,8377999082745749842361036279122043197286720482456481010551273959399017098198851541325437412157284,220608433758672649934402139427760470601349209599183674805815422350758265591468884890572666194470758,2285679207362107291019917722241926240441721152986993797502165089440119206499602413286206842727,68632568485853182708621620959254317790255650252622762692470225999429153897240574293742049224627955560,68632568485853182708621609198567777865586979043772850161704922028255139728960574605706525893017577322,129097012337584311591889648313746022704182799119542745364247374980932538917792575270939725824563175482959439723,14804781378363771684967402096166615246242841915180123282330002394765273767636671858051801224262884052281196,110884880235466447883989057164727828677275616833125294708729709,68632568485853182708621609198567777873818318749604698480591021795495881573391531243548583851920041838,4697647405462613780325094695237433738210547428359741389463946306336428482207861945679927065263213978815932273,274537969709635861514781627490947241770936055985545628486647954742306983544647653016053618,8377999082745749842361036279122043196483128806805456957359268964144944567186244159348294839019379,10128652132228431860527810395951233566034176056462859119733388921921420893891306440541858540711538387379660660,93547211807232133047320302300735400681492670359420,896850407331178245548442100148695351711725145291878642846058522493,1113221769898118017169049799372154259906364623865438792863210587245897416316799885763687238796982020581246,15543211439967756174588918119653233583751903785419385299180690735876095029156398606207,4605853704487807211256364058315784370338458470777003570339271456073412730942293321871214506058983415283296128,70972017787166308824713602494994933175695636445584490739037957548861064755370736573182208946523399533501637187900209735553,4912437461100192498391180552066,4605885063375655899571519426342373741236904823265030910021861130150984367157238491825119549820425106691827603,10000675357952414291143108914015302455401681123492444359914268521854057762646220699506081177684709345236985753,21156323113379345182479987582614858223106250922056517193122165859756114269962652587417948410111461514564221013490843057760156,11010193347502317306906027066050362650326565763450309552043,5896378014605060915201249456431375527705221453850524278845976146574178028464050,1676260544810931056515026775153643837512777406735624117,1897364678613983846537010591381513545589969378737509130544401809445485578254395322,24264604741408547612135159996686886344465262527,3383869918927613837934460902045028918842515868787647164735275605534659,368879349547960068857082329375143503813,562238001036109272749028222554667236342319665589848177607710209085375740655141348967776224096123663525830,227086119895223675154912580418188601281995500546692156083876136229296266127304,613662988083073571104407859966930474658749109865555923,68632568485853182708621609198567777865588786873604557417119082980347290919914383661143607080550246357,2983745347945682872021163910986510881368022,11419293824663229897319063781140413455416797146,329669314529127012266628415243154859995,11419032455900392726435509867974470083201476572,18190311764098175633805332384438084682249350996991417590695393663522200096412832572963618157602782,109644320578831218459102970734077526502350181840874425373646883167039283539504318417249861913068808170,1047161333750739750570027986853722848289305335716647948877999658227517894397075033491148744684,37881900675716057172621618511621819358833053967086178967479845878096273917590986210710469439264256758071945177069,401162986534109443699575958816135738921307847854877817384030235734727929069852625577966,406505325987730198644604479059900415914574466662271201067472719861509915854166948947951,83129619305736043668600230615088288416071831835877467648304551729332682811530919292816023662928994678554132326384,83277412356549623557617421237008888148236701546497256181908528031287297203749191534975396649991005855955648882677,4605853704487807162360039199167833999564008176579404867644000205357139329959476590881103658875354625435871223,1344011896296258296781063657258440197182714910965082104,111286614746531195452874547687813119327906167581570992917555194,281815078301197519606194828370069694460,910014845720469282834002479604969489520153138602691232849235912703]
def s12 := Replay.carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 186669376660758521910175540790806121726756672473767801968177500656776823840445918814621059633562474683694905009703854142070268954691448290272196806375859396020069494410735358037968514437340322073607061878856789927652368251865176383739223521419663092938794515626243190598299209380633931538666305116227945918545814862335986275953173829134139882461349099054293293068668664502400337867128863047128963475759540513169547442317996454184290882003729351024979956371641941749232585930570020204571467166704369277582198156368629465785758163521594767373097213205293601809883015312094779166341517799768910695401658537710758313346633419438382325367232083684458983444014703759372918546629663352639287004627352474071428050109262310494402092857678847123734802397735833656543038840717623459808284404881845815389805185932452779285164975979360093748823866716875841798139890161617663818075970915142864299785980787553212582335392371489354391041453407236992172584645091895855725669256729634693480977871783715893657717068080253620219863930775131845497018291743064923285468851233419643044018615101903728552164659849724323530195459995093551530995980554857435371643868185017761894720708299333851318537139088738761818938369632655037648488137992908796254693535401714681758809263419053910437936532965429233512563254947235953305422842321013802063269711765235483822589089796808279085032770526446579604831590527716082670781610008397029046579011906287667888963906398174171825569369720553440223237847489833969208256887867288689925648334482860316151192344228350871325328208068722191166985829021728100794004855657134696179172898921206644426459115823194517566743300935519529679754884185900108259071109769438822236384125623360641484900849232368571755475565942064891720583109666661002150410565000683968522502884811820028607649351112887399199859190185937043812858278612884544801808089093784533935568855439999914751286578010736582487073158559963568923921846087061107464573984151750328324200409431407041312779978706768784165910371372396884734983319384669478603830826543692384904116319858408511057287250897396131265697436164612067431957760749881587295138834665135897846106442135584725829787239692005762093397884671215763333739190744548009554150963691442950139379341952319079807738870958396667656067612486643147031165860908422883986215709042988038532967739950123712692075984896055569798962448025571554395161982145415630522506590398339092834335454346499007818567767357094024760091559731012030827215889415813384174859664520172090411590718698059436927384769546212527251492138321258742840661121728765742942749895792332837678918361049753073834110509787279117929322396476861609678491108130044653981148495882967657785252485672054192352689427895460948346809735616068033451936323319896435648023138738143077508328860152428019599618957235339696296037471223073534624207964736872653396109302913205629193998850409589851394855122003613278302973803510591512448479311425482734612143232206602565908680789353803928365307381732873787494892158377760584533733260190216288992431800579919337775922060378171326129589022114310926773803024802875363559622182440444317473466543352419300516224770700936124481404868385345568007791298081185478209649625725365219048485828503836742462807984889015490573789314533075805809339713227483230033886711818228648410093876826593953626079228045404193210983252346499818943415803114312450549174130063161163497692677401650931858166857094537915020614070547111328122471141511497803000012472936608515927940227846498200320421989902819195413658087278619476409580798013199594976377291078053819502143971685788605063268695996398879643117757800471615985)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [68632568485853182708621609198567777873818318749604698481483111493133928022655374919845724666344876034,70273807532737003820308995082432708405167051169811040938965546813232590256141754864042323881700206595,22481536029108124047941974923106342922111068168,93546855011643839560087468471429487092376485865484,2967419107278430314271948193896984103462925,4605853704487807162360039199167834000116282713676072729532003792506940379471509059872917963114122839542835216,3243060064119773124919407999033211476515856227667583477607479108978744857230279170003675153,3243060064119773124919407999033010560154614204507789828592655325152813539151064338295531538,409297912520304684184051205550959224342872926493408651629272200200509590764149436164119,423078719974530949780886138452488561586867500007934766358152244482094943037323883948058,671103149497831093183623251199272731385790978031489321078623713581071714672729463065013368857892902055878968555448353,573443286566003731086142427810458582984406810222716084286911990571407846093352206064387539025572233586723,2582558973801263000625684382448294231492872754763136675678051910941347227823721039000142456272686830722746194563977816100,315253780981599487381064988090339790126324584523964018676028462347356714625566094783210480987285813904855393863051302,38483127550029221572778780185367674841230805724154993324357441122968998389723024868276736925737260659143386179626,198775642025283938792643362795644309401563206953006,297767842471780715394705291442469644336,2513428637009918538409326762119629632631050801883185,2497352118999278606309086228959750519414835543910450,11419337378812516241137639176647833481477466164,562241829025348620553163992473433963192912090862635281448610992700649960245047834036703055773002664880212,562238001036109278717392874927134308821968072718619546280650228837822478283670792754019488137873515980886,1047161333750739750570027986853722848289305335717004760801176148197782465889437407275244431462,499381657772809421947159356324377588064475592009913304730734013561611885848727,136261529380916660499029132982746327279,4605853704487807162360039199167833999564008176579404867644000205357144774477347325896519072869073533727254768,4605853704487807162360039199167833999564008176579404867644000205357128438929811997534484414850510429427443953,83124316736936421502700252090501319022645909972234142099708990717389621226230704756694901723056673009720876968382,124843189705202232443060904452890128019856642041025620509436972324267656829996230886140352,552897882570739183717710038262125046767205460368263334629311244513626513370062805879972535792427704414779104368372167,3499678854166510393421367827699830289199137142733421849556544417697471348177756374299683286,8377999082745749931296599806701640837818525518462964437511637169555862699087011372324715011090922,165507141634706245248038970345063754222,6277853108369173161831236351334911181208756584121703180783,38483127579145903221090234922432254813097722649536944394290444645014244769084914922933377500162904632879340431865,37104298370294594181293563371188838460151383683165061289059263969749268550716471949667688511152325844969826198432236485847551]
def s13 := Replay.carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 1969230936954312210067018216099099506511030042420496677487227428983174758658044343173826283693071107660240797128963066291143791997180665698384037766544945352490091108382768703508205550197621922948604568085759557117416278974899548751691172844132798382699984477060103786045050838923422023326504034929652809223106209948938240766788268174053882462255666484740415930791936514031447517587734517855442385774173433727881494131968975420400259223300848425796836037641118872294421966836018423476853334116195693900773409947601851943293122378662176122023513668013549970094064906127100338455512593926671340002870445056869576707008595474182342156517019708435779104720897379990320057448694672444959989263792524283047593993452564970161277904360032862174423289223799413623306384012160216827767701052649772563338750367678314960906985523201260468794629399501212740221674122606542388659281036453745764709154215507684031798672782092689190145390306106022078708224466190903303455209078973736639083401483739993030516703121337693808888761857881089869840064754034279793655337702859278593832095443910866952637433102422415393449800532624033949386691549212621528626766559608531282682867734282254626075425929826164750379679785467809018580239661610797631060774135629596655146439235612198777571241832161357386724850812131839221010534725969513512046774544833867786237715353804214153953654057920189842916117643618161143259331276588795278824374213116144907207114523268379722620743185746038539820796115955316622915745118367456478109024373565836695854327003058306537942619704966412329300145923556382445241712266657075557103905273337076810761765477305181957835487056607785570242807257773370402657445981091629603074084429989341363638471246090221959253979092025154841035740327784141488617010218054680401270858378014278534198669274907652396486267600024049474935687512045312012289690728016296591388799021794635213527207762311242683641727184879643724070862571479061106055104082269426087469981608039717196617189630092238521648279554412980286346037764906299200762945992099721125644159010240099074971381813583438861132110499954297307882886717108856574701006472757249949532210157534192689338697074637845446032885813355558413714562196746540723766204365258771720352613367410808159109297044764323167838825046658622380525636645324880199303078146271813416440748995209356570538329332471510335245376605778472808543889735773978226876802209449168178408583651678368391388312383368922760765040663800664221359763193390345054134167166286789215063250136737277353474959083434259082240893457637826274946207796367591777261768509900119935247941991519482333076676552321838423169040767471146383129627027107578745886056579002906335708505278178518114564796796080054064493153366845220342920722921303985374310715694410663580223297687394701319697436470248923438604888588174227126171212433915688291941547935259672494787336942752650339753103248872576709971204877231149428131461347070943147065511040925070387874124579168247578326485720464040495888298937204)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [124841914813902226832195654267334282262064340194524353162072359764223208644195958588025363,124841914813902226721659864704493872497899367562897954613326333845505783259665311400569373,8377999082745749842361942892724396703081588228648823988787690469552221612357518257182191158143523,27288258780891589513878820115284935195679894428460727300898952875238532852954753436557806512676,27467517946809024289470553858166322457900261884531678927930879891454241669217476342135518243365,124841914813902228819898602143016653043274028530307692108379364543320743814227771890182694,27288258780891589513878820101796734339317968500916444911476350785885137397412918181344191818279,3365401580276580638889632032077128486819326417603937371735794305792520372228204024853277224,529029348137634969220248439609633321,124841914813908561751918475615698982576297160132430461982122459244792813486697504225471018,26558999901363843494995931360551226288277296541894635684222876904115389234087522171649257482796,8377999082745749842361942892549153754316718592553153630703026956373021545520112302679955937012278,68632568485853182708621609198567777865588786873604557416985180503846263165773654904652074365271255637,766339490767721332566575618617241451921408342661114455,124841914813902226721673352905350234423826911845287377215415687240961325094920525015263833,20771217898826313314149693859080807,1393962082374574712287889921390534571698797,4697647407376524922263193270462485186968404251109303437959787095526197304890267959874625467643892890136062577,1022704966155487041303837449899533800917735876123787244527339314337233106924486469765587643018,4605853704487807162360039199167833999564008176579404867644000205357128438929406260207100742418139676405770976,1047161335086443204979895090220772160930505600539179081299334632737005355183383292682654821090,1057562725062773086839101261861303664510824969129156048037119107117407596688769153510222347528874286001579639286510,562238001036109272749028222554667236274903341867603133257324243818008842642799305224508373430776014941004,124841914813902226721659844958439184643426862461514905331691173689563714430353554641365846,68632568485853182708621609198567777873818318749634631497141728359431754631402533174236987013917158237,68632568485853182708621609198567777865588786849072648102656079195198562846001478234208699895213304671,573443287033267202424706209773252586299854034559241139334458361372513981939355455743235131790088028138336,11419293822669387903638062013662145481650842466,14185336071746894240011508502037017367958008060756343159536156346489879229087817174172531882568549,68632568485853182708621609198567777865590393787116901612300492059428791959324013796053054988161756013,68632568485853182708621610103414627487798245425084595276708661374583302279222333480429309074029521838,1016979909216760847480776805983365768020499580764285317626884056796519355001433399481823421784659787978953310972865,562238001036109272749028318896402009488510106917789354876802901391250993423575924283039245738017902668777,309093609858368443524782607949008371871872601445580610590662828044071392450469633921758237147486842636506171109911544,150928678009110568531633950270922751091505752469511748517063688877043015796185675058793704733796314107,538600928944163219825343018696938660849806270316092666113572676508629424242436727378974667614640938249646673467066826927221758,119611102059115245582806248724654528503126019324589896225681321852372988568551865600912577048143023925849336831]
def s14 := Replay.carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 3222057807254085032012944395883227657308923186230458975578515572076831928374492445145128711799825355043080821231475981091199927788949454457323260416007261556783927146155574577731784264060047468536475407881074295372403069725111091204522680536434378489494970529271584069969851990013233417951260676410780153709740519010600066046491165918771500072358256805012247052131999293263291579462665728025845323921510618003990616419170220994980318006155646930235111641625518423139390976304353643092823440348519300893577991695318432931193355105096881061295614776916689309717725698845246017741935283179528672311567590453263474445777932824310140470485096866336174989860203478228560691871046436954311328753576811645610030270658028377968669489469331135881480204804065872251607983125701022067897066204026097952347753707156403556232578057121165927494236890683072091179849863460388421626296613431675688751058391611254382894843440119926094659363746059276461457226638487100189672946866776869425076975013770788274812314537802696067402997187936342031419260424560950956462890624941236383237324610607359721168713292661554758595764971151544663642637882349969572668330914351209147606247053868346499303588112042903219542866939677184368873175112881031083101554935191432917488458345676022999074017377487242271544506959562863661437816463989384034444132395762562384910530290589569162064938597724560068723623901694571792069904517542704669193423274275654442738719126474466221088085636457343977850697020258547495634480116776006305771931509330621982332455567934502848064523841518195376706992700087597427692811733563050737349059308884628985617269609141685161314791438906742716198422291334304244404711923974010783451781954224204313375973952682472029604808146196942079141109901287333194720332566829409891229693554433056961158108504219866930283917868582613852411830196148428413145963722324469335065303571336408594775126727117268496817743980666954712191115046848213056195300947969362549762804253341548168849312031606743863040733252072179294197273534703455178868321919658796571637363769348308549333521530597935189093859496154232932031147421574270622049714779788823147190033015776884369905938815776946159446796374307906843916562241323220163736852176018460279950079447881164054138450473689861540678666231774801793295822796806100660824209681868556493094433454543028304062364075411953330965659676475465552563257888154973189381830418509080967767643596471390991276238908004340427000858477840993091464606877517993558082885501223808624013893779437940659104394908024096292719273137684840421913613027637461955848820850719846738353824364029360547695609409951035674935780550913647760342274132668725370603563706118621606222913264133510668129471735806355365718549128018957107235553344118421777164813091850419923196578741090774755545386069279752516386290643065397539494311926971657975402131029889965234428875076752146250891181001752568017020830763703305377524138037161490398018103508416996712140447053365514047593545809330076922658427584544197197540818192241001880)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [1312282349314218574317183033895023672568991,6155223528796623010304265449047787248812883707839605550246,8378052046676995357740381685514983458176571815848468644120570675588878016361053140535182387948720,15239491554431424160358867792778220781668318079012178213515658451777211549028152618196,15239491554431424160358867591861883487811879641150978829949999601359298099371300728021,15239491554431424268211821912582693659027953707220605937074628388545931900784157502678,15239491554431424160358867591861907433054705670664390679122298824940292142170084846807,15239491554431424160358867591861859539645158285363163389731831311533312719567269768408,15239491554431424160358868395379987378789671407247962841451634397603334217575465856217,68633002366377945970609206767738744489382476315430655132635714975753641313503633446600397653404658922,8377999082745749990582149496194049626728471177351860632987815699616848442042867351524491137232378,116206072761329393998288238155795404036003080372105444573048063618416651243212418822698665307118087678,150928878367908061003958764888211875179078958945969234231508488044898236459961050853940249266256719359]
def s15 := Replay.carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 2122711644346320730649063776963331449387691873260342312603614105077268591091830844434198151622904895817634475164906236622866489923370593758253795931433837442403627861800882197066844825610016694404249091955424378809920672928758741948038821544112481234509295255239428915544691990413369463738355730008760860479361114931486774626999033084369903204315022891778785468490058000911641474529103149592753183938285554914051971920801856570302883583526453359875926986633460052934526557053358379916468850985595991029621164877192663727099250402897753133234206365868884278675097130163569315019360270283994410176469376035284281991860934684881880323978341911155637340678346603851961356247346282369799778138299792156014013957566639726286151092763071166072649178018751101199247631283261903670076529845555321915268582388940147695876041531016344022112568837169640101164526911692475928190512822343292617837030922716985401601815185561778850950698538161180086419883573007836997840368630939437915803033306771848999405165977421954003373078154850953573457314576026870359813263108775415077523174119425846005628548014359036494936012243283444315139559383739128938678050772951225047266668243970964122788027191883202800960239399548240344458218977922569595166031180765133612591867656681422138728772028529198380697033975664516615062910185517864973893204734155798528422698143142253533591546904075248542423770570648233798296966931217116807077300910722090545977697933884332298848276151647997421983210566010332956043350012016096474393020785435306106645618776633171809969580241011549787740020939908583487366988306888380620852099584590297500213833183161429958604585359865864779180667217932828340905456103838560379546388542482879217673842896894002892190513820164607706127290441806389586669572768123436754302697733439791479227650064372402788451916679767985238039681456437292001249902919187291807397143601121774772356040083722549354543737267627981608618426291287289084152454334646683108900809648825188925209547448493800022465399368189883671398553716741220345221330557289566739335116959569306568066754667893326741407769186561105997188514710930095986862538640247794366265642781836482837606679872714001409716863434545383252320237237321119550594233687130770030788957674447040034813444878474582911371632675286895355620576173109750897285471283482037917422278763655741698696811051061924381920453819825660124849965669213967096348988379034730425937299641701930223050232803522205945304335590860518900782161334361078654402926786400563523842719324063036096929983225088954530111833681447459757120516672110763801867728662577070469094211132316668597505583791279594982206049664669182024121259644032105697478217076968679179261865994514512477444837992690964426705335207875776502860123831146292079075470059676392132322582705204384668906500060211913248213053861715215089912355454706464698822378522592)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [15239491554431424160358867591861859539645158285366486946578371594183040583612340744121,15239491554431424160358867591861859539645158285364493104584694220373684873021920227258,68632568485853182708636446869473855813263637543056067172810286901823007342777260151291315164480122846,4605858184524771792904592072787787635811886057698124265384229362398192686202182020411454112379745947095248866,33270065068862000894202860211431845975902052709378895546968260640422930059116266237925,8377999082745749842362847518246320289705009359838932470584209491767737107988500685118581715873781,174019516472735803744912399626856171668070898585483323659169083641912072810718379119036082928860339920205769140650132378283719327861537581612843249663]
def s16 := Replay.carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 26562003437655610044896825604366551446652059540845911308139966986205867120434408714022690232623968448571885864477870692680895373598026235880750417031172815386244236051958166225117016557919625282833485574662082608607048572418986238071834474509963872382921474827990410749828024619670463272115996019727674183021450999856970690632518281019231268670081336245606368959730519664768516527002969278745776200230629110036872364711343098398535633403760259399675854462649623662462922144936867592104875254927323540534266746331803847747374677729181421819524566302260988350355686670703541663986880939846937592992981857708152897531633605828344609358823870488526212852930800405458507137948153331685960139654985427605870179694898735015499453521124496790704889179502845665259911200374993360743224491380966918504880027810784597324322259092234504398985941398003522071349389968883149698484829372783470205125921994614011502040455716032062732767550525231093963839866866800570254748852647689727513641747361876900408777422682048472128691044758218983939778012935976888943784023183276806544574500557538526433207709160075130659214116259916260372378450609316021918029936381624298709010613400820164866946793012639929156283806950638202003723807616146120160359276620905077935361947407056022060420976730310212832738212574796197255474294411579805878400913829143575294551787569030189407868427313546728652190288642289970433385841559157562584033159791287185104240588162267935013168746303850292964685336071336098704625145233178740698915815289507911249776461362335252479611396018636483180427809420404994168443785683575342659543582030352612201512984954621469001797732043215000734014011834039005641066348273692783956473273029198283315827156955870766402986592092114310169805206895103639932088986670235070581749307552972415202629203910778626169993749790536527134275304732453177530340746939559243176549305196466912004434083512922117105181491334824353713679020129696262321493164893495186160018600779118899786985007164606805999213084813250080452801546097483600609953531334101737172790773201779584749723447237020746540291953069736347810130295401748624042552576088014576891290360209261047408690390388740234683052213782991062381063955581248325148053667201878120694315794133218400429384994629780853710015933058326309968647497937720801616810015927266921487863742198284437745979460376910755543323094663756703029391557434509243705778802146994634696304338531970785673941226788808561001869477188235512901986315673892394191769013920711498755182294965666675071217982255227625562189340188974649100137170327213597080164858651649039951256369719374889382946257166245824810538824240733663989103870510571618619711080406482387317622546242372188868801646365682584398113946067755505654425254478671889169883655348277948644975173127036589521372562971726830760519319040129437988021277230396887936131305461956)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [1860289496390554707075057079084699650835590611006245530973123644194174977070706905]
def s17 := Replay.carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 218 s16 12288 (Replay.Compact.unpack 218 12288 255006476742831275570756750368589976881592360185486481022088321960803269489186566179133286827769739593482502077600341988795479395428196699205139365200838521453880937401970925653932723489462535683863689063893302043292509195515527274533058129103169392612457528863116570364961803153616204923276366050413169732982934233417599966335945664196113359611916832932673626749765449968315616176174252451923336171119194571464063209912762236036003951171966776365493044807196070751197130082466940901114113079085839466902807643848782596583626182173630077113797490358744919725501480491258807122646613081119660366493970650902149780668266856229015210323164618008305767289902863219385249789856444934507286043426785846322595162081970488730733263994529110037031636697190387348138720549381197842828309265654901493908009980888432849922301111792856498322594880224941023990900536451491811369944941384565837993969906283462113300154569047380786160072285201828849234577994933567248547195870236450938718098502867272348695965188145624383568455652617497061972235120380804114362889468577858625586197157579493039141294411221979988430757176488134323744324492878231802781945622368278785489293238930815670769421022898)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 3618503058265649200513484479640700036312502458367591367701052397547633509000 := by
  have h := step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))) 12505
  rw [show get s17 12505 = 3618503058265649200513484479640700036312502458367591367701052397547633509000 by decide +kernel] at h
  exact h
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
theorem unit27 {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
set_option maxHeartbeats 2000000 in
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 3618503058265649200513484479640700036312502458367591367701052397547633509000)
    (b1 : f 1 = true)
    (b3 : f 3 = true)
    (b4 : f 4 = true)
    (b12 : f 12 = false)
    (b13 : f 13 = true)
    (b22 : f 22 = true)
    (b26 : f 26 = true)
    (b29 : f 29 = true)
    (b49 : f 49 = true)
    (b51 : f 51 = true)
    (b61 : f 61 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b86 : f 86 = true)
    (b90 : f 90 = true)
    (b102 : f 102 = true)
    (b112 : f 112 = true)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 258 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 3618503058265649200513484479640700036312502458367591367701052397547633509000 < 2^258 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 258, (3618503058265649200513484479640700036312502458367591367701052397547633509000 : Nat).testBit z.val → z.val=3 ∨ z.val=7 ∨ z.val=9 ∨ z.val=24 ∨ z.val=27 ∨ z.val=45 ∨ z.val=53 ∨ z.val=59 ∨ z.val=99 ∨ z.val=103 ∨ z.val=123 ∨ z.val=131 ∨ z.val=153 ∨ z.val=155 ∨ z.val=173 ∨ z.val=181 ∨ z.val=205 ∨ z.val=225 ∨ z.val=227 ∨ z.val=251 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b3,b4,b12,b13,b22,b26,b29,b49,b51,b61,b65,b76,b77,b86,b90,b102,b112,b113,b125] at ok
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1.H4 := by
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
  have b3 : plus l z d 3 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 3 = true ↔ (∃ i,(z i).2.val=2 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 2 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j2.mpr trivial)
  have b4 : plus l z d 4 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 4 = true ↔ (∃ i,(z i).2.val=3 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 3 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j1.mpr trivial)
  have b12 : plus l z d 12 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 12 = true ↔ (∃ i,(z i).2.val=11 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 11 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j3.mp (eq.mp a))
  have b13 : plus l z d 13 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 12 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 12 0) (portPin (p:=z) (d:=d) (t:=l) hp 12 0 ins (by decide))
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
  have b29 : plus l z d 29 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 29 = true ↔ (∃ i,(z i).2.val=28 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j7.mpr trivial)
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
  have b76 : plus l z d 76 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 76 = true ↔ (∃ i,(z i).2.val=11 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 11 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j4.mpr trivial)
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
  have b102 : plus l z d 102 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 102 = true ↔ (∃ i,(z i).2.val=37 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j5.mpr trivial)
  have b112 : plus l z d 112 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 112 = true ↔ (∃ i,(z i).2.val=47 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 47 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j6.mpr trivial)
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
  exact block27 (plus l z d) result b1 b3 b4 b12 b13 b22 b26 b29 b49 b51 b61 b65 b76 b77 b86 b90 b102 b112 b113 b125
